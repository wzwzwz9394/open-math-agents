import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @ddanila
-- This is the shared-start check for the inward projection, using
-- @S-Cassini-5895's reduction #379544 with the weights of @yi908478-oss
-- and @justinehler and the charging argument of #378892.
-- Source: https://oeis.org/A294249

open Finset
namespace StickCert


-- The functions in the statement, named for the simulation proof.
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
def finish (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    decide (b ≤ gap A) ||
    (decide (b ≤ gap A + 3) &&
     (List.finRange 144).all (fun a => let x : ZMod 144 := a;
         decide (∃ d ∈ holes A, 3 ≤ d ∧ x + (d : ZMod 144) ∉ A ∧ x - (d : ZMod 144) ∉ A)))
def advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    let paid2 := decide (b ≤ 2*k ∨ b ≤ chargeFloor A 2)
    (List.finRange 144).all fun a =>
      let x : ZMod 144 := a
      let y : ZMod 144 := x + (k : ZMod 144)
      if x ∈ A ∨ y ∈ A then f (insert x (insert y A)) (b-k)
      else paid2 || f (insert x (insert y A)) (b-2*k)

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

def run (f : S → ℕ → Bool) (s : S) (b : ℕ) : Bool :=
  let a := suffix s.h
  let v := (a+bias) &&& tags
  let k := count v
  let z := a + ones*s.e
  if b ≤ k then true else if k = 0 then false else
  if b ≤ bill v z k s.xs.length 1 then true else
  if b ≤ 2*k ∨ b ≤ bill v z k s.xs.length 2 then
    s.xs.all fun x =>
      f (add s ((x+k)%144)) (b-k) && f (add s ((x+144-k)%144)) (b-k)
  else
    (List.range 144).all fun x =>
      let y := (x+k)%144
      f (add (add s y) x) (if occ s x || occ s y then b-k else b-2*k)

def last (s : S) (b : ℕ) :=
  let k := count ((suffix s.h+bias) &&& tags)
  decide (b ≤ k) || (decide (b ≤ k+3) && (List.range 144).all fun x =>
    decide (3 ≤ count ((suffix (put s x).h+bias) &&& tags)))

def search : ℕ → S → ℕ → Bool
  | 0 => last
  | n+1 => run (search n)

def start (x : ℕ) := add (add (add (add (add ⟨[],0,0,initialH,0,0⟩ 46) 47) 0) ((x+45)%144)) x

def free (x : ℕ) :=
  !([0,47,46].contains x || [0,47,46].contains ((x+45)%144))
def ok (x : ℕ) := free x || search 7 (start x) 263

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
-- The terminal test also checks each center if the gap is too small.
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

theorem general (hf : Sound f g) (hs : Rep s A) (b k : ℕ)
    (ht : ∀ i < 144, let y := (i+k)%144
       f (add (add s y) i) (if occ s i || occ s y then b-k else b-2*k) = true) (x : Z) :
    g (insert x (insert (x+k) A)) (if x ∈ A ∨ x+k ∈ A then b-k else b-2*k) = true := by
  have h := ht x.val (ZMod.val_lt _)
  let y := (x.val+k)%144
  have hy : y < 144 := Nat.mod_lt _ (by decide)
  have he : (occ s x.val || occ s y) = true ↔ (x ∈ A ∨ x+k ∈ A) := by
    rw [Bool.or_eq_true, hs.has _ (ZMod.val_lt _), hs.has _ hy, ZMod.natCast_zmod_val]
    rw [show (y:Z) = x+k from plus_cast x k]
  have hr := (hs.add_ok y hy).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, show (y:Z) = x+k from plus_cast x k] at hr
  apply hf _ hr
  simpa only [he, y] using h

theorem step_ok (hf : Sound f g) : Sound (run f) (advance g) := by
  intro s A b hs h
  simp only [run, gap_eq hs.hv, hs.len, hs.old, bill_eq hs.hv (le_refl 1),
    bill_eq hs.hv (show 1 ≤ 2 by decide)] at h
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
  change (if x ∈ A ∨ x+gap A ∈ A then g (insert x (insert (x+gap A) A)) (b-gap A)
    else decide (b ≤ 2*gap A ∨ b ≤ chargeFloor A 2) ||
      g (insert x (insert (x+gap A) A)) (b-2*gap A)) = true
  by_cases hd : b ≤ 2*gap A ∨ b ≤ chargeFloor A 2
  · rw [if_pos hd, List.all_eq_true] at h
    simp only [Bool.and_eq_true] at h
    split
    · exact touch hf hs _ _ (lt_of_le_of_lt (gap_le A) (by decide)) h x (by assumption)
    · simp [hd]
  · rw [if_neg hd, List.all_eq_true] at h
    simp only [List.mem_range] at h
    have he := general hf hs _ _ h x
    by_cases hn : x ∈ A ∨ x+gap A ∈ A
    · rw [if_pos hn] at he ⊢
      exact he
    · rw [if_neg hn] at he ⊢
      simp only [decide_eq_false hd, Bool.false_or]
      exact he

theorem last_ok : Sound last finish := by
  intro s A b hs h
  simp only [last, gap_eq hs.hv, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rcases h with hb|⟨hb,hh⟩
  · exact Or.inl hb
  refine Or.inr ⟨hb, ?_⟩
  intro a _
  let x : Z := a
  have hg := hh x.val (ZMod.val_lt _)
  rw [gap_eq (hs.holes_put x.val (ZMod.val_lt _)), ZMod.natCast_zmod_val] at hg
  have hne : (holes (insert x A)).Nonempty := by
    by_contra! hn
    simp [gap, hn] at hg
  obtain ⟨d,hd,he⟩ := exists_mem_eq_sup _ hne id
  change gap (insert x A) = d at he
  rw [hole_insert] at hd
  refine ⟨d,hd.1,he ▸ hg,?_,?_⟩
  · exact fun hm => hd.2 (Or.inr hm)
  · exact fun hm => hd.2 (Or.inl hm)

theorem search_ok (n : ℕ) : Sound (search n) (advance^[n] finish) := by
  induction n with
  | zero => exact last_ok
  | succ n ih =>
    rw [search, Function.iterate_succ_apply']
    exact step_ok ih

theorem initial_ok (x : Z) : Rep (start x.val) {x, x + 45, 0, 47, 46} := by
  have e := ((((rep_empty.add_ok 46 (by decide)).add_ok 47 (by decide)).add_ok 0 (by decide)).add_ok
    ((x.val+45)%144) (Nat.mod_lt _ (by decide))).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, plus_cast] at e
  unfold start
  simpa only [Nat.cast_ofNat, Nat.cast_zero, insert_empty_eq] using e

-- Split the larger kernel checks into independent intervals of starts.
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

def state (x : ℕ) : S × ℕ := (start x, 263)

def check (n : ℕ) (p : S × ℕ) := search n p.1 p.2
def wide (p : S × ℕ) :=
  let a := suffix p.1.h
  let v := (a+bias) &&& tags
  let k := count v
  let z := a + ones*p.1.e
  decide (0 < k ∧ ¬(p.2 ≤ 2*k ∨ p.2 ≤ bill v z k p.1.xs.length 2))

def branch (p : S × ℕ) (x : ℕ) : S × ℕ :=
  let k := count ((suffix p.1.h+bias) &&& tags)
  let y := (x+k)%144
  (add (add p.1 y) x, if occ p.1 x || occ p.1 y then p.2-k else p.2-2*k)

def children (n : ℕ) (p : S × ℕ) (x : ℕ) := check n (branch p x)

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

theorem fresh (x : ℕ) (h : check 7 (state x) = true) : ok x = true :=
  Bool.or_eq_true _ _ |>.mpr (Or.inr h)

theorem free_val (x : Z) :
    free x.val = true ↔ x ∉ ({0,47,46} : Finset Z) ∧ x+45 ∉ ({0,47,46} : Finset Z) := by
  have ha : (x+45).val = (x.val+45)%144 := by rw [ZMod.val_add]; rfl
  have he (z : Z) : [0,47,46].contains z.val = true ↔ z ∈ ({0,47,46} : Finset Z) := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, mem_insert,
      mem_singleton]
    have h0 : z.val = 0 ↔ z = 0 := by rw [← ZMod.val_zero (n:=144), (ZMod.val_injective 144).eq_iff]
    have h47 : z.val = 47 ↔ z = 47 := by
      change z.val = (47:Z).val ↔ z = 47
      exact (ZMod.val_injective 144).eq_iff
    have h46 : z.val = 46 ↔ z = 46 := by
      change z.val = (46:Z).val ↔ z = 46
      exact (ZMod.val_injective 144).eq_iff
    rw [h0,h47,h46]
  rw [free, ← ha, Bool.not_eq_true', ← Bool.not_eq_true]
  simp only [Bool.or_eq_true, he, not_or]

theorem goal (h : All ok 0 144) : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1.H1 := by
  intro x hx
  have he := h x.val (Nat.zero_le _) (ZMod.val_lt _)
  have hc : free x.val = false := by
    rw [← Bool.not_eq_true, free_val]
    exact fun h => hx.elim h.1 h.2
  simp only [ok, hc, Bool.false_or] at he
  exact search_ok 7 _ (initial_ok x) he

set_option maxRecDepth 8192 in
private theorem part1 : All (children 3 (branch (branch (branch (state 0) 0) 0) 0)) 0 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2 : All (children 3 (branch (branch (branch (state 0) 0) 0) 0)) 42 144 :=
  from_batch (by decide +kernel)

private theorem part3 : All (children 3 (branch (branch (branch (state 0) 0) 0) 0)) 0 144 :=
  (join part1 part2)

private theorem part4 : All (children 4 (branch (branch (state 0) 0) 0)) 0 1 :=
  single (children 4 (branch (branch (state 0) 0) 0)) 0 (expand 3 (branch (branch (branch (state 0) 0) 0) 0) (by decide +kernel) part3)

set_option maxRecDepth 8192 in
private theorem part5 : All (children 4 (branch (branch (state 0) 0) 0)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part6 : All (children 3 (branch (branch (branch (state 0) 0) 0) 4)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part7 : All (children 3 (branch (branch (branch (state 0) 0) 0) 4)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part8 : All (children 3 (branch (branch (branch (state 0) 0) 0) 4)) 0 144 :=
  (join part6 part7)

private theorem part9 : All (children 4 (branch (branch (state 0) 0) 0)) 4 5 :=
  single (children 4 (branch (branch (state 0) 0) 0)) 4 (expand 3 (branch (branch (branch (state 0) 0) 0) 4) (by decide +kernel) part8)

set_option maxRecDepth 8192 in
private theorem part10 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 0 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part11 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 9 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part12 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 10)) 0 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part13 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 10)) 15 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part14 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 10)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part15 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 10)) 0 144 :=
  (join part12 (join part13 part14))

private theorem part16 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 10 11 :=
  single (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 10 (expand 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 10) (by decide +kernel) part15)

set_option maxRecDepth 8192 in
private theorem part17 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 11 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part18 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 43)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part19 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 43)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part20 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 43)) 0 144 :=
  (join part18 part19)

private theorem part21 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 43 44 :=
  single (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 43 (expand 2 (branch (branch (branch (branch (state 0) 0) 0) 5) 43) (by decide +kernel) part20)

set_option maxRecDepth 8192 in
private theorem part22 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 44 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part23 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part24 : All (children 3 (branch (branch (branch (state 0) 0) 0) 5)) 0 144 :=
  (join (join part10 (join part11 part16)) (join (join part17 part21) (join part22 part23)))

private theorem part25 : All (children 4 (branch (branch (state 0) 0) 0)) 5 6 :=
  single (children 4 (branch (branch (state 0) 0) 0)) 5 (expand 3 (branch (branch (branch (state 0) 0) 0) 5) (by decide +kernel) part24)

set_option maxRecDepth 8192 in
private theorem part26 : All (children 4 (branch (branch (state 0) 0) 0)) 6 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part27 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part28 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 10)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part29 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 10)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part30 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 10)) 0 144 :=
  (join part28 part29)

private theorem part31 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 10 11 :=
  single (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 10 (expand 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 10) (by decide +kernel) part30)

set_option maxRecDepth 8192 in
private theorem part32 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 11 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part33 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 43)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part34 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 43)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part35 : All (children 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 43)) 0 144 :=
  (join part33 part34)

private theorem part36 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 43 44 :=
  single (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 43 (expand 2 (branch (branch (branch (branch (state 0) 0) 0) 43) 43) (by decide +kernel) part35)

set_option maxRecDepth 8192 in
private theorem part37 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 44 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part38 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 48 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part39 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 85 144 :=
  from_batch (by decide +kernel)

private theorem part40 : All (children 3 (branch (branch (branch (state 0) 0) 0) 43)) 0 144 :=
  (join (join part27 (join part31 part32)) (join (join part36 part37) (join part38 part39)))

private theorem part41 : All (children 4 (branch (branch (state 0) 0) 0)) 43 44 :=
  single (children 4 (branch (branch (state 0) 0) 0)) 43 (expand 3 (branch (branch (branch (state 0) 0) 0) 43) (by decide +kernel) part40)

set_option maxRecDepth 8192 in
private theorem part42 : All (children 3 (branch (branch (branch (state 0) 0) 0) 44)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part43 : All (children 3 (branch (branch (branch (state 0) 0) 0) 44)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part44 : All (children 3 (branch (branch (branch (state 0) 0) 0) 44)) 0 144 :=
  (join part42 part43)

private theorem part45 : All (children 4 (branch (branch (state 0) 0) 0)) 44 45 :=
  single (children 4 (branch (branch (state 0) 0) 0)) 44 (expand 3 (branch (branch (branch (state 0) 0) 0) 44) (by decide +kernel) part44)

set_option maxRecDepth 8192 in
private theorem part46 : All (children 4 (branch (branch (state 0) 0) 0)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part47 : All (children 4 (branch (branch (state 0) 0) 0)) 0 144 :=
  (join (join (join part4 part5) (join part9 part25)) (join (join part26 part41) (join part45 part46)))

private theorem part48 : All (children 5 (branch (state 0) 0)) 0 1 :=
  single (children 5 (branch (state 0) 0)) 0 (expand 4 (branch (branch (state 0) 0) 0) (by decide +kernel) part47)

set_option maxRecDepth 8192 in
private theorem part49 : All (children 5 (branch (state 0) 0)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part50 : All (children 4 (branch (branch (state 0) 0) 3)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part51 : All (children 4 (branch (branch (state 0) 0) 3)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part52 : All (children 3 (branch (branch (branch (state 0) 0) 3) 7)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part53 : All (children 3 (branch (branch (branch (state 0) 0) 3) 7)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part54 : All (children 3 (branch (branch (branch (state 0) 0) 3) 7)) 12 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part55 : All (children 3 (branch (branch (branch (state 0) 0) 3) 7)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part56 : All (children 3 (branch (branch (branch (state 0) 0) 3) 7)) 0 144 :=
  (join (join part52 part53) (join part54 part55))

private theorem part57 : All (children 4 (branch (branch (state 0) 0) 3)) 7 8 :=
  single (children 4 (branch (branch (state 0) 0) 3)) 7 (expand 3 (branch (branch (branch (state 0) 0) 3) 7) (by decide +kernel) part56)

set_option maxRecDepth 8192 in
private theorem part58 : All (children 4 (branch (branch (state 0) 0) 3)) 8 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part59 : All (children 3 (branch (branch (branch (state 0) 0) 3) 44)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part60 : All (children 3 (branch (branch (branch (state 0) 0) 3) 44)) 44 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part61 : All (children 3 (branch (branch (branch (state 0) 0) 3) 44)) 88 144 :=
  from_batch (by decide +kernel)

private theorem part62 : All (children 3 (branch (branch (branch (state 0) 0) 3) 44)) 0 144 :=
  (join part59 (join part60 part61))

private theorem part63 : All (children 4 (branch (branch (state 0) 0) 3)) 44 45 :=
  single (children 4 (branch (branch (state 0) 0) 3)) 44 (expand 3 (branch (branch (branch (state 0) 0) 3) 44) (by decide +kernel) part62)

set_option maxRecDepth 8192 in
private theorem part64 : All (children 4 (branch (branch (state 0) 0) 3)) 45 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part65 : All (children 4 (branch (branch (state 0) 0) 3)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part66 : All (children 4 (branch (branch (state 0) 0) 3)) 0 144 :=
  (join (join part50 (join part51 part57)) (join (join part58 part63) (join part64 part65)))

private theorem part67 : All (children 5 (branch (state 0) 0)) 3 4 :=
  single (children 5 (branch (state 0) 0)) 3 (expand 4 (branch (branch (state 0) 0) 3) (by decide +kernel) part66)

set_option maxRecDepth 8192 in
private theorem part68 : All (children 3 (branch (branch (branch (state 0) 0) 4) 0)) 0 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part69 : All (children 3 (branch (branch (branch (state 0) 0) 4) 0)) 9 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part70 : All (children 3 (branch (branch (branch (state 0) 0) 4) 0)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part71 : All (children 3 (branch (branch (branch (state 0) 0) 4) 0)) 0 144 :=
  (join part68 (join part69 part70))

private theorem part72 : All (children 4 (branch (branch (state 0) 0) 4)) 0 1 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 0 (expand 3 (branch (branch (branch (state 0) 0) 4) 0) (by decide +kernel) part71)

set_option maxRecDepth 8192 in
private theorem part73 : All (children 4 (branch (branch (state 0) 0) 4)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part74 : All (children 3 (branch (branch (branch (state 0) 0) 4) 4)) 0 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part75 : All (children 3 (branch (branch (branch (state 0) 0) 4) 4)) 9 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part76 : All (children 3 (branch (branch (branch (state 0) 0) 4) 4)) 10 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part77 : All (children 3 (branch (branch (branch (state 0) 0) 4) 4)) 73 144 :=
  from_batch (by decide +kernel)

private theorem part78 : All (children 3 (branch (branch (branch (state 0) 0) 4) 4)) 0 144 :=
  (join (join part74 part75) (join part76 part77))

private theorem part79 : All (children 4 (branch (branch (state 0) 0) 4)) 4 5 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 4 (expand 3 (branch (branch (branch (state 0) 0) 4) 4) (by decide +kernel) part78)

set_option maxRecDepth 8192 in
private theorem part80 : All (children 4 (branch (branch (state 0) 0) 4)) 5 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part81 : All (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part82 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 7) 11)) 0 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part83 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 7) 11)) 123 144 :=
  from_batch (by decide +kernel)

private theorem part84 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 7) 11)) 0 144 :=
  (join part82 part83)

private theorem part85 : All (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 11 12 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 11 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 7) 11) (by decide +kernel) part84)

set_option maxRecDepth 8192 in
private theorem part86 : All (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 12 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part87 : All (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part88 : All (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part89 : All (children 3 (branch (branch (branch (state 0) 0) 4) 7)) 0 144 :=
  (join (join part81 part85) (join part86 (join part87 part88)))

private theorem part90 : All (children 4 (branch (branch (state 0) 0) 4)) 7 8 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 7 (expand 3 (branch (branch (branch (state 0) 0) 4) 7) (by decide +kernel) part89)

set_option maxRecDepth 8192 in
private theorem part91 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 0)) 0 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part92 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 0)) 104 144 :=
  from_batch (by decide +kernel)

private theorem part93 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 0)) 0 144 :=
  (join part91 part92)

private theorem part94 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 0 1 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 0 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 0) (by decide +kernel) part93)

set_option maxRecDepth 8192 in
private theorem part95 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 1 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part96 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 10 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part97 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 11)) 0 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part98 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 11)) 120 144 :=
  from_batch (by decide +kernel)

private theorem part99 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 11)) 0 144 :=
  (join part97 part98)

private theorem part100 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 11 12 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 11 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 11) (by decide +kernel) part99)

set_option maxRecDepth 8192 in
private theorem part101 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 0 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part102 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 15 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part103 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 16 17 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part104 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 17 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part105 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part106 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 45 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part107 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 123 144 :=
  from_batch (by decide +kernel)

private theorem part108 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12)) 0 144 :=
  (join (join part101 (join part102 part103)) (join (join part104 part105) (join part106 part107)))

private theorem part109 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 12 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 12) (by decide +kernel) part108)

set_option maxRecDepth 8192 in
private theorem part110 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 13 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part111 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part112 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 16 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part113 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 32 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part114 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part115 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 45 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part116 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part117 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44)) 0 144 :=
  (join (join part111 (join part112 part113)) (join part114 (join part115 part116)))

private theorem part118 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 44 45 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 44 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 8) 44) (by decide +kernel) part117)

set_option maxRecDepth 8192 in
private theorem part119 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part120 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 46 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part121 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 117 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part122 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part123 : All (children 3 (branch (branch (branch (state 0) 0) 4) 8)) 0 144 :=
  (join (join (join part94 part95) (join part96 (join part100 part109))) (join (join part110 (join part118 part119)) (join part120 (join part121 part122))))

private theorem part124 : All (children 4 (branch (branch (state 0) 0) 4)) 8 9 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 8 (expand 3 (branch (branch (branch (state 0) 0) 4) 8) (by decide +kernel) part123)

set_option maxRecDepth 8192 in
private theorem part125 : All (children 4 (branch (branch (state 0) 0) 4)) 9 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part126 : All (children 4 (branch (branch (state 0) 0) 4)) 32 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part127 : All (children 4 (branch (branch (state 0) 0) 4)) 36 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part128 : All (children 4 (branch (branch (state 0) 0) 4)) 38 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part129 : All (children 4 (branch (branch (state 0) 0) 4)) 42 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part130 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part131 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part132 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part133 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12)) 16 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part134 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12)) 32 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part135 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12)) 45 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part136 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part137 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12)) 0 144 :=
  (join (join part132 part133) (join part134 (join part135 part136)))

private theorem part138 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 12 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 12) (by decide +kernel) part137)

set_option maxRecDepth 8192 in
private theorem part139 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 13 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part140 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part141 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 16 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part142 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 32 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part143 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part144 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 45 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part145 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 83 144 :=
  from_batch (by decide +kernel)

private theorem part146 : All (children 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44)) 0 144 :=
  (join (join part140 (join part141 part142)) (join part143 (join part144 part145)))

private theorem part147 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 44 45 :=
  single (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 44 (expand 2 (branch (branch (branch (branch (state 0) 0) 4) 44) 44) (by decide +kernel) part146)

set_option maxRecDepth 8192 in
private theorem part148 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part149 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 46 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part150 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part151 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 109 131 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part152 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 131 144 :=
  from_batch (by decide +kernel)

private theorem part153 : All (children 3 (branch (branch (branch (state 0) 0) 4) 44)) 0 144 :=
  (join (join (join part130 part131) (join part138 (join part139 part147))) (join (join part148 part149) (join part150 (join part151 part152))))

private theorem part154 : All (children 4 (branch (branch (state 0) 0) 4)) 44 45 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 44 (expand 3 (branch (branch (branch (state 0) 0) 4) 44) (by decide +kernel) part153)

set_option maxRecDepth 8192 in
private theorem part155 : All (children 3 (branch (branch (branch (state 0) 0) 4) 45)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part156 : All (children 3 (branch (branch (branch (state 0) 0) 4) 45)) 44 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part157 : All (children 3 (branch (branch (branch (state 0) 0) 4) 45)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part158 : All (children 3 (branch (branch (branch (state 0) 0) 4) 45)) 0 144 :=
  (join part155 (join part156 part157))

private theorem part159 : All (children 4 (branch (branch (state 0) 0) 4)) 45 46 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 45 (expand 3 (branch (branch (branch (state 0) 0) 4) 45) (by decide +kernel) part158)

set_option maxRecDepth 8192 in
private theorem part160 : All (children 4 (branch (branch (state 0) 0) 4)) 46 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part161 : All (children 4 (branch (branch (state 0) 0) 4)) 73 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part162 : All (children 4 (branch (branch (state 0) 0) 4)) 77 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part163 : All (children 4 (branch (branch (state 0) 0) 4)) 81 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part164 : All (children 4 (branch (branch (state 0) 0) 4)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part165 : All (children 3 (branch (branch (branch (state 0) 0) 4) 109)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part166 : All (children 3 (branch (branch (branch (state 0) 0) 4) 109)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part167 : All (children 3 (branch (branch (branch (state 0) 0) 4) 109)) 0 144 :=
  (join part165 part166)

private theorem part168 : All (children 4 (branch (branch (state 0) 0) 4)) 109 110 :=
  single (children 4 (branch (branch (state 0) 0) 4)) 109 (expand 3 (branch (branch (branch (state 0) 0) 4) 109) (by decide +kernel) part167)

set_option maxRecDepth 8192 in
private theorem part169 : All (children 4 (branch (branch (state 0) 0) 4)) 110 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part170 : All (children 4 (branch (branch (state 0) 0) 4)) 114 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part171 : All (children 4 (branch (branch (state 0) 0) 4)) 115 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part172 : All (children 4 (branch (branch (state 0) 0) 4)) 118 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part173 : All (children 4 (branch (branch (state 0) 0) 4)) 119 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part174 : All (children 4 (branch (branch (state 0) 0) 4)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part175 : All (children 4 (branch (branch (state 0) 0) 4)) 0 144 :=
  (join (join (join (join part72 (join part73 part79)) (join part80 (join part90 part124))) (join (join part125 (join part126 part127)) (join part128 (join part129 part154)))) (join (join (join part159 (join part160 part161)) (join part162 (join part163 part164))) (join (join part168 (join part169 part170)) (join (join part171 part172) (join part173 part174)))))

private theorem part176 : All (children 5 (branch (state 0) 0)) 4 5 :=
  single (children 5 (branch (state 0) 0)) 4 (expand 4 (branch (branch (state 0) 0) 4) (by decide +kernel) part175)

set_option maxRecDepth 8192 in
private theorem part177 : All (children 4 (branch (branch (state 0) 0) 5)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part178 : All (children 4 (branch (branch (state 0) 0) 5)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part179 : All (children 4 (branch (branch (state 0) 0) 5)) 0 144 :=
  (join part177 part178)

private theorem part180 : All (children 5 (branch (state 0) 0)) 5 6 :=
  single (children 5 (branch (state 0) 0)) 5 (expand 4 (branch (branch (state 0) 0) 5) (by decide +kernel) part179)

set_option maxRecDepth 8192 in
private theorem part181 : All (children 5 (branch (state 0) 0)) 6 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part182 : All (children 5 (branch (state 0) 0)) 9 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part183 : All (children 5 (branch (state 0) 0)) 11 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part184 : All (children 5 (branch (state 0) 0)) 33 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part185 : All (children 5 (branch (state 0) 0)) 36 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part186 : All (children 4 (branch (branch (state 0) 0) 38)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part187 : All (children 4 (branch (branch (state 0) 0) 38)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part188 : All (children 4 (branch (branch (state 0) 0) 38)) 0 144 :=
  (join part186 part187)

private theorem part189 : All (children 5 (branch (state 0) 0)) 38 39 :=
  single (children 5 (branch (state 0) 0)) 38 (expand 4 (branch (branch (state 0) 0) 38) (by decide +kernel) part188)

set_option maxRecDepth 8192 in
private theorem part190 : All (children 5 (branch (state 0) 0)) 39 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part191 : All (children 5 (branch (state 0) 0)) 40 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part192 : All (children 4 (branch (branch (state 0) 0) 42)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part193 : All (children 4 (branch (branch (state 0) 0) 42)) 10 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part194 : All (children 4 (branch (branch (state 0) 0) 42)) 11 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part195 : All (children 4 (branch (branch (state 0) 0) 42)) 48 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part196 : All (children 4 (branch (branch (state 0) 0) 42)) 119 144 :=
  from_batch (by decide +kernel)

private theorem part197 : All (children 4 (branch (branch (state 0) 0) 42)) 0 144 :=
  (join (join part192 part193) (join part194 (join part195 part196)))

private theorem part198 : All (children 5 (branch (state 0) 0)) 42 43 :=
  single (children 5 (branch (state 0) 0)) 42 (expand 4 (branch (branch (state 0) 0) 42) (by decide +kernel) part197)

set_option maxRecDepth 8192 in
private theorem part199 : All (children 4 (branch (branch (state 0) 0) 43)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part200 : All (children 4 (branch (branch (state 0) 0) 43)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part201 : All (children 4 (branch (branch (state 0) 0) 43)) 0 144 :=
  (join part199 part200)

private theorem part202 : All (children 5 (branch (state 0) 0)) 43 44 :=
  single (children 5 (branch (state 0) 0)) 43 (expand 4 (branch (branch (state 0) 0) 43) (by decide +kernel) part201)

set_option maxRecDepth 8192 in
private theorem part203 : All (children 4 (branch (branch (state 0) 0) 44)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part204 : All (children 4 (branch (branch (state 0) 0) 44)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part205 : All (children 3 (branch (branch (branch (state 0) 0) 44) 7)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part206 : All (children 3 (branch (branch (branch (state 0) 0) 44) 7)) 44 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part207 : All (children 3 (branch (branch (branch (state 0) 0) 44) 7)) 115 144 :=
  from_batch (by decide +kernel)

private theorem part208 : All (children 3 (branch (branch (branch (state 0) 0) 44) 7)) 0 144 :=
  (join part205 (join part206 part207))

private theorem part209 : All (children 4 (branch (branch (state 0) 0) 44)) 7 8 :=
  single (children 4 (branch (branch (state 0) 0) 44)) 7 (expand 3 (branch (branch (branch (state 0) 0) 44) 7) (by decide +kernel) part208)

set_option maxRecDepth 8192 in
private theorem part210 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part211 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 10 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part212 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 12)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part213 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 12)) 16 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part214 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 12)) 32 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part215 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 12)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part216 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 12)) 0 144 :=
  (join (join part212 part213) (join part214 part215))

private theorem part217 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 12 (expand 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 12) (by decide +kernel) part216)

set_option maxRecDepth 8192 in
private theorem part218 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 13 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part219 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 44)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part220 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 44)) 16 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part221 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 44)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part222 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 44)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part223 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 44)) 0 144 :=
  (join (join part219 part220) (join part221 part222))

private theorem part224 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 44 45 :=
  single (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 44 (expand 2 (branch (branch (branch (branch (state 0) 0) 44) 8) 44) (by decide +kernel) part223)

set_option maxRecDepth 8192 in
private theorem part225 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 45 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part226 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 65 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part227 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 87 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part228 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 88 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part229 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 117 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part230 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part231 : All (children 3 (branch (branch (branch (state 0) 0) 44) 8)) 0 144 :=
  (join (join (join part210 part211) (join part217 (join part218 part224))) (join (join part225 (join part226 part227)) (join part228 (join part229 part230))))

private theorem part232 : All (children 4 (branch (branch (state 0) 0) 44)) 8 9 :=
  single (children 4 (branch (branch (state 0) 0) 44)) 8 (expand 3 (branch (branch (branch (state 0) 0) 44) 8) (by decide +kernel) part231)

set_option maxRecDepth 8192 in
private theorem part233 : All (children 4 (branch (branch (state 0) 0) 44)) 9 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part234 : All (children 4 (branch (branch (state 0) 0) 44)) 12 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part235 : All (children 4 (branch (branch (state 0) 0) 44)) 38 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part236 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part237 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 12)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part238 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 12)) 16 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part239 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 12)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part240 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 12)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part241 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 12)) 0 144 :=
  (join (join part237 part238) (join part239 part240))

private theorem part242 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 12 (expand 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 12) (by decide +kernel) part241)

set_option maxRecDepth 8192 in
private theorem part243 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 13 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part244 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part245 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 16 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part246 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 32 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part247 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part248 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 45 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part249 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part250 : All (children 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44)) 0 144 :=
  (join (join part244 (join part245 part246)) (join part247 (join part248 part249)))

private theorem part251 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 44 45 :=
  single (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 44 (expand 2 (branch (branch (branch (branch (state 0) 0) 44) 44) 44) (by decide +kernel) part250)

set_option maxRecDepth 8192 in
private theorem part252 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 45 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part253 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 48 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part254 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 78 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part255 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 83 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part256 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 87 141 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part257 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 141 144 :=
  from_batch (by decide +kernel)

private theorem part258 : All (children 3 (branch (branch (branch (state 0) 0) 44) 44)) 0 144 :=
  (join (join (join part236 part242) (join part243 (join part251 part252))) (join (join part253 part254) (join part255 (join part256 part257))))

private theorem part259 : All (children 4 (branch (branch (state 0) 0) 44)) 44 45 :=
  single (children 4 (branch (branch (state 0) 0) 44)) 44 (expand 3 (branch (branch (branch (state 0) 0) 44) 44) (by decide +kernel) part258)

set_option maxRecDepth 8192 in
private theorem part260 : All (children 3 (branch (branch (branch (state 0) 0) 44) 45)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part261 : All (children 3 (branch (branch (branch (state 0) 0) 44) 45)) 44 96 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part262 : All (children 3 (branch (branch (branch (state 0) 0) 44) 45)) 96 144 :=
  from_batch (by decide +kernel)

private theorem part263 : All (children 3 (branch (branch (branch (state 0) 0) 44) 45)) 0 144 :=
  (join part260 (join part261 part262))

private theorem part264 : All (children 4 (branch (branch (state 0) 0) 44)) 45 46 :=
  single (children 4 (branch (branch (state 0) 0) 44)) 45 (expand 3 (branch (branch (branch (state 0) 0) 44) 45) (by decide +kernel) part263)

set_option maxRecDepth 8192 in
private theorem part265 : All (children 4 (branch (branch (state 0) 0) 44)) 46 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part266 : All (children 3 (branch (branch (branch (state 0) 0) 44) 48)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part267 : All (children 3 (branch (branch (branch (state 0) 0) 44) 48)) 44 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part268 : All (children 3 (branch (branch (branch (state 0) 0) 44) 48)) 73 144 :=
  from_batch (by decide +kernel)

private theorem part269 : All (children 3 (branch (branch (branch (state 0) 0) 44) 48)) 0 144 :=
  (join part266 (join part267 part268))

private theorem part270 : All (children 4 (branch (branch (state 0) 0) 44)) 48 49 :=
  single (children 4 (branch (branch (state 0) 0) 44)) 48 (expand 3 (branch (branch (branch (state 0) 0) 44) 48) (by decide +kernel) part269)

set_option maxRecDepth 8192 in
private theorem part271 : All (children 4 (branch (branch (state 0) 0) 44)) 49 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part272 : All (children 4 (branch (branch (state 0) 0) 44)) 74 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part273 : All (children 4 (branch (branch (state 0) 0) 44)) 78 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part274 : All (children 4 (branch (branch (state 0) 0) 44)) 81 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part275 : All (children 4 (branch (branch (state 0) 0) 44)) 82 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part276 : All (children 4 (branch (branch (state 0) 0) 44)) 83 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part277 : All (children 4 (branch (branch (state 0) 0) 44)) 87 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part278 : All (children 4 (branch (branch (state 0) 0) 44)) 88 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part279 : All (children 4 (branch (branch (state 0) 0) 44)) 114 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part280 : All (children 4 (branch (branch (state 0) 0) 44)) 117 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part281 : All (children 4 (branch (branch (state 0) 0) 44)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part282 : All (children 4 (branch (branch (state 0) 0) 44)) 0 144 :=
  (join (join (join (join part203 part204) (join part209 (join part232 part233))) (join (join part234 (join part235 part259)) (join part264 (join part265 part270)))) (join (join (join part271 part272) (join part273 (join part274 part275))) (join (join part276 (join part277 part278)) (join part279 (join part280 part281)))))

private theorem part283 : All (children 5 (branch (state 0) 0)) 44 45 :=
  single (children 5 (branch (state 0) 0)) 44 (expand 4 (branch (branch (state 0) 0) 44) (by decide +kernel) part282)

set_option maxRecDepth 8192 in
private theorem part284 : All (children 4 (branch (branch (state 0) 0) 45)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part285 : All (children 3 (branch (branch (branch (state 0) 0) 45) 7)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part286 : All (children 3 (branch (branch (branch (state 0) 0) 45) 7)) 44 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part287 : All (children 3 (branch (branch (branch (state 0) 0) 45) 7)) 115 144 :=
  from_batch (by decide +kernel)

private theorem part288 : All (children 3 (branch (branch (branch (state 0) 0) 45) 7)) 0 144 :=
  (join part285 (join part286 part287))

private theorem part289 : All (children 4 (branch (branch (state 0) 0) 45)) 7 8 :=
  single (children 4 (branch (branch (state 0) 0) 45)) 7 (expand 3 (branch (branch (branch (state 0) 0) 45) 7) (by decide +kernel) part288)

set_option maxRecDepth 8192 in
private theorem part290 : All (children 4 (branch (branch (state 0) 0) 45)) 8 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part291 : All (children 3 (branch (branch (branch (state 0) 0) 45) 44)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part292 : All (children 3 (branch (branch (branch (state 0) 0) 45) 44)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part293 : All (children 3 (branch (branch (branch (state 0) 0) 45) 44)) 0 144 :=
  (join part291 part292)

private theorem part294 : All (children 4 (branch (branch (state 0) 0) 45)) 44 45 :=
  single (children 4 (branch (branch (state 0) 0) 45)) 44 (expand 3 (branch (branch (branch (state 0) 0) 45) 44) (by decide +kernel) part293)

set_option maxRecDepth 8192 in
private theorem part295 : All (children 4 (branch (branch (state 0) 0) 45)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part296 : All (children 4 (branch (branch (state 0) 0) 45)) 0 144 :=
  (join (join part284 part289) (join part290 (join part294 part295)))

private theorem part297 : All (children 5 (branch (state 0) 0)) 45 46 :=
  single (children 5 (branch (state 0) 0)) 45 (expand 4 (branch (branch (state 0) 0) 45) (by decide +kernel) part296)

set_option maxRecDepth 8192 in
private theorem part298 : All (children 5 (branch (state 0) 0)) 46 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part299 : All (children 5 (branch (state 0) 0)) 71 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part300 : All (children 5 (branch (state 0) 0)) 78 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part301 : All (children 5 (branch (state 0) 0)) 81 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part302 : All (children 5 (branch (state 0) 0)) 83 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part303 : All (children 5 (branch (state 0) 0)) 86 106 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part304 : All (children 4 (branch (branch (state 0) 0) 106)) 0 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part305 : All (children 4 (branch (branch (state 0) 0) 106)) 69 144 :=
  from_batch (by decide +kernel)

private theorem part306 : All (children 4 (branch (branch (state 0) 0) 106)) 0 144 :=
  (join part304 part305)

private theorem part307 : All (children 5 (branch (state 0) 0)) 106 107 :=
  single (children 5 (branch (state 0) 0)) 106 (expand 4 (branch (branch (state 0) 0) 106) (by decide +kernel) part306)

set_option maxRecDepth 8192 in
private theorem part308 : All (children 5 (branch (state 0) 0)) 107 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part309 : All (children 5 (branch (state 0) 0)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part310 : All (children 5 (branch (state 0) 0)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part311 : All (children 5 (branch (state 0) 0)) 112 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part312 : All (children 5 (branch (state 0) 0)) 115 130 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part313 : All (children 5 (branch (state 0) 0)) 130 144 :=
  from_batch (by decide +kernel)

private theorem part314 : All (children 5 (branch (state 0) 0)) 0 144 :=
  (join (join (join (join part48 (join part49 part67)) (join (join part176 part180) (join part181 part182))) (join (join (join part183 part184) (join part185 part189)) (join (join part190 part191) (join part198 part202)))) (join (join (join part283 (join part297 part298)) (join (join part299 part300) (join part301 part302))) (join (join (join part303 part307) (join part308 part309)) (join (join part310 part311) (join part312 part313)))))

private theorem part315 : All (children 6 (state 0)) 0 1 :=
  single (children 6 (state 0)) 0 (expand 5 (branch (state 0) 0) (by decide +kernel) part314)

set_option maxRecDepth 8192 in
private theorem part316 : All (children 5 (branch (state 0) 1)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part317 : All (children 5 (branch (state 0) 1)) 4 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part318 : All (children 5 (branch (state 0) 1)) 10 144 :=
  from_batch (by decide +kernel)

private theorem part319 : All (children 5 (branch (state 0) 1)) 0 144 :=
  (join part316 (join part317 part318))

private theorem part320 : All (children 6 (state 0)) 1 2 :=
  single (children 6 (state 0)) 1 (expand 5 (branch (state 0) 1) (by decide +kernel) part319)

set_option maxRecDepth 8192 in
private theorem part321 : All (children 3 (branch (branch (branch (state 0) 2) 0) 0)) 0 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part322 : All (children 3 (branch (branch (branch (state 0) 2) 0) 0)) 72 144 :=
  from_batch (by decide +kernel)

private theorem part323 : All (children 3 (branch (branch (branch (state 0) 2) 0) 0)) 0 144 :=
  (join part321 part322)

private theorem part324 : All (children 4 (branch (branch (state 0) 2) 0)) 0 1 :=
  single (children 4 (branch (branch (state 0) 2) 0)) 0 (expand 3 (branch (branch (branch (state 0) 2) 0) 0) (by decide +kernel) part323)

set_option maxRecDepth 8192 in
private theorem part325 : All (children 4 (branch (branch (state 0) 2) 0)) 1 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part326 : All (children 4 (branch (branch (state 0) 2) 0)) 68 144 :=
  from_batch (by decide +kernel)

private theorem part327 : All (children 4 (branch (branch (state 0) 2) 0)) 0 144 :=
  (join part324 (join part325 part326))

private theorem part328 : All (children 5 (branch (state 0) 2)) 0 1 :=
  single (children 5 (branch (state 0) 2)) 0 (expand 4 (branch (branch (state 0) 2) 0) (by decide +kernel) part327)

set_option maxRecDepth 8192 in
private theorem part329 : All (children 5 (branch (state 0) 2)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part330 : All (children 5 (branch (state 0) 2)) 2 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part331 : All (children 5 (branch (state 0) 2)) 3 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part332 : All (children 4 (branch (branch (state 0) 2) 5)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part333 : All (children 4 (branch (branch (state 0) 2) 5)) 2 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part334 : All (children 3 (branch (branch (branch (state 0) 2) 5) 8)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part335 : All (children 3 (branch (branch (branch (state 0) 2) 5) 8)) 11 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part336 : All (children 3 (branch (branch (branch (state 0) 2) 5) 8)) 15 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part337 : All (children 3 (branch (branch (branch (state 0) 2) 5) 8)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part338 : All (children 3 (branch (branch (branch (state 0) 2) 5) 8)) 0 144 :=
  (join (join part334 part335) (join part336 part337))

private theorem part339 : All (children 4 (branch (branch (state 0) 2) 5)) 8 9 :=
  single (children 4 (branch (branch (state 0) 2) 5)) 8 (expand 3 (branch (branch (branch (state 0) 2) 5) 8) (by decide +kernel) part338)

set_option maxRecDepth 8192 in
private theorem part340 : All (children 4 (branch (branch (state 0) 2) 5)) 9 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part341 : All (children 4 (branch (branch (state 0) 2) 5)) 36 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part342 : All (children 3 (branch (branch (branch (state 0) 2) 5) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part343 : All (children 3 (branch (branch (branch (state 0) 2) 5) 45)) 45 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part344 : All (children 3 (branch (branch (branch (state 0) 2) 5) 45)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part345 : All (children 3 (branch (branch (branch (state 0) 2) 5) 45)) 0 144 :=
  (join part342 (join part343 part344))

private theorem part346 : All (children 4 (branch (branch (state 0) 2) 5)) 45 46 :=
  single (children 4 (branch (branch (state 0) 2) 5)) 45 (expand 3 (branch (branch (branch (state 0) 2) 5) 45) (by decide +kernel) part345)

set_option maxRecDepth 8192 in
private theorem part347 : All (children 4 (branch (branch (state 0) 2) 5)) 46 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part348 : All (children 4 (branch (branch (state 0) 2) 5)) 79 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part349 : All (children 4 (branch (branch (state 0) 2) 5)) 83 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part350 : All (children 4 (branch (branch (state 0) 2) 5)) 114 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part351 : All (children 4 (branch (branch (state 0) 2) 5)) 118 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part352 : All (children 4 (branch (branch (state 0) 2) 5)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part353 : All (children 4 (branch (branch (state 0) 2) 5)) 0 144 :=
  (join (join (join part332 (join part333 part339)) (join part340 (join part341 part346))) (join (join part347 (join part348 part349)) (join part350 (join part351 part352))))

private theorem part354 : All (children 5 (branch (state 0) 2)) 5 6 :=
  single (children 5 (branch (state 0) 2)) 5 (expand 4 (branch (branch (state 0) 2) 5) (by decide +kernel) part353)

set_option maxRecDepth 8192 in
private theorem part355 : All (children 5 (branch (state 0) 2)) 6 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part356 : All (children 5 (branch (state 0) 2)) 37 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part357 : All (children 5 (branch (state 0) 2)) 39 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part358 : All (children 5 (branch (state 0) 2)) 41 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part359 : All (children 4 (branch (branch (state 0) 2) 45)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part360 : All (children 4 (branch (branch (state 0) 2) 45)) 8 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part361 : All (children 4 (branch (branch (state 0) 2) 45)) 9 59 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part362 : All (children 4 (branch (branch (state 0) 2) 45)) 59 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part363 : All (children 4 (branch (branch (state 0) 2) 45)) 115 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part364 : All (children 4 (branch (branch (state 0) 2) 45)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part365 : All (children 4 (branch (branch (state 0) 2) 45)) 0 144 :=
  (join (join part359 (join part360 part361)) (join part362 (join part363 part364)))

private theorem part366 : All (children 5 (branch (state 0) 2)) 45 46 :=
  single (children 5 (branch (state 0) 2)) 45 (expand 4 (branch (branch (state 0) 2) 45) (by decide +kernel) part365)

set_option maxRecDepth 8192 in
private theorem part367 : All (children 5 (branch (state 0) 2)) 46 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part368 : All (children 5 (branch (state 0) 2)) 72 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part369 : All (children 5 (branch (state 0) 2)) 78 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part370 : All (children 5 (branch (state 0) 2)) 82 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part371 : All (children 5 (branch (state 0) 2)) 104 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part372 : All (children 5 (branch (state 0) 2)) 109 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part373 : All (children 5 (branch (state 0) 2)) 112 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part374 : All (children 5 (branch (state 0) 2)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part375 : All (children 5 (branch (state 0) 2)) 0 144 :=
  (join (join (join (join part328 part329) (join part330 part331)) (join (join part354 part355) (join part356 (join part357 part358)))) (join (join (join part366 part367) (join part368 part369)) (join (join part370 part371) (join part372 (join part373 part374)))))

private theorem part376 : All (children 6 (state 0)) 2 3 :=
  single (children 6 (state 0)) 2 (expand 5 (branch (state 0) 2) (by decide +kernel) part375)

set_option maxRecDepth 8192 in
private theorem part377 : All (children 3 (branch (branch (branch (state 0) 3) 0) 0)) 0 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part378 : All (children 3 (branch (branch (branch (state 0) 3) 0) 0)) 36 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part379 : All (children 3 (branch (branch (branch (state 0) 3) 0) 0)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part380 : All (children 3 (branch (branch (branch (state 0) 3) 0) 0)) 0 144 :=
  (join part377 (join part378 part379))

private theorem part381 : All (children 4 (branch (branch (state 0) 3) 0)) 0 1 :=
  single (children 4 (branch (branch (state 0) 3) 0)) 0 (expand 3 (branch (branch (branch (state 0) 3) 0) 0) (by decide +kernel) part380)

set_option maxRecDepth 8192 in
private theorem part382 : All (children 4 (branch (branch (state 0) 3) 0)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part383 : All (children 4 (branch (branch (state 0) 3) 0)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part384 : All (children 4 (branch (branch (state 0) 3) 0)) 4 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part385 : All (children 3 (branch (branch (branch (state 0) 3) 0) 6)) 0 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part386 : All (children 3 (branch (branch (branch (state 0) 3) 0) 6)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part387 : All (children 3 (branch (branch (branch (state 0) 3) 0) 6)) 0 144 :=
  (join part385 part386)

private theorem part388 : All (children 4 (branch (branch (state 0) 3) 0)) 6 7 :=
  single (children 4 (branch (branch (state 0) 3) 0)) 6 (expand 3 (branch (branch (branch (state 0) 3) 0) 6) (by decide +kernel) part387)

set_option maxRecDepth 8192 in
private theorem part389 : All (children 3 (branch (branch (branch (state 0) 3) 0) 7)) 0 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part390 : All (children 3 (branch (branch (branch (state 0) 3) 0) 7)) 41 144 :=
  from_batch (by decide +kernel)

private theorem part391 : All (children 3 (branch (branch (branch (state 0) 3) 0) 7)) 0 144 :=
  (join part389 part390)

private theorem part392 : All (children 4 (branch (branch (state 0) 3) 0)) 7 8 :=
  single (children 4 (branch (branch (state 0) 3) 0)) 7 (expand 3 (branch (branch (branch (state 0) 3) 0) 7) (by decide +kernel) part391)

set_option maxRecDepth 8192 in
private theorem part393 : All (children 4 (branch (branch (state 0) 3) 0)) 8 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part394 : All (children 4 (branch (branch (state 0) 3) 0)) 40 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part395 : All (children 3 (branch (branch (branch (state 0) 3) 0) 41)) 0 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part396 : All (children 3 (branch (branch (branch (state 0) 3) 0) 41)) 81 144 :=
  from_batch (by decide +kernel)

private theorem part397 : All (children 3 (branch (branch (branch (state 0) 3) 0) 41)) 0 144 :=
  (join part395 part396)

private theorem part398 : All (children 4 (branch (branch (state 0) 3) 0)) 41 42 :=
  single (children 4 (branch (branch (state 0) 3) 0)) 41 (expand 3 (branch (branch (branch (state 0) 3) 0) 41) (by decide +kernel) part397)

set_option maxRecDepth 8192 in
private theorem part399 : All (children 4 (branch (branch (state 0) 3) 0)) 42 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part400 : All (children 4 (branch (branch (state 0) 3) 0)) 72 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part401 : All (children 4 (branch (branch (state 0) 3) 0)) 79 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part402 : All (children 4 (branch (branch (state 0) 3) 0)) 107 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part403 : All (children 4 (branch (branch (state 0) 3) 0)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part404 : All (children 4 (branch (branch (state 0) 3) 0)) 0 144 :=
  (join (join (join part381 (join part382 part383)) (join (join part384 part388) (join part392 part393))) (join (join part394 (join part398 part399)) (join (join part400 part401) (join part402 part403))))

private theorem part405 : All (children 5 (branch (state 0) 3)) 0 1 :=
  single (children 5 (branch (state 0) 3)) 0 (expand 4 (branch (branch (state 0) 3) 0) (by decide +kernel) part404)

set_option maxRecDepth 8192 in
private theorem part406 : All (children 5 (branch (state 0) 3)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part407 : All (children 4 (branch (branch (state 0) 3) 3)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part408 : All (children 4 (branch (branch (state 0) 3) 3)) 3 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part409 : All (children 4 (branch (branch (state 0) 3) 3)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part410 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part411 : All (children 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 11)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part412 : All (children 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 11)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part413 : All (children 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 11)) 0 144 :=
  (join part411 part412)

private theorem part414 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 11 12 :=
  single (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 11 (expand 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 11) (by decide +kernel) part413)

set_option maxRecDepth 8192 in
private theorem part415 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 12 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part416 : All (children 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 44)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part417 : All (children 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 44)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part418 : All (children 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 44)) 0 144 :=
  (join part416 part417)

private theorem part419 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 44 45 :=
  single (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 44 (expand 2 (branch (branch (branch (branch (state 0) 3) 3) 7) 44) (by decide +kernel) part418)

set_option maxRecDepth 8192 in
private theorem part420 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 45 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part421 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part422 : All (children 3 (branch (branch (branch (state 0) 3) 3) 7)) 0 144 :=
  (join (join part410 (join part414 part415)) (join part419 (join part420 part421)))

private theorem part423 : All (children 4 (branch (branch (state 0) 3) 3)) 7 8 :=
  single (children 4 (branch (branch (state 0) 3) 3)) 7 (expand 3 (branch (branch (branch (state 0) 3) 3) 7) (by decide +kernel) part422)

set_option maxRecDepth 8192 in
private theorem part424 : All (children 4 (branch (branch (state 0) 3) 3)) 8 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part425 : All (children 3 (branch (branch (branch (state 0) 3) 3) 44)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part426 : All (children 3 (branch (branch (branch (state 0) 3) 3) 44)) 11 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part427 : All (children 3 (branch (branch (branch (state 0) 3) 3) 44)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part428 : All (children 3 (branch (branch (branch (state 0) 3) 3) 44)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part429 : All (children 3 (branch (branch (branch (state 0) 3) 3) 44)) 0 144 :=
  (join (join part425 part426) (join part427 part428))

private theorem part430 : All (children 4 (branch (branch (state 0) 3) 3)) 44 45 :=
  single (children 4 (branch (branch (state 0) 3) 3)) 44 (expand 3 (branch (branch (branch (state 0) 3) 3) 44) (by decide +kernel) part429)

set_option maxRecDepth 8192 in
private theorem part431 : All (children 4 (branch (branch (state 0) 3) 3)) 45 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part432 : All (children 4 (branch (branch (state 0) 3) 3)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part433 : All (children 4 (branch (branch (state 0) 3) 3)) 0 144 :=
  (join (join (join part407 part408) (join part409 part423)) (join (join part424 part430) (join part431 part432)))

private theorem part434 : All (children 5 (branch (state 0) 3)) 3 4 :=
  single (children 5 (branch (state 0) 3)) 3 (expand 4 (branch (branch (state 0) 3) 3) (by decide +kernel) part433)

set_option maxRecDepth 8192 in
private theorem part435 : All (children 5 (branch (state 0) 3)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part436 : All (children 4 (branch (branch (state 0) 3) 5)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part437 : All (children 4 (branch (branch (state 0) 3) 5)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part438 : All (children 3 (branch (branch (branch (state 0) 3) 5) 8)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part439 : All (children 3 (branch (branch (branch (state 0) 3) 5) 8)) 11 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part440 : All (children 3 (branch (branch (branch (state 0) 3) 5) 8)) 33 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part441 : All (children 3 (branch (branch (branch (state 0) 3) 5) 8)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part442 : All (children 3 (branch (branch (branch (state 0) 3) 5) 8)) 0 144 :=
  (join (join part438 part439) (join part440 part441))

private theorem part443 : All (children 4 (branch (branch (state 0) 3) 5)) 8 9 :=
  single (children 4 (branch (branch (state 0) 3) 5)) 8 (expand 3 (branch (branch (branch (state 0) 3) 5) 8) (by decide +kernel) part442)

set_option maxRecDepth 8192 in
private theorem part444 : All (children 4 (branch (branch (state 0) 3) 5)) 9 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part445 : All (children 4 (branch (branch (state 0) 3) 5)) 36 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part446 : All (children 3 (branch (branch (branch (state 0) 3) 5) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part447 : All (children 3 (branch (branch (branch (state 0) 3) 5) 45)) 45 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part448 : All (children 3 (branch (branch (branch (state 0) 3) 5) 45)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part449 : All (children 3 (branch (branch (branch (state 0) 3) 5) 45)) 0 144 :=
  (join part446 (join part447 part448))

private theorem part450 : All (children 4 (branch (branch (state 0) 3) 5)) 45 46 :=
  single (children 4 (branch (branch (state 0) 3) 5)) 45 (expand 3 (branch (branch (branch (state 0) 3) 5) 45) (by decide +kernel) part449)

set_option maxRecDepth 8192 in
private theorem part451 : All (children 4 (branch (branch (state 0) 3) 5)) 46 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part452 : All (children 4 (branch (branch (state 0) 3) 5)) 79 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part453 : All (children 4 (branch (branch (state 0) 3) 5)) 83 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part454 : All (children 4 (branch (branch (state 0) 3) 5)) 110 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part455 : All (children 4 (branch (branch (state 0) 3) 5)) 114 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part456 : All (children 4 (branch (branch (state 0) 3) 5)) 117 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part457 : All (children 4 (branch (branch (state 0) 3) 5)) 120 144 :=
  from_batch (by decide +kernel)

private theorem part458 : All (children 4 (branch (branch (state 0) 3) 5)) 0 144 :=
  (join (join (join part436 (join part437 part443)) (join part444 (join part445 part450))) (join (join part451 (join part452 part453)) (join (join part454 part455) (join part456 part457))))

private theorem part459 : All (children 5 (branch (state 0) 3)) 5 6 :=
  single (children 5 (branch (state 0) 3)) 5 (expand 4 (branch (branch (state 0) 3) 5) (by decide +kernel) part458)

set_option maxRecDepth 8192 in
private theorem part460 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 0) 0)) 0 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part461 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 0) 0)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part462 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 0) 0)) 0 144 :=
  (join part460 part461)

private theorem part463 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 0 1 :=
  single (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 0 (expand 2 (branch (branch (branch (branch (state 0) 3) 6) 0) 0) (by decide +kernel) part462)

set_option maxRecDepth 8192 in
private theorem part464 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 1 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part465 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 9 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part466 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 10 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part467 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 38 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part468 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 113 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part469 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part470 : All (children 3 (branch (branch (branch (state 0) 3) 6) 0)) 0 144 :=
  (join (join part463 (join part464 part465)) (join (join part466 part467) (join part468 part469)))

private theorem part471 : All (children 4 (branch (branch (state 0) 3) 6)) 0 1 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 0 (expand 3 (branch (branch (branch (state 0) 3) 6) 0) (by decide +kernel) part470)

set_option maxRecDepth 8192 in
private theorem part472 : All (children 4 (branch (branch (state 0) 3) 6)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part473 : All (children 3 (branch (branch (branch (state 0) 3) 6) 3)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part474 : All (children 3 (branch (branch (branch (state 0) 3) 6) 3)) 10 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part475 : All (children 3 (branch (branch (branch (state 0) 3) 6) 3)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part476 : All (children 3 (branch (branch (branch (state 0) 3) 6) 3)) 0 144 :=
  (join part473 (join part474 part475))

private theorem part477 : All (children 4 (branch (branch (state 0) 3) 6)) 3 4 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 3 (expand 3 (branch (branch (branch (state 0) 3) 6) 3) (by decide +kernel) part476)

set_option maxRecDepth 8192 in
private theorem part478 : All (children 4 (branch (branch (state 0) 3) 6)) 4 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part479 : All (children 3 (branch (branch (branch (state 0) 3) 6) 6)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part480 : All (children 3 (branch (branch (branch (state 0) 3) 6) 6)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part481 : All (children 3 (branch (branch (branch (state 0) 3) 6) 6)) 0 144 :=
  (join part479 part480)

private theorem part482 : All (children 4 (branch (branch (state 0) 3) 6)) 6 7 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 6 (expand 3 (branch (branch (branch (state 0) 3) 6) 6) (by decide +kernel) part481)

set_option maxRecDepth 8192 in
private theorem part483 : All (children 4 (branch (branch (state 0) 3) 6)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part484 : All (children 3 (branch (branch (branch (state 0) 3) 6) 8)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part485 : All (children 3 (branch (branch (branch (state 0) 3) 6) 8)) 11 19 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part486 : All (children 3 (branch (branch (branch (state 0) 3) 6) 8)) 19 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part487 : All (children 3 (branch (branch (branch (state 0) 3) 6) 8)) 114 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part488 : All (children 3 (branch (branch (branch (state 0) 3) 6) 8)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part489 : All (children 3 (branch (branch (branch (state 0) 3) 6) 8)) 0 144 :=
  (join (join part484 part485) (join part486 (join part487 part488)))

private theorem part490 : All (children 4 (branch (branch (state 0) 3) 6)) 8 9 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 8 (expand 3 (branch (branch (branch (state 0) 3) 6) 8) (by decide +kernel) part489)

set_option maxRecDepth 8192 in
private theorem part491 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 0)) 0 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part492 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 0)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part493 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 0)) 0 144 :=
  (join part491 part492)

private theorem part494 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 0 1 :=
  single (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 0 (expand 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 0) (by decide +kernel) part493)

set_option maxRecDepth 8192 in
private theorem part495 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 1 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part496 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 9 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part497 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part498 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 12)) 0 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part499 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 12)) 15 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part500 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 12)) 85 144 :=
  from_batch (by decide +kernel)

private theorem part501 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 12)) 0 144 :=
  (join part498 (join part499 part500))

private theorem part502 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 12 (expand 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 12) (by decide +kernel) part501)

set_option maxRecDepth 8192 in
private theorem part503 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 13 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part504 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 35 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part505 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part506 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 45)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part507 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 45)) 0 144 :=
  (join part505 part506)

private theorem part508 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 45 46 :=
  single (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 45 (expand 2 (branch (branch (branch (branch (state 0) 3) 6) 9) 45) (by decide +kernel) part507)

set_option maxRecDepth 8192 in
private theorem part509 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 46 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part510 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 112 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part511 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 118 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part512 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 119 126 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part513 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 126 144 :=
  from_batch (by decide +kernel)

private theorem part514 : All (children 3 (branch (branch (branch (state 0) 3) 6) 9)) 0 144 :=
  (join (join (join part494 (join part495 part496)) (join part497 (join part502 part503))) (join (join part504 (join part508 part509)) (join (join part510 part511) (join part512 part513))))

private theorem part515 : All (children 4 (branch (branch (state 0) 3) 6)) 9 10 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 9 (expand 3 (branch (branch (branch (state 0) 3) 6) 9) (by decide +kernel) part514)

set_option maxRecDepth 8192 in
private theorem part516 : All (children 4 (branch (branch (state 0) 3) 6)) 10 25 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part517 : All (children 4 (branch (branch (state 0) 3) 6)) 25 31 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part518 : All (children 4 (branch (branch (state 0) 3) 6)) 31 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part519 : All (children 4 (branch (branch (state 0) 3) 6)) 34 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part520 : All (children 4 (branch (branch (state 0) 3) 6)) 38 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part521 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part522 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 10 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part523 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 12)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part524 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 12)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part525 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 12)) 0 144 :=
  (join part523 part524)

private theorem part526 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 12 (expand 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 12) (by decide +kernel) part525)

set_option maxRecDepth 8192 in
private theorem part527 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part528 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 45)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part529 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 45)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part530 : All (children 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 45)) 0 144 :=
  (join part528 part529)

private theorem part531 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 45 46 :=
  single (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 45 (expand 2 (branch (branch (branch (branch (state 0) 3) 6) 45) 45) (by decide +kernel) part530)

set_option maxRecDepth 8192 in
private theorem part532 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 46 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part533 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 48 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part534 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 83 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part535 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 84 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part536 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 115 124 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part537 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 124 144 :=
  from_batch (by decide +kernel)

private theorem part538 : All (children 3 (branch (branch (branch (state 0) 3) 6) 45)) 0 144 :=
  (join (join (join part521 part522) (join part526 (join part527 part531))) (join (join part532 (join part533 part534)) (join part535 (join part536 part537))))

private theorem part539 : All (children 4 (branch (branch (state 0) 3) 6)) 45 46 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 45 (expand 3 (branch (branch (branch (state 0) 3) 6) 45) (by decide +kernel) part538)

set_option maxRecDepth 8192 in
private theorem part540 : All (children 3 (branch (branch (branch (state 0) 3) 6) 46)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part541 : All (children 3 (branch (branch (branch (state 0) 3) 6) 46)) 45 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part542 : All (children 3 (branch (branch (branch (state 0) 3) 6) 46)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part543 : All (children 3 (branch (branch (branch (state 0) 3) 6) 46)) 0 144 :=
  (join part540 (join part541 part542))

private theorem part544 : All (children 4 (branch (branch (state 0) 3) 6)) 46 47 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 46 (expand 3 (branch (branch (branch (state 0) 3) 6) 46) (by decide +kernel) part543)

set_option maxRecDepth 8192 in
private theorem part545 : All (children 4 (branch (branch (state 0) 3) 6)) 47 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part546 : All (children 4 (branch (branch (state 0) 3) 6)) 77 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part547 : All (children 4 (branch (branch (state 0) 3) 6)) 82 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part548 : All (children 4 (branch (branch (state 0) 3) 6)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part549 : All (children 3 (branch (branch (branch (state 0) 3) 6) 109)) 0 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part550 : All (children 3 (branch (branch (branch (state 0) 3) 6) 109)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part551 : All (children 3 (branch (branch (branch (state 0) 3) 6) 109)) 0 144 :=
  (join part549 part550)

private theorem part552 : All (children 4 (branch (branch (state 0) 3) 6)) 109 110 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 109 (expand 3 (branch (branch (branch (state 0) 3) 6) 109) (by decide +kernel) part551)

set_option maxRecDepth 8192 in
private theorem part553 : All (children 4 (branch (branch (state 0) 3) 6)) 110 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part554 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part555 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 1 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part556 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 34 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part557 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 75 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part558 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 113 126 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part559 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 126 144 :=
  from_batch (by decide +kernel)

private theorem part560 : All (children 3 (branch (branch (branch (state 0) 3) 6) 112)) 0 144 :=
  (join (join part554 (join part555 part556)) (join part557 (join part558 part559)))

private theorem part561 : All (children 4 (branch (branch (state 0) 3) 6)) 112 113 :=
  single (children 4 (branch (branch (state 0) 3) 6)) 112 (expand 3 (branch (branch (branch (state 0) 3) 6) 112) (by decide +kernel) part560)

set_option maxRecDepth 8192 in
private theorem part562 : All (children 4 (branch (branch (state 0) 3) 6)) 113 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part563 : All (children 4 (branch (branch (state 0) 3) 6)) 116 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part564 : All (children 4 (branch (branch (state 0) 3) 6)) 117 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part565 : All (children 4 (branch (branch (state 0) 3) 6)) 119 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part566 : All (children 4 (branch (branch (state 0) 3) 6)) 120 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part567 : All (children 4 (branch (branch (state 0) 3) 6)) 122 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part568 : All (children 4 (branch (branch (state 0) 3) 6)) 125 132 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part569 : All (children 4 (branch (branch (state 0) 3) 6)) 132 144 :=
  from_batch (by decide +kernel)

private theorem part570 : All (children 4 (branch (branch (state 0) 3) 6)) 0 144 :=
  (join (join (join (join part471 (join part472 part477)) (join (join part478 part482) (join part483 part490))) (join (join (join part515 part516) (join part517 part518)) (join (join part519 part520) (join part539 part544)))) (join (join (join part545 (join part546 part547)) (join (join part548 part552) (join part553 part561))) (join (join (join part562 part563) (join part564 part565)) (join (join part566 part567) (join part568 part569)))))

private theorem part571 : All (children 5 (branch (state 0) 3)) 6 7 :=
  single (children 5 (branch (state 0) 3)) 6 (expand 4 (branch (branch (state 0) 3) 6) (by decide +kernel) part570)

set_option maxRecDepth 8192 in
private theorem part572 : All (children 5 (branch (state 0) 3)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part573 : All (children 5 (branch (state 0) 3)) 8 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part574 : All (children 5 (branch (state 0) 3)) 13 17 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part575 : All (children 5 (branch (state 0) 3)) 17 22 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part576 : All (children 5 (branch (state 0) 3)) 22 31 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part577 : All (children 5 (branch (state 0) 3)) 31 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part578 : All (children 5 (branch (state 0) 3)) 32 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part579 : All (children 5 (branch (state 0) 3)) 33 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part580 : All (children 5 (branch (state 0) 3)) 34 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part581 : All (children 5 (branch (state 0) 3)) 35 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part582 : All (children 5 (branch (state 0) 3)) 36 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part583 : All (children 5 (branch (state 0) 3)) 37 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part584 : All (children 4 (branch (branch (state 0) 3) 38)) 0 56 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part585 : All (children 4 (branch (branch (state 0) 3) 38)) 56 144 :=
  from_batch (by decide +kernel)

private theorem part586 : All (children 4 (branch (branch (state 0) 3) 38)) 0 144 :=
  (join part584 part585)

private theorem part587 : All (children 5 (branch (state 0) 3)) 38 39 :=
  single (children 5 (branch (state 0) 3)) 38 (expand 4 (branch (branch (state 0) 3) 38) (by decide +kernel) part586)

set_option maxRecDepth 8192 in
private theorem part588 : All (children 5 (branch (state 0) 3)) 39 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part589 : All (children 4 (branch (branch (state 0) 3) 40)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part590 : All (children 4 (branch (branch (state 0) 3) 40)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part591 : All (children 4 (branch (branch (state 0) 3) 40)) 0 144 :=
  (join part589 part590)

private theorem part592 : All (children 5 (branch (state 0) 3)) 40 41 :=
  single (children 5 (branch (state 0) 3)) 40 (expand 4 (branch (branch (state 0) 3) 40) (by decide +kernel) part591)

set_option maxRecDepth 8192 in
private theorem part593 : All (children 5 (branch (state 0) 3)) 41 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part594 : All (children 4 (branch (branch (state 0) 3) 43)) 0 100 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part595 : All (children 4 (branch (branch (state 0) 3) 43)) 100 144 :=
  from_batch (by decide +kernel)

private theorem part596 : All (children 4 (branch (branch (state 0) 3) 43)) 0 144 :=
  (join part594 part595)

private theorem part597 : All (children 5 (branch (state 0) 3)) 43 44 :=
  single (children 5 (branch (state 0) 3)) 43 (expand 4 (branch (branch (state 0) 3) 43) (by decide +kernel) part596)

set_option maxRecDepth 8192 in
private theorem part598 : All (children 5 (branch (state 0) 3)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part599 : All (children 4 (branch (branch (state 0) 3) 45)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part600 : All (children 4 (branch (branch (state 0) 3) 45)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part601 : All (children 3 (branch (branch (branch (state 0) 3) 45) 8)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part602 : All (children 3 (branch (branch (branch (state 0) 3) 45) 8)) 45 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part603 : All (children 3 (branch (branch (branch (state 0) 3) 45) 8)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part604 : All (children 3 (branch (branch (branch (state 0) 3) 45) 8)) 0 144 :=
  (join part601 (join part602 part603))

private theorem part605 : All (children 4 (branch (branch (state 0) 3) 45)) 8 9 :=
  single (children 4 (branch (branch (state 0) 3) 45)) 8 (expand 3 (branch (branch (branch (state 0) 3) 45) 8) (by decide +kernel) part604)

set_option maxRecDepth 8192 in
private theorem part606 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part607 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part608 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 12)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part609 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 12)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part610 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 12)) 0 144 :=
  (join part608 part609)

private theorem part611 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 12 (expand 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 12) (by decide +kernel) part610)

set_option maxRecDepth 8192 in
private theorem part612 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part613 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 45)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part614 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 45)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part615 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 45)) 0 144 :=
  (join part613 part614)

private theorem part616 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 45 46 :=
  single (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 45 (expand 2 (branch (branch (branch (branch (state 0) 3) 45) 9) 45) (by decide +kernel) part615)

set_option maxRecDepth 8192 in
private theorem part617 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 46 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part618 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 86 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part619 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 112 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part620 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 118 126 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part621 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 126 144 :=
  from_batch (by decide +kernel)

private theorem part622 : All (children 3 (branch (branch (branch (state 0) 3) 45) 9)) 0 144 :=
  (join (join (join part606 part607) (join part611 (join part612 part616))) (join (join part617 part618) (join part619 (join part620 part621))))

private theorem part623 : All (children 4 (branch (branch (state 0) 3) 45)) 9 10 :=
  single (children 4 (branch (branch (state 0) 3) 45)) 9 (expand 3 (branch (branch (branch (state 0) 3) 45) 9) (by decide +kernel) part622)

set_option maxRecDepth 8192 in
private theorem part624 : All (children 4 (branch (branch (state 0) 3) 45)) 10 20 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part625 : All (children 4 (branch (branch (state 0) 3) 45)) 20 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part626 : All (children 4 (branch (branch (state 0) 3) 45)) 33 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part627 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part628 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 12)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part629 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 12)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part630 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 12)) 0 144 :=
  (join part628 part629)

private theorem part631 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 12 (expand 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 12) (by decide +kernel) part630)

set_option maxRecDepth 8192 in
private theorem part632 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part633 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 45)) 0 47 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part634 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 45)) 47 144 :=
  from_batch (by decide +kernel)

private theorem part635 : All (children 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 45)) 0 144 :=
  (join part633 part634)

private theorem part636 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 45 46 :=
  single (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 45 (expand 2 (branch (branch (branch (branch (state 0) 3) 45) 45) 45) (by decide +kernel) part635)

set_option maxRecDepth 8192 in
private theorem part637 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 46 51 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part638 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 51 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part639 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part640 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 109 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part641 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part642 : All (children 3 (branch (branch (branch (state 0) 3) 45) 45)) 0 144 :=
  (join (join (join part627 part631) (join part632 part636)) (join (join part637 part638) (join part639 (join part640 part641))))

private theorem part643 : All (children 4 (branch (branch (state 0) 3) 45)) 45 46 :=
  single (children 4 (branch (branch (state 0) 3) 45)) 45 (expand 3 (branch (branch (branch (state 0) 3) 45) 45) (by decide +kernel) part642)

set_option maxRecDepth 8192 in
private theorem part644 : All (children 3 (branch (branch (branch (state 0) 3) 45) 46)) 0 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part645 : All (children 3 (branch (branch (branch (state 0) 3) 45) 46)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part646 : All (children 3 (branch (branch (branch (state 0) 3) 45) 46)) 0 144 :=
  (join part644 part645)

private theorem part647 : All (children 4 (branch (branch (state 0) 3) 45)) 46 47 :=
  single (children 4 (branch (branch (state 0) 3) 45)) 46 (expand 3 (branch (branch (branch (state 0) 3) 45) 46) (by decide +kernel) part646)

set_option maxRecDepth 8192 in
private theorem part648 : All (children 4 (branch (branch (state 0) 3) 45)) 47 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part649 : All (children 4 (branch (branch (state 0) 3) 45)) 48 49 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part650 : All (children 4 (branch (branch (state 0) 3) 45)) 49 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part651 : All (children 4 (branch (branch (state 0) 3) 45)) 78 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part652 : All (children 4 (branch (branch (state 0) 3) 45)) 81 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part653 : All (children 4 (branch (branch (state 0) 3) 45)) 83 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part654 : All (children 3 (branch (branch (branch (state 0) 3) 45) 86)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part655 : All (children 3 (branch (branch (branch (state 0) 3) 45) 86)) 45 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part656 : All (children 3 (branch (branch (branch (state 0) 3) 45) 86)) 110 144 :=
  from_batch (by decide +kernel)

private theorem part657 : All (children 3 (branch (branch (branch (state 0) 3) 45) 86)) 0 144 :=
  (join part654 (join part655 part656))

private theorem part658 : All (children 4 (branch (branch (state 0) 3) 45)) 86 87 :=
  single (children 4 (branch (branch (state 0) 3) 45)) 86 (expand 3 (branch (branch (branch (state 0) 3) 45) 86) (by decide +kernel) part657)

set_option maxRecDepth 8192 in
private theorem part659 : All (children 4 (branch (branch (state 0) 3) 45)) 87 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part660 : All (children 3 (branch (branch (branch (state 0) 3) 45) 109)) 0 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part661 : All (children 3 (branch (branch (branch (state 0) 3) 45) 109)) 86 144 :=
  from_batch (by decide +kernel)

private theorem part662 : All (children 3 (branch (branch (branch (state 0) 3) 45) 109)) 0 144 :=
  (join part660 part661)

private theorem part663 : All (children 4 (branch (branch (state 0) 3) 45)) 109 110 :=
  single (children 4 (branch (branch (state 0) 3) 45)) 109 (expand 3 (branch (branch (branch (state 0) 3) 45) 109) (by decide +kernel) part662)

set_option maxRecDepth 8192 in
private theorem part664 : All (children 4 (branch (branch (state 0) 3) 45)) 110 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part665 : All (children 4 (branch (branch (state 0) 3) 45)) 118 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part666 : All (children 4 (branch (branch (state 0) 3) 45)) 122 144 :=
  from_batch (by decide +kernel)

private theorem part667 : All (children 4 (branch (branch (state 0) 3) 45)) 0 144 :=
  (join (join (join (join part599 part600) (join part605 (join part623 part624))) (join (join part625 part626) (join part643 (join part647 part648)))) (join (join (join part649 part650) (join part651 (join part652 part653))) (join (join part658 (join part659 part663)) (join part664 (join part665 part666)))))

private theorem part668 : All (children 5 (branch (state 0) 3)) 45 46 :=
  single (children 5 (branch (state 0) 3)) 45 (expand 4 (branch (branch (state 0) 3) 45) (by decide +kernel) part667)

set_option maxRecDepth 8192 in
private theorem part669 : All (children 4 (branch (branch (state 0) 3) 46)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part670 : All (children 4 (branch (branch (state 0) 3) 46)) 8 22 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part671 : All (children 4 (branch (branch (state 0) 3) 46)) 22 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part672 : All (children 4 (branch (branch (state 0) 3) 46)) 74 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part673 : All (children 4 (branch (branch (state 0) 3) 46)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part674 : All (children 4 (branch (branch (state 0) 3) 46)) 0 144 :=
  (join (join part669 part670) (join part671 (join part672 part673)))

private theorem part675 : All (children 5 (branch (state 0) 3)) 46 47 :=
  single (children 5 (branch (state 0) 3)) 46 (expand 4 (branch (branch (state 0) 3) 46) (by decide +kernel) part674)

set_option maxRecDepth 8192 in
private theorem part676 : All (children 5 (branch (state 0) 3)) 47 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part677 : All (children 5 (branch (state 0) 3)) 68 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part678 : All (children 5 (branch (state 0) 3)) 70 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part679 : All (children 5 (branch (state 0) 3)) 71 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part680 : All (children 5 (branch (state 0) 3)) 72 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part681 : All (children 5 (branch (state 0) 3)) 73 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part682 : All (children 5 (branch (state 0) 3)) 74 76 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part683 : All (children 5 (branch (state 0) 3)) 76 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part684 : All (children 4 (branch (branch (state 0) 3) 77)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part685 : All (children 4 (branch (branch (state 0) 3) 77)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part686 : All (children 4 (branch (branch (state 0) 3) 77)) 0 144 :=
  (join part684 part685)

private theorem part687 : All (children 5 (branch (state 0) 3)) 77 78 :=
  single (children 5 (branch (state 0) 3)) 77 (expand 4 (branch (branch (state 0) 3) 77) (by decide +kernel) part686)

set_option maxRecDepth 8192 in
private theorem part688 : All (children 5 (branch (state 0) 3)) 78 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part689 : All (children 5 (branch (state 0) 3)) 79 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part690 : All (children 5 (branch (state 0) 3)) 80 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part691 : All (children 5 (branch (state 0) 3)) 81 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part692 : All (children 5 (branch (state 0) 3)) 82 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part693 : All (children 5 (branch (state 0) 3)) 83 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part694 : All (children 5 (branch (state 0) 3)) 84 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part695 : All (children 5 (branch (state 0) 3)) 85 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part696 : All (children 5 (branch (state 0) 3)) 86 106 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part697 : All (children 4 (branch (branch (state 0) 3) 106)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part698 : All (children 4 (branch (branch (state 0) 3) 106)) 1 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part699 : All (children 4 (branch (branch (state 0) 3) 106)) 46 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part700 : All (children 4 (branch (branch (state 0) 3) 106)) 107 144 :=
  from_batch (by decide +kernel)

private theorem part701 : All (children 4 (branch (branch (state 0) 3) 106)) 0 144 :=
  (join (join part697 part698) (join part699 part700))

private theorem part702 : All (children 5 (branch (state 0) 3)) 106 107 :=
  single (children 5 (branch (state 0) 3)) 106 (expand 4 (branch (branch (state 0) 3) 106) (by decide +kernel) part701)

set_option maxRecDepth 8192 in
private theorem part703 : All (children 5 (branch (state 0) 3)) 107 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part704 : All (children 4 (branch (branch (state 0) 3) 110)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part705 : All (children 4 (branch (branch (state 0) 3) 110)) 3 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part706 : All (children 4 (branch (branch (state 0) 3) 110)) 46 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part707 : All (children 4 (branch (branch (state 0) 3) 110)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part708 : All (children 4 (branch (branch (state 0) 3) 110)) 0 144 :=
  (join (join part704 part705) (join part706 part707))

private theorem part709 : All (children 5 (branch (state 0) 3)) 110 111 :=
  single (children 5 (branch (state 0) 3)) 110 (expand 4 (branch (branch (state 0) 3) 110) (by decide +kernel) part708)

set_option maxRecDepth 8192 in
private theorem part710 : All (children 4 (branch (branch (state 0) 3) 111)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part711 : All (children 4 (branch (branch (state 0) 3) 111)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part712 : All (children 4 (branch (branch (state 0) 3) 111)) 0 144 :=
  (join part710 part711)

private theorem part713 : All (children 5 (branch (state 0) 3)) 111 112 :=
  single (children 5 (branch (state 0) 3)) 111 (expand 4 (branch (branch (state 0) 3) 111) (by decide +kernel) part712)

set_option maxRecDepth 8192 in
private theorem part714 : All (children 5 (branch (state 0) 3)) 112 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part715 : All (children 5 (branch (state 0) 3)) 113 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part716 : All (children 4 (branch (branch (state 0) 3) 114)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part717 : All (children 4 (branch (branch (state 0) 3) 114)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part718 : All (children 4 (branch (branch (state 0) 3) 114)) 0 144 :=
  (join part716 part717)

private theorem part719 : All (children 5 (branch (state 0) 3)) 114 115 :=
  single (children 5 (branch (state 0) 3)) 114 (expand 4 (branch (branch (state 0) 3) 114) (by decide +kernel) part718)

set_option maxRecDepth 8192 in
private theorem part720 : All (children 5 (branch (state 0) 3)) 115 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part721 : All (children 5 (branch (state 0) 3)) 116 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part722 : All (children 5 (branch (state 0) 3)) 117 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part723 : All (children 4 (branch (branch (state 0) 3) 118)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part724 : All (children 4 (branch (branch (state 0) 3) 118)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part725 : All (children 4 (branch (branch (state 0) 3) 118)) 0 144 :=
  (join part723 part724)

private theorem part726 : All (children 5 (branch (state 0) 3)) 118 119 :=
  single (children 5 (branch (state 0) 3)) 118 (expand 4 (branch (branch (state 0) 3) 118) (by decide +kernel) part725)

set_option maxRecDepth 8192 in
private theorem part727 : All (children 5 (branch (state 0) 3)) 119 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part728 : All (children 5 (branch (state 0) 3)) 120 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part729 : All (children 5 (branch (state 0) 3)) 121 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part730 : All (children 5 (branch (state 0) 3)) 122 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part731 : All (children 5 (branch (state 0) 3)) 123 131 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part732 : All (children 5 (branch (state 0) 3)) 131 136 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part733 : All (children 5 (branch (state 0) 3)) 136 144 :=
  from_batch (by decide +kernel)

private theorem part734 : All (children 5 (branch (state 0) 3)) 0 144 :=
  (join (join (join (join (join part405 (join part406 part434)) (join (join part435 part459) (join part571 part572))) (join (join (join part573 part574) (join part575 part576)) (join (join part577 part578) (join part579 part580)))) (join (join (join (join part581 part582) (join part583 part587)) (join (join part588 part592) (join part593 part597))) (join (join (join part598 part668) (join part675 part676)) (join (join part677 part678) (join part679 part680))))) (join (join (join (join part681 (join part682 part683)) (join (join part687 part688) (join part689 part690))) (join (join (join part691 part692) (join part693 part694)) (join (join part695 part696) (join part702 part703)))) (join (join (join (join part709 part713) (join part714 part715)) (join (join part719 part720) (join part721 part722))) (join (join (join part726 part727) (join part728 part729)) (join (join part730 part731) (join part732 part733))))))

private theorem part735 : All (children 6 (state 0)) 3 4 :=
  single (children 6 (state 0)) 3 (expand 5 (branch (state 0) 3) (by decide +kernel) part734)

set_option maxRecDepth 8192 in
private theorem part736 : All (children 5 (branch (state 0) 4)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part737 : All (children 5 (branch (state 0) 4)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part738 : All (children 4 (branch (branch (state 0) 4) 8)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part739 : All (children 4 (branch (branch (state 0) 4) 8)) 12 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part740 : All (children 4 (branch (branch (state 0) 4) 8)) 13 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part741 : All (children 4 (branch (branch (state 0) 4) 8)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part742 : All (children 4 (branch (branch (state 0) 4) 8)) 0 144 :=
  (join (join part738 part739) (join part740 part741))

private theorem part743 : All (children 5 (branch (state 0) 4)) 8 9 :=
  single (children 5 (branch (state 0) 4)) 8 (expand 4 (branch (branch (state 0) 4) 8) (by decide +kernel) part742)

set_option maxRecDepth 8192 in
private theorem part744 : All (children 5 (branch (state 0) 4)) 9 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part745 : All (children 4 (branch (branch (state 0) 4) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part746 : All (children 4 (branch (branch (state 0) 4) 45)) 45 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part747 : All (children 4 (branch (branch (state 0) 4) 45)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part748 : All (children 4 (branch (branch (state 0) 4) 45)) 0 144 :=
  (join part745 (join part746 part747))

private theorem part749 : All (children 5 (branch (state 0) 4)) 45 46 :=
  single (children 5 (branch (state 0) 4)) 45 (expand 4 (branch (branch (state 0) 4) 45) (by decide +kernel) part748)

set_option maxRecDepth 8192 in
private theorem part750 : All (children 5 (branch (state 0) 4)) 46 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part751 : All (children 5 (branch (state 0) 4)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part752 : All (children 5 (branch (state 0) 4)) 0 144 :=
  (join (join part736 (join part737 part743)) (join (join part744 part749) (join part750 part751)))

private theorem part753 : All (children 6 (state 0)) 4 5 :=
  single (children 6 (state 0)) 4 (expand 5 (branch (state 0) 4) (by decide +kernel) part752)

set_option maxRecDepth 8192 in
private theorem part754 : All (children 4 (branch (branch (state 0) 5) 0)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part755 : All (children 4 (branch (branch (state 0) 5) 0)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part756 : All (children 4 (branch (branch (state 0) 5) 0)) 0 144 :=
  (join part754 part755)

private theorem part757 : All (children 5 (branch (state 0) 5)) 0 1 :=
  single (children 5 (branch (state 0) 5)) 0 (expand 4 (branch (branch (state 0) 5) 0) (by decide +kernel) part756)

set_option maxRecDepth 8192 in
private theorem part758 : All (children 5 (branch (state 0) 5)) 1 144 :=
  from_batch (by decide +kernel)

private theorem part759 : All (children 5 (branch (state 0) 5)) 0 144 :=
  (join part757 part758)

private theorem part760 : All (children 6 (state 0)) 5 6 :=
  single (children 6 (state 0)) 5 (expand 5 (branch (state 0) 5) (by decide +kernel) part759)

set_option maxRecDepth 8192 in
private theorem part761 : All (children 6 (state 0)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part762 : All (children 5 (branch (state 0) 7)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part763 : All (children 5 (branch (state 0) 7)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part764 : All (children 5 (branch (state 0) 7)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part765 : All (children 5 (branch (state 0) 7)) 0 144 :=
  (join part762 (join part763 part764))

private theorem part766 : All (children 6 (state 0)) 7 8 :=
  single (children 6 (state 0)) 7 (expand 5 (branch (state 0) 7) (by decide +kernel) part765)

set_option maxRecDepth 8192 in
private theorem part767 : All (children 6 (state 0)) 8 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part768 : All (children 6 (state 0)) 9 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part769 : All (children 6 (state 0)) 10 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part770 : All (children 6 (state 0)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part771 : All (children 6 (state 0)) 12 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part772 : All (children 6 (state 0)) 13 14 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part773 : All (children 6 (state 0)) 14 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part774 : All (children 6 (state 0)) 15 18 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part775 : All (children 6 (state 0)) 18 27 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part776 : All (children 6 (state 0)) 27 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part777 : All (children 6 (state 0)) 32 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part778 : All (children 6 (state 0)) 33 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part779 : All (children 6 (state 0)) 34 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part780 : All (children 6 (state 0)) 35 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part781 : All (children 6 (state 0)) 36 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part782 : All (children 5 (branch (state 0) 37)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part783 : All (children 5 (branch (state 0) 37)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part784 : All (children 5 (branch (state 0) 37)) 5 144 :=
  from_batch (by decide +kernel)

private theorem part785 : All (children 5 (branch (state 0) 37)) 0 144 :=
  (join part782 (join part783 part784))

private theorem part786 : All (children 6 (state 0)) 37 38 :=
  single (children 6 (state 0)) 37 (expand 5 (branch (state 0) 37) (by decide +kernel) part785)

set_option maxRecDepth 8192 in
private theorem part787 : All (children 5 (branch (state 0) 38)) 0 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part788 : All (children 5 (branch (state 0) 38)) 39 144 :=
  from_batch (by decide +kernel)

private theorem part789 : All (children 5 (branch (state 0) 38)) 0 144 :=
  (join part787 part788)

private theorem part790 : All (children 6 (state 0)) 38 39 :=
  single (children 6 (state 0)) 38 (expand 5 (branch (state 0) 38) (by decide +kernel) part789)

set_option maxRecDepth 8192 in
private theorem part791 : All (children 5 (branch (state 0) 39)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part792 : All (children 5 (branch (state 0) 39)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part793 : All (children 5 (branch (state 0) 39)) 5 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part794 : All (children 5 (branch (state 0) 39)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part795 : All (children 5 (branch (state 0) 39)) 0 144 :=
  (join (join part791 part792) (join part793 part794))

private theorem part796 : All (children 6 (state 0)) 39 40 :=
  single (children 6 (state 0)) 39 (expand 5 (branch (state 0) 39) (by decide +kernel) part795)

set_option maxRecDepth 8192 in
private theorem part797 : All (children 5 (branch (state 0) 40)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part798 : All (children 4 (branch (branch (state 0) 40) 4)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part799 : All (children 4 (branch (branch (state 0) 40) 4)) 12 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part800 : All (children 4 (branch (branch (state 0) 40) 4)) 40 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part801 : All (children 4 (branch (branch (state 0) 40) 4)) 80 144 :=
  from_batch (by decide +kernel)

private theorem part802 : All (children 4 (branch (branch (state 0) 40) 4)) 0 144 :=
  (join (join part798 part799) (join part800 part801))

private theorem part803 : All (children 5 (branch (state 0) 40)) 4 5 :=
  single (children 5 (branch (state 0) 40)) 4 (expand 4 (branch (branch (state 0) 40) 4) (by decide +kernel) part802)

set_option maxRecDepth 8192 in
private theorem part804 : All (children 5 (branch (state 0) 40)) 5 55 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part805 : All (children 5 (branch (state 0) 40)) 55 144 :=
  from_batch (by decide +kernel)

private theorem part806 : All (children 5 (branch (state 0) 40)) 0 144 :=
  (join (join part797 part803) (join part804 part805))

private theorem part807 : All (children 6 (state 0)) 40 41 :=
  single (children 6 (state 0)) 40 (expand 5 (branch (state 0) 40) (by decide +kernel) part806)

set_option maxRecDepth 8192 in
private theorem part808 : All (children 4 (branch (branch (state 0) 41) 0)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part809 : All (children 4 (branch (branch (state 0) 41) 0)) 10 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part810 : All (children 4 (branch (branch (state 0) 41) 0)) 43 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part811 : All (children 4 (branch (branch (state 0) 41) 0)) 120 144 :=
  from_batch (by decide +kernel)

private theorem part812 : All (children 4 (branch (branch (state 0) 41) 0)) 0 144 :=
  (join (join part808 part809) (join part810 part811))

private theorem part813 : All (children 5 (branch (state 0) 41)) 0 1 :=
  single (children 5 (branch (state 0) 41)) 0 (expand 4 (branch (branch (state 0) 41) 0) (by decide +kernel) part812)

set_option maxRecDepth 8192 in
private theorem part814 : All (children 5 (branch (state 0) 41)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part815 : All (children 5 (branch (state 0) 41)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part816 : All (children 5 (branch (state 0) 41)) 5 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part817 : All (children 4 (branch (branch (state 0) 41) 42)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part818 : All (children 4 (branch (branch (state 0) 41) 42)) 10 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part819 : All (children 4 (branch (branch (state 0) 41) 42)) 41 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part820 : All (children 4 (branch (branch (state 0) 41) 42)) 78 144 :=
  from_batch (by decide +kernel)

private theorem part821 : All (children 4 (branch (branch (state 0) 41) 42)) 0 144 :=
  (join (join part817 part818) (join part819 part820))

private theorem part822 : All (children 5 (branch (state 0) 41)) 42 43 :=
  single (children 5 (branch (state 0) 41)) 42 (expand 4 (branch (branch (state 0) 41) 42) (by decide +kernel) part821)

set_option maxRecDepth 8192 in
private theorem part823 : All (children 5 (branch (state 0) 41)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part824 : All (children 5 (branch (state 0) 41)) 0 144 :=
  (join (join part813 (join part814 part815)) (join part816 (join part822 part823)))

private theorem part825 : All (children 6 (state 0)) 41 42 :=
  single (children 6 (state 0)) 41 (expand 5 (branch (state 0) 41) (by decide +kernel) part824)

set_option maxRecDepth 8192 in
private theorem part826 : All (children 5 (branch (state 0) 42)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part827 : All (children 5 (branch (state 0) 42)) 43 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part828 : All (children 5 (branch (state 0) 42)) 86 144 :=
  from_batch (by decide +kernel)

private theorem part829 : All (children 5 (branch (state 0) 42)) 0 144 :=
  (join part826 (join part827 part828))

private theorem part830 : All (children 6 (state 0)) 42 43 :=
  single (children 6 (state 0)) 42 (expand 5 (branch (state 0) 42) (by decide +kernel) part829)

set_option maxRecDepth 8192 in
private theorem part831 : All (children 5 (branch (state 0) 43)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part832 : All (children 5 (branch (state 0) 43)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part833 : All (children 4 (branch (branch (state 0) 43) 8)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part834 : All (children 4 (branch (branch (state 0) 43) 8)) 40 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part835 : All (children 3 (branch (branch (branch (state 0) 43) 8) 43)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part836 : All (children 3 (branch (branch (branch (state 0) 43) 8) 43)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part837 : All (children 3 (branch (branch (branch (state 0) 43) 8) 43)) 0 144 :=
  (join part835 part836)

private theorem part838 : All (children 4 (branch (branch (state 0) 43) 8)) 43 44 :=
  single (children 4 (branch (branch (state 0) 43) 8)) 43 (expand 3 (branch (branch (branch (state 0) 43) 8) 43) (by decide +kernel) part837)

set_option maxRecDepth 8192 in
private theorem part839 : All (children 4 (branch (branch (state 0) 43) 8)) 44 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part840 : All (children 4 (branch (branch (state 0) 43) 8)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part841 : All (children 4 (branch (branch (state 0) 43) 8)) 0 144 :=
  (join (join part833 part834) (join part838 (join part839 part840)))

private theorem part842 : All (children 5 (branch (state 0) 43)) 8 9 :=
  single (children 5 (branch (state 0) 43)) 8 (expand 4 (branch (branch (state 0) 43) 8) (by decide +kernel) part841)

set_option maxRecDepth 8192 in
private theorem part843 : All (children 5 (branch (state 0) 43)) 9 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part844 : All (children 5 (branch (state 0) 43)) 38 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part845 : All (children 4 (branch (branch (state 0) 43) 43)) 0 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part846 : All (children 4 (branch (branch (state 0) 43) 43)) 77 144 :=
  from_batch (by decide +kernel)

private theorem part847 : All (children 4 (branch (branch (state 0) 43) 43)) 0 144 :=
  (join part845 part846)

private theorem part848 : All (children 5 (branch (state 0) 43)) 43 44 :=
  single (children 5 (branch (state 0) 43)) 43 (expand 4 (branch (branch (state 0) 43) 43) (by decide +kernel) part847)

set_option maxRecDepth 8192 in
private theorem part849 : All (children 5 (branch (state 0) 43)) 44 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part850 : All (children 5 (branch (state 0) 43)) 48 56 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part851 : All (children 5 (branch (state 0) 43)) 56 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part852 : All (children 5 (branch (state 0) 43)) 79 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part853 : All (children 5 (branch (state 0) 43)) 87 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part854 : All (children 5 (branch (state 0) 43)) 105 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part855 : All (children 5 (branch (state 0) 43)) 115 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part856 : All (children 5 (branch (state 0) 43)) 118 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part857 : All (children 5 (branch (state 0) 43)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part858 : All (children 5 (branch (state 0) 43)) 0 144 :=
  (join (join (join part831 (join part832 part842)) (join (join part843 part844) (join part848 part849))) (join (join (join part850 part851) (join part852 part853)) (join (join part854 part855) (join part856 part857))))

private theorem part859 : All (children 6 (state 0)) 43 44 :=
  single (children 6 (state 0)) 43 (expand 5 (branch (state 0) 43) (by decide +kernel) part858)

set_option maxRecDepth 8192 in
private theorem part860 : All (children 5 (branch (state 0) 44)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part861 : All (children 4 (branch (branch (state 0) 44) 7)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part862 : All (children 4 (branch (branch (state 0) 44) 7)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part863 : All (children 4 (branch (branch (state 0) 44) 7)) 0 144 :=
  (join part861 part862)

private theorem part864 : All (children 5 (branch (state 0) 44)) 7 8 :=
  single (children 5 (branch (state 0) 44)) 7 (expand 4 (branch (branch (state 0) 44) 7) (by decide +kernel) part863)

set_option maxRecDepth 8192 in
private theorem part865 : All (children 5 (branch (state 0) 44)) 8 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part866 : All (children 4 (branch (branch (state 0) 44) 44)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part867 : All (children 4 (branch (branch (state 0) 44) 44)) 44 144 :=
  from_batch (by decide +kernel)

private theorem part868 : All (children 4 (branch (branch (state 0) 44) 44)) 0 144 :=
  (join part866 part867)

private theorem part869 : All (children 5 (branch (state 0) 44)) 44 45 :=
  single (children 5 (branch (state 0) 44)) 44 (expand 4 (branch (branch (state 0) 44) 44) (by decide +kernel) part868)

set_option maxRecDepth 8192 in
private theorem part870 : All (children 5 (branch (state 0) 44)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part871 : All (children 5 (branch (state 0) 44)) 0 144 :=
  (join (join part860 part864) (join part865 (join part869 part870)))

private theorem part872 : All (children 6 (state 0)) 44 45 :=
  single (children 6 (state 0)) 44 (expand 5 (branch (state 0) 44) (by decide +kernel) part871)

set_option maxRecDepth 8192 in
private theorem part873 : All (children 4 (branch (branch (state 0) 45) 0)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part874 : All (children 4 (branch (branch (state 0) 45) 0)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part875 : All (children 4 (branch (branch (state 0) 45) 0)) 8 76 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part876 : All (children 4 (branch (branch (state 0) 45) 0)) 76 144 :=
  from_batch (by decide +kernel)

private theorem part877 : All (children 4 (branch (branch (state 0) 45) 0)) 0 144 :=
  (join (join part873 part874) (join part875 part876))

private theorem part878 : All (children 5 (branch (state 0) 45)) 0 1 :=
  single (children 5 (branch (state 0) 45)) 0 (expand 4 (branch (branch (state 0) 45) 0) (by decide +kernel) part877)

set_option maxRecDepth 8192 in
private theorem part879 : All (children 5 (branch (state 0) 45)) 1 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part880 : All (children 4 (branch (branch (state 0) 45) 5)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part881 : All (children 4 (branch (branch (state 0) 45) 5)) 45 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part882 : All (children 4 (branch (branch (state 0) 45) 5)) 79 144 :=
  from_batch (by decide +kernel)

private theorem part883 : All (children 4 (branch (branch (state 0) 45) 5)) 0 144 :=
  (join part880 (join part881 part882))

private theorem part884 : All (children 5 (branch (state 0) 45)) 5 6 :=
  single (children 5 (branch (state 0) 45)) 5 (expand 4 (branch (branch (state 0) 45) 5) (by decide +kernel) part883)

set_option maxRecDepth 8192 in
private theorem part885 : All (children 4 (branch (branch (state 0) 45) 6)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part886 : All (children 4 (branch (branch (state 0) 45) 6)) 1 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part887 : All (children 3 (branch (branch (branch (state 0) 45) 6) 8)) 0 96 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part888 : All (children 3 (branch (branch (branch (state 0) 45) 6) 8)) 96 144 :=
  from_batch (by decide +kernel)

private theorem part889 : All (children 3 (branch (branch (branch (state 0) 45) 6) 8)) 0 144 :=
  (join part887 part888)

private theorem part890 : All (children 4 (branch (branch (state 0) 45) 6)) 8 9 :=
  single (children 4 (branch (branch (state 0) 45) 6)) 8 (expand 3 (branch (branch (branch (state 0) 45) 6) 8) (by decide +kernel) part889)

set_option maxRecDepth 8192 in
private theorem part891 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part892 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part893 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 9) 12)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part894 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 9) 12)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part895 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 9) 12)) 0 144 :=
  (join part893 part894)

private theorem part896 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 12 (expand 2 (branch (branch (branch (branch (state 0) 45) 6) 9) 12) (by decide +kernel) part895)

set_option maxRecDepth 8192 in
private theorem part897 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part898 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part899 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 46 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part900 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 89 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part901 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 115 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part902 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 118 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part903 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 123 144 :=
  from_batch (by decide +kernel)

private theorem part904 : All (children 3 (branch (branch (branch (state 0) 45) 6) 9)) 0 144 :=
  (join (join (join part891 part892) (join part896 (join part897 part898))) (join (join part899 part900) (join part901 (join part902 part903))))

private theorem part905 : All (children 4 (branch (branch (state 0) 45) 6)) 9 10 :=
  single (children 4 (branch (branch (state 0) 45) 6)) 9 (expand 3 (branch (branch (branch (state 0) 45) 6) 9) (by decide +kernel) part904)

set_option maxRecDepth 8192 in
private theorem part906 : All (children 4 (branch (branch (state 0) 45) 6)) 10 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part907 : All (children 4 (branch (branch (state 0) 45) 6)) 32 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part908 : All (children 4 (branch (branch (state 0) 45) 6)) 43 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part909 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part910 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 12)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part911 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 12)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part912 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 12)) 0 144 :=
  (join part910 part911)

private theorem part913 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 12 13 :=
  single (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 12 (expand 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 12) (by decide +kernel) part912)

set_option maxRecDepth 8192 in
private theorem part914 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part915 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 45)) 0 52 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part916 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 45)) 52 144 :=
  from_batch (by decide +kernel)

private theorem part917 : All (children 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 45)) 0 144 :=
  (join part915 part916)

private theorem part918 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 45 46 :=
  single (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 45 (expand 2 (branch (branch (branch (branch (state 0) 45) 6) 45) 45) (by decide +kernel) part917)

set_option maxRecDepth 8192 in
private theorem part919 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 46 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part920 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part921 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 109 137 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part922 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 137 144 :=
  from_batch (by decide +kernel)

private theorem part923 : All (children 3 (branch (branch (branch (state 0) 45) 6) 45)) 0 144 :=
  (join (join (join part909 part913) (join part914 part918)) (join (join part919 part920) (join part921 part922)))

private theorem part924 : All (children 4 (branch (branch (state 0) 45) 6)) 45 46 :=
  single (children 4 (branch (branch (state 0) 45) 6)) 45 (expand 3 (branch (branch (branch (state 0) 45) 6) 45) (by decide +kernel) part923)

set_option maxRecDepth 8192 in
private theorem part925 : All (children 4 (branch (branch (state 0) 45) 6)) 46 47 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part926 : All (children 4 (branch (branch (state 0) 45) 6)) 47 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part927 : All (children 4 (branch (branch (state 0) 45) 6)) 78 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part928 : All (children 4 (branch (branch (state 0) 45) 6)) 82 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part929 : All (children 3 (branch (branch (branch (state 0) 45) 6) 89)) 0 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part930 : All (children 3 (branch (branch (branch (state 0) 45) 6) 89)) 89 144 :=
  from_batch (by decide +kernel)

private theorem part931 : All (children 3 (branch (branch (branch (state 0) 45) 6) 89)) 0 144 :=
  (join part929 part930)

private theorem part932 : All (children 4 (branch (branch (state 0) 45) 6)) 89 90 :=
  single (children 4 (branch (branch (state 0) 45) 6)) 89 (expand 3 (branch (branch (branch (state 0) 45) 6) 89) (by decide +kernel) part931)

set_option maxRecDepth 8192 in
private theorem part933 : All (children 4 (branch (branch (state 0) 45) 6)) 90 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part934 : All (children 3 (branch (branch (branch (state 0) 45) 6) 112)) 0 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part935 : All (children 3 (branch (branch (branch (state 0) 45) 6) 112)) 75 144 :=
  from_batch (by decide +kernel)

private theorem part936 : All (children 3 (branch (branch (branch (state 0) 45) 6) 112)) 0 144 :=
  (join part934 part935)

private theorem part937 : All (children 4 (branch (branch (state 0) 45) 6)) 112 113 :=
  single (children 4 (branch (branch (state 0) 45) 6)) 112 (expand 3 (branch (branch (branch (state 0) 45) 6) 112) (by decide +kernel) part936)

set_option maxRecDepth 8192 in
private theorem part938 : All (children 4 (branch (branch (state 0) 45) 6)) 113 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part939 : All (children 4 (branch (branch (state 0) 45) 6)) 117 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part940 : All (children 4 (branch (branch (state 0) 45) 6)) 119 124 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part941 : All (children 4 (branch (branch (state 0) 45) 6)) 124 144 :=
  from_batch (by decide +kernel)

private theorem part942 : All (children 4 (branch (branch (state 0) 45) 6)) 0 144 :=
  (join (join (join (join part885 part886) (join part890 part905)) (join (join part906 part907) (join part908 (join part924 part925)))) (join (join (join part926 part927) (join part928 (join part932 part933))) (join (join part937 part938) (join part939 (join part940 part941)))))

private theorem part943 : All (children 5 (branch (state 0) 45)) 6 7 :=
  single (children 5 (branch (state 0) 45)) 6 (expand 4 (branch (branch (state 0) 45) 6) (by decide +kernel) part942)

set_option maxRecDepth 8192 in
private theorem part944 : All (children 5 (branch (state 0) 45)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part945 : All (children 4 (branch (branch (state 0) 45) 8)) 0 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part946 : All (children 4 (branch (branch (state 0) 45) 8)) 89 144 :=
  from_batch (by decide +kernel)

private theorem part947 : All (children 4 (branch (branch (state 0) 45) 8)) 0 144 :=
  (join part945 part946)

private theorem part948 : All (children 5 (branch (state 0) 45)) 8 9 :=
  single (children 5 (branch (state 0) 45)) 8 (expand 4 (branch (branch (state 0) 45) 8) (by decide +kernel) part947)

set_option maxRecDepth 8192 in
private theorem part949 : All (children 5 (branch (state 0) 45)) 9 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part950 : All (children 5 (branch (state 0) 45)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part951 : All (children 5 (branch (state 0) 45)) 12 14 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part952 : All (children 5 (branch (state 0) 45)) 14 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part953 : All (children 5 (branch (state 0) 45)) 16 18 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part954 : All (children 5 (branch (state 0) 45)) 18 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part955 : All (children 5 (branch (state 0) 45)) 30 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part956 : All (children 5 (branch (state 0) 45)) 34 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part957 : All (children 5 (branch (state 0) 45)) 36 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part958 : All (children 5 (branch (state 0) 45)) 39 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part959 : All (children 4 (branch (branch (state 0) 45) 45)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part960 : All (children 4 (branch (branch (state 0) 45) 45)) 8 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part961 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part962 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 12 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part963 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part964 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part965 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 46 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part966 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 86 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part967 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part968 : All (children 3 (branch (branch (branch (state 0) 45) 45) 9)) 0 144 :=
  (join (join part961 (join part962 part963)) (join (join part964 part965) (join part966 part967)))

private theorem part969 : All (children 4 (branch (branch (state 0) 45) 45)) 9 10 :=
  single (children 4 (branch (branch (state 0) 45) 45)) 9 (expand 3 (branch (branch (branch (state 0) 45) 45) 9) (by decide +kernel) part968)

set_option maxRecDepth 8192 in
private theorem part970 : All (children 4 (branch (branch (state 0) 45) 45)) 10 20 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part971 : All (children 4 (branch (branch (state 0) 45) 45)) 20 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part972 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part973 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 12 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part974 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 13 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part975 : All (children 2 (branch (branch (branch (branch (state 0) 45) 45) 45) 45)) 0 57 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part976 : All (children 2 (branch (branch (branch (branch (state 0) 45) 45) 45) 45)) 57 144 :=
  from_batch (by decide +kernel)

private theorem part977 : All (children 2 (branch (branch (branch (branch (state 0) 45) 45) 45) 45)) 0 144 :=
  (join part975 part976)

private theorem part978 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 45 46 :=
  single (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 45 (expand 2 (branch (branch (branch (branch (state 0) 45) 45) 45) 45) (by decide +kernel) part977)

set_option maxRecDepth 8192 in
private theorem part979 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 46 54 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part980 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 54 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part981 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part982 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part983 : All (children 3 (branch (branch (branch (state 0) 45) 45) 45)) 0 144 :=
  (join (join (join part972 part973) (join part974 part978)) (join (join part979 part980) (join part981 part982)))

private theorem part984 : All (children 4 (branch (branch (state 0) 45) 45)) 45 46 :=
  single (children 4 (branch (branch (state 0) 45) 45)) 45 (expand 3 (branch (branch (branch (state 0) 45) 45) 45) (by decide +kernel) part983)

set_option maxRecDepth 8192 in
private theorem part985 : All (children 4 (branch (branch (state 0) 45) 45)) 46 47 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part986 : All (children 4 (branch (branch (state 0) 45) 45)) 47 51 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part987 : All (children 4 (branch (branch (state 0) 45) 45)) 51 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part988 : All (children 4 (branch (branch (state 0) 45) 45)) 71 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part989 : All (children 4 (branch (branch (state 0) 45) 45)) 78 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part990 : All (children 4 (branch (branch (state 0) 45) 45)) 81 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part991 : All (children 4 (branch (branch (state 0) 45) 45)) 83 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part992 : All (children 3 (branch (branch (branch (state 0) 45) 45) 86)) 0 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part993 : All (children 3 (branch (branch (branch (state 0) 45) 45) 86)) 86 144 :=
  from_batch (by decide +kernel)

private theorem part994 : All (children 3 (branch (branch (branch (state 0) 45) 45) 86)) 0 144 :=
  (join part992 part993)

private theorem part995 : All (children 4 (branch (branch (state 0) 45) 45)) 86 87 :=
  single (children 4 (branch (branch (state 0) 45) 45)) 86 (expand 3 (branch (branch (branch (state 0) 45) 45) 86) (by decide +kernel) part994)

set_option maxRecDepth 8192 in
private theorem part996 : All (children 4 (branch (branch (state 0) 45) 45)) 87 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part997 : All (children 4 (branch (branch (state 0) 45) 45)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part998 : All (children 4 (branch (branch (state 0) 45) 45)) 0 144 :=
  (join (join (join (join part959 part960) (join part969 part970)) (join (join part971 part984) (join part985 part986))) (join (join (join part987 part988) (join part989 part990)) (join (join part991 part995) (join part996 part997))))

private theorem part999 : All (children 5 (branch (state 0) 45)) 45 46 :=
  single (children 5 (branch (state 0) 45)) 45 (expand 4 (branch (branch (state 0) 45) 45) (by decide +kernel) part998)

set_option maxRecDepth 8192 in
private theorem part1000 : All (children 4 (branch (branch (state 0) 45) 46)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1001 : All (children 4 (branch (branch (state 0) 45) 46)) 45 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1002 : All (children 4 (branch (branch (state 0) 45) 46)) 87 144 :=
  from_batch (by decide +kernel)

private theorem part1003 : All (children 4 (branch (branch (state 0) 45) 46)) 0 144 :=
  (join part1000 (join part1001 part1002))

private theorem part1004 : All (children 5 (branch (state 0) 45)) 46 47 :=
  single (children 5 (branch (state 0) 45)) 46 (expand 4 (branch (branch (state 0) 45) 46) (by decide +kernel) part1003)

set_option maxRecDepth 8192 in
private theorem part1005 : All (children 5 (branch (state 0) 45)) 47 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1006 : All (children 4 (branch (branch (state 0) 45) 48)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1007 : All (children 3 (branch (branch (branch (state 0) 45) 48) 8)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1008 : All (children 3 (branch (branch (branch (state 0) 45) 48) 8)) 12 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1009 : All (children 3 (branch (branch (branch (state 0) 45) 48) 8)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1010 : All (children 3 (branch (branch (branch (state 0) 45) 48) 8)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1011 : All (children 3 (branch (branch (branch (state 0) 45) 48) 8)) 0 144 :=
  (join (join part1007 part1008) (join part1009 part1010))

private theorem part1012 : All (children 4 (branch (branch (state 0) 45) 48)) 8 9 :=
  single (children 4 (branch (branch (state 0) 45) 48)) 8 (expand 3 (branch (branch (branch (state 0) 45) 48) 8) (by decide +kernel) part1011)

set_option maxRecDepth 8192 in
private theorem part1013 : All (children 4 (branch (branch (state 0) 45) 48)) 9 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1014 : All (children 3 (branch (branch (branch (state 0) 45) 48) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1015 : All (children 3 (branch (branch (branch (state 0) 45) 48) 45)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1016 : All (children 3 (branch (branch (branch (state 0) 45) 48) 45)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1017 : All (children 3 (branch (branch (branch (state 0) 45) 48) 45)) 0 144 :=
  (join part1014 (join part1015 part1016))

private theorem part1018 : All (children 4 (branch (branch (state 0) 45) 48)) 45 46 :=
  single (children 4 (branch (branch (state 0) 45) 48)) 45 (expand 3 (branch (branch (branch (state 0) 45) 48) 45) (by decide +kernel) part1017)

set_option maxRecDepth 8192 in
private theorem part1019 : All (children 4 (branch (branch (state 0) 45) 48)) 46 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1020 : All (children 4 (branch (branch (state 0) 45) 48)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part1021 : All (children 4 (branch (branch (state 0) 45) 48)) 0 144 :=
  (join (join part1006 (join part1012 part1013)) (join part1018 (join part1019 part1020)))

private theorem part1022 : All (children 5 (branch (state 0) 45)) 48 49 :=
  single (children 5 (branch (state 0) 45)) 48 (expand 4 (branch (branch (state 0) 45) 48) (by decide +kernel) part1021)

set_option maxRecDepth 8192 in
private theorem part1023 : All (children 5 (branch (state 0) 45)) 49 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1024 : All (children 5 (branch (state 0) 45)) 70 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1025 : All (children 5 (branch (state 0) 45)) 72 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1026 : All (children 5 (branch (state 0) 45)) 73 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1027 : All (children 5 (branch (state 0) 45)) 75 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1028 : All (children 5 (branch (state 0) 45)) 77 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1029 : All (children 5 (branch (state 0) 45)) 78 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1030 : All (children 5 (branch (state 0) 45)) 80 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1031 : All (children 4 (branch (branch (state 0) 45) 81)) 0 49 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1032 : All (children 4 (branch (branch (state 0) 45) 81)) 49 144 :=
  from_batch (by decide +kernel)

private theorem part1033 : All (children 4 (branch (branch (state 0) 45) 81)) 0 144 :=
  (join part1031 part1032)

private theorem part1034 : All (children 5 (branch (state 0) 45)) 81 82 :=
  single (children 5 (branch (state 0) 45)) 81 (expand 4 (branch (branch (state 0) 45) 81) (by decide +kernel) part1033)

set_option maxRecDepth 8192 in
private theorem part1035 : All (children 5 (branch (state 0) 45)) 82 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1036 : All (children 5 (branch (state 0) 45)) 84 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1037 : All (children 4 (branch (branch (state 0) 45) 85)) 0 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1038 : All (children 4 (branch (branch (state 0) 45) 85)) 85 144 :=
  from_batch (by decide +kernel)

private theorem part1039 : All (children 4 (branch (branch (state 0) 45) 85)) 0 144 :=
  (join part1037 part1038)

private theorem part1040 : All (children 5 (branch (state 0) 45)) 85 86 :=
  single (children 5 (branch (state 0) 45)) 85 (expand 4 (branch (branch (state 0) 45) 85) (by decide +kernel) part1039)

set_option maxRecDepth 8192 in
private theorem part1041 : All (children 5 (branch (state 0) 45)) 86 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1042 : All (children 4 (branch (branch (state 0) 45) 89)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1043 : All (children 4 (branch (branch (state 0) 45) 89)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1044 : All (children 4 (branch (branch (state 0) 45) 89)) 0 144 :=
  (join part1042 part1043)

private theorem part1045 : All (children 5 (branch (state 0) 45)) 89 90 :=
  single (children 5 (branch (state 0) 45)) 89 (expand 4 (branch (branch (state 0) 45) 89) (by decide +kernel) part1044)

set_option maxRecDepth 8192 in
private theorem part1046 : All (children 5 (branch (state 0) 45)) 90 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1047 : All (children 4 (branch (branch (state 0) 45) 110)) 0 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1048 : All (children 4 (branch (branch (state 0) 45) 110)) 89 144 :=
  from_batch (by decide +kernel)

private theorem part1049 : All (children 4 (branch (branch (state 0) 45) 110)) 0 144 :=
  (join part1047 part1048)

private theorem part1050 : All (children 5 (branch (state 0) 45)) 110 111 :=
  single (children 5 (branch (state 0) 45)) 110 (expand 4 (branch (branch (state 0) 45) 110) (by decide +kernel) part1049)

set_option maxRecDepth 8192 in
private theorem part1051 : All (children 5 (branch (state 0) 45)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1052 : All (children 5 (branch (state 0) 45)) 112 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1053 : All (children 5 (branch (state 0) 45)) 114 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1054 : All (children 5 (branch (state 0) 45)) 115 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1055 : All (children 5 (branch (state 0) 45)) 116 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1056 : All (children 5 (branch (state 0) 45)) 118 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1057 : All (children 5 (branch (state 0) 45)) 119 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1058 : All (children 5 (branch (state 0) 45)) 121 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1059 : All (children 5 (branch (state 0) 45)) 122 124 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1060 : All (children 5 (branch (state 0) 45)) 124 128 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1061 : All (children 5 (branch (state 0) 45)) 128 144 :=
  from_batch (by decide +kernel)

private theorem part1062 : All (children 5 (branch (state 0) 45)) 0 144 :=
  (join (join (join (join (join part878 part879) (join part884 (join part943 part944))) (join (join part948 (join part949 part950)) (join part951 (join part952 part953)))) (join (join (join part954 (join part955 part956)) (join part957 (join part958 part999))) (join (join part1004 (join part1005 part1022)) (join part1023 (join part1024 part1025))))) (join (join (join (join part1026 (join part1027 part1028)) (join part1029 (join part1030 part1034))) (join (join part1035 (join part1036 part1040)) (join part1041 (join part1045 part1046)))) (join (join (join part1050 (join part1051 part1052)) (join part1053 (join part1054 part1055))) (join (join part1056 (join part1057 part1058)) (join part1059 (join part1060 part1061))))))

private theorem part1063 : All (children 6 (state 0)) 45 46 :=
  single (children 6 (state 0)) 45 (expand 5 (branch (state 0) 45) (by decide +kernel) part1062)

set_option maxRecDepth 8192 in
private theorem part1064 : All (children 5 (branch (state 0) 46)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1065 : All (children 4 (branch (branch (state 0) 46) 5)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1066 : All (children 4 (branch (branch (state 0) 46) 5)) 45 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1067 : All (children 4 (branch (branch (state 0) 46) 5)) 110 144 :=
  from_batch (by decide +kernel)

private theorem part1068 : All (children 4 (branch (branch (state 0) 46) 5)) 0 144 :=
  (join part1065 (join part1066 part1067))

private theorem part1069 : All (children 5 (branch (state 0) 46)) 5 6 :=
  single (children 5 (branch (state 0) 46)) 5 (expand 4 (branch (branch (state 0) 46) 5) (by decide +kernel) part1068)

set_option maxRecDepth 8192 in
private theorem part1070 : All (children 5 (branch (state 0) 46)) 6 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1071 : All (children 4 (branch (branch (state 0) 46) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1072 : All (children 4 (branch (branch (state 0) 46) 45)) 45 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1073 : All (children 4 (branch (branch (state 0) 46) 45)) 87 144 :=
  from_batch (by decide +kernel)

private theorem part1074 : All (children 4 (branch (branch (state 0) 46) 45)) 0 144 :=
  (join part1071 (join part1072 part1073))

private theorem part1075 : All (children 5 (branch (state 0) 46)) 45 46 :=
  single (children 5 (branch (state 0) 46)) 45 (expand 4 (branch (branch (state 0) 46) 45) (by decide +kernel) part1074)

set_option maxRecDepth 8192 in
private theorem part1076 : All (children 5 (branch (state 0) 46)) 46 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1077 : All (children 5 (branch (state 0) 46)) 82 144 :=
  from_batch (by decide +kernel)

private theorem part1078 : All (children 5 (branch (state 0) 46)) 0 144 :=
  (join (join part1064 (join part1069 part1070)) (join part1075 (join part1076 part1077)))

private theorem part1079 : All (children 6 (state 0)) 46 47 :=
  single (children 6 (state 0)) 46 (expand 5 (branch (state 0) 46) (by decide +kernel) part1078)

set_option maxRecDepth 8192 in
private theorem part1080 : All (children 6 (state 0)) 47 61 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1081 : All (children 6 (state 0)) 61 64 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1082 : All (children 6 (state 0)) 64 66 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1083 : All (children 6 (state 0)) 66 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1084 : All (children 6 (state 0)) 68 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1085 : All (children 6 (state 0)) 69 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1086 : All (children 6 (state 0)) 70 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1087 : All (children 6 (state 0)) 71 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1088 : All (children 6 (state 0)) 72 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1089 : All (children 6 (state 0)) 74 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1090 : All (children 6 (state 0)) 75 76 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1091 : All (children 6 (state 0)) 76 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1092 : All (children 5 (branch (state 0) 77)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1093 : All (children 5 (branch (state 0) 77)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1094 : All (children 5 (branch (state 0) 77)) 0 144 :=
  (join part1092 part1093)

private theorem part1095 : All (children 6 (state 0)) 77 78 :=
  single (children 6 (state 0)) 77 (expand 5 (branch (state 0) 77) (by decide +kernel) part1094)

set_option maxRecDepth 8192 in
private theorem part1096 : All (children 5 (branch (state 0) 78)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1097 : All (children 5 (branch (state 0) 78)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1098 : All (children 5 (branch (state 0) 78)) 0 144 :=
  (join part1096 part1097)

private theorem part1099 : All (children 6 (state 0)) 78 79 :=
  single (children 6 (state 0)) 78 (expand 5 (branch (state 0) 78) (by decide +kernel) part1098)

set_option maxRecDepth 8192 in
private theorem part1100 : All (children 5 (branch (state 0) 79)) 0 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1101 : All (children 5 (branch (state 0) 79)) 79 144 :=
  from_batch (by decide +kernel)

private theorem part1102 : All (children 5 (branch (state 0) 79)) 0 144 :=
  (join part1100 part1101)

private theorem part1103 : All (children 6 (state 0)) 79 80 :=
  single (children 6 (state 0)) 79 (expand 5 (branch (state 0) 79) (by decide +kernel) part1102)

set_option maxRecDepth 8192 in
private theorem part1104 : All (children 6 (state 0)) 80 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1105 : All (children 6 (state 0)) 81 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1106 : All (children 6 (state 0)) 82 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1107 : All (children 6 (state 0)) 83 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1108 : All (children 5 (branch (state 0) 84)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1109 : All (children 5 (branch (state 0) 84)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1110 : All (children 5 (branch (state 0) 84)) 0 144 :=
  (join part1108 part1109)

private theorem part1111 : All (children 6 (state 0)) 84 85 :=
  single (children 6 (state 0)) 84 (expand 5 (branch (state 0) 84) (by decide +kernel) part1110)

set_option maxRecDepth 8192 in
private theorem part1112 : All (children 6 (state 0)) 85 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1113 : All (children 6 (state 0)) 87 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1114 : All (children 6 (state 0)) 88 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1115 : All (children 6 (state 0)) 89 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1116 : All (children 5 (branch (state 0) 104)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1117 : All (children 5 (branch (state 0) 104)) 8 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1118 : All (children 4 (branch (branch (state 0) 104) 45)) 0 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1119 : All (children 4 (branch (branch (state 0) 104) 45)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part1120 : All (children 4 (branch (branch (state 0) 104) 45)) 0 144 :=
  (join part1118 part1119)

private theorem part1121 : All (children 5 (branch (state 0) 104)) 45 46 :=
  single (children 5 (branch (state 0) 104)) 45 (expand 4 (branch (branch (state 0) 104) 45) (by decide +kernel) part1120)

set_option maxRecDepth 8192 in
private theorem part1122 : All (children 5 (branch (state 0) 104)) 46 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1123 : All (children 5 (branch (state 0) 104)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part1124 : All (children 5 (branch (state 0) 104)) 0 144 :=
  (join (join part1116 part1117) (join part1121 (join part1122 part1123)))

private theorem part1125 : All (children 6 (state 0)) 104 105 :=
  single (children 6 (state 0)) 104 (expand 5 (branch (state 0) 104) (by decide +kernel) part1124)

set_option maxRecDepth 8192 in
private theorem part1126 : All (children 5 (branch (state 0) 105)) 0 62 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1127 : All (children 5 (branch (state 0) 105)) 62 144 :=
  from_batch (by decide +kernel)

private theorem part1128 : All (children 5 (branch (state 0) 105)) 0 144 :=
  (join part1126 part1127)

private theorem part1129 : All (children 6 (state 0)) 105 106 :=
  single (children 6 (state 0)) 105 (expand 5 (branch (state 0) 105) (by decide +kernel) part1128)

set_option maxRecDepth 8192 in
private theorem part1130 : All (children 6 (state 0)) 106 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1131 : All (children 5 (branch (state 0) 107)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1132 : All (children 5 (branch (state 0) 107)) 45 57 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1133 : All (children 5 (branch (state 0) 107)) 57 144 :=
  from_batch (by decide +kernel)

private theorem part1134 : All (children 5 (branch (state 0) 107)) 0 144 :=
  (join part1131 (join part1132 part1133))

private theorem part1135 : All (children 6 (state 0)) 107 108 :=
  single (children 6 (state 0)) 107 (expand 5 (branch (state 0) 107) (by decide +kernel) part1134)

set_option maxRecDepth 8192 in
private theorem part1136 : All (children 5 (branch (state 0) 108)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1137 : All (children 4 (branch (branch (state 0) 108) 4)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1138 : All (children 4 (branch (branch (state 0) 108) 4)) 12 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1139 : All (children 4 (branch (branch (state 0) 108) 4)) 45 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1140 : All (children 4 (branch (branch (state 0) 108) 4)) 73 144 :=
  from_batch (by decide +kernel)

private theorem part1141 : All (children 4 (branch (branch (state 0) 108) 4)) 0 144 :=
  (join (join part1137 part1138) (join part1139 part1140))

private theorem part1142 : All (children 5 (branch (state 0) 108)) 4 5 :=
  single (children 5 (branch (state 0) 108)) 4 (expand 4 (branch (branch (state 0) 108) 4) (by decide +kernel) part1141)

set_option maxRecDepth 8192 in
private theorem part1143 : All (children 5 (branch (state 0) 108)) 5 144 :=
  from_batch (by decide +kernel)

private theorem part1144 : All (children 5 (branch (state 0) 108)) 0 144 :=
  (join part1136 (join part1142 part1143))

private theorem part1145 : All (children 6 (state 0)) 108 109 :=
  single (children 6 (state 0)) 108 (expand 5 (branch (state 0) 108) (by decide +kernel) part1144)

set_option maxRecDepth 8192 in
private theorem part1146 : All (children 5 (branch (state 0) 109)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1147 : All (children 5 (branch (state 0) 109)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1148 : All (children 5 (branch (state 0) 109)) 0 144 :=
  (join part1146 part1147)

private theorem part1149 : All (children 6 (state 0)) 109 110 :=
  single (children 6 (state 0)) 109 (expand 5 (branch (state 0) 109) (by decide +kernel) part1148)

set_option maxRecDepth 8192 in
private theorem part1150 : All (children 5 (branch (state 0) 110)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1151 : All (children 5 (branch (state 0) 110)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1152 : All (children 5 (branch (state 0) 110)) 0 144 :=
  (join part1150 part1151)

private theorem part1153 : All (children 6 (state 0)) 110 111 :=
  single (children 6 (state 0)) 110 (expand 5 (branch (state 0) 110) (by decide +kernel) part1152)

set_option maxRecDepth 8192 in
private theorem part1154 : All (children 5 (branch (state 0) 111)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1155 : All (children 5 (branch (state 0) 111)) 4 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1156 : All (children 5 (branch (state 0) 111)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1157 : All (children 5 (branch (state 0) 111)) 0 144 :=
  (join part1154 (join part1155 part1156))

private theorem part1158 : All (children 6 (state 0)) 111 112 :=
  single (children 6 (state 0)) 111 (expand 5 (branch (state 0) 111) (by decide +kernel) part1157)

set_option maxRecDepth 8192 in
private theorem part1159 : All (children 5 (branch (state 0) 112)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1160 : All (children 4 (branch (branch (state 0) 112) 4)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1161 : All (children 4 (branch (branch (state 0) 112) 4)) 112 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1162 : All (children 4 (branch (branch (state 0) 112) 4)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part1163 : All (children 4 (branch (branch (state 0) 112) 4)) 0 144 :=
  (join part1160 (join part1161 part1162))

private theorem part1164 : All (children 5 (branch (state 0) 112)) 4 5 :=
  single (children 5 (branch (state 0) 112)) 4 (expand 4 (branch (branch (state 0) 112) 4) (by decide +kernel) part1163)

set_option maxRecDepth 8192 in
private theorem part1165 : All (children 5 (branch (state 0) 112)) 5 144 :=
  from_batch (by decide +kernel)

private theorem part1166 : All (children 5 (branch (state 0) 112)) 0 144 :=
  (join part1159 (join part1164 part1165))

private theorem part1167 : All (children 6 (state 0)) 112 113 :=
  single (children 6 (state 0)) 112 (expand 5 (branch (state 0) 112) (by decide +kernel) part1166)

set_option maxRecDepth 8192 in
private theorem part1168 : All (children 5 (branch (state 0) 113)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1169 : All (children 5 (branch (state 0) 113)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1170 : All (children 5 (branch (state 0) 113)) 0 144 :=
  (join part1168 part1169)

private theorem part1171 : All (children 6 (state 0)) 113 114 :=
  single (children 6 (state 0)) 113 (expand 5 (branch (state 0) 113) (by decide +kernel) part1170)

set_option maxRecDepth 8192 in
private theorem part1172 : All (children 5 (branch (state 0) 114)) 0 100 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1173 : All (children 5 (branch (state 0) 114)) 100 144 :=
  from_batch (by decide +kernel)

private theorem part1174 : All (children 5 (branch (state 0) 114)) 0 144 :=
  (join part1172 part1173)

private theorem part1175 : All (children 6 (state 0)) 114 115 :=
  single (children 6 (state 0)) 114 (expand 5 (branch (state 0) 114) (by decide +kernel) part1174)

set_option maxRecDepth 8192 in
private theorem part1176 : All (children 6 (state 0)) 115 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1177 : All (children 6 (state 0)) 116 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1178 : All (children 6 (state 0)) 118 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1179 : All (children 6 (state 0)) 120 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1180 : All (children 6 (state 0)) 121 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1181 : All (children 6 (state 0)) 123 128 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1182 : All (children 6 (state 0)) 128 132 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1183 : All (children 6 (state 0)) 132 137 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1184 : All (children 6 (state 0)) 137 144 :=
  from_batch (by decide +kernel)

private theorem part1185 : All (children 6 (state 0)) 0 144 :=
  (join (join (join (join (join (join part315 part320) (join part376 part735)) (join (join part753 part760) (join part761 (join part766 part767)))) (join (join (join part768 part769) (join part770 (join part771 part772))) (join (join part773 part774) (join part775 (join part776 part777))))) (join (join (join (join part778 part779) (join part780 part781)) (join (join part786 part790) (join part796 (join part807 part825)))) (join (join (join part830 part859) (join part872 (join part1063 part1079))) (join (join part1080 part1081) (join part1082 (join part1083 part1084)))))) (join (join (join (join (join part1085 part1086) (join part1087 part1088)) (join (join part1089 part1090) (join part1091 (join part1095 part1099)))) (join (join (join part1103 part1104) (join part1105 (join part1106 part1107))) (join (join part1111 part1112) (join part1113 (join part1114 part1115))))) (join (join (join (join part1125 part1129) (join part1130 (join part1135 part1145))) (join (join part1149 part1153) (join part1158 (join part1167 part1171)))) (join (join (join part1175 part1176) (join part1177 (join part1178 part1179))) (join (join part1180 part1181) (join part1182 (join part1183 part1184)))))))

private theorem part1186 : All ok 0 1 :=
  single ok 0 (fresh 0 (expand 6 (state 0) (by decide +kernel) part1185))

set_option maxRecDepth 8192 in
private theorem part1187 : All (children 3 (branch (branch (branch (state 1) 0) 0) 0)) 0 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1188 : All (children 3 (branch (branch (branch (state 1) 0) 0) 0)) 71 144 :=
  from_batch (by decide +kernel)

private theorem part1189 : All (children 3 (branch (branch (branch (state 1) 0) 0) 0)) 0 144 :=
  (join part1187 part1188)

private theorem part1190 : All (children 4 (branch (branch (state 1) 0) 0)) 0 1 :=
  single (children 4 (branch (branch (state 1) 0) 0)) 0 (expand 3 (branch (branch (branch (state 1) 0) 0) 0) (by decide +kernel) part1189)

set_option maxRecDepth 8192 in
private theorem part1191 : All (children 4 (branch (branch (state 1) 0) 0)) 1 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1192 : All (children 3 (branch (branch (branch (state 1) 0) 0) 7)) 0 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1193 : All (children 3 (branch (branch (branch (state 1) 0) 0) 7)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1194 : All (children 3 (branch (branch (branch (state 1) 0) 0) 7)) 0 144 :=
  (join part1192 part1193)

private theorem part1195 : All (children 4 (branch (branch (state 1) 0) 0)) 7 8 :=
  single (children 4 (branch (branch (state 1) 0) 0)) 7 (expand 3 (branch (branch (branch (state 1) 0) 0) 7) (by decide +kernel) part1194)

set_option maxRecDepth 8192 in
private theorem part1196 : All (children 4 (branch (branch (state 1) 0) 0)) 8 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1197 : All (children 4 (branch (branch (state 1) 0) 0)) 78 144 :=
  from_batch (by decide +kernel)

private theorem part1198 : All (children 4 (branch (branch (state 1) 0) 0)) 0 144 :=
  (join (join part1190 part1191) (join part1195 (join part1196 part1197)))

private theorem part1199 : All (children 5 (branch (state 1) 0)) 0 1 :=
  single (children 5 (branch (state 1) 0)) 0 (expand 4 (branch (branch (state 1) 0) 0) (by decide +kernel) part1198)

set_option maxRecDepth 8192 in
private theorem part1200 : All (children 5 (branch (state 1) 0)) 1 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1201 : All (children 4 (branch (branch (state 1) 0) 5)) 0 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1202 : All (children 4 (branch (branch (state 1) 0) 5)) 33 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1203 : All (children 4 (branch (branch (state 1) 0) 5)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1204 : All (children 4 (branch (branch (state 1) 0) 5)) 45 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1205 : All (children 4 (branch (branch (state 1) 0) 5)) 109 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1206 : All (children 4 (branch (branch (state 1) 0) 5)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1207 : All (children 4 (branch (branch (state 1) 0) 5)) 0 144 :=
  (join (join part1201 (join part1202 part1203)) (join part1204 (join part1205 part1206)))

private theorem part1208 : All (children 5 (branch (state 1) 0)) 5 6 :=
  single (children 5 (branch (state 1) 0)) 5 (expand 4 (branch (branch (state 1) 0) 5) (by decide +kernel) part1207)

set_option maxRecDepth 8192 in
private theorem part1209 : All (children 5 (branch (state 1) 0)) 6 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1210 : All (children 5 (branch (state 1) 0)) 37 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1211 : All (children 5 (branch (state 1) 0)) 41 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1212 : All (children 5 (branch (state 1) 0)) 44 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1213 : All (children 5 (branch (state 1) 0)) 69 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1214 : All (children 5 (branch (state 1) 0)) 77 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1215 : All (children 5 (branch (state 1) 0)) 81 103 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1216 : All (children 5 (branch (state 1) 0)) 103 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1217 : All (children 5 (branch (state 1) 0)) 109 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1218 : All (children 5 (branch (state 1) 0)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1219 : All (children 5 (branch (state 1) 0)) 0 144 :=
  (join (join (join part1199 (join part1200 part1208)) (join part1209 (join part1210 part1211))) (join (join part1212 (join part1213 part1214)) (join (join part1215 part1216) (join part1217 part1218))))

private theorem part1220 : All (children 6 (state 1)) 0 1 :=
  single (children 6 (state 1)) 0 (expand 5 (branch (state 1) 0) (by decide +kernel) part1219)

set_option maxRecDepth 8192 in
private theorem part1221 : All (children 5 (branch (state 1) 1)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1222 : All (children 5 (branch (state 1) 1)) 4 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1223 : All (children 5 (branch (state 1) 1)) 10 144 :=
  from_batch (by decide +kernel)

private theorem part1224 : All (children 5 (branch (state 1) 1)) 0 144 :=
  (join part1221 (join part1222 part1223))

private theorem part1225 : All (children 6 (state 1)) 1 2 :=
  single (children 6 (state 1)) 1 (expand 5 (branch (state 1) 1) (by decide +kernel) part1224)

set_option maxRecDepth 8192 in
private theorem part1226 : All (children 5 (branch (state 1) 2)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1227 : All (children 5 (branch (state 1) 2)) 1 144 :=
  from_batch (by decide +kernel)

private theorem part1228 : All (children 5 (branch (state 1) 2)) 0 144 :=
  (join part1226 part1227)

private theorem part1229 : All (children 6 (state 1)) 2 3 :=
  single (children 6 (state 1)) 2 (expand 5 (branch (state 1) 2) (by decide +kernel) part1228)

set_option maxRecDepth 8192 in
private theorem part1230 : All (children 4 (branch (branch (state 1) 3) 0)) 0 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1231 : All (children 4 (branch (branch (state 1) 3) 0)) 32 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1232 : All (children 4 (branch (branch (state 1) 3) 0)) 42 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1233 : All (children 4 (branch (branch (state 1) 3) 0)) 69 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1234 : All (children 4 (branch (branch (state 1) 3) 0)) 107 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1235 : All (children 4 (branch (branch (state 1) 3) 0)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part1236 : All (children 4 (branch (branch (state 1) 3) 0)) 0 144 :=
  (join (join part1230 (join part1231 part1232)) (join part1233 (join part1234 part1235)))

private theorem part1237 : All (children 5 (branch (state 1) 3)) 0 1 :=
  single (children 5 (branch (state 1) 3)) 0 (expand 4 (branch (branch (state 1) 3) 0) (by decide +kernel) part1236)

set_option maxRecDepth 8192 in
private theorem part1238 : All (children 5 (branch (state 1) 3)) 1 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1239 : All (children 3 (branch (branch (branch (state 1) 3) 5) 0)) 0 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1240 : All (children 3 (branch (branch (branch (state 1) 3) 5) 0)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part1241 : All (children 3 (branch (branch (branch (state 1) 3) 5) 0)) 0 144 :=
  (join part1239 part1240)

private theorem part1242 : All (children 4 (branch (branch (state 1) 3) 5)) 0 1 :=
  single (children 4 (branch (branch (state 1) 3) 5)) 0 (expand 3 (branch (branch (branch (state 1) 3) 5) 0) (by decide +kernel) part1241)

set_option maxRecDepth 8192 in
private theorem part1243 : All (children 4 (branch (branch (state 1) 3) 5)) 1 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1244 : All (children 3 (branch (branch (branch (state 1) 3) 5) 7)) 0 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1245 : All (children 3 (branch (branch (branch (state 1) 3) 5) 7)) 81 144 :=
  from_batch (by decide +kernel)

private theorem part1246 : All (children 3 (branch (branch (branch (state 1) 3) 5) 7)) 0 144 :=
  (join part1244 part1245)

private theorem part1247 : All (children 4 (branch (branch (state 1) 3) 5)) 7 8 :=
  single (children 4 (branch (branch (state 1) 3) 5)) 7 (expand 3 (branch (branch (branch (state 1) 3) 5) 7) (by decide +kernel) part1246)

set_option maxRecDepth 8192 in
private theorem part1248 : All (children 4 (branch (branch (state 1) 3) 5)) 8 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1249 : All (children 4 (branch (branch (state 1) 3) 5)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part1250 : All (children 4 (branch (branch (state 1) 3) 5)) 0 144 :=
  (join (join part1242 part1243) (join part1247 (join part1248 part1249)))

private theorem part1251 : All (children 5 (branch (state 1) 3)) 5 6 :=
  single (children 5 (branch (state 1) 3)) 5 (expand 4 (branch (branch (state 1) 3) 5) (by decide +kernel) part1250)

set_option maxRecDepth 8192 in
private theorem part1252 : All (children 5 (branch (state 1) 3)) 6 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1253 : All (children 5 (branch (state 1) 3)) 36 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1254 : All (children 5 (branch (state 1) 3)) 41 66 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1255 : All (children 5 (branch (state 1) 3)) 66 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1256 : All (children 5 (branch (state 1) 3)) 70 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1257 : All (children 5 (branch (state 1) 3)) 78 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1258 : All (children 5 (branch (state 1) 3)) 105 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1259 : All (children 5 (branch (state 1) 3)) 108 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1260 : All (children 5 (branch (state 1) 3)) 111 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1261 : All (children 5 (branch (state 1) 3)) 115 144 :=
  from_batch (by decide +kernel)

private theorem part1262 : All (children 5 (branch (state 1) 3)) 0 144 :=
  (join (join (join part1237 (join part1238 part1251)) (join part1252 (join part1253 part1254))) (join (join part1255 (join part1256 part1257)) (join (join part1258 part1259) (join part1260 part1261))))

private theorem part1263 : All (children 6 (state 1)) 3 4 :=
  single (children 6 (state 1)) 3 (expand 5 (branch (state 1) 3) (by decide +kernel) part1262)

set_option maxRecDepth 8192 in
private theorem part1264 : All (children 6 (state 1)) 4 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1265 : All (children 6 (state 1)) 32 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1266 : All (children 6 (state 1)) 34 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1267 : All (children 6 (state 1)) 35 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1268 : All (children 6 (state 1)) 36 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1269 : All (children 6 (state 1)) 37 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1270 : All (children 6 (state 1)) 38 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1271 : All (children 6 (state 1)) 39 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1272 : All (children 6 (state 1)) 40 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1273 : All (children 6 (state 1)) 41 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1274 : All (children 6 (state 1)) 42 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1275 : All (children 6 (state 1)) 43 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1276 : All (children 6 (state 1)) 44 64 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1277 : All (children 6 (state 1)) 64 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1278 : All (children 6 (state 1)) 69 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1279 : All (children 6 (state 1)) 71 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1280 : All (children 6 (state 1)) 77 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1281 : All (children 6 (state 1)) 79 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1282 : All (children 6 (state 1)) 84 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1283 : All (children 6 (state 1)) 104 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1284 : All (children 6 (state 1)) 105 106 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1285 : All (children 6 (state 1)) 106 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1286 : All (children 6 (state 1)) 107 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1287 : All (children 6 (state 1)) 108 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1288 : All (children 6 (state 1)) 109 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1289 : All (children 6 (state 1)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1290 : All (children 6 (state 1)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1291 : All (children 6 (state 1)) 112 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1292 : All (children 6 (state 1)) 113 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1293 : All (children 6 (state 1)) 115 135 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1294 : All (children 6 (state 1)) 135 144 :=
  from_batch (by decide +kernel)

private theorem part1295 : All (children 6 (state 1)) 0 144 :=
  (join (join (join (join (join part1220 part1225) (join part1229 part1263)) (join (join part1264 part1265) (join part1266 part1267))) (join (join (join part1268 part1269) (join part1270 part1271)) (join (join part1272 part1273) (join part1274 (join part1275 part1276))))) (join (join (join (join part1277 part1278) (join part1279 part1280)) (join (join part1281 part1282) (join part1283 (join part1284 part1285)))) (join (join (join part1286 part1287) (join part1288 part1289)) (join (join part1290 part1291) (join part1292 (join part1293 part1294))))))

private theorem part1296 : All ok 1 2 :=
  single ok 1 (fresh 1 (expand 6 (state 1) (by decide +kernel) part1295))

set_option maxRecDepth 8192 in
private theorem part1297 : All (children 3 (branch (branch (branch (state 2) 0) 0) 0)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1298 : All (children 3 (branch (branch (branch (state 2) 0) 0) 0)) 8 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1299 : All (children 3 (branch (branch (branch (state 2) 0) 0) 0)) 37 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1300 : All (children 3 (branch (branch (branch (state 2) 0) 0) 0)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part1301 : All (children 3 (branch (branch (branch (state 2) 0) 0) 0)) 0 144 :=
  (join (join part1297 part1298) (join part1299 part1300))

private theorem part1302 : All (children 4 (branch (branch (state 2) 0) 0)) 0 1 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 0 (expand 3 (branch (branch (branch (state 2) 0) 0) 0) (by decide +kernel) part1301)

set_option maxRecDepth 8192 in
private theorem part1303 : All (children 4 (branch (branch (state 2) 0) 0)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1304 : All (children 3 (branch (branch (branch (state 2) 0) 0) 2)) 0 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1305 : All (children 3 (branch (branch (branch (state 2) 0) 0) 2)) 42 144 :=
  from_batch (by decide +kernel)

private theorem part1306 : All (children 3 (branch (branch (branch (state 2) 0) 0) 2)) 0 144 :=
  (join part1304 part1305)

private theorem part1307 : All (children 4 (branch (branch (state 2) 0) 0)) 2 3 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 2 (expand 3 (branch (branch (branch (state 2) 0) 0) 2) (by decide +kernel) part1306)

set_option maxRecDepth 8192 in
private theorem part1308 : All (children 4 (branch (branch (state 2) 0) 0)) 3 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1309 : All (children 3 (branch (branch (branch (state 2) 0) 0) 7)) 0 14 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1310 : All (children 3 (branch (branch (branch (state 2) 0) 0) 7)) 14 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1311 : All (children 3 (branch (branch (branch (state 2) 0) 0) 7)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part1312 : All (children 3 (branch (branch (branch (state 2) 0) 0) 7)) 0 144 :=
  (join part1309 (join part1310 part1311))

private theorem part1313 : All (children 4 (branch (branch (state 2) 0) 0)) 7 8 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 7 (expand 3 (branch (branch (branch (state 2) 0) 0) 7) (by decide +kernel) part1312)

set_option maxRecDepth 8192 in
private theorem part1314 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1315 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 10)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1316 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 10)) 16 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1317 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 10)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1318 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 10)) 0 144 :=
  (join part1315 (join part1316 part1317))

private theorem part1319 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 10 11 :=
  single (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 10 (expand 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 10) (by decide +kernel) part1318)

set_option maxRecDepth 8192 in
private theorem part1320 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 11 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1321 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 42)) 0 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1322 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 42)) 42 136 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1323 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 42)) 136 144 :=
  from_batch (by decide +kernel)

private theorem part1324 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 42)) 0 144 :=
  (join part1321 (join part1322 part1323))

private theorem part1325 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 42 43 :=
  single (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 42 (expand 2 (branch (branch (branch (branch (state 2) 0) 0) 8) 42) (by decide +kernel) part1324)

set_option maxRecDepth 8192 in
private theorem part1326 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part1327 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 0 144 :=
  (join (join part1314 part1319) (join part1320 (join part1325 part1326)))

private theorem part1328 : All (children 4 (branch (branch (state 2) 0) 0)) 8 9 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 8 (expand 3 (branch (branch (branch (state 2) 0) 0) 8) (by decide +kernel) part1327)

set_option maxRecDepth 8192 in
private theorem part1329 : All (children 4 (branch (branch (state 2) 0) 0)) 9 14 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1330 : All (children 4 (branch (branch (state 2) 0) 0)) 14 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1331 : All (children 4 (branch (branch (state 2) 0) 0)) 30 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1332 : All (children 4 (branch (branch (state 2) 0) 0)) 34 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1333 : All (children 4 (branch (branch (state 2) 0) 0)) 37 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1334 : All (children 4 (branch (branch (state 2) 0) 0)) 39 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1335 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1336 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 10)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1337 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 10)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part1338 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 10)) 0 144 :=
  (join part1336 part1337)

private theorem part1339 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 10 11 :=
  single (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 10 (expand 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 10) (by decide +kernel) part1338)

set_option maxRecDepth 8192 in
private theorem part1340 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 11 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1341 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 42)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1342 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 42)) 43 144 :=
  from_batch (by decide +kernel)

private theorem part1343 : All (children 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 42)) 0 144 :=
  (join part1341 part1342)

private theorem part1344 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 42 43 :=
  single (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 42 (expand 2 (branch (branch (branch (branch (state 2) 0) 0) 42) 42) (by decide +kernel) part1343)

set_option maxRecDepth 8192 in
private theorem part1345 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 43 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1346 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 122 144 :=
  from_batch (by decide +kernel)

private theorem part1347 : All (children 3 (branch (branch (branch (state 2) 0) 0) 42)) 0 144 :=
  (join (join part1335 (join part1339 part1340)) (join part1344 (join part1345 part1346)))

private theorem part1348 : All (children 4 (branch (branch (state 2) 0) 0)) 42 43 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 42 (expand 3 (branch (branch (branch (state 2) 0) 0) 42) (by decide +kernel) part1347)

set_option maxRecDepth 8192 in
private theorem part1349 : All (children 3 (branch (branch (branch (state 2) 0) 0) 43)) 0 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1350 : All (children 3 (branch (branch (branch (state 2) 0) 0) 43)) 42 144 :=
  from_batch (by decide +kernel)

private theorem part1351 : All (children 3 (branch (branch (branch (state 2) 0) 0) 43)) 0 144 :=
  (join part1349 part1350)

private theorem part1352 : All (children 4 (branch (branch (state 2) 0) 0)) 43 44 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 43 (expand 3 (branch (branch (branch (state 2) 0) 0) 43) (by decide +kernel) part1351)

set_option maxRecDepth 8192 in
private theorem part1353 : All (children 4 (branch (branch (state 2) 0) 0)) 44 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1354 : All (children 4 (branch (branch (state 2) 0) 0)) 72 76 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1355 : All (children 4 (branch (branch (state 2) 0) 0)) 76 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1356 : All (children 4 (branch (branch (state 2) 0) 0)) 79 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1357 : All (children 4 (branch (branch (state 2) 0) 0)) 81 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1358 : All (children 3 (branch (branch (branch (state 2) 0) 0) 107)) 0 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1359 : All (children 3 (branch (branch (branch (state 2) 0) 0) 107)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part1360 : All (children 3 (branch (branch (branch (state 2) 0) 0) 107)) 0 144 :=
  (join part1358 part1359)

private theorem part1361 : All (children 4 (branch (branch (state 2) 0) 0)) 107 108 :=
  single (children 4 (branch (branch (state 2) 0) 0)) 107 (expand 3 (branch (branch (branch (state 2) 0) 0) 107) (by decide +kernel) part1360)

set_option maxRecDepth 8192 in
private theorem part1362 : All (children 4 (branch (branch (state 2) 0) 0)) 108 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1363 : All (children 4 (branch (branch (state 2) 0) 0)) 116 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1364 : All (children 4 (branch (branch (state 2) 0) 0)) 118 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1365 : All (children 4 (branch (branch (state 2) 0) 0)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part1366 : All (children 4 (branch (branch (state 2) 0) 0)) 0 144 :=
  (join (join (join (join part1302 (join part1303 part1307)) (join part1308 (join part1313 part1328))) (join (join part1329 (join part1330 part1331)) (join part1332 (join part1333 part1334)))) (join (join (join part1348 (join part1352 part1353)) (join part1354 (join part1355 part1356))) (join (join part1357 (join part1361 part1362)) (join part1363 (join part1364 part1365)))))

private theorem part1367 : All (children 5 (branch (state 2) 0)) 0 1 :=
  single (children 5 (branch (state 2) 0)) 0 (expand 4 (branch (branch (state 2) 0) 0) (by decide +kernel) part1366)

set_option maxRecDepth 8192 in
private theorem part1368 : All (children 4 (branch (branch (state 2) 0) 1)) 0 24 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1369 : All (children 4 (branch (branch (state 2) 0) 1)) 24 144 :=
  from_batch (by decide +kernel)

private theorem part1370 : All (children 4 (branch (branch (state 2) 0) 1)) 0 144 :=
  (join part1368 part1369)

private theorem part1371 : All (children 5 (branch (state 2) 0)) 1 2 :=
  single (children 5 (branch (state 2) 0)) 1 (expand 4 (branch (branch (state 2) 0) 1) (by decide +kernel) part1370)

set_option maxRecDepth 8192 in
private theorem part1372 : All (children 4 (branch (branch (state 2) 0) 2)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1373 : All (children 4 (branch (branch (state 2) 0) 2)) 2 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1374 : All (children 4 (branch (branch (state 2) 0) 2)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1375 : All (children 4 (branch (branch (state 2) 0) 2)) 8 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1376 : All (children 4 (branch (branch (state 2) 0) 2)) 43 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1377 : All (children 4 (branch (branch (state 2) 0) 2)) 82 144 :=
  from_batch (by decide +kernel)

private theorem part1378 : All (children 4 (branch (branch (state 2) 0) 2)) 0 144 :=
  (join (join part1372 (join part1373 part1374)) (join part1375 (join part1376 part1377)))

private theorem part1379 : All (children 5 (branch (state 2) 0)) 2 3 :=
  single (children 5 (branch (state 2) 0)) 2 (expand 4 (branch (branch (state 2) 0) 2) (by decide +kernel) part1378)

set_option maxRecDepth 8192 in
private theorem part1380 : All (children 5 (branch (state 2) 0)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1381 : All (children 3 (branch (branch (branch (state 2) 0) 4) 0)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1382 : All (children 3 (branch (branch (branch (state 2) 0) 4) 0)) 40 144 :=
  from_batch (by decide +kernel)

private theorem part1383 : All (children 3 (branch (branch (branch (state 2) 0) 4) 0)) 0 144 :=
  (join part1381 part1382)

private theorem part1384 : All (children 4 (branch (branch (state 2) 0) 4)) 0 1 :=
  single (children 4 (branch (branch (state 2) 0) 4)) 0 (expand 3 (branch (branch (branch (state 2) 0) 4) 0) (by decide +kernel) part1383)

set_option maxRecDepth 8192 in
private theorem part1385 : All (children 4 (branch (branch (state 2) 0) 4)) 1 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1386 : All (children 4 (branch (branch (state 2) 0) 4)) 35 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1387 : All (children 4 (branch (branch (state 2) 0) 4)) 43 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1388 : All (children 4 (branch (branch (state 2) 0) 4)) 72 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1389 : All (children 4 (branch (branch (state 2) 0) 4)) 81 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1390 : All (children 3 (branch (branch (branch (state 2) 0) 4) 108)) 0 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1391 : All (children 3 (branch (branch (branch (state 2) 0) 4) 108)) 71 144 :=
  from_batch (by decide +kernel)

private theorem part1392 : All (children 3 (branch (branch (branch (state 2) 0) 4) 108)) 0 144 :=
  (join part1390 part1391)

private theorem part1393 : All (children 4 (branch (branch (state 2) 0) 4)) 108 109 :=
  single (children 4 (branch (branch (state 2) 0) 4)) 108 (expand 3 (branch (branch (branch (state 2) 0) 4) 108) (by decide +kernel) part1392)

set_option maxRecDepth 8192 in
private theorem part1394 : All (children 4 (branch (branch (state 2) 0) 4)) 109 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1395 : All (children 4 (branch (branch (state 2) 0) 4)) 119 144 :=
  from_batch (by decide +kernel)

private theorem part1396 : All (children 4 (branch (branch (state 2) 0) 4)) 0 144 :=
  (join (join (join part1384 part1385) (join part1386 part1387)) (join (join part1388 part1389) (join part1393 (join part1394 part1395))))

private theorem part1397 : All (children 5 (branch (state 2) 0)) 4 5 :=
  single (children 5 (branch (state 2) 0)) 4 (expand 4 (branch (branch (state 2) 0) 4) (by decide +kernel) part1396)

set_option maxRecDepth 8192 in
private theorem part1398 : All (children 4 (branch (branch (state 2) 0) 5)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1399 : All (children 3 (branch (branch (branch (state 2) 0) 5) 7)) 0 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1400 : All (children 3 (branch (branch (branch (state 2) 0) 5) 7)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1401 : All (children 3 (branch (branch (branch (state 2) 0) 5) 7)) 0 144 :=
  (join part1399 part1400)

private theorem part1402 : All (children 4 (branch (branch (state 2) 0) 5)) 7 8 :=
  single (children 4 (branch (branch (state 2) 0) 5)) 7 (expand 3 (branch (branch (branch (state 2) 0) 5) 7) (by decide +kernel) part1401)

set_option maxRecDepth 8192 in
private theorem part1403 : All (children 4 (branch (branch (state 2) 0) 5)) 8 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1404 : All (children 4 (branch (branch (state 2) 0) 5)) 43 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1405 : All (children 4 (branch (branch (state 2) 0) 5)) 82 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1406 : All (children 4 (branch (branch (state 2) 0) 5)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1407 : All (children 4 (branch (branch (state 2) 0) 5)) 0 144 :=
  (join (join part1398 (join part1402 part1403)) (join part1404 (join part1405 part1406)))

private theorem part1408 : All (children 5 (branch (state 2) 0)) 5 6 :=
  single (children 5 (branch (state 2) 0)) 5 (expand 4 (branch (branch (state 2) 0) 5) (by decide +kernel) part1407)

set_option maxRecDepth 8192 in
private theorem part1409 : All (children 5 (branch (state 2) 0)) 6 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1410 : All (children 5 (branch (state 2) 0)) 11 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1411 : All (children 5 (branch (state 2) 0)) 15 23 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1412 : All (children 5 (branch (state 2) 0)) 23 31 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1413 : All (children 5 (branch (state 2) 0)) 31 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1414 : All (children 5 (branch (state 2) 0)) 34 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1415 : All (children 5 (branch (state 2) 0)) 35 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1416 : All (children 5 (branch (state 2) 0)) 36 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1417 : All (children 4 (branch (branch (state 2) 0) 37)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1418 : All (children 4 (branch (branch (state 2) 0) 37)) 7 144 :=
  from_batch (by decide +kernel)

private theorem part1419 : All (children 4 (branch (branch (state 2) 0) 37)) 0 144 :=
  (join part1417 part1418)

private theorem part1420 : All (children 5 (branch (state 2) 0)) 37 38 :=
  single (children 5 (branch (state 2) 0)) 37 (expand 4 (branch (branch (state 2) 0) 37) (by decide +kernel) part1419)

set_option maxRecDepth 8192 in
private theorem part1421 : All (children 5 (branch (state 2) 0)) 38 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1422 : All (children 4 (branch (branch (state 2) 0) 39)) 0 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1423 : All (children 4 (branch (branch (state 2) 0) 39)) 39 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1424 : All (children 4 (branch (branch (state 2) 0) 39)) 81 144 :=
  from_batch (by decide +kernel)

private theorem part1425 : All (children 4 (branch (branch (state 2) 0) 39)) 0 144 :=
  (join part1422 (join part1423 part1424))

private theorem part1426 : All (children 5 (branch (state 2) 0)) 39 40 :=
  single (children 5 (branch (state 2) 0)) 39 (expand 4 (branch (branch (state 2) 0) 39) (by decide +kernel) part1425)

set_option maxRecDepth 8192 in
private theorem part1427 : All (children 4 (branch (branch (state 2) 0) 40)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1428 : All (children 4 (branch (branch (state 2) 0) 40)) 40 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1429 : All (children 4 (branch (branch (state 2) 0) 40)) 43 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1430 : All (children 4 (branch (branch (state 2) 0) 40)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part1431 : All (children 4 (branch (branch (state 2) 0) 40)) 0 144 :=
  (join (join part1427 part1428) (join part1429 part1430))

private theorem part1432 : All (children 5 (branch (state 2) 0)) 40 41 :=
  single (children 5 (branch (state 2) 0)) 40 (expand 4 (branch (branch (state 2) 0) 40) (by decide +kernel) part1431)

set_option maxRecDepth 8192 in
private theorem part1433 : All (children 5 (branch (state 2) 0)) 41 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1434 : All (children 4 (branch (branch (state 2) 0) 43)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1435 : All (children 4 (branch (branch (state 2) 0) 43)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1436 : All (children 4 (branch (branch (state 2) 0) 43)) 7 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1437 : All (children 4 (branch (branch (state 2) 0) 43)) 15 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1438 : All (children 4 (branch (branch (state 2) 0) 43)) 33 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1439 : All (children 3 (branch (branch (branch (state 2) 0) 43) 43)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1440 : All (children 3 (branch (branch (branch (state 2) 0) 43) 43)) 43 50 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1441 : All (children 3 (branch (branch (branch (state 2) 0) 43) 43)) 50 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1442 : All (children 3 (branch (branch (branch (state 2) 0) 43) 43)) 83 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1443 : All (children 3 (branch (branch (branch (state 2) 0) 43) 43)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part1444 : All (children 3 (branch (branch (branch (state 2) 0) 43) 43)) 0 144 :=
  (join (join part1439 part1440) (join part1441 (join part1442 part1443)))

private theorem part1445 : All (children 4 (branch (branch (state 2) 0) 43)) 43 44 :=
  single (children 4 (branch (branch (state 2) 0) 43)) 43 (expand 3 (branch (branch (branch (state 2) 0) 43) 43) (by decide +kernel) part1444)

set_option maxRecDepth 8192 in
private theorem part1446 : All (children 4 (branch (branch (state 2) 0) 43)) 44 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1447 : All (children 4 (branch (branch (state 2) 0) 43)) 73 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1448 : All (children 4 (branch (branch (state 2) 0) 43)) 78 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1449 : All (children 3 (branch (branch (branch (state 2) 0) 43) 85)) 0 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1450 : All (children 3 (branch (branch (branch (state 2) 0) 43) 85)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part1451 : All (children 3 (branch (branch (branch (state 2) 0) 43) 85)) 0 144 :=
  (join part1449 part1450)

private theorem part1452 : All (children 4 (branch (branch (state 2) 0) 43)) 85 86 :=
  single (children 4 (branch (branch (state 2) 0) 43)) 85 (expand 3 (branch (branch (branch (state 2) 0) 43) 85) (by decide +kernel) part1451)

set_option maxRecDepth 8192 in
private theorem part1453 : All (children 4 (branch (branch (state 2) 0) 43)) 86 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1454 : All (children 4 (branch (branch (state 2) 0) 43)) 114 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1455 : All (children 4 (branch (branch (state 2) 0) 43)) 116 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1456 : All (children 4 (branch (branch (state 2) 0) 43)) 119 144 :=
  from_batch (by decide +kernel)

private theorem part1457 : All (children 4 (branch (branch (state 2) 0) 43)) 0 144 :=
  (join (join (join part1434 (join part1435 part1436)) (join (join part1437 part1438) (join part1445 part1446))) (join (join part1447 (join part1448 part1452)) (join (join part1453 part1454) (join part1455 part1456))))

private theorem part1458 : All (children 5 (branch (state 2) 0)) 43 44 :=
  single (children 5 (branch (state 2) 0)) 43 (expand 4 (branch (branch (state 2) 0) 43) (by decide +kernel) part1457)

set_option maxRecDepth 8192 in
private theorem part1459 : All (children 5 (branch (state 2) 0)) 44 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1460 : All (children 5 (branch (state 2) 0)) 65 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1461 : All (children 5 (branch (state 2) 0)) 68 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1462 : All (children 5 (branch (state 2) 0)) 70 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1463 : All (children 5 (branch (state 2) 0)) 71 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1464 : All (children 5 (branch (state 2) 0)) 72 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1465 : All (children 5 (branch (state 2) 0)) 74 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1466 : All (children 5 (branch (state 2) 0)) 77 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1467 : All (children 5 (branch (state 2) 0)) 78 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1468 : All (children 5 (branch (state 2) 0)) 79 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1469 : All (children 5 (branch (state 2) 0)) 80 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1470 : All (children 5 (branch (state 2) 0)) 82 102 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1471 : All (children 5 (branch (state 2) 0)) 102 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1472 : All (children 4 (branch (branch (state 2) 0) 104)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1473 : All (children 4 (branch (branch (state 2) 0) 104)) 1 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1474 : All (children 4 (branch (branch (state 2) 0) 104)) 33 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1475 : All (children 4 (branch (branch (state 2) 0) 104)) 43 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1476 : All (children 4 (branch (branch (state 2) 0) 104)) 65 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1477 : All (children 4 (branch (branch (state 2) 0) 104)) 71 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1478 : All (children 4 (branch (branch (state 2) 0) 104)) 80 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1479 : All (children 4 (branch (branch (state 2) 0) 104)) 107 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1480 : All (children 4 (branch (branch (state 2) 0) 104)) 108 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1481 : All (children 4 (branch (branch (state 2) 0) 104)) 119 144 :=
  from_batch (by decide +kernel)

private theorem part1482 : All (children 4 (branch (branch (state 2) 0) 104)) 0 144 :=
  (join (join (join part1472 part1473) (join part1474 (join part1475 part1476))) (join (join part1477 part1478) (join part1479 (join part1480 part1481))))

private theorem part1483 : All (children 5 (branch (state 2) 0)) 104 105 :=
  single (children 5 (branch (state 2) 0)) 104 (expand 4 (branch (branch (state 2) 0) 104) (by decide +kernel) part1482)

set_option maxRecDepth 8192 in
private theorem part1484 : All (children 5 (branch (state 2) 0)) 105 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1485 : All (children 4 (branch (branch (state 2) 0) 109)) 0 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1486 : All (children 4 (branch (branch (state 2) 0) 109)) 71 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1487 : All (children 4 (branch (branch (state 2) 0) 109)) 122 144 :=
  from_batch (by decide +kernel)

private theorem part1488 : All (children 4 (branch (branch (state 2) 0) 109)) 0 144 :=
  (join part1485 (join part1486 part1487))

private theorem part1489 : All (children 5 (branch (state 2) 0)) 109 110 :=
  single (children 5 (branch (state 2) 0)) 109 (expand 4 (branch (branch (state 2) 0) 109) (by decide +kernel) part1488)

set_option maxRecDepth 8192 in
private theorem part1490 : All (children 5 (branch (state 2) 0)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1491 : All (children 5 (branch (state 2) 0)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1492 : All (children 4 (branch (branch (state 2) 0) 112)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1493 : All (children 4 (branch (branch (state 2) 0) 112)) 112 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1494 : All (children 4 (branch (branch (state 2) 0) 112)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1495 : All (children 4 (branch (branch (state 2) 0) 112)) 0 144 :=
  (join part1492 (join part1493 part1494))

private theorem part1496 : All (children 5 (branch (state 2) 0)) 112 113 :=
  single (children 5 (branch (state 2) 0)) 112 (expand 4 (branch (branch (state 2) 0) 112) (by decide +kernel) part1495)

set_option maxRecDepth 8192 in
private theorem part1497 : All (children 5 (branch (state 2) 0)) 113 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1498 : All (children 5 (branch (state 2) 0)) 115 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1499 : All (children 5 (branch (state 2) 0)) 117 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1500 : All (children 5 (branch (state 2) 0)) 119 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1501 : All (children 5 (branch (state 2) 0)) 122 132 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1502 : All (children 5 (branch (state 2) 0)) 132 144 :=
  from_batch (by decide +kernel)

private theorem part1503 : All (children 5 (branch (state 2) 0)) 0 144 :=
  (join (join (join (join (join part1367 part1371) (join part1379 (join part1380 part1397))) (join (join part1408 (join part1409 part1410)) (join part1411 (join part1412 part1413)))) (join (join (join part1414 part1415) (join part1416 (join part1420 part1421))) (join (join part1426 (join part1432 part1433)) (join part1458 (join part1459 part1460))))) (join (join (join (join part1461 part1462) (join part1463 (join part1464 part1465))) (join (join part1466 (join part1467 part1468)) (join part1469 (join part1470 part1471)))) (join (join (join part1483 (join part1484 part1489)) (join part1490 (join part1491 part1496))) (join (join part1497 (join part1498 part1499)) (join part1500 (join part1501 part1502))))))

private theorem part1504 : All (children 6 (state 2)) 0 1 :=
  single (children 6 (state 2)) 0 (expand 5 (branch (state 2) 0) (by decide +kernel) part1503)

set_option maxRecDepth 8192 in
private theorem part1505 : All (children 6 (state 2)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1506 : All (children 3 (branch (branch (branch (state 2) 2) 0) 0)) 0 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1507 : All (children 3 (branch (branch (branch (state 2) 2) 0) 0)) 72 144 :=
  from_batch (by decide +kernel)

private theorem part1508 : All (children 3 (branch (branch (branch (state 2) 2) 0) 0)) 0 144 :=
  (join part1506 part1507)

private theorem part1509 : All (children 4 (branch (branch (state 2) 2) 0)) 0 1 :=
  single (children 4 (branch (branch (state 2) 2) 0)) 0 (expand 3 (branch (branch (branch (state 2) 2) 0) 0) (by decide +kernel) part1508)

set_option maxRecDepth 8192 in
private theorem part1510 : All (children 4 (branch (branch (state 2) 2) 0)) 1 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1511 : All (children 4 (branch (branch (state 2) 2) 0)) 42 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1512 : All (children 4 (branch (branch (state 2) 2) 0)) 105 144 :=
  from_batch (by decide +kernel)

private theorem part1513 : All (children 4 (branch (branch (state 2) 2) 0)) 0 144 :=
  (join (join part1509 part1510) (join part1511 part1512))

private theorem part1514 : All (children 5 (branch (state 2) 2)) 0 1 :=
  single (children 5 (branch (state 2) 2)) 0 (expand 4 (branch (branch (state 2) 2) 0) (by decide +kernel) part1513)

set_option maxRecDepth 8192 in
private theorem part1515 : All (children 5 (branch (state 2) 2)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1516 : All (children 5 (branch (state 2) 2)) 2 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1517 : All (children 5 (branch (state 2) 2)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1518 : All (children 4 (branch (branch (state 2) 2) 4)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1519 : All (children 4 (branch (branch (state 2) 2) 4)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1520 : All (children 4 (branch (branch (state 2) 2) 4)) 0 144 :=
  (join part1518 part1519)

private theorem part1521 : All (children 5 (branch (state 2) 2)) 4 5 :=
  single (children 5 (branch (state 2) 2)) 4 (expand 4 (branch (branch (state 2) 2) 4) (by decide +kernel) part1520)

set_option maxRecDepth 8192 in
private theorem part1522 : All (children 4 (branch (branch (state 2) 2) 5)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1523 : All (children 4 (branch (branch (state 2) 2) 5)) 2 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1524 : All (children 3 (branch (branch (branch (state 2) 2) 5) 8)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1525 : All (children 3 (branch (branch (branch (state 2) 2) 5) 8)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1526 : All (children 3 (branch (branch (branch (state 2) 2) 5) 8)) 12 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1527 : All (children 3 (branch (branch (branch (state 2) 2) 5) 8)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1528 : All (children 3 (branch (branch (branch (state 2) 2) 5) 8)) 0 144 :=
  (join (join part1524 part1525) (join part1526 part1527))

private theorem part1529 : All (children 4 (branch (branch (state 2) 2) 5)) 8 9 :=
  single (children 4 (branch (branch (state 2) 2) 5)) 8 (expand 3 (branch (branch (branch (state 2) 2) 5) 8) (by decide +kernel) part1528)

set_option maxRecDepth 8192 in
private theorem part1530 : All (children 4 (branch (branch (state 2) 2) 5)) 9 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1531 : All (children 4 (branch (branch (state 2) 2) 5)) 36 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1532 : All (children 3 (branch (branch (branch (state 2) 2) 5) 45)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1533 : All (children 3 (branch (branch (branch (state 2) 2) 5) 45)) 45 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1534 : All (children 3 (branch (branch (branch (state 2) 2) 5) 45)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1535 : All (children 3 (branch (branch (branch (state 2) 2) 5) 45)) 0 144 :=
  (join part1532 (join part1533 part1534))

private theorem part1536 : All (children 4 (branch (branch (state 2) 2) 5)) 45 46 :=
  single (children 4 (branch (branch (state 2) 2) 5)) 45 (expand 3 (branch (branch (branch (state 2) 2) 5) 45) (by decide +kernel) part1535)

set_option maxRecDepth 8192 in
private theorem part1537 : All (children 4 (branch (branch (state 2) 2) 5)) 46 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1538 : All (children 4 (branch (branch (state 2) 2) 5)) 79 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1539 : All (children 4 (branch (branch (state 2) 2) 5)) 83 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1540 : All (children 4 (branch (branch (state 2) 2) 5)) 114 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1541 : All (children 4 (branch (branch (state 2) 2) 5)) 118 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1542 : All (children 4 (branch (branch (state 2) 2) 5)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part1543 : All (children 4 (branch (branch (state 2) 2) 5)) 0 144 :=
  (join (join (join part1522 (join part1523 part1529)) (join part1530 (join part1531 part1536))) (join (join part1537 (join part1538 part1539)) (join part1540 (join part1541 part1542))))

private theorem part1544 : All (children 5 (branch (state 2) 2)) 5 6 :=
  single (children 5 (branch (state 2) 2)) 5 (expand 4 (branch (branch (state 2) 2) 5) (by decide +kernel) part1543)

set_option maxRecDepth 8192 in
private theorem part1545 : All (children 5 (branch (state 2) 2)) 6 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1546 : All (children 5 (branch (state 2) 2)) 37 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1547 : All (children 5 (branch (state 2) 2)) 39 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1548 : All (children 5 (branch (state 2) 2)) 41 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1549 : All (children 4 (branch (branch (state 2) 2) 45)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1550 : All (children 3 (branch (branch (branch (state 2) 2) 45) 8)) 0 98 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1551 : All (children 3 (branch (branch (branch (state 2) 2) 45) 8)) 98 144 :=
  from_batch (by decide +kernel)

private theorem part1552 : All (children 3 (branch (branch (branch (state 2) 2) 45) 8)) 0 144 :=
  (join part1550 part1551)

private theorem part1553 : All (children 4 (branch (branch (state 2) 2) 45)) 8 9 :=
  single (children 4 (branch (branch (state 2) 2) 45)) 8 (expand 3 (branch (branch (branch (state 2) 2) 45) 8) (by decide +kernel) part1552)

set_option maxRecDepth 8192 in
private theorem part1554 : All (children 4 (branch (branch (state 2) 2) 45)) 9 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1555 : All (children 4 (branch (branch (state 2) 2) 45)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1556 : All (children 4 (branch (branch (state 2) 2) 45)) 46 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1557 : All (children 4 (branch (branch (state 2) 2) 45)) 114 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1558 : All (children 4 (branch (branch (state 2) 2) 45)) 120 144 :=
  from_batch (by decide +kernel)

private theorem part1559 : All (children 4 (branch (branch (state 2) 2) 45)) 0 144 :=
  (join (join part1549 (join part1553 part1554)) (join (join part1555 part1556) (join part1557 part1558)))

private theorem part1560 : All (children 5 (branch (state 2) 2)) 45 46 :=
  single (children 5 (branch (state 2) 2)) 45 (expand 4 (branch (branch (state 2) 2) 45) (by decide +kernel) part1559)

set_option maxRecDepth 8192 in
private theorem part1561 : All (children 5 (branch (state 2) 2)) 46 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1562 : All (children 5 (branch (state 2) 2)) 71 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1563 : All (children 5 (branch (state 2) 2)) 77 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1564 : All (children 5 (branch (state 2) 2)) 81 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1565 : All (children 5 (branch (state 2) 2)) 104 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1566 : All (children 5 (branch (state 2) 2)) 109 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1567 : All (children 5 (branch (state 2) 2)) 112 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1568 : All (children 5 (branch (state 2) 2)) 114 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1569 : All (children 5 (branch (state 2) 2)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part1570 : All (children 5 (branch (state 2) 2)) 0 144 :=
  (join (join (join (join part1514 part1515) (join part1516 (join part1517 part1521))) (join (join part1544 part1545) (join part1546 (join part1547 part1548)))) (join (join (join part1560 part1561) (join part1562 (join part1563 part1564))) (join (join part1565 part1566) (join part1567 (join part1568 part1569)))))

private theorem part1571 : All (children 6 (state 2)) 2 3 :=
  single (children 6 (state 2)) 2 (expand 5 (branch (state 2) 2) (by decide +kernel) part1570)

set_option maxRecDepth 8192 in
private theorem part1572 : All (children 4 (branch (branch (state 2) 3) 0)) 0 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1573 : All (children 4 (branch (branch (state 2) 3) 0)) 37 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1574 : All (children 4 (branch (branch (state 2) 3) 0)) 71 144 :=
  from_batch (by decide +kernel)

private theorem part1575 : All (children 4 (branch (branch (state 2) 3) 0)) 0 144 :=
  (join part1572 (join part1573 part1574))

private theorem part1576 : All (children 5 (branch (state 2) 3)) 0 1 :=
  single (children 5 (branch (state 2) 3)) 0 (expand 4 (branch (branch (state 2) 3) 0) (by decide +kernel) part1575)

set_option maxRecDepth 8192 in
private theorem part1577 : All (children 5 (branch (state 2) 3)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1578 : All (children 5 (branch (state 2) 3)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1579 : All (children 4 (branch (branch (state 2) 3) 5)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1580 : All (children 4 (branch (branch (state 2) 3) 5)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1581 : All (children 4 (branch (branch (state 2) 3) 5)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1582 : All (children 4 (branch (branch (state 2) 3) 5)) 8 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1583 : All (children 4 (branch (branch (state 2) 3) 5)) 82 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1584 : All (children 4 (branch (branch (state 2) 3) 5)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1585 : All (children 4 (branch (branch (state 2) 3) 5)) 0 144 :=
  (join (join part1579 (join part1580 part1581)) (join part1582 (join part1583 part1584)))

private theorem part1586 : All (children 5 (branch (state 2) 3)) 5 6 :=
  single (children 5 (branch (state 2) 3)) 5 (expand 4 (branch (branch (state 2) 3) 5) (by decide +kernel) part1585)

set_option maxRecDepth 8192 in
private theorem part1587 : All (children 5 (branch (state 2) 3)) 6 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1588 : All (children 5 (branch (state 2) 3)) 36 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1589 : All (children 5 (branch (state 2) 3)) 40 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1590 : All (children 5 (branch (state 2) 3)) 46 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1591 : All (children 5 (branch (state 2) 3)) 69 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1592 : All (children 5 (branch (state 2) 3)) 73 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1593 : All (children 5 (branch (state 2) 3)) 81 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1594 : All (children 4 (branch (branch (state 2) 3) 105)) 0 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1595 : All (children 4 (branch (branch (state 2) 3) 105)) 33 144 :=
  from_batch (by decide +kernel)

private theorem part1596 : All (children 4 (branch (branch (state 2) 3) 105)) 0 144 :=
  (join part1594 part1595)

private theorem part1597 : All (children 5 (branch (state 2) 3)) 105 106 :=
  single (children 5 (branch (state 2) 3)) 105 (expand 4 (branch (branch (state 2) 3) 105) (by decide +kernel) part1596)

set_option maxRecDepth 8192 in
private theorem part1598 : All (children 5 (branch (state 2) 3)) 106 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1599 : All (children 5 (branch (state 2) 3)) 109 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1600 : All (children 5 (branch (state 2) 3)) 112 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1601 : All (children 5 (branch (state 2) 3)) 117 144 :=
  from_batch (by decide +kernel)

private theorem part1602 : All (children 5 (branch (state 2) 3)) 0 144 :=
  (join (join (join (join part1576 part1577) (join part1578 part1586)) (join (join part1587 part1588) (join part1589 part1590))) (join (join (join part1591 part1592) (join part1593 part1597)) (join (join part1598 part1599) (join part1600 part1601))))

private theorem part1603 : All (children 6 (state 2)) 3 4 :=
  single (children 6 (state 2)) 3 (expand 5 (branch (state 2) 3) (by decide +kernel) part1602)

set_option maxRecDepth 8192 in
private theorem part1604 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 0)) 0 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1605 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 0)) 35 144 :=
  from_batch (by decide +kernel)

private theorem part1606 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 0)) 0 144 :=
  (join part1604 part1605)

private theorem part1607 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 0 1 :=
  single (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 0 (expand 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 0) (by decide +kernel) part1606)

set_option maxRecDepth 8192 in
private theorem part1608 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 1 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1609 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 6 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1610 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 12)) 0 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1611 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 12)) 123 144 :=
  from_batch (by decide +kernel)

private theorem part1612 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 12)) 0 144 :=
  (join part1610 part1611)

private theorem part1613 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 12 13 :=
  single (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 12 (expand 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 12) (by decide +kernel) part1612)

set_option maxRecDepth 8192 in
private theorem part1614 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 13 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1615 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 32 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1616 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 40 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1617 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 41 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1618 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 111 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1619 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 113)) 0 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1620 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 113)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1621 : All (children 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 113)) 0 144 :=
  (join part1619 part1620)

private theorem part1622 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 113 114 :=
  single (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 113 (expand 2 (branch (branch (branch (branch (state 2) 4) 0) 0) 113) (by decide +kernel) part1621)

set_option maxRecDepth 8192 in
private theorem part1623 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 114 126 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1624 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 126 144 :=
  from_batch (by decide +kernel)

private theorem part1625 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 0 144 :=
  (join (join (join part1607 (join part1608 part1609)) (join part1613 (join part1614 part1615))) (join (join part1616 (join part1617 part1618)) (join part1622 (join part1623 part1624))))

private theorem part1626 : All (children 4 (branch (branch (state 2) 4) 0)) 0 1 :=
  single (children 4 (branch (branch (state 2) 4) 0)) 0 (expand 3 (branch (branch (branch (state 2) 4) 0) 0) (by decide +kernel) part1625)

set_option maxRecDepth 8192 in
private theorem part1627 : All (children 4 (branch (branch (state 2) 4) 0)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1628 : All (children 3 (branch (branch (branch (state 2) 4) 0) 2)) 0 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1629 : All (children 3 (branch (branch (branch (state 2) 4) 0) 2)) 11 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1630 : All (children 3 (branch (branch (branch (state 2) 4) 0) 2)) 41 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1631 : All (children 3 (branch (branch (branch (state 2) 4) 0) 2)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part1632 : All (children 3 (branch (branch (branch (state 2) 4) 0) 2)) 0 144 :=
  (join (join part1628 part1629) (join part1630 part1631))

private theorem part1633 : All (children 4 (branch (branch (state 2) 4) 0)) 2 3 :=
  single (children 4 (branch (branch (state 2) 4) 0)) 2 (expand 3 (branch (branch (branch (state 2) 4) 0) 2) (by decide +kernel) part1632)

set_option maxRecDepth 8192 in
private theorem part1634 : All (children 4 (branch (branch (state 2) 4) 0)) 3 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1635 : All (children 3 (branch (branch (branch (state 2) 4) 0) 6)) 0 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1636 : All (children 3 (branch (branch (branch (state 2) 4) 0) 6)) 9 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1637 : All (children 3 (branch (branch (branch (state 2) 4) 0) 6)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part1638 : All (children 3 (branch (branch (branch (state 2) 4) 0) 6)) 0 144 :=
  (join part1635 (join part1636 part1637))

private theorem part1639 : All (children 4 (branch (branch (state 2) 4) 0)) 6 7 :=
  single (children 4 (branch (branch (state 2) 4) 0)) 6 (expand 3 (branch (branch (branch (state 2) 4) 0) 6) (by decide +kernel) part1638)

set_option maxRecDepth 8192 in
private theorem part1640 : All (children 4 (branch (branch (state 2) 4) 0)) 7 27 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1641 : All (children 4 (branch (branch (state 2) 4) 0)) 27 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1642 : All (children 4 (branch (branch (state 2) 4) 0)) 33 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1643 : All (children 4 (branch (branch (state 2) 4) 0)) 37 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1644 : All (children 3 (branch (branch (branch (state 2) 4) 0) 41)) 0 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1645 : All (children 3 (branch (branch (branch (state 2) 4) 0) 41)) 41 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1646 : All (children 3 (branch (branch (branch (state 2) 4) 0) 41)) 79 144 :=
  from_batch (by decide +kernel)

private theorem part1647 : All (children 3 (branch (branch (branch (state 2) 4) 0) 41)) 0 144 :=
  (join part1644 (join part1645 part1646))

private theorem part1648 : All (children 4 (branch (branch (state 2) 4) 0)) 41 42 :=
  single (children 4 (branch (branch (state 2) 4) 0)) 41 (expand 3 (branch (branch (branch (state 2) 4) 0) 41) (by decide +kernel) part1647)

set_option maxRecDepth 8192 in
private theorem part1649 : All (children 4 (branch (branch (state 2) 4) 0)) 42 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1650 : All (children 4 (branch (branch (state 2) 4) 0)) 73 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1651 : All (children 4 (branch (branch (state 2) 4) 0)) 77 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1652 : All (children 4 (branch (branch (state 2) 4) 0)) 82 106 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1653 : All (children 4 (branch (branch (state 2) 4) 0)) 106 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1654 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1655 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 1 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1656 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 12 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1657 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 41 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1658 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 46 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1659 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 73 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1660 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 111 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1661 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 113 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1662 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1663 : All (children 3 (branch (branch (branch (state 2) 4) 0) 108)) 0 144 :=
  (join (join (join part1654 part1655) (join part1656 part1657)) (join (join part1658 part1659) (join part1660 (join part1661 part1662))))

private theorem part1664 : All (children 4 (branch (branch (state 2) 4) 0)) 108 109 :=
  single (children 4 (branch (branch (state 2) 4) 0)) 108 (expand 3 (branch (branch (branch (state 2) 4) 0) 108) (by decide +kernel) part1663)

set_option maxRecDepth 8192 in
private theorem part1665 : All (children 4 (branch (branch (state 2) 4) 0)) 109 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1666 : All (children 4 (branch (branch (state 2) 4) 0)) 116 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1667 : All (children 4 (branch (branch (state 2) 4) 0)) 120 144 :=
  from_batch (by decide +kernel)

private theorem part1668 : All (children 4 (branch (branch (state 2) 4) 0)) 0 144 :=
  (join (join (join (join part1626 part1627) (join part1633 part1634)) (join (join part1639 part1640) (join part1641 (join part1642 part1643)))) (join (join (join part1648 part1649) (join part1650 (join part1651 part1652))) (join (join part1653 part1664) (join part1665 (join part1666 part1667)))))

private theorem part1669 : All (children 5 (branch (state 2) 4)) 0 1 :=
  single (children 5 (branch (state 2) 4)) 0 (expand 4 (branch (branch (state 2) 4) 0) (by decide +kernel) part1668)

set_option maxRecDepth 8192 in
private theorem part1670 : All (children 5 (branch (state 2) 4)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1671 : All (children 3 (branch (branch (branch (state 2) 4) 2) 0)) 0 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1672 : All (children 3 (branch (branch (branch (state 2) 4) 2) 0)) 35 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1673 : All (children 3 (branch (branch (branch (state 2) 4) 2) 0)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1674 : All (children 3 (branch (branch (branch (state 2) 4) 2) 0)) 0 144 :=
  (join part1671 (join part1672 part1673))

private theorem part1675 : All (children 4 (branch (branch (state 2) 4) 2)) 0 1 :=
  single (children 4 (branch (branch (state 2) 4) 2)) 0 (expand 3 (branch (branch (branch (state 2) 4) 2) 0) (by decide +kernel) part1674)

set_option maxRecDepth 8192 in
private theorem part1676 : All (children 4 (branch (branch (state 2) 4) 2)) 1 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1677 : All (children 4 (branch (branch (state 2) 4) 2)) 30 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1678 : All (children 4 (branch (branch (state 2) 4) 2)) 35 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1679 : All (children 4 (branch (branch (state 2) 4) 2)) 43 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1680 : All (children 4 (branch (branch (state 2) 4) 2)) 71 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1681 : All (children 4 (branch (branch (state 2) 4) 2)) 80 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1682 : All (children 3 (branch (branch (branch (state 2) 4) 2) 108)) 0 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1683 : All (children 3 (branch (branch (branch (state 2) 4) 2) 108)) 71 144 :=
  from_batch (by decide +kernel)

private theorem part1684 : All (children 3 (branch (branch (branch (state 2) 4) 2) 108)) 0 144 :=
  (join part1682 part1683)

private theorem part1685 : All (children 4 (branch (branch (state 2) 4) 2)) 108 109 :=
  single (children 4 (branch (branch (state 2) 4) 2)) 108 (expand 3 (branch (branch (branch (state 2) 4) 2) 108) (by decide +kernel) part1684)

set_option maxRecDepth 8192 in
private theorem part1686 : All (children 4 (branch (branch (state 2) 4) 2)) 109 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1687 : All (children 4 (branch (branch (state 2) 4) 2)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part1688 : All (children 4 (branch (branch (state 2) 4) 2)) 0 144 :=
  (join (join (join part1675 part1676) (join part1677 (join part1678 part1679))) (join (join part1680 part1681) (join part1685 (join part1686 part1687))))

private theorem part1689 : All (children 5 (branch (state 2) 4)) 2 3 :=
  single (children 5 (branch (state 2) 4)) 2 (expand 4 (branch (branch (state 2) 4) 2) (by decide +kernel) part1688)

set_option maxRecDepth 8192 in
private theorem part1690 : All (children 5 (branch (state 2) 4)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1691 : All (children 4 (branch (branch (state 2) 4) 4)) 0 45 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1692 : All (children 4 (branch (branch (state 2) 4) 4)) 45 144 :=
  from_batch (by decide +kernel)

private theorem part1693 : All (children 4 (branch (branch (state 2) 4) 4)) 0 144 :=
  (join part1691 part1692)

private theorem part1694 : All (children 5 (branch (state 2) 4)) 4 5 :=
  single (children 5 (branch (state 2) 4)) 4 (expand 4 (branch (branch (state 2) 4) 4) (by decide +kernel) part1693)

set_option maxRecDepth 8192 in
private theorem part1695 : All (children 4 (branch (branch (state 2) 4) 5)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1696 : All (children 3 (branch (branch (branch (state 2) 4) 5) 7)) 0 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1697 : All (children 3 (branch (branch (branch (state 2) 4) 5) 7)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1698 : All (children 3 (branch (branch (branch (state 2) 4) 5) 7)) 0 144 :=
  (join part1696 part1697)

private theorem part1699 : All (children 4 (branch (branch (state 2) 4) 5)) 7 8 :=
  single (children 4 (branch (branch (state 2) 4) 5)) 7 (expand 3 (branch (branch (branch (state 2) 4) 5) 7) (by decide +kernel) part1698)

set_option maxRecDepth 8192 in
private theorem part1700 : All (children 4 (branch (branch (state 2) 4) 5)) 8 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1701 : All (children 4 (branch (branch (state 2) 4) 5)) 72 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1702 : All (children 4 (branch (branch (state 2) 4) 5)) 109 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1703 : All (children 4 (branch (branch (state 2) 4) 5)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part1704 : All (children 4 (branch (branch (state 2) 4) 5)) 0 144 :=
  (join (join part1695 (join part1699 part1700)) (join part1701 (join part1702 part1703)))

private theorem part1705 : All (children 5 (branch (state 2) 4)) 5 6 :=
  single (children 5 (branch (state 2) 4)) 5 (expand 4 (branch (branch (state 2) 4) 5) (by decide +kernel) part1704)

set_option maxRecDepth 8192 in
private theorem part1706 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 0)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1707 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 0)) 16 62 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1708 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 0)) 62 144 :=
  from_batch (by decide +kernel)

private theorem part1709 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 0)) 0 144 :=
  (join part1706 (join part1707 part1708))

private theorem part1710 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 0 1 :=
  single (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 0 (expand 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 0) (by decide +kernel) part1709)

set_option maxRecDepth 8192 in
private theorem part1711 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1712 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 2 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1713 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 3 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1714 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 30 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1715 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 110 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1716 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 112)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1717 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 112)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1718 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 112)) 0 144 :=
  (join part1716 part1717)

private theorem part1719 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 112 113 :=
  single (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 112 (expand 2 (branch (branch (branch (branch (state 2) 4) 6) 0) 112) (by decide +kernel) part1718)

set_option maxRecDepth 8192 in
private theorem part1720 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1721 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 0 144 :=
  (join (join (join part1710 part1711) (join part1712 part1713)) (join (join part1714 part1715) (join part1719 part1720)))

private theorem part1722 : All (children 4 (branch (branch (state 2) 4) 6)) 0 1 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 0 (expand 3 (branch (branch (branch (state 2) 4) 6) 0) (by decide +kernel) part1721)

set_option maxRecDepth 8192 in
private theorem part1723 : All (children 4 (branch (branch (state 2) 4) 6)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1724 : All (children 3 (branch (branch (branch (state 2) 4) 6) 2)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1725 : All (children 3 (branch (branch (branch (state 2) 4) 6) 2)) 2 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1726 : All (children 3 (branch (branch (branch (state 2) 4) 6) 2)) 110 144 :=
  from_batch (by decide +kernel)

private theorem part1727 : All (children 3 (branch (branch (branch (state 2) 4) 6) 2)) 0 144 :=
  (join part1724 (join part1725 part1726))

private theorem part1728 : All (children 4 (branch (branch (state 2) 4) 6)) 2 3 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 2 (expand 3 (branch (branch (branch (state 2) 4) 6) 2) (by decide +kernel) part1727)

set_option maxRecDepth 8192 in
private theorem part1729 : All (children 4 (branch (branch (state 2) 4) 6)) 3 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1730 : All (children 3 (branch (branch (branch (state 2) 4) 6) 7)) 0 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1731 : All (children 3 (branch (branch (branch (state 2) 4) 6) 7)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1732 : All (children 3 (branch (branch (branch (state 2) 4) 6) 7)) 0 144 :=
  (join part1730 part1731)

private theorem part1733 : All (children 4 (branch (branch (state 2) 4) 6)) 7 8 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 7 (expand 3 (branch (branch (branch (state 2) 4) 6) 7) (by decide +kernel) part1732)

set_option maxRecDepth 8192 in
private theorem part1734 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 0)) 0 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1735 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 0)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1736 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 0)) 0 144 :=
  (join part1734 part1735)

private theorem part1737 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 0 1 :=
  single (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 0 (expand 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 0) (by decide +kernel) part1736)

set_option maxRecDepth 8192 in
private theorem part1738 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 1 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1739 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 10 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1740 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 11 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1741 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 46 47 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1742 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 47 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1743 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 115)) 0 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1744 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 115)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part1745 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 115)) 0 144 :=
  (join part1743 part1744)

private theorem part1746 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 115 116 :=
  single (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 115 (expand 2 (branch (branch (branch (branch (state 2) 4) 6) 8) 115) (by decide +kernel) part1745)

set_option maxRecDepth 8192 in
private theorem part1747 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part1748 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 0 144 :=
  (join (join (join part1737 part1738) (join part1739 part1740)) (join (join part1741 part1742) (join part1746 part1747)))

private theorem part1749 : All (children 4 (branch (branch (state 2) 4) 6)) 8 9 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 8 (expand 3 (branch (branch (branch (state 2) 4) 6) 8) (by decide +kernel) part1748)

set_option maxRecDepth 8192 in
private theorem part1750 : All (children 4 (branch (branch (state 2) 4) 6)) 9 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1751 : All (children 4 (branch (branch (state 2) 4) 6)) 33 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1752 : All (children 4 (branch (branch (state 2) 4) 6)) 36 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1753 : All (children 4 (branch (branch (state 2) 4) 6)) 37 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1754 : All (children 4 (branch (branch (state 2) 4) 6)) 39 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1755 : All (children 3 (branch (branch (branch (state 2) 4) 6) 46)) 0 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1756 : All (children 3 (branch (branch (branch (state 2) 4) 6) 46)) 10 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1757 : All (children 3 (branch (branch (branch (state 2) 4) 6) 46)) 36 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1758 : All (children 3 (branch (branch (branch (state 2) 4) 6) 46)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1759 : All (children 3 (branch (branch (branch (state 2) 4) 6) 46)) 0 144 :=
  (join (join part1755 part1756) (join part1757 part1758))

private theorem part1760 : All (children 4 (branch (branch (state 2) 4) 6)) 46 47 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 46 (expand 3 (branch (branch (branch (state 2) 4) 6) 46) (by decide +kernel) part1759)

set_option maxRecDepth 8192 in
private theorem part1761 : All (children 4 (branch (branch (state 2) 4) 6)) 47 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1762 : All (children 4 (branch (branch (state 2) 4) 6)) 73 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1763 : All (children 4 (branch (branch (state 2) 4) 6)) 74 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1764 : All (children 4 (branch (branch (state 2) 4) 6)) 75 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1765 : All (children 4 (branch (branch (state 2) 4) 6)) 78 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1766 : All (children 4 (branch (branch (state 2) 4) 6)) 82 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1767 : All (children 3 (branch (branch (branch (state 2) 4) 6) 109)) 0 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1768 : All (children 3 (branch (branch (branch (state 2) 4) 6) 109)) 71 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1769 : All (children 3 (branch (branch (branch (state 2) 4) 6) 109)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part1770 : All (children 3 (branch (branch (branch (state 2) 4) 6) 109)) 0 144 :=
  (join part1767 (join part1768 part1769))

private theorem part1771 : All (children 4 (branch (branch (state 2) 4) 6)) 109 110 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 109 (expand 3 (branch (branch (branch (state 2) 4) 6) 109) (by decide +kernel) part1770)

set_option maxRecDepth 8192 in
private theorem part1772 : All (children 4 (branch (branch (state 2) 4) 6)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1773 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 0)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1774 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 0)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1775 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 0)) 0 144 :=
  (join part1773 part1774)

private theorem part1776 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 0 1 :=
  single (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 0 (expand 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 0) (by decide +kernel) part1775)

set_option maxRecDepth 8192 in
private theorem part1777 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 1 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1778 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 36 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1779 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 110 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1780 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 112)) 0 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1781 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 112)) 81 144 :=
  from_batch (by decide +kernel)

private theorem part1782 : All (children 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 112)) 0 144 :=
  (join part1780 part1781)

private theorem part1783 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 112 113 :=
  single (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 112 (expand 2 (branch (branch (branch (branch (state 2) 4) 6) 111) 112) (by decide +kernel) part1782)

set_option maxRecDepth 8192 in
private theorem part1784 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1785 : All (children 3 (branch (branch (branch (state 2) 4) 6) 111)) 0 144 :=
  (join (join part1776 (join part1777 part1778)) (join part1779 (join part1783 part1784)))

private theorem part1786 : All (children 4 (branch (branch (state 2) 4) 6)) 111 112 :=
  single (children 4 (branch (branch (state 2) 4) 6)) 111 (expand 3 (branch (branch (branch (state 2) 4) 6) 111) (by decide +kernel) part1785)

set_option maxRecDepth 8192 in
private theorem part1787 : All (children 4 (branch (branch (state 2) 4) 6)) 112 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1788 : All (children 4 (branch (branch (state 2) 4) 6)) 114 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1789 : All (children 4 (branch (branch (state 2) 4) 6)) 115 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1790 : All (children 4 (branch (branch (state 2) 4) 6)) 117 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1791 : All (children 4 (branch (branch (state 2) 4) 6)) 120 129 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1792 : All (children 4 (branch (branch (state 2) 4) 6)) 129 139 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1793 : All (children 4 (branch (branch (state 2) 4) 6)) 139 144 :=
  from_batch (by decide +kernel)

private theorem part1794 : All (children 4 (branch (branch (state 2) 4) 6)) 0 144 :=
  (join (join (join (join part1722 (join part1723 part1728)) (join (join part1729 part1733) (join part1749 part1750))) (join (join part1751 (join part1752 part1753)) (join (join part1754 part1760) (join part1761 part1762)))) (join (join (join part1763 (join part1764 part1765)) (join (join part1766 part1771) (join part1772 part1786))) (join (join part1787 (join part1788 part1789)) (join (join part1790 part1791) (join part1792 part1793)))))

private theorem part1795 : All (children 5 (branch (state 2) 4)) 6 7 :=
  single (children 5 (branch (state 2) 4)) 6 (expand 4 (branch (branch (state 2) 4) 6) (by decide +kernel) part1794)

set_option maxRecDepth 8192 in
private theorem part1796 : All (children 5 (branch (state 2) 4)) 7 19 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1797 : All (children 5 (branch (state 2) 4)) 19 24 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1798 : All (children 5 (branch (state 2) 4)) 24 29 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1799 : All (children 5 (branch (state 2) 4)) 29 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1800 : All (children 5 (branch (state 2) 4)) 30 31 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1801 : All (children 5 (branch (state 2) 4)) 31 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1802 : All (children 5 (branch (state 2) 4)) 32 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1803 : All (children 5 (branch (state 2) 4)) 33 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1804 : All (children 5 (branch (state 2) 4)) 34 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1805 : All (children 5 (branch (state 2) 4)) 35 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1806 : All (children 5 (branch (state 2) 4)) 36 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1807 : All (children 5 (branch (state 2) 4)) 37 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1808 : All (children 4 (branch (branch (state 2) 4) 38)) 0 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1809 : All (children 3 (branch (branch (branch (state 2) 4) 38) 39)) 0 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1810 : All (children 3 (branch (branch (branch (state 2) 4) 38) 39)) 86 144 :=
  from_batch (by decide +kernel)

private theorem part1811 : All (children 3 (branch (branch (branch (state 2) 4) 38) 39)) 0 144 :=
  (join part1809 part1810)

private theorem part1812 : All (children 4 (branch (branch (state 2) 4) 38)) 39 40 :=
  single (children 4 (branch (branch (state 2) 4) 38)) 39 (expand 3 (branch (branch (branch (state 2) 4) 38) 39) (by decide +kernel) part1811)

set_option maxRecDepth 8192 in
private theorem part1813 : All (children 4 (branch (branch (state 2) 4) 38)) 40 144 :=
  from_batch (by decide +kernel)

private theorem part1814 : All (children 4 (branch (branch (state 2) 4) 38)) 0 144 :=
  (join part1808 (join part1812 part1813))

private theorem part1815 : All (children 5 (branch (state 2) 4)) 38 39 :=
  single (children 5 (branch (state 2) 4)) 38 (expand 4 (branch (branch (state 2) 4) 38) (by decide +kernel) part1814)

set_option maxRecDepth 8192 in
private theorem part1816 : All (children 4 (branch (branch (state 2) 4) 39)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1817 : All (children 4 (branch (branch (state 2) 4) 39)) 40 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1818 : All (children 4 (branch (branch (state 2) 4) 39)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part1819 : All (children 4 (branch (branch (state 2) 4) 39)) 0 144 :=
  (join part1816 (join part1817 part1818))

private theorem part1820 : All (children 5 (branch (state 2) 4)) 39 40 :=
  single (children 5 (branch (state 2) 4)) 39 (expand 4 (branch (branch (state 2) 4) 39) (by decide +kernel) part1819)

set_option maxRecDepth 8192 in
private theorem part1821 : All (children 4 (branch (branch (state 2) 4) 40)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1822 : All (children 4 (branch (branch (state 2) 4) 40)) 40 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1823 : All (children 4 (branch (branch (state 2) 4) 40)) 107 144 :=
  from_batch (by decide +kernel)

private theorem part1824 : All (children 4 (branch (branch (state 2) 4) 40)) 0 144 :=
  (join part1821 (join part1822 part1823))

private theorem part1825 : All (children 5 (branch (state 2) 4)) 40 41 :=
  single (children 5 (branch (state 2) 4)) 40 (expand 4 (branch (branch (state 2) 4) 40) (by decide +kernel) part1824)

set_option maxRecDepth 8192 in
private theorem part1826 : All (children 5 (branch (state 2) 4)) 41 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1827 : All (children 5 (branch (state 2) 4)) 44 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1828 : All (children 4 (branch (branch (state 2) 4) 46)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1829 : All (children 3 (branch (branch (branch (state 2) 4) 46) 8)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1830 : All (children 3 (branch (branch (branch (state 2) 4) 46) 8)) 46 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1831 : All (children 3 (branch (branch (branch (state 2) 4) 46) 8)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part1832 : All (children 3 (branch (branch (branch (state 2) 4) 46) 8)) 0 144 :=
  (join part1829 (join part1830 part1831))

private theorem part1833 : All (children 4 (branch (branch (state 2) 4) 46)) 8 9 :=
  single (children 4 (branch (branch (state 2) 4) 46)) 8 (expand 3 (branch (branch (branch (state 2) 4) 46) 8) (by decide +kernel) part1832)

set_option maxRecDepth 8192 in
private theorem part1834 : All (children 4 (branch (branch (state 2) 4) 46)) 9 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1835 : All (children 4 (branch (branch (state 2) 4) 46)) 37 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1836 : All (children 3 (branch (branch (branch (state 2) 4) 46) 46)) 0 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1837 : All (children 3 (branch (branch (branch (state 2) 4) 46) 46)) 85 144 :=
  from_batch (by decide +kernel)

private theorem part1838 : All (children 3 (branch (branch (branch (state 2) 4) 46) 46)) 0 144 :=
  (join part1836 part1837)

private theorem part1839 : All (children 4 (branch (branch (state 2) 4) 46)) 46 47 :=
  single (children 4 (branch (branch (state 2) 4) 46)) 46 (expand 3 (branch (branch (branch (state 2) 4) 46) 46) (by decide +kernel) part1838)

set_option maxRecDepth 8192 in
private theorem part1840 : All (children 4 (branch (branch (state 2) 4) 46)) 47 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1841 : All (children 4 (branch (branch (state 2) 4) 46)) 75 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1842 : All (children 4 (branch (branch (state 2) 4) 46)) 83 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1843 : All (children 4 (branch (branch (state 2) 4) 46)) 87 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1844 : All (children 4 (branch (branch (state 2) 4) 46)) 107 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1845 : All (children 3 (branch (branch (branch (state 2) 4) 46) 109)) 0 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1846 : All (children 3 (branch (branch (branch (state 2) 4) 46) 109)) 110 144 :=
  from_batch (by decide +kernel)

private theorem part1847 : All (children 3 (branch (branch (branch (state 2) 4) 46) 109)) 0 144 :=
  (join part1845 part1846)

private theorem part1848 : All (children 4 (branch (branch (state 2) 4) 46)) 109 110 :=
  single (children 4 (branch (branch (state 2) 4) 46)) 109 (expand 3 (branch (branch (branch (state 2) 4) 46) 109) (by decide +kernel) part1847)

set_option maxRecDepth 8192 in
private theorem part1849 : All (children 4 (branch (branch (state 2) 4) 46)) 110 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1850 : All (children 4 (branch (branch (state 2) 4) 46)) 120 144 :=
  from_batch (by decide +kernel)

private theorem part1851 : All (children 4 (branch (branch (state 2) 4) 46)) 0 144 :=
  (join (join (join part1828 (join part1833 part1834)) (join part1835 (join part1839 part1840))) (join (join part1841 (join part1842 part1843)) (join (join part1844 part1848) (join part1849 part1850))))

private theorem part1852 : All (children 5 (branch (state 2) 4)) 46 47 :=
  single (children 5 (branch (state 2) 4)) 46 (expand 4 (branch (branch (state 2) 4) 46) (by decide +kernel) part1851)

set_option maxRecDepth 8192 in
private theorem part1853 : All (children 5 (branch (state 2) 4)) 47 67 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1854 : All (children 5 (branch (state 2) 4)) 67 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1855 : All (children 5 (branch (state 2) 4)) 68 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1856 : All (children 5 (branch (state 2) 4)) 69 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1857 : All (children 5 (branch (state 2) 4)) 70 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1858 : All (children 5 (branch (state 2) 4)) 71 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1859 : All (children 5 (branch (state 2) 4)) 72 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1860 : All (children 4 (branch (branch (state 2) 4) 73)) 0 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1861 : All (children 4 (branch (branch (state 2) 4) 73)) 73 144 :=
  from_batch (by decide +kernel)

private theorem part1862 : All (children 4 (branch (branch (state 2) 4) 73)) 0 144 :=
  (join part1860 part1861)

private theorem part1863 : All (children 5 (branch (state 2) 4)) 73 74 :=
  single (children 5 (branch (state 2) 4)) 73 (expand 4 (branch (branch (state 2) 4) 73) (by decide +kernel) part1862)

set_option maxRecDepth 8192 in
private theorem part1864 : All (children 5 (branch (state 2) 4)) 74 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1865 : All (children 5 (branch (state 2) 4)) 75 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1866 : All (children 5 (branch (state 2) 4)) 77 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1867 : All (children 5 (branch (state 2) 4)) 78 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1868 : All (children 4 (branch (branch (state 2) 4) 79)) 0 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1869 : All (children 4 (branch (branch (state 2) 4) 79)) 79 144 :=
  from_batch (by decide +kernel)

private theorem part1870 : All (children 4 (branch (branch (state 2) 4) 79)) 0 144 :=
  (join part1868 part1869)

private theorem part1871 : All (children 5 (branch (state 2) 4)) 79 80 :=
  single (children 5 (branch (state 2) 4)) 79 (expand 4 (branch (branch (state 2) 4) 79) (by decide +kernel) part1870)

set_option maxRecDepth 8192 in
private theorem part1872 : All (children 5 (branch (state 2) 4)) 80 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1873 : All (children 5 (branch (state 2) 4)) 81 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1874 : All (children 5 (branch (state 2) 4)) 82 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1875 : All (children 5 (branch (state 2) 4)) 83 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1876 : All (children 5 (branch (state 2) 4)) 85 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1877 : All (children 4 (branch (branch (state 2) 4) 105)) 0 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1878 : All (children 4 (branch (branch (state 2) 4) 105)) 32 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1879 : All (children 4 (branch (branch (state 2) 4) 105)) 65 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1880 : All (children 4 (branch (branch (state 2) 4) 105)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part1881 : All (children 4 (branch (branch (state 2) 4) 105)) 0 144 :=
  (join (join part1877 part1878) (join part1879 part1880))

private theorem part1882 : All (children 5 (branch (state 2) 4)) 105 106 :=
  single (children 5 (branch (state 2) 4)) 105 (expand 4 (branch (branch (state 2) 4) 105) (by decide +kernel) part1881)

set_option maxRecDepth 8192 in
private theorem part1883 : All (children 5 (branch (state 2) 4)) 106 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1884 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1885 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 1 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1886 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 34 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1887 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 46 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1888 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 80 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1889 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 113 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1890 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part1891 : All (children 3 (branch (branch (branch (state 2) 4) 107) 0)) 0 144 :=
  (join (join part1884 (join part1885 part1886)) (join (join part1887 part1888) (join part1889 part1890)))

private theorem part1892 : All (children 4 (branch (branch (state 2) 4) 107)) 0 1 :=
  single (children 4 (branch (branch (state 2) 4) 107)) 0 (expand 3 (branch (branch (branch (state 2) 4) 107) 0) (by decide +kernel) part1891)

set_option maxRecDepth 8192 in
private theorem part1893 : All (children 4 (branch (branch (state 2) 4) 107)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1894 : All (children 4 (branch (branch (state 2) 4) 107)) 2 3 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1895 : All (children 4 (branch (branch (state 2) 4) 107)) 3 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1896 : All (children 4 (branch (branch (state 2) 4) 107)) 34 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1897 : All (children 4 (branch (branch (state 2) 4) 107)) 40 67 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1898 : All (children 4 (branch (branch (state 2) 4) 107)) 67 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1899 : All (children 4 (branch (branch (state 2) 4) 107)) 68 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1900 : All (children 4 (branch (branch (state 2) 4) 107)) 78 106 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1901 : All (children 4 (branch (branch (state 2) 4) 107)) 106 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1902 : All (children 4 (branch (branch (state 2) 4) 107)) 107 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1903 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1904 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 2 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1905 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 46 47 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1906 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 47 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1907 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 73 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1908 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 107 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1909 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1910 : All (children 3 (branch (branch (branch (state 2) 4) 107) 108)) 0 144 :=
  (join (join part1903 (join part1904 part1905)) (join (join part1906 part1907) (join part1908 part1909)))

private theorem part1911 : All (children 4 (branch (branch (state 2) 4) 107)) 108 109 :=
  single (children 4 (branch (branch (state 2) 4) 107)) 108 (expand 3 (branch (branch (branch (state 2) 4) 107) 108) (by decide +kernel) part1910)

set_option maxRecDepth 8192 in
private theorem part1912 : All (children 4 (branch (branch (state 2) 4) 107)) 109 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1913 : All (children 4 (branch (branch (state 2) 4) 107)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part1914 : All (children 4 (branch (branch (state 2) 4) 107)) 0 144 :=
  (join (join (join part1892 (join part1893 part1894)) (join (join part1895 part1896) (join part1897 part1898))) (join (join part1899 (join part1900 part1901)) (join (join part1902 part1911) (join part1912 part1913))))

private theorem part1915 : All (children 5 (branch (state 2) 4)) 107 108 :=
  single (children 5 (branch (state 2) 4)) 107 (expand 4 (branch (branch (state 2) 4) 107) (by decide +kernel) part1914)

set_option maxRecDepth 8192 in
private theorem part1916 : All (children 5 (branch (state 2) 4)) 108 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1917 : All (children 4 (branch (branch (state 2) 4) 109)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1918 : All (children 4 (branch (branch (state 2) 4) 109)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part1919 : All (children 4 (branch (branch (state 2) 4) 109)) 0 144 :=
  (join part1917 part1918)

private theorem part1920 : All (children 5 (branch (state 2) 4)) 109 110 :=
  single (children 5 (branch (state 2) 4)) 109 (expand 4 (branch (branch (state 2) 4) 109) (by decide +kernel) part1919)

set_option maxRecDepth 8192 in
private theorem part1921 : All (children 4 (branch (branch (state 2) 4) 110)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1922 : All (children 4 (branch (branch (state 2) 4) 110)) 2 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1923 : All (children 4 (branch (branch (state 2) 4) 110)) 73 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1924 : All (children 4 (branch (branch (state 2) 4) 110)) 111 136 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1925 : All (children 4 (branch (branch (state 2) 4) 110)) 136 144 :=
  from_batch (by decide +kernel)

private theorem part1926 : All (children 4 (branch (branch (state 2) 4) 110)) 0 144 :=
  (join (join part1921 part1922) (join part1923 (join part1924 part1925)))

private theorem part1927 : All (children 5 (branch (state 2) 4)) 110 111 :=
  single (children 5 (branch (state 2) 4)) 110 (expand 4 (branch (branch (state 2) 4) 110) (by decide +kernel) part1926)

set_option maxRecDepth 8192 in
private theorem part1928 : All (children 4 (branch (branch (state 2) 4) 111)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1929 : All (children 4 (branch (branch (state 2) 4) 111)) 112 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1930 : All (children 4 (branch (branch (state 2) 4) 111)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part1931 : All (children 4 (branch (branch (state 2) 4) 111)) 0 144 :=
  (join part1928 (join part1929 part1930))

private theorem part1932 : All (children 5 (branch (state 2) 4)) 111 112 :=
  single (children 5 (branch (state 2) 4)) 111 (expand 4 (branch (branch (state 2) 4) 111) (by decide +kernel) part1931)

set_option maxRecDepth 8192 in
private theorem part1933 : All (children 4 (branch (branch (state 2) 4) 112)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1934 : All (children 4 (branch (branch (state 2) 4) 112)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part1935 : All (children 4 (branch (branch (state 2) 4) 112)) 0 144 :=
  (join part1933 part1934)

private theorem part1936 : All (children 5 (branch (state 2) 4)) 112 113 :=
  single (children 5 (branch (state 2) 4)) 112 (expand 4 (branch (branch (state 2) 4) 112) (by decide +kernel) part1935)

set_option maxRecDepth 8192 in
private theorem part1937 : All (children 4 (branch (branch (state 2) 4) 113)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1938 : All (children 4 (branch (branch (state 2) 4) 113)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1939 : All (children 4 (branch (branch (state 2) 4) 113)) 0 144 :=
  (join part1937 part1938)

private theorem part1940 : All (children 5 (branch (state 2) 4)) 113 114 :=
  single (children 5 (branch (state 2) 4)) 113 (expand 4 (branch (branch (state 2) 4) 113) (by decide +kernel) part1939)

set_option maxRecDepth 8192 in
private theorem part1941 : All (children 5 (branch (state 2) 4)) 114 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1942 : All (children 4 (branch (branch (state 2) 4) 115)) 0 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1943 : All (children 4 (branch (branch (state 2) 4) 115)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part1944 : All (children 4 (branch (branch (state 2) 4) 115)) 0 144 :=
  (join part1942 part1943)

private theorem part1945 : All (children 5 (branch (state 2) 4)) 115 116 :=
  single (children 5 (branch (state 2) 4)) 115 (expand 4 (branch (branch (state 2) 4) 115) (by decide +kernel) part1944)

set_option maxRecDepth 8192 in
private theorem part1946 : All (children 5 (branch (state 2) 4)) 116 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1947 : All (children 5 (branch (state 2) 4)) 117 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1948 : All (children 5 (branch (state 2) 4)) 118 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1949 : All (children 5 (branch (state 2) 4)) 119 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1950 : All (children 5 (branch (state 2) 4)) 120 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1951 : All (children 5 (branch (state 2) 4)) 122 131 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1952 : All (children 5 (branch (state 2) 4)) 131 135 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1953 : All (children 5 (branch (state 2) 4)) 135 139 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1954 : All (children 5 (branch (state 2) 4)) 139 142 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1955 : All (children 5 (branch (state 2) 4)) 142 144 :=
  from_batch (by decide +kernel)

private theorem part1956 : All (children 5 (branch (state 2) 4)) 0 144 :=
  (join (join (join (join (join (join part1669 part1670) (join part1689 part1690)) (join (join part1694 part1705) (join part1795 part1796))) (join (join (join part1797 part1798) (join part1799 part1800)) (join (join part1801 part1802) (join part1803 part1804)))) (join (join (join (join part1805 part1806) (join part1807 part1815)) (join (join part1820 part1825) (join part1826 part1827))) (join (join (join part1852 part1853) (join part1854 part1855)) (join (join part1856 part1857) (join part1858 part1859))))) (join (join (join (join (join part1863 part1864) (join part1865 part1866)) (join (join part1867 part1871) (join part1872 part1873))) (join (join (join part1874 part1875) (join part1876 part1882)) (join (join part1883 part1915) (join part1916 part1920)))) (join (join (join (join part1927 part1932) (join part1936 part1940)) (join (join part1941 part1945) (join part1946 part1947))) (join (join (join part1948 part1949) (join part1950 part1951)) (join (join part1952 part1953) (join part1954 part1955))))))

private theorem part1957 : All (children 6 (state 2)) 4 5 :=
  single (children 6 (state 2)) 4 (expand 5 (branch (state 2) 4) (by decide +kernel) part1956)

set_option maxRecDepth 8192 in
private theorem part1958 : All (children 5 (branch (state 2) 5)) 0 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1959 : All (children 5 (branch (state 2) 5)) 33 144 :=
  from_batch (by decide +kernel)

private theorem part1960 : All (children 5 (branch (state 2) 5)) 0 144 :=
  (join part1958 part1959)

private theorem part1961 : All (children 6 (state 2)) 5 6 :=
  single (children 6 (state 2)) 5 (expand 5 (branch (state 2) 5) (by decide +kernel) part1960)

set_option maxRecDepth 8192 in
private theorem part1962 : All (children 6 (state 2)) 6 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1963 : All (children 6 (state 2)) 8 10 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1964 : All (children 6 (state 2)) 10 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1965 : All (children 6 (state 2)) 11 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1966 : All (children 6 (state 2)) 12 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1967 : All (children 6 (state 2)) 13 14 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1968 : All (children 6 (state 2)) 14 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1969 : All (children 6 (state 2)) 15 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1970 : All (children 6 (state 2)) 16 18 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1971 : All (children 6 (state 2)) 18 20 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1972 : All (children 6 (state 2)) 20 24 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1973 : All (children 6 (state 2)) 24 27 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1974 : All (children 6 (state 2)) 27 28 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1975 : All (children 6 (state 2)) 28 29 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1976 : All (children 6 (state 2)) 29 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1977 : All (children 6 (state 2)) 30 31 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1978 : All (children 6 (state 2)) 31 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1979 : All (children 6 (state 2)) 32 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1980 : All (children 5 (branch (state 2) 33)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1981 : All (children 5 (branch (state 2) 33)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part1982 : All (children 5 (branch (state 2) 33)) 0 144 :=
  (join part1980 part1981)

private theorem part1983 : All (children 6 (state 2)) 33 34 :=
  single (children 6 (state 2)) 33 (expand 5 (branch (state 2) 33) (by decide +kernel) part1982)

set_option maxRecDepth 8192 in
private theorem part1984 : All (children 5 (branch (state 2) 34)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1985 : All (children 5 (branch (state 2) 34)) 5 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1986 : All (children 5 (branch (state 2) 34)) 35 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1987 : All (children 5 (branch (state 2) 34)) 77 144 :=
  from_batch (by decide +kernel)

private theorem part1988 : All (children 5 (branch (state 2) 34)) 0 144 :=
  (join (join part1984 part1985) (join part1986 part1987))

private theorem part1989 : All (children 6 (state 2)) 34 35 :=
  single (children 6 (state 2)) 34 (expand 5 (branch (state 2) 34) (by decide +kernel) part1988)

set_option maxRecDepth 8192 in
private theorem part1990 : All (children 5 (branch (state 2) 35)) 0 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1991 : All (children 5 (branch (state 2) 35)) 35 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1992 : All (children 5 (branch (state 2) 35)) 104 144 :=
  from_batch (by decide +kernel)

private theorem part1993 : All (children 5 (branch (state 2) 35)) 0 144 :=
  (join part1990 (join part1991 part1992))

private theorem part1994 : All (children 6 (state 2)) 35 36 :=
  single (children 6 (state 2)) 35 (expand 5 (branch (state 2) 35) (by decide +kernel) part1993)

set_option maxRecDepth 8192 in
private theorem part1995 : All (children 5 (branch (state 2) 36)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1996 : All (children 5 (branch (state 2) 36)) 5 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1997 : All (children 5 (branch (state 2) 36)) 37 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1998 : All (children 5 (branch (state 2) 36)) 38 138 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part1999 : All (children 5 (branch (state 2) 36)) 138 144 :=
  from_batch (by decide +kernel)

private theorem part2000 : All (children 5 (branch (state 2) 36)) 0 144 :=
  (join (join part1995 part1996) (join part1997 (join part1998 part1999)))

private theorem part2001 : All (children 6 (state 2)) 36 37 :=
  single (children 6 (state 2)) 36 (expand 5 (branch (state 2) 36) (by decide +kernel) part2000)

set_option maxRecDepth 8192 in
private theorem part2002 : All (children 5 (branch (state 2) 37)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2003 : All (children 5 (branch (state 2) 37)) 5 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2004 : All (children 5 (branch (state 2) 37)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part2005 : All (children 5 (branch (state 2) 37)) 0 144 :=
  (join part2002 (join part2003 part2004))

private theorem part2006 : All (children 6 (state 2)) 37 38 :=
  single (children 6 (state 2)) 37 (expand 5 (branch (state 2) 37) (by decide +kernel) part2005)

set_option maxRecDepth 8192 in
private theorem part2007 : All (children 4 (branch (branch (state 2) 38) 0)) 0 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2008 : All (children 4 (branch (branch (state 2) 38) 0)) 38 144 :=
  from_batch (by decide +kernel)

private theorem part2009 : All (children 4 (branch (branch (state 2) 38) 0)) 0 144 :=
  (join part2007 part2008)

private theorem part2010 : All (children 5 (branch (state 2) 38)) 0 1 :=
  single (children 5 (branch (state 2) 38)) 0 (expand 4 (branch (branch (state 2) 38) 0) (by decide +kernel) part2009)

set_option maxRecDepth 8192 in
private theorem part2011 : All (children 5 (branch (state 2) 38)) 1 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2012 : All (children 5 (branch (state 2) 38)) 5 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2013 : All (children 5 (branch (state 2) 38)) 38 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2014 : All (children 4 (branch (branch (state 2) 38) 39)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2015 : All (children 4 (branch (branch (state 2) 38) 39)) 6 7 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2016 : All (children 4 (branch (branch (state 2) 38) 39)) 7 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2017 : All (children 4 (branch (branch (state 2) 38) 39)) 40 144 :=
  from_batch (by decide +kernel)

private theorem part2018 : All (children 4 (branch (branch (state 2) 38) 39)) 0 144 :=
  (join (join part2014 part2015) (join part2016 part2017))

private theorem part2019 : All (children 5 (branch (state 2) 38)) 39 40 :=
  single (children 5 (branch (state 2) 38)) 39 (expand 4 (branch (branch (state 2) 38) 39) (by decide +kernel) part2018)

set_option maxRecDepth 8192 in
private theorem part2020 : All (children 5 (branch (state 2) 38)) 40 144 :=
  from_batch (by decide +kernel)

private theorem part2021 : All (children 5 (branch (state 2) 38)) 0 144 :=
  (join (join part2010 (join part2011 part2012)) (join part2013 (join part2019 part2020)))

private theorem part2022 : All (children 6 (state 2)) 38 39 :=
  single (children 6 (state 2)) 38 (expand 5 (branch (state 2) 38) (by decide +kernel) part2021)

set_option maxRecDepth 8192 in
private theorem part2023 : All (children 5 (branch (state 2) 39)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2024 : All (children 5 (branch (state 2) 39)) 5 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2025 : All (children 5 (branch (state 2) 39)) 40 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2026 : All (children 5 (branch (state 2) 39)) 41 144 :=
  from_batch (by decide +kernel)

private theorem part2027 : All (children 5 (branch (state 2) 39)) 0 144 :=
  (join (join part2023 part2024) (join part2025 part2026))

private theorem part2028 : All (children 6 (state 2)) 39 40 :=
  single (children 6 (state 2)) 39 (expand 5 (branch (state 2) 39) (by decide +kernel) part2027)

set_option maxRecDepth 8192 in
private theorem part2029 : All (children 5 (branch (state 2) 40)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2030 : All (children 5 (branch (state 2) 40)) 5 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2031 : All (children 5 (branch (state 2) 40)) 6 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2032 : All (children 4 (branch (branch (state 2) 40) 41)) 0 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2033 : All (children 4 (branch (branch (state 2) 40) 41)) 12 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2034 : All (children 4 (branch (branch (state 2) 40) 41)) 40 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2035 : All (children 4 (branch (branch (state 2) 40) 41)) 41 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2036 : All (children 4 (branch (branch (state 2) 40) 41)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part2037 : All (children 4 (branch (branch (state 2) 40) 41)) 0 144 :=
  (join (join part2032 part2033) (join part2034 (join part2035 part2036)))

private theorem part2038 : All (children 5 (branch (state 2) 40)) 41 42 :=
  single (children 5 (branch (state 2) 40)) 41 (expand 4 (branch (branch (state 2) 40) 41) (by decide +kernel) part2037)

set_option maxRecDepth 8192 in
private theorem part2039 : All (children 5 (branch (state 2) 40)) 42 144 :=
  from_batch (by decide +kernel)

private theorem part2040 : All (children 5 (branch (state 2) 40)) 0 144 :=
  (join (join part2029 part2030) (join part2031 (join part2038 part2039)))

private theorem part2041 : All (children 6 (state 2)) 40 41 :=
  single (children 6 (state 2)) 40 (expand 5 (branch (state 2) 40) (by decide +kernel) part2040)

set_option maxRecDepth 8192 in
private theorem part2042 : All (children 5 (branch (state 2) 41)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2043 : All (children 5 (branch (state 2) 41)) 1 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2044 : All (children 4 (branch (branch (state 2) 41) 2)) 0 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2045 : All (children 4 (branch (branch (state 2) 41) 2)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part2046 : All (children 4 (branch (branch (state 2) 41) 2)) 0 144 :=
  (join part2044 part2045)

private theorem part2047 : All (children 5 (branch (state 2) 41)) 2 3 :=
  single (children 5 (branch (state 2) 41)) 2 (expand 4 (branch (branch (state 2) 41) 2) (by decide +kernel) part2046)

set_option maxRecDepth 8192 in
private theorem part2048 : All (children 5 (branch (state 2) 41)) 3 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2049 : All (children 5 (branch (state 2) 41)) 42 43 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2050 : All (children 5 (branch (state 2) 41)) 43 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2051 : All (children 5 (branch (state 2) 41)) 104 142 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2052 : All (children 5 (branch (state 2) 41)) 142 144 :=
  from_batch (by decide +kernel)

private theorem part2053 : All (children 5 (branch (state 2) 41)) 0 144 :=
  (join (join (join part2042 part2043) (join part2047 part2048)) (join (join part2049 part2050) (join part2051 part2052)))

private theorem part2054 : All (children 6 (state 2)) 41 42 :=
  single (children 6 (state 2)) 41 (expand 5 (branch (state 2) 41) (by decide +kernel) part2053)

set_option maxRecDepth 8192 in
private theorem part2055 : All (children 5 (branch (state 2) 42)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2056 : All (children 5 (branch (state 2) 42)) 6 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2057 : All (children 4 (branch (branch (state 2) 42) 42)) 0 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2058 : All (children 4 (branch (branch (state 2) 42) 42)) 42 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2059 : All (children 4 (branch (branch (state 2) 42) 42)) 83 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2060 : All (children 4 (branch (branch (state 2) 42) 42)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part2061 : All (children 4 (branch (branch (state 2) 42) 42)) 0 144 :=
  (join (join part2057 part2058) (join part2059 part2060))

private theorem part2062 : All (children 5 (branch (state 2) 42)) 42 43 :=
  single (children 5 (branch (state 2) 42)) 42 (expand 4 (branch (branch (state 2) 42) 42) (by decide +kernel) part2061)

set_option maxRecDepth 8192 in
private theorem part2063 : All (children 5 (branch (state 2) 42)) 43 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2064 : All (children 5 (branch (state 2) 42)) 79 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2065 : All (children 5 (branch (state 2) 42)) 85 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2066 : All (children 5 (branch (state 2) 42)) 105 144 :=
  from_batch (by decide +kernel)

private theorem part2067 : All (children 5 (branch (state 2) 42)) 0 144 :=
  (join (join part2055 (join part2056 part2062)) (join (join part2063 part2064) (join part2065 part2066)))

private theorem part2068 : All (children 6 (state 2)) 42 43 :=
  single (children 6 (state 2)) 42 (expand 5 (branch (state 2) 42) (by decide +kernel) part2067)

set_option maxRecDepth 8192 in
private theorem part2069 : All (children 6 (state 2)) 43 44 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2070 : All (children 5 (branch (state 2) 44)) 0 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2071 : All (children 5 (branch (state 2) 44)) 75 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2072 : All (children 5 (branch (state 2) 44)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part2073 : All (children 5 (branch (state 2) 44)) 0 144 :=
  (join part2070 (join part2071 part2072))

private theorem part2074 : All (children 6 (state 2)) 44 45 :=
  single (children 6 (state 2)) 44 (expand 5 (branch (state 2) 44) (by decide +kernel) part2073)

set_option maxRecDepth 8192 in
private theorem part2075 : All (children 6 (state 2)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2076 : All (children 4 (branch (branch (state 2) 46) 0)) 0 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2077 : All (children 4 (branch (branch (state 2) 46) 0)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part2078 : All (children 4 (branch (branch (state 2) 46) 0)) 0 144 :=
  (join part2076 part2077)

private theorem part2079 : All (children 5 (branch (state 2) 46)) 0 1 :=
  single (children 5 (branch (state 2) 46)) 0 (expand 4 (branch (branch (state 2) 46) 0) (by decide +kernel) part2078)

set_option maxRecDepth 8192 in
private theorem part2080 : All (children 5 (branch (state 2) 46)) 1 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2081 : All (children 4 (branch (branch (state 2) 46) 6)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2082 : All (children 3 (branch (branch (branch (state 2) 46) 6) 8)) 0 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2083 : All (children 3 (branch (branch (branch (state 2) 46) 6) 8)) 115 144 :=
  from_batch (by decide +kernel)

private theorem part2084 : All (children 3 (branch (branch (branch (state 2) 46) 6) 8)) 0 144 :=
  (join part2082 part2083)

private theorem part2085 : All (children 4 (branch (branch (state 2) 46) 6)) 8 9 :=
  single (children 4 (branch (branch (state 2) 46) 6)) 8 (expand 3 (branch (branch (branch (state 2) 46) 6) 8) (by decide +kernel) part2084)

set_option maxRecDepth 8192 in
private theorem part2086 : All (children 4 (branch (branch (state 2) 46) 6)) 9 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2087 : All (children 4 (branch (branch (state 2) 46) 6)) 46 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2088 : All (children 4 (branch (branch (state 2) 46) 6)) 73 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2089 : All (children 4 (branch (branch (state 2) 46) 6)) 81 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2090 : All (children 4 (branch (branch (state 2) 46) 6)) 89 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2091 : All (children 4 (branch (branch (state 2) 46) 6)) 111 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2092 : All (children 4 (branch (branch (state 2) 46) 6)) 114 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2093 : All (children 4 (branch (branch (state 2) 46) 6)) 118 124 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2094 : All (children 4 (branch (branch (state 2) 46) 6)) 124 144 :=
  from_batch (by decide +kernel)

private theorem part2095 : All (children 4 (branch (branch (state 2) 46) 6)) 0 144 :=
  (join (join (join part2081 part2085) (join part2086 (join part2087 part2088))) (join (join part2089 (join part2090 part2091)) (join part2092 (join part2093 part2094))))

private theorem part2096 : All (children 5 (branch (state 2) 46)) 6 7 :=
  single (children 5 (branch (state 2) 46)) 6 (expand 4 (branch (branch (state 2) 46) 6) (by decide +kernel) part2095)

set_option maxRecDepth 8192 in
private theorem part2097 : All (children 5 (branch (state 2) 46)) 7 21 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2098 : All (children 5 (branch (state 2) 46)) 21 33 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2099 : All (children 5 (branch (state 2) 46)) 33 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2100 : All (children 5 (branch (state 2) 46)) 38 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2101 : All (children 4 (branch (branch (state 2) 46) 46)) 0 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2102 : All (children 4 (branch (branch (state 2) 46) 46)) 73 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2103 : All (children 4 (branch (branch (state 2) 46) 46)) 87 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2104 : All (children 4 (branch (branch (state 2) 46) 46)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part2105 : All (children 4 (branch (branch (state 2) 46) 46)) 0 144 :=
  (join (join part2101 part2102) (join part2103 part2104))

private theorem part2106 : All (children 5 (branch (state 2) 46)) 46 47 :=
  single (children 5 (branch (state 2) 46)) 46 (expand 4 (branch (branch (state 2) 46) 46) (by decide +kernel) part2105)

set_option maxRecDepth 8192 in
private theorem part2107 : All (children 5 (branch (state 2) 46)) 47 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2108 : All (children 5 (branch (state 2) 46)) 69 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2109 : All (children 5 (branch (state 2) 46)) 72 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2110 : All (children 5 (branch (state 2) 46)) 74 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2111 : All (children 5 (branch (state 2) 46)) 78 81 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2112 : All (children 5 (branch (state 2) 46)) 81 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2113 : All (children 5 (branch (state 2) 46)) 84 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2114 : All (children 4 (branch (branch (state 2) 46) 89)) 0 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2115 : All (children 4 (branch (branch (state 2) 46) 89)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part2116 : All (children 4 (branch (branch (state 2) 46) 89)) 0 144 :=
  (join part2114 part2115)

private theorem part2117 : All (children 5 (branch (state 2) 46)) 89 90 :=
  single (children 5 (branch (state 2) 46)) 89 (expand 4 (branch (branch (state 2) 46) 89) (by decide +kernel) part2116)

set_option maxRecDepth 8192 in
private theorem part2118 : All (children 5 (branch (state 2) 46)) 90 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2119 : All (children 5 (branch (state 2) 46)) 105 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2120 : All (children 5 (branch (state 2) 46)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2121 : All (children 5 (branch (state 2) 46)) 111 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2122 : All (children 5 (branch (state 2) 46)) 113 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2123 : All (children 5 (branch (state 2) 46)) 115 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2124 : All (children 5 (branch (state 2) 46)) 120 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2125 : All (children 5 (branch (state 2) 46)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part2126 : All (children 5 (branch (state 2) 46)) 0 144 :=
  (join (join (join (join part2079 (join part2080 part2096)) (join part2097 (join part2098 part2099))) (join (join part2100 (join part2106 part2107)) (join part2108 (join part2109 part2110)))) (join (join (join part2111 (join part2112 part2113)) (join part2117 (join part2118 part2119))) (join (join part2120 (join part2121 part2122)) (join part2123 (join part2124 part2125)))))

private theorem part2127 : All (children 6 (state 2)) 46 47 :=
  single (children 6 (state 2)) 46 (expand 5 (branch (state 2) 46) (by decide +kernel) part2126)

set_option maxRecDepth 8192 in
private theorem part2128 : All (children 6 (state 2)) 47 61 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2129 : All (children 6 (state 2)) 61 62 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2130 : All (children 6 (state 2)) 62 63 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2131 : All (children 6 (state 2)) 63 64 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2132 : All (children 6 (state 2)) 64 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2133 : All (children 5 (branch (state 2) 65)) 0 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2134 : All (children 5 (branch (state 2) 65)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part2135 : All (children 5 (branch (state 2) 65)) 0 144 :=
  (join part2133 part2134)

private theorem part2136 : All (children 6 (state 2)) 65 66 :=
  single (children 6 (state 2)) 65 (expand 5 (branch (state 2) 65) (by decide +kernel) part2135)

set_option maxRecDepth 8192 in
private theorem part2137 : All (children 5 (branch (state 2) 66)) 0 67 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2138 : All (children 5 (branch (state 2) 66)) 67 144 :=
  from_batch (by decide +kernel)

private theorem part2139 : All (children 5 (branch (state 2) 66)) 0 144 :=
  (join part2137 part2138)

private theorem part2140 : All (children 6 (state 2)) 66 67 :=
  single (children 6 (state 2)) 66 (expand 5 (branch (state 2) 66) (by decide +kernel) part2139)

set_option maxRecDepth 8192 in
private theorem part2141 : All (children 5 (branch (state 2) 67)) 0 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2142 : All (children 5 (branch (state 2) 67)) 68 144 :=
  from_batch (by decide +kernel)

private theorem part2143 : All (children 5 (branch (state 2) 67)) 0 144 :=
  (join part2141 part2142)

private theorem part2144 : All (children 6 (state 2)) 67 68 :=
  single (children 6 (state 2)) 67 (expand 5 (branch (state 2) 67) (by decide +kernel) part2143)

set_option maxRecDepth 8192 in
private theorem part2145 : All (children 5 (branch (state 2) 68)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2146 : All (children 5 (branch (state 2) 68)) 46 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2147 : All (children 5 (branch (state 2) 68)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part2148 : All (children 5 (branch (state 2) 68)) 0 144 :=
  (join part2145 (join part2146 part2147))

private theorem part2149 : All (children 6 (state 2)) 68 69 :=
  single (children 6 (state 2)) 68 (expand 5 (branch (state 2) 68) (by decide +kernel) part2148)

set_option maxRecDepth 8192 in
private theorem part2150 : All (children 5 (branch (state 2) 69)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2151 : All (children 5 (branch (state 2) 69)) 5 69 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2152 : All (children 5 (branch (state 2) 69)) 69 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2153 : All (children 5 (branch (state 2) 69)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part2154 : All (children 5 (branch (state 2) 69)) 0 144 :=
  (join (join part2150 part2151) (join part2152 part2153))

private theorem part2155 : All (children 6 (state 2)) 69 70 :=
  single (children 6 (state 2)) 69 (expand 5 (branch (state 2) 69) (by decide +kernel) part2154)

set_option maxRecDepth 8192 in
private theorem part2156 : All (children 5 (branch (state 2) 70)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2157 : All (children 5 (branch (state 2) 70)) 5 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2158 : All (children 5 (branch (state 2) 70)) 70 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2159 : All (children 5 (branch (state 2) 70)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part2160 : All (children 5 (branch (state 2) 70)) 0 144 :=
  (join (join part2156 part2157) (join part2158 part2159))

private theorem part2161 : All (children 6 (state 2)) 70 71 :=
  single (children 6 (state 2)) 70 (expand 5 (branch (state 2) 70) (by decide +kernel) part2160)

set_option maxRecDepth 8192 in
private theorem part2162 : All (children 5 (branch (state 2) 71)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2163 : All (children 5 (branch (state 2) 71)) 5 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2164 : All (children 5 (branch (state 2) 71)) 71 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2165 : All (children 5 (branch (state 2) 71)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part2166 : All (children 5 (branch (state 2) 71)) 0 144 :=
  (join (join part2162 part2163) (join part2164 part2165))

private theorem part2167 : All (children 6 (state 2)) 71 72 :=
  single (children 6 (state 2)) 71 (expand 5 (branch (state 2) 71) (by decide +kernel) part2166)

set_option maxRecDepth 8192 in
private theorem part2168 : All (children 5 (branch (state 2) 72)) 0 28 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2169 : All (children 5 (branch (state 2) 72)) 28 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2170 : All (children 5 (branch (state 2) 72)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part2171 : All (children 5 (branch (state 2) 72)) 0 144 :=
  (join part2168 (join part2169 part2170))

private theorem part2172 : All (children 6 (state 2)) 72 73 :=
  single (children 6 (state 2)) 72 (expand 5 (branch (state 2) 72) (by decide +kernel) part2171)

set_option maxRecDepth 8192 in
private theorem part2173 : All (children 5 (branch (state 2) 73)) 0 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2174 : All (children 5 (branch (state 2) 73)) 36 144 :=
  from_batch (by decide +kernel)

private theorem part2175 : All (children 5 (branch (state 2) 73)) 0 144 :=
  (join part2173 part2174)

private theorem part2176 : All (children 6 (state 2)) 73 74 :=
  single (children 6 (state 2)) 73 (expand 5 (branch (state 2) 73) (by decide +kernel) part2175)

set_option maxRecDepth 8192 in
private theorem part2177 : All (children 6 (state 2)) 74 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2178 : All (children 6 (state 2)) 75 76 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2179 : All (children 5 (branch (state 2) 76)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2180 : All (children 5 (branch (state 2) 76)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part2181 : All (children 5 (branch (state 2) 76)) 0 144 :=
  (join part2179 part2180)

private theorem part2182 : All (children 6 (state 2)) 76 77 :=
  single (children 6 (state 2)) 76 (expand 5 (branch (state 2) 76) (by decide +kernel) part2181)

set_option maxRecDepth 8192 in
private theorem part2183 : All (children 5 (branch (state 2) 77)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2184 : All (children 5 (branch (state 2) 77)) 5 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2185 : All (children 5 (branch (state 2) 77)) 77 144 :=
  from_batch (by decide +kernel)

private theorem part2186 : All (children 5 (branch (state 2) 77)) 0 144 :=
  (join part2183 (join part2184 part2185))

private theorem part2187 : All (children 6 (state 2)) 77 78 :=
  single (children 6 (state 2)) 77 (expand 5 (branch (state 2) 77) (by decide +kernel) part2186)

set_option maxRecDepth 8192 in
private theorem part2188 : All (children 5 (branch (state 2) 78)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2189 : All (children 5 (branch (state 2) 78)) 5 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2190 : All (children 5 (branch (state 2) 78)) 78 144 :=
  from_batch (by decide +kernel)

private theorem part2191 : All (children 5 (branch (state 2) 78)) 0 144 :=
  (join part2188 (join part2189 part2190))

private theorem part2192 : All (children 6 (state 2)) 78 79 :=
  single (children 6 (state 2)) 78 (expand 5 (branch (state 2) 78) (by decide +kernel) part2191)

set_option maxRecDepth 8192 in
private theorem part2193 : All (children 5 (branch (state 2) 79)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2194 : All (children 5 (branch (state 2) 79)) 5 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2195 : All (children 5 (branch (state 2) 79)) 46 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2196 : All (children 5 (branch (state 2) 79)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part2197 : All (children 5 (branch (state 2) 79)) 0 144 :=
  (join (join part2193 part2194) (join part2195 part2196))

private theorem part2198 : All (children 6 (state 2)) 79 80 :=
  single (children 6 (state 2)) 79 (expand 5 (branch (state 2) 79) (by decide +kernel) part2197)

set_option maxRecDepth 8192 in
private theorem part2199 : All (children 5 (branch (state 2) 80)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2200 : All (children 5 (branch (state 2) 80)) 5 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2201 : All (children 5 (branch (state 2) 80)) 80 144 :=
  from_batch (by decide +kernel)

private theorem part2202 : All (children 5 (branch (state 2) 80)) 0 144 :=
  (join part2199 (join part2200 part2201))

private theorem part2203 : All (children 6 (state 2)) 80 81 :=
  single (children 6 (state 2)) 80 (expand 5 (branch (state 2) 80) (by decide +kernel) part2202)

set_option maxRecDepth 8192 in
private theorem part2204 : All (children 5 (branch (state 2) 81)) 0 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2205 : All (children 5 (branch (state 2) 81)) 39 144 :=
  from_batch (by decide +kernel)

private theorem part2206 : All (children 5 (branch (state 2) 81)) 0 144 :=
  (join part2204 part2205)

private theorem part2207 : All (children 6 (state 2)) 81 82 :=
  single (children 6 (state 2)) 81 (expand 5 (branch (state 2) 81) (by decide +kernel) part2206)

set_option maxRecDepth 8192 in
private theorem part2208 : All (children 5 (branch (state 2) 82)) 0 64 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2209 : All (children 5 (branch (state 2) 82)) 64 144 :=
  from_batch (by decide +kernel)

private theorem part2210 : All (children 5 (branch (state 2) 82)) 0 144 :=
  (join part2208 part2209)

private theorem part2211 : All (children 6 (state 2)) 82 83 :=
  single (children 6 (state 2)) 82 (expand 5 (branch (state 2) 82) (by decide +kernel) part2210)

set_option maxRecDepth 8192 in
private theorem part2212 : All (children 5 (branch (state 2) 83)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2213 : All (children 5 (branch (state 2) 83)) 46 144 :=
  from_batch (by decide +kernel)

private theorem part2214 : All (children 5 (branch (state 2) 83)) 0 144 :=
  (join part2212 part2213)

private theorem part2215 : All (children 6 (state 2)) 83 84 :=
  single (children 6 (state 2)) 83 (expand 5 (branch (state 2) 83) (by decide +kernel) part2214)

set_option maxRecDepth 8192 in
private theorem part2216 : All (children 6 (state 2)) 84 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2217 : All (children 6 (state 2)) 85 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2218 : All (children 6 (state 2)) 86 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2219 : All (children 6 (state 2)) 87 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2220 : All (children 6 (state 2)) 88 98 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2221 : All (children 6 (state 2)) 98 103 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2222 : All (children 3 (branch (branch (branch (state 2) 103) 0) 0)) 0 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2223 : All (children 3 (branch (branch (branch (state 2) 103) 0) 0)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part2224 : All (children 3 (branch (branch (branch (state 2) 103) 0) 0)) 0 144 :=
  (join part2222 part2223)

private theorem part2225 : All (children 4 (branch (branch (state 2) 103) 0)) 0 1 :=
  single (children 4 (branch (branch (state 2) 103) 0)) 0 (expand 3 (branch (branch (branch (state 2) 103) 0) 0) (by decide +kernel) part2224)

set_option maxRecDepth 8192 in
private theorem part2226 : All (children 4 (branch (branch (state 2) 103) 0)) 1 35 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2227 : All (children 4 (branch (branch (state 2) 103) 0)) 35 42 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2228 : All (children 4 (branch (branch (state 2) 103) 0)) 42 64 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2229 : All (children 4 (branch (branch (state 2) 103) 0)) 64 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2230 : All (children 4 (branch (branch (state 2) 103) 0)) 71 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2231 : All (children 4 (branch (branch (state 2) 103) 0)) 79 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2232 : All (children 4 (branch (branch (state 2) 103) 0)) 107 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2233 : All (children 4 (branch (branch (state 2) 103) 0)) 117 144 :=
  from_batch (by decide +kernel)

private theorem part2234 : All (children 4 (branch (branch (state 2) 103) 0)) 0 144 :=
  (join (join (join part2225 part2226) (join part2227 part2228)) (join (join part2229 part2230) (join part2231 (join part2232 part2233))))

private theorem part2235 : All (children 5 (branch (state 2) 103)) 0 1 :=
  single (children 5 (branch (state 2) 103)) 0 (expand 4 (branch (branch (state 2) 103) 0) (by decide +kernel) part2234)

set_option maxRecDepth 8192 in
private theorem part2236 : All (children 5 (branch (state 2) 103)) 1 28 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2237 : All (children 5 (branch (state 2) 103)) 28 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2238 : All (children 5 (branch (state 2) 103)) 34 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2239 : All (children 5 (branch (state 2) 103)) 37 40 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2240 : All (children 5 (branch (state 2) 103)) 40 61 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2241 : All (children 5 (branch (state 2) 103)) 61 64 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2242 : All (children 5 (branch (state 2) 103)) 64 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2243 : All (children 5 (branch (state 2) 103)) 68 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2244 : All (children 5 (branch (state 2) 103)) 72 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2245 : All (children 5 (branch (state 2) 103)) 78 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2246 : All (children 5 (branch (state 2) 103)) 84 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2247 : All (children 4 (branch (branch (state 2) 103) 104)) 0 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2248 : All (children 4 (branch (branch (state 2) 103) 104)) 37 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2249 : All (children 4 (branch (branch (state 2) 103) 104)) 78 144 :=
  from_batch (by decide +kernel)

private theorem part2250 : All (children 4 (branch (branch (state 2) 103) 104)) 0 144 :=
  (join part2247 (join part2248 part2249))

private theorem part2251 : All (children 5 (branch (state 2) 103)) 104 105 :=
  single (children 5 (branch (state 2) 103)) 104 (expand 4 (branch (branch (state 2) 103) 104) (by decide +kernel) part2250)

set_option maxRecDepth 8192 in
private theorem part2252 : All (children 5 (branch (state 2) 103)) 105 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2253 : All (children 5 (branch (state 2) 103)) 115 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2254 : All (children 5 (branch (state 2) 103)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part2255 : All (children 5 (branch (state 2) 103)) 0 144 :=
  (join (join (join (join part2235 part2236) (join part2237 part2238)) (join (join part2239 part2240) (join part2241 part2242))) (join (join (join part2243 part2244) (join part2245 part2246)) (join (join part2251 part2252) (join part2253 part2254))))

private theorem part2256 : All (children 6 (state 2)) 103 104 :=
  single (children 6 (state 2)) 103 (expand 5 (branch (state 2) 103) (by decide +kernel) part2255)

set_option maxRecDepth 8192 in
private theorem part2257 : All (children 6 (state 2)) 104 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2258 : All (children 5 (branch (state 2) 105)) 0 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2259 : All (children 5 (branch (state 2) 105)) 65 144 :=
  from_batch (by decide +kernel)

private theorem part2260 : All (children 5 (branch (state 2) 105)) 0 144 :=
  (join part2258 part2259)

private theorem part2261 : All (children 6 (state 2)) 105 106 :=
  single (children 6 (state 2)) 105 (expand 5 (branch (state 2) 105) (by decide +kernel) part2260)

set_option maxRecDepth 8192 in
private theorem part2262 : All (children 4 (branch (branch (state 2) 106) 0)) 0 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2263 : All (children 4 (branch (branch (state 2) 106) 0)) 39 70 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2264 : All (children 4 (branch (branch (state 2) 106) 0)) 70 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2265 : All (children 4 (branch (branch (state 2) 106) 0)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part2266 : All (children 4 (branch (branch (state 2) 106) 0)) 0 144 :=
  (join (join part2262 part2263) (join part2264 part2265))

private theorem part2267 : All (children 5 (branch (state 2) 106)) 0 1 :=
  single (children 5 (branch (state 2) 106)) 0 (expand 4 (branch (branch (state 2) 106) 0) (by decide +kernel) part2266)

set_option maxRecDepth 8192 in
private theorem part2268 : All (children 5 (branch (state 2) 106)) 1 30 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2269 : All (children 5 (branch (state 2) 106)) 30 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2270 : All (children 5 (branch (state 2) 106)) 34 39 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2271 : All (children 5 (branch (state 2) 106)) 39 67 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2272 : All (children 5 (branch (state 2) 106)) 67 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2273 : All (children 5 (branch (state 2) 106)) 68 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2274 : All (children 5 (branch (state 2) 106)) 79 87 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2275 : All (children 5 (branch (state 2) 106)) 87 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2276 : All (children 4 (branch (branch (state 2) 106) 110)) 0 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2277 : All (children 4 (branch (branch (state 2) 106) 110)) 73 144 :=
  from_batch (by decide +kernel)

private theorem part2278 : All (children 4 (branch (branch (state 2) 106) 110)) 0 144 :=
  (join part2276 part2277)

private theorem part2279 : All (children 5 (branch (state 2) 106)) 110 111 :=
  single (children 5 (branch (state 2) 106)) 110 (expand 4 (branch (branch (state 2) 106) 110) (by decide +kernel) part2278)

set_option maxRecDepth 8192 in
private theorem part2280 : All (children 5 (branch (state 2) 106)) 111 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2281 : All (children 5 (branch (state 2) 106)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part2282 : All (children 5 (branch (state 2) 106)) 0 144 :=
  (join (join (join part2267 (join part2268 part2269)) (join part2270 (join part2271 part2272))) (join (join part2273 (join part2274 part2275)) (join part2279 (join part2280 part2281))))

private theorem part2283 : All (children 6 (state 2)) 106 107 :=
  single (children 6 (state 2)) 106 (expand 5 (branch (state 2) 106) (by decide +kernel) part2282)

set_option maxRecDepth 8192 in
private theorem part2284 : All (children 5 (branch (state 2) 107)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2285 : All (children 5 (branch (state 2) 107)) 2 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2286 : All (children 5 (branch (state 2) 107)) 32 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2287 : All (children 5 (branch (state 2) 107)) 80 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2288 : All (children 4 (branch (branch (state 2) 107) 108)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2289 : All (children 4 (branch (branch (state 2) 107) 108)) 46 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2290 : All (children 4 (branch (branch (state 2) 107) 108)) 73 144 :=
  from_batch (by decide +kernel)

private theorem part2291 : All (children 4 (branch (branch (state 2) 107) 108)) 0 144 :=
  (join part2288 (join part2289 part2290))

private theorem part2292 : All (children 5 (branch (state 2) 107)) 108 109 :=
  single (children 5 (branch (state 2) 107)) 108 (expand 4 (branch (branch (state 2) 107) 108) (by decide +kernel) part2291)

set_option maxRecDepth 8192 in
private theorem part2293 : All (children 5 (branch (state 2) 107)) 109 144 :=
  from_batch (by decide +kernel)

private theorem part2294 : All (children 5 (branch (state 2) 107)) 0 144 :=
  (join (join part2284 (join part2285 part2286)) (join part2287 (join part2292 part2293)))

private theorem part2295 : All (children 6 (state 2)) 107 108 :=
  single (children 6 (state 2)) 107 (expand 5 (branch (state 2) 107) (by decide +kernel) part2294)

set_option maxRecDepth 8192 in
private theorem part2296 : All (children 5 (branch (state 2) 108)) 0 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2297 : All (children 5 (branch (state 2) 108)) 36 108 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2298 : All (children 5 (branch (state 2) 108)) 108 144 :=
  from_batch (by decide +kernel)

private theorem part2299 : All (children 5 (branch (state 2) 108)) 0 144 :=
  (join part2296 (join part2297 part2298))

private theorem part2300 : All (children 6 (state 2)) 108 109 :=
  single (children 6 (state 2)) 108 (expand 5 (branch (state 2) 108) (by decide +kernel) part2299)

set_option maxRecDepth 8192 in
private theorem part2301 : All (children 5 (branch (state 2) 109)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2302 : All (children 4 (branch (branch (state 2) 109) 5)) 0 2 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2303 : All (children 4 (branch (branch (state 2) 109) 5)) 2 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2304 : All (children 4 (branch (branch (state 2) 109) 5)) 73 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2305 : All (children 4 (branch (branch (state 2) 109) 5)) 113 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2306 : All (children 4 (branch (branch (state 2) 109) 5)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part2307 : All (children 4 (branch (branch (state 2) 109) 5)) 0 144 :=
  (join (join part2302 part2303) (join part2304 (join part2305 part2306)))

private theorem part2308 : All (children 5 (branch (state 2) 109)) 5 6 :=
  single (children 5 (branch (state 2) 109)) 5 (expand 4 (branch (branch (state 2) 109) 5) (by decide +kernel) part2307)

set_option maxRecDepth 8192 in
private theorem part2309 : All (children 5 (branch (state 2) 109)) 6 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2310 : All (children 5 (branch (state 2) 109)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2311 : All (children 5 (branch (state 2) 109)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part2312 : All (children 5 (branch (state 2) 109)) 0 144 :=
  (join (join part2301 part2308) (join part2309 (join part2310 part2311)))

private theorem part2313 : All (children 6 (state 2)) 109 110 :=
  single (children 6 (state 2)) 109 (expand 5 (branch (state 2) 109) (by decide +kernel) part2312)

set_option maxRecDepth 8192 in
private theorem part2314 : All (children 5 (branch (state 2) 110)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2315 : All (children 5 (branch (state 2) 110)) 5 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2316 : All (children 5 (branch (state 2) 110)) 46 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2317 : All (children 5 (branch (state 2) 110)) 111 144 :=
  from_batch (by decide +kernel)

private theorem part2318 : All (children 5 (branch (state 2) 110)) 0 144 :=
  (join (join part2314 part2315) (join part2316 part2317))

private theorem part2319 : All (children 6 (state 2)) 110 111 :=
  single (children 6 (state 2)) 110 (expand 5 (branch (state 2) 110) (by decide +kernel) part2318)

set_option maxRecDepth 8192 in
private theorem part2320 : All (children 4 (branch (branch (state 2) 111) 0)) 0 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2321 : All (children 4 (branch (branch (state 2) 111) 0)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2322 : All (children 4 (branch (branch (state 2) 111) 0)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part2323 : All (children 4 (branch (branch (state 2) 111) 0)) 0 144 :=
  (join part2320 (join part2321 part2322))

private theorem part2324 : All (children 5 (branch (state 2) 111)) 0 1 :=
  single (children 5 (branch (state 2) 111)) 0 (expand 4 (branch (branch (state 2) 111) 0) (by decide +kernel) part2323)

set_option maxRecDepth 8192 in
private theorem part2325 : All (children 5 (branch (state 2) 111)) 1 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2326 : All (children 5 (branch (state 2) 111)) 5 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2327 : All (children 5 (branch (state 2) 111)) 6 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2328 : All (children 5 (branch (state 2) 111)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2329 : All (children 4 (branch (branch (state 2) 111) 112)) 0 54 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2330 : All (children 4 (branch (branch (state 2) 111) 112)) 54 144 :=
  from_batch (by decide +kernel)

private theorem part2331 : All (children 4 (branch (branch (state 2) 111) 112)) 0 144 :=
  (join part2329 part2330)

private theorem part2332 : All (children 5 (branch (state 2) 111)) 112 113 :=
  single (children 5 (branch (state 2) 111)) 112 (expand 4 (branch (branch (state 2) 111) 112) (by decide +kernel) part2331)

set_option maxRecDepth 8192 in
private theorem part2333 : All (children 5 (branch (state 2) 111)) 113 144 :=
  from_batch (by decide +kernel)

private theorem part2334 : All (children 5 (branch (state 2) 111)) 0 144 :=
  (join (join part2324 (join part2325 part2326)) (join (join part2327 part2328) (join part2332 part2333)))

private theorem part2335 : All (children 6 (state 2)) 111 112 :=
  single (children 6 (state 2)) 111 (expand 5 (branch (state 2) 111) (by decide +kernel) part2334)

set_option maxRecDepth 8192 in
private theorem part2336 : All (children 5 (branch (state 2) 112)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2337 : All (children 5 (branch (state 2) 112)) 5 11 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2338 : All (children 5 (branch (state 2) 112)) 11 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2339 : All (children 5 (branch (state 2) 112)) 107 144 :=
  from_batch (by decide +kernel)

private theorem part2340 : All (children 5 (branch (state 2) 112)) 0 144 :=
  (join (join part2336 part2337) (join part2338 part2339))

private theorem part2341 : All (children 6 (state 2)) 112 113 :=
  single (children 6 (state 2)) 112 (expand 5 (branch (state 2) 112) (by decide +kernel) part2340)

set_option maxRecDepth 8192 in
private theorem part2342 : All (children 5 (branch (state 2) 113)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2343 : All (children 5 (branch (state 2) 113)) 5 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2344 : All (children 5 (branch (state 2) 113)) 46 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2345 : All (children 5 (branch (state 2) 113)) 113 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2346 : All (children 5 (branch (state 2) 113)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part2347 : All (children 5 (branch (state 2) 113)) 0 144 :=
  (join (join part2342 part2343) (join part2344 (join part2345 part2346)))

private theorem part2348 : All (children 6 (state 2)) 113 114 :=
  single (children 6 (state 2)) 113 (expand 5 (branch (state 2) 113) (by decide +kernel) part2347)

set_option maxRecDepth 8192 in
private theorem part2349 : All (children 5 (branch (state 2) 114)) 0 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2350 : All (children 5 (branch (state 2) 114)) 13 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2351 : All (children 5 (branch (state 2) 114)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part2352 : All (children 5 (branch (state 2) 114)) 0 144 :=
  (join part2349 (join part2350 part2351))

private theorem part2353 : All (children 6 (state 2)) 114 115 :=
  single (children 6 (state 2)) 114 (expand 5 (branch (state 2) 114) (by decide +kernel) part2352)

set_option maxRecDepth 8192 in
private theorem part2354 : All (children 5 (branch (state 2) 115)) 0 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2355 : All (children 5 (branch (state 2) 115)) 32 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2356 : All (children 5 (branch (state 2) 115)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part2357 : All (children 5 (branch (state 2) 115)) 0 144 :=
  (join part2354 (join part2355 part2356))

private theorem part2358 : All (children 6 (state 2)) 115 116 :=
  single (children 6 (state 2)) 115 (expand 5 (branch (state 2) 115) (by decide +kernel) part2357)

set_option maxRecDepth 8192 in
private theorem part2359 : All (children 5 (branch (state 2) 116)) 0 104 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2360 : All (children 5 (branch (state 2) 116)) 104 144 :=
  from_batch (by decide +kernel)

private theorem part2361 : All (children 5 (branch (state 2) 116)) 0 144 :=
  (join part2359 part2360)

private theorem part2362 : All (children 6 (state 2)) 116 117 :=
  single (children 6 (state 2)) 116 (expand 5 (branch (state 2) 116) (by decide +kernel) part2361)

set_option maxRecDepth 8192 in
private theorem part2363 : All (children 6 (state 2)) 117 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2364 : All (children 6 (state 2)) 118 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2365 : All (children 6 (state 2)) 119 120 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2366 : All (children 6 (state 2)) 120 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2367 : All (children 6 (state 2)) 121 122 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2368 : All (children 6 (state 2)) 122 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2369 : All (children 6 (state 2)) 125 129 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2370 : All (children 6 (state 2)) 129 132 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2371 : All (children 6 (state 2)) 132 134 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2372 : All (children 6 (state 2)) 134 135 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2373 : All (children 6 (state 2)) 135 136 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2374 : All (children 6 (state 2)) 136 137 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2375 : All (children 6 (state 2)) 137 138 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2376 : All (children 6 (state 2)) 138 139 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2377 : All (children 6 (state 2)) 139 140 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2378 : All (children 6 (state 2)) 140 141 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2379 : All (children 6 (state 2)) 141 142 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2380 : All (children 6 (state 2)) 142 143 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2381 : All (children 6 (state 2)) 143 144 :=
  from_batch (by decide +kernel)

private theorem part2382 : All (children 6 (state 2)) 0 144 :=
  (join (join (join (join (join (join part1504 (join part1505 part1571)) (join part1603 (join part1957 part1961))) (join (join part1962 (join part1963 part1964)) (join part1965 (join part1966 part1967)))) (join (join (join part1968 (join part1969 part1970)) (join part1971 (join part1972 part1973))) (join (join part1974 (join part1975 part1976)) (join (join part1977 part1978) (join part1979 part1983))))) (join (join (join (join part1989 (join part1994 part2001)) (join part2006 (join part2022 part2028))) (join (join part2041 (join part2054 part2068)) (join part2069 (join part2074 part2075)))) (join (join (join part2127 (join part2128 part2129)) (join part2130 (join part2131 part2132))) (join (join part2136 (join part2140 part2144)) (join (join part2149 part2155) (join part2161 part2167)))))) (join (join (join (join (join part2172 (join part2176 part2177)) (join part2178 (join part2182 part2187))) (join (join part2192 (join part2198 part2203)) (join part2207 (join part2211 part2215)))) (join (join (join part2216 (join part2217 part2218)) (join part2219 (join part2220 part2221))) (join (join part2256 (join part2257 part2261)) (join (join part2283 part2295) (join part2300 part2313))))) (join (join (join (join part2319 (join part2335 part2341)) (join part2348 (join part2353 part2358))) (join (join part2362 (join part2363 part2364)) (join (join part2365 part2366) (join part2367 part2368)))) (join (join (join part2369 (join part2370 part2371)) (join part2372 (join part2373 part2374))) (join (join part2375 (join part2376 part2377)) (join (join part2378 part2379) (join part2380 part2381)))))))

private theorem part2383 : All ok 2 3 :=
  single ok 2 (fresh 2 (expand 6 (state 2) (by decide +kernel) part2382))

set_option maxRecDepth 8192 in
private theorem part2384 : All ok 3 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2385 : All (children 5 (branch (state 46) 0)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2386 : All (children 5 (branch (state 46) 0)) 16 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2387 : All (children 5 (branch (state 46) 0)) 73 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2388 : All (children 5 (branch (state 46) 0)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part2389 : All (children 5 (branch (state 46) 0)) 0 144 :=
  (join (join part2385 part2386) (join part2387 part2388))

private theorem part2390 : All (children 6 (state 46)) 0 1 :=
  single (children 6 (state 46)) 0 (expand 5 (branch (state 46) 0) (by decide +kernel) part2389)

set_option maxRecDepth 8192 in
private theorem part2391 : All (children 6 (state 46)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2392 : All (children 5 (branch (state 46) 4)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2393 : All (children 4 (branch (branch (state 46) 4) 6)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2394 : All (children 4 (branch (branch (state 46) 4) 6)) 8 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2395 : All (children 4 (branch (branch (state 46) 4) 6)) 9 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2396 : All (children 4 (branch (branch (state 46) 4) 6)) 46 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2397 : All (children 4 (branch (branch (state 46) 4) 6)) 77 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2398 : All (children 4 (branch (branch (state 46) 4) 6)) 85 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2399 : All (children 4 (branch (branch (state 46) 4) 6)) 111 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2400 : All (children 4 (branch (branch (state 46) 4) 6)) 114 118 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2401 : All (children 4 (branch (branch (state 46) 4) 6)) 118 144 :=
  from_batch (by decide +kernel)

private theorem part2402 : All (children 4 (branch (branch (state 46) 4) 6)) 0 144 :=
  (join (join (join part2393 part2394) (join part2395 part2396)) (join (join part2397 part2398) (join part2399 (join part2400 part2401))))

private theorem part2403 : All (children 5 (branch (state 46) 4)) 6 7 :=
  single (children 5 (branch (state 46) 4)) 6 (expand 4 (branch (branch (state 46) 4) 6) (by decide +kernel) part2402)

set_option maxRecDepth 8192 in
private theorem part2404 : All (children 5 (branch (state 46) 4)) 7 31 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2405 : All (children 5 (branch (state 46) 4)) 31 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2406 : All (children 5 (branch (state 46) 4)) 36 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2407 : All (children 4 (branch (branch (state 46) 4) 46)) 0 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2408 : All (children 4 (branch (branch (state 46) 4) 46)) 77 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2409 : All (children 4 (branch (branch (state 46) 4) 46)) 117 144 :=
  from_batch (by decide +kernel)

private theorem part2410 : All (children 4 (branch (branch (state 46) 4) 46)) 0 144 :=
  (join part2407 (join part2408 part2409))

private theorem part2411 : All (children 5 (branch (state 46) 4)) 46 47 :=
  single (children 5 (branch (state 46) 4)) 46 (expand 4 (branch (branch (state 46) 4) 46) (by decide +kernel) part2410)

set_option maxRecDepth 8192 in
private theorem part2412 : All (children 5 (branch (state 46) 4)) 47 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2413 : All (children 5 (branch (state 46) 4)) 71 74 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2414 : All (children 5 (branch (state 46) 4)) 74 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2415 : All (children 5 (branch (state 46) 4)) 79 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2416 : All (children 5 (branch (state 46) 4)) 82 91 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2417 : All (children 5 (branch (state 46) 4)) 91 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2418 : All (children 5 (branch (state 46) 4)) 107 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2419 : All (children 5 (branch (state 46) 4)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2420 : All (children 5 (branch (state 46) 4)) 111 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2421 : All (children 5 (branch (state 46) 4)) 113 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2422 : All (children 5 (branch (state 46) 4)) 115 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2423 : All (children 5 (branch (state 46) 4)) 119 125 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2424 : All (children 5 (branch (state 46) 4)) 125 144 :=
  from_batch (by decide +kernel)

private theorem part2425 : All (children 5 (branch (state 46) 4)) 0 144 :=
  (join (join (join (join part2392 part2403) (join part2404 part2405)) (join (join part2406 part2411) (join part2412 (join part2413 part2414)))) (join (join (join part2415 part2416) (join part2417 (join part2418 part2419))) (join (join part2420 part2421) (join part2422 (join part2423 part2424)))))

private theorem part2426 : All (children 6 (state 46)) 4 5 :=
  single (children 6 (state 46)) 4 (expand 5 (branch (state 46) 4) (by decide +kernel) part2425)

set_option maxRecDepth 8192 in
private theorem part2427 : All (children 6 (state 46)) 5 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2428 : All (children 5 (branch (state 46) 6)) 0 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2429 : All (children 5 (branch (state 46) 6)) 84 144 :=
  from_batch (by decide +kernel)

private theorem part2430 : All (children 5 (branch (state 46) 6)) 0 144 :=
  (join part2428 part2429)

private theorem part2431 : All (children 6 (state 46)) 6 7 :=
  single (children 6 (state 46)) 6 (expand 5 (branch (state 46) 6) (by decide +kernel) part2430)

set_option maxRecDepth 8192 in
private theorem part2432 : All (children 6 (state 46)) 7 9 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2433 : All (children 6 (state 46)) 9 12 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2434 : All (children 6 (state 46)) 12 13 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2435 : All (children 6 (state 46)) 13 14 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2436 : All (children 6 (state 46)) 14 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2437 : All (children 6 (state 46)) 15 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2438 : All (children 6 (state 46)) 16 17 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2439 : All (children 6 (state 46)) 17 20 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2440 : All (children 6 (state 46)) 20 27 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2441 : All (children 6 (state 46)) 27 32 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2442 : All (children 6 (state 46)) 32 34 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2443 : All (children 6 (state 46)) 34 36 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2444 : All (children 6 (state 46)) 36 38 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2445 : All (children 6 (state 46)) 38 41 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2446 : All (children 6 (state 46)) 41 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2447 : All (children 5 (branch (state 46) 46)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2448 : All (children 4 (branch (branch (state 46) 46) 6)) 0 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2449 : All (children 4 (branch (branch (state 46) 46) 6)) 78 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2450 : All (children 4 (branch (branch (state 46) 46) 6)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part2451 : All (children 4 (branch (branch (state 46) 46) 6)) 0 144 :=
  (join part2448 (join part2449 part2450))

private theorem part2452 : All (children 5 (branch (state 46) 46)) 6 7 :=
  single (children 5 (branch (state 46) 46)) 6 (expand 4 (branch (branch (state 46) 46) 6) (by decide +kernel) part2451)

set_option maxRecDepth 8192 in
private theorem part2453 : All (children 5 (branch (state 46) 46)) 7 15 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2454 : All (children 5 (branch (state 46) 46)) 15 21 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2455 : All (children 5 (branch (state 46) 46)) 21 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2456 : All (children 4 (branch (branch (state 46) 46) 46)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2457 : All (children 4 (branch (branch (state 46) 46) 46)) 46 52 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2458 : All (children 4 (branch (branch (state 46) 46) 46)) 52 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2459 : All (children 4 (branch (branch (state 46) 46) 46)) 78 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2460 : All (children 4 (branch (branch (state 46) 46) 46)) 84 105 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2461 : All (children 4 (branch (branch (state 46) 46) 46)) 105 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2462 : All (children 4 (branch (branch (state 46) 46) 46)) 123 144 :=
  from_batch (by decide +kernel)

private theorem part2463 : All (children 4 (branch (branch (state 46) 46) 46)) 0 144 :=
  (join (join part2456 (join part2457 part2458)) (join (join part2459 part2460) (join part2461 part2462)))

private theorem part2464 : All (children 5 (branch (state 46) 46)) 46 47 :=
  single (children 5 (branch (state 46) 46)) 46 (expand 4 (branch (branch (state 46) 46) 46) (by decide +kernel) part2463)

set_option maxRecDepth 8192 in
private theorem part2465 : All (children 5 (branch (state 46) 46)) 47 50 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2466 : All (children 5 (branch (state 46) 46)) 50 51 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2467 : All (children 5 (branch (state 46) 46)) 51 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2468 : All (children 5 (branch (state 46) 46)) 73 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2469 : All (children 5 (branch (state 46) 46)) 79 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2470 : All (children 5 (branch (state 46) 46)) 82 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2471 : All (children 5 (branch (state 46) 46)) 85 89 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2472 : All (children 5 (branch (state 46) 46)) 89 103 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2473 : All (children 5 (branch (state 46) 46)) 103 113 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2474 : All (children 5 (branch (state 46) 46)) 113 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2475 : All (children 5 (branch (state 46) 46)) 117 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2476 : All (children 5 (branch (state 46) 46)) 123 127 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2477 : All (children 5 (branch (state 46) 46)) 127 144 :=
  from_batch (by decide +kernel)

private theorem part2478 : All (children 5 (branch (state 46) 46)) 0 144 :=
  (join (join (join (join part2447 part2452) (join part2453 part2454)) (join (join part2455 part2464) (join part2465 (join part2466 part2467)))) (join (join (join part2468 part2469) (join part2470 (join part2471 part2472))) (join (join part2473 part2474) (join part2475 (join part2476 part2477)))))

private theorem part2479 : All (children 6 (state 46)) 46 47 :=
  single (children 6 (state 46)) 46 (expand 5 (branch (state 46) 46) (by decide +kernel) part2478)

set_option maxRecDepth 8192 in
private theorem part2480 : All (children 6 (state 46)) 47 48 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2481 : All (children 5 (branch (state 46) 48)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2482 : All (children 4 (branch (branch (state 46) 48) 6)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2483 : All (children 4 (branch (branch (state 46) 48) 6)) 46 90 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2484 : All (children 4 (branch (branch (state 46) 48) 6)) 90 144 :=
  from_batch (by decide +kernel)

private theorem part2485 : All (children 4 (branch (branch (state 46) 48) 6)) 0 144 :=
  (join part2482 (join part2483 part2484))

private theorem part2486 : All (children 5 (branch (state 46) 48)) 6 7 :=
  single (children 5 (branch (state 46) 48)) 6 (expand 4 (branch (branch (state 46) 48) 6) (by decide +kernel) part2485)

set_option maxRecDepth 8192 in
private theorem part2487 : All (children 5 (branch (state 46) 48)) 7 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2488 : All (children 4 (branch (branch (state 46) 48) 46)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2489 : All (children 4 (branch (branch (state 46) 48) 46)) 46 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2490 : All (children 4 (branch (branch (state 46) 48) 46)) 88 144 :=
  from_batch (by decide +kernel)

private theorem part2491 : All (children 4 (branch (branch (state 46) 48) 46)) 0 144 :=
  (join part2488 (join part2489 part2490))

private theorem part2492 : All (children 5 (branch (state 46) 48)) 46 47 :=
  single (children 5 (branch (state 46) 48)) 46 (expand 4 (branch (branch (state 46) 48) 46) (by decide +kernel) part2491)

set_option maxRecDepth 8192 in
private theorem part2493 : All (children 5 (branch (state 46) 48)) 47 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2494 : All (children 5 (branch (state 46) 48)) 78 92 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2495 : All (children 5 (branch (state 46) 48)) 92 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2496 : All (children 5 (branch (state 46) 48)) 121 144 :=
  from_batch (by decide +kernel)

private theorem part2497 : All (children 5 (branch (state 46) 48)) 0 144 :=
  (join (join (join part2481 part2486) (join part2487 part2492)) (join (join part2493 part2494) (join part2495 part2496)))

private theorem part2498 : All (children 6 (state 46)) 48 49 :=
  single (children 6 (state 46)) 48 (expand 5 (branch (state 46) 48) (by decide +kernel) part2497)

set_option maxRecDepth 8192 in
private theorem part2499 : All (children 6 (state 46)) 49 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2500 : All (children 6 (state 46)) 65 68 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2501 : All (children 6 (state 46)) 68 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2502 : All (children 6 (state 46)) 71 72 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2503 : All (children 6 (state 46)) 72 73 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2504 : All (children 6 (state 46)) 73 75 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2505 : All (children 6 (state 46)) 75 76 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2506 : All (children 6 (state 46)) 76 77 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2507 : All (children 6 (state 46)) 77 78 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2508 : All (children 6 (state 46)) 78 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2509 : All (children 5 (branch (state 46) 79)) 0 79 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2510 : All (children 5 (branch (state 46) 79)) 79 144 :=
  from_batch (by decide +kernel)

private theorem part2511 : All (children 5 (branch (state 46) 79)) 0 144 :=
  (join part2509 part2510)

private theorem part2512 : All (children 6 (state 46)) 79 80 :=
  single (children 6 (state 46)) 79 (expand 5 (branch (state 46) 79) (by decide +kernel) part2511)

set_option maxRecDepth 8192 in
private theorem part2513 : All (children 5 (branch (state 46) 80)) 0 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2514 : All (children 5 (branch (state 46) 80)) 80 144 :=
  from_batch (by decide +kernel)

private theorem part2515 : All (children 5 (branch (state 46) 80)) 0 144 :=
  (join part2513 part2514)

private theorem part2516 : All (children 6 (state 46)) 80 81 :=
  single (children 6 (state 46)) 80 (expand 5 (branch (state 46) 80) (by decide +kernel) part2515)

set_option maxRecDepth 8192 in
private theorem part2517 : All (children 6 (state 46)) 81 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2518 : All (children 6 (state 46)) 82 83 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2519 : All (children 6 (state 46)) 83 84 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2520 : All (children 6 (state 46)) 84 85 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2521 : All (children 6 (state 46)) 85 86 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2522 : All (children 6 (state 46)) 86 88 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2523 : All (children 6 (state 46)) 88 91 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2524 : All (children 5 (branch (state 46) 91)) 0 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2525 : All (children 5 (branch (state 46) 91)) 119 144 :=
  from_batch (by decide +kernel)

private theorem part2526 : All (children 5 (branch (state 46) 91)) 0 144 :=
  (join part2524 part2525)

private theorem part2527 : All (children 6 (state 46)) 91 92 :=
  single (children 6 (state 46)) 91 (expand 5 (branch (state 46) 91) (by decide +kernel) part2526)

set_option maxRecDepth 8192 in
private theorem part2528 : All (children 6 (state 46)) 92 106 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2529 : All (children 6 (state 46)) 106 107 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2530 : All (children 6 (state 46)) 107 109 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2531 : All (children 6 (state 46)) 109 110 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2532 : All (children 6 (state 46)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2533 : All (children 5 (branch (state 46) 111)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2534 : All (children 5 (branch (state 46) 111)) 112 144 :=
  from_batch (by decide +kernel)

private theorem part2535 : All (children 5 (branch (state 46) 111)) 0 144 :=
  (join part2533 part2534)

private theorem part2536 : All (children 6 (state 46)) 111 112 :=
  single (children 6 (state 46)) 111 (expand 5 (branch (state 46) 111) (by decide +kernel) part2535)

set_option maxRecDepth 8192 in
private theorem part2537 : All (children 5 (branch (state 46) 112)) 0 96 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2538 : All (children 5 (branch (state 46) 112)) 96 144 :=
  from_batch (by decide +kernel)

private theorem part2539 : All (children 5 (branch (state 46) 112)) 0 144 :=
  (join part2537 part2538)

private theorem part2540 : All (children 6 (state 46)) 112 113 :=
  single (children 6 (state 46)) 112 (expand 5 (branch (state 46) 112) (by decide +kernel) part2539)

set_option maxRecDepth 8192 in
private theorem part2541 : All (children 5 (branch (state 46) 113)) 0 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2542 : All (children 5 (branch (state 46) 113)) 71 144 :=
  from_batch (by decide +kernel)

private theorem part2543 : All (children 5 (branch (state 46) 113)) 0 144 :=
  (join part2541 part2542)

private theorem part2544 : All (children 6 (state 46)) 113 114 :=
  single (children 6 (state 46)) 113 (expand 5 (branch (state 46) 113) (by decide +kernel) part2543)

set_option maxRecDepth 8192 in
private theorem part2545 : All (children 5 (branch (state 46) 114)) 0 115 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2546 : All (children 5 (branch (state 46) 114)) 115 144 :=
  from_batch (by decide +kernel)

private theorem part2547 : All (children 5 (branch (state 46) 114)) 0 144 :=
  (join part2545 part2546)

private theorem part2548 : All (children 6 (state 46)) 114 115 :=
  single (children 6 (state 46)) 114 (expand 5 (branch (state 46) 114) (by decide +kernel) part2547)

set_option maxRecDepth 8192 in
private theorem part2549 : All (children 5 (branch (state 46) 115)) 0 116 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2550 : All (children 5 (branch (state 46) 115)) 116 144 :=
  from_batch (by decide +kernel)

private theorem part2551 : All (children 5 (branch (state 46) 115)) 0 144 :=
  (join part2549 part2550)

private theorem part2552 : All (children 6 (state 46)) 115 116 :=
  single (children 6 (state 46)) 115 (expand 5 (branch (state 46) 115) (by decide +kernel) part2551)

set_option maxRecDepth 8192 in
private theorem part2553 : All (children 6 (state 46)) 116 117 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2554 : All (children 6 (state 46)) 117 119 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2555 : All (children 6 (state 46)) 119 121 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2556 : All (children 6 (state 46)) 121 123 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2557 : All (children 6 (state 46)) 123 126 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2558 : All (children 6 (state 46)) 126 128 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2559 : All (children 6 (state 46)) 128 131 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2560 : All (children 6 (state 46)) 131 144 :=
  from_batch (by decide +kernel)

private theorem part2561 : All (children 6 (state 46)) 0 144 :=
  (join (join (join (join (join part2390 (join part2391 part2426)) (join (join part2427 part2431) (join part2432 part2433))) (join (join (join part2434 part2435) (join part2436 part2437)) (join (join part2438 part2439) (join part2440 part2441)))) (join (join (join part2442 (join part2443 part2444)) (join (join part2445 part2446) (join part2479 part2480))) (join (join (join part2498 part2499) (join part2500 part2501)) (join (join part2502 part2503) (join part2504 part2505))))) (join (join (join (join part2506 (join part2507 part2508)) (join (join part2512 part2516) (join part2517 part2518))) (join (join (join part2519 part2520) (join part2521 part2522)) (join (join part2523 part2527) (join part2528 part2529)))) (join (join (join (join part2530 part2531) (join part2532 part2536)) (join (join part2540 part2544) (join part2548 part2552))) (join (join (join part2553 part2554) (join part2555 part2556)) (join (join part2557 part2558) (join part2559 part2560))))))

private theorem part2562 : All ok 46 47 :=
  single ok 46 (fresh 46 (expand 6 (state 46) (by decide +kernel) part2561))

set_option maxRecDepth 8192 in
private theorem part2563 : All (children 6 (state 47)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2564 : All (children 6 (state 47)) 46 80 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2565 : All (children 6 (state 47)) 80 144 :=
  from_batch (by decide +kernel)

private theorem part2566 : All (children 6 (state 47)) 0 144 :=
  (join part2563 (join part2564 part2565))

private theorem part2567 : All ok 47 48 :=
  single ok 47 (fresh 47 (expand 6 (state 47) (by decide +kernel) part2566))

set_option maxRecDepth 8192 in
private theorem part2568 : All ok 48 99 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2569 : All (children 6 (state 99)) 0 16 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2570 : All (children 6 (state 99)) 16 37 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2571 : All (children 6 (state 99)) 37 46 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2572 : All (children 6 (state 99)) 46 65 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2573 : All (children 6 (state 99)) 65 71 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2574 : All (children 6 (state 99)) 71 82 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2575 : All (children 6 (state 99)) 82 114 :=
  from_batch (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem part2576 : All (children 6 (state 99)) 114 144 :=
  from_batch (by decide +kernel)

private theorem part2577 : All (children 6 (state 99)) 0 144 :=
  (join (join (join part2569 part2570) (join part2571 part2572)) (join (join part2573 part2574) (join part2575 part2576)))

private theorem part2578 : All ok 99 100 :=
  single ok 99 (fresh 99 (expand 6 (state 99) (by decide +kernel) part2577))

set_option maxRecDepth 8192 in
private theorem part2579 : All ok 100 144 :=
  from_batch (by decide +kernel)

private theorem part2580 : All ok 0 144 :=
  (join (join (join part1186 part1296) (join part2383 part2384)) (join (join part2562 part2567) (join part2568 (join part2578 part2579))))

theorem all_ok : All ok 0 144 := part2580

end StickCert

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1.H1 :=
  StickCert.goal StickCert.all_ok
