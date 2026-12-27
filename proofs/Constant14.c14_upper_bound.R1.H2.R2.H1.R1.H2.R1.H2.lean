import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Internal consistency from K230 nonhalting, with definable orbits, stacks and arithmetic.
Machine and register program due to Elliot Glazer. The simulation uses internal lengths
throughout, except for a finite initial trace from the standard blank tape. -/
-- Credit: @oneski
-- Credit: @GusEllerm
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R2.H1.lean (via LTS Wiki)

section
-- KExternal
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L4-L2869 (via LTS Wiki)
-- Credit: @bigdegenenergy
namespace C14External
namespace K230
open Relation

def hx : ℕ := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b

def wd (q : ℕ) (b : Bool) : ℕ := (hx >>> (10 * (2 * q + cond b 1 0))) % 1024
def nx (q : ℕ) (b : Bool) : ℕ := wd q b / 4
def wr (q : ℕ) (b : Bool) : Bool := Nat.beq (wd q b / 2 % 2) 1
def mv (q : ℕ) (b : Bool) : Bool := Nat.beq (wd q b % 2) 1

def bf (b : Bool) : Fin 2 := cond b 1 0

def tp (l r : List Bool) : ℤ → Fin 2
  | .ofNat n => bf (r.getD n false)
  | .negSucc n => bf (l.getD n false)

open Turing in
def stp (c : Fin 231 × (ℤ → Fin 2)) : Option (Fin 231 × (ℤ → Fin 2)) :=
  let table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir := fun q b =>
    let w := (hx >>> (10 * (2 * q.val + b.val))) % 1024
    (Fin.ofNat 231 (w / 4), Fin.ofNat 2 (w / 2), if w % 2 = 0 then .left else .right)
  if h : c.1.val < 230 then
    let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)
    let offset : ℤ := match dir with | .left => -1 | .right => 1
    some (target, fun i => Function.update c.2 0 written (i + offset))
  else none

abbrev Cn := Fin 231 × (ℤ → Fin 2)

def C (q : ℕ) (l r : List Bool) : Cn := (Fin.ofNat 231 q, tp l r)
def Z (q : ℕ) : List Bool → List Bool → Cn
  | [], r => C q [] (false :: r)
  | x :: l, r => C q l (x :: r)

theorem Z_cons (q x l r) : Z q (x :: l) r = C q l (x :: r) := rfl
theorem Z_nil (q r) : Z q [] r = C q [] (false :: r) := rfl

theorem C_nil_r (q l) : C q l [] = C q l [false] := by
  unfold C; congr 1; funext i
  rcases i with n | n
  · cases n <;> simp [tp]
  · rfl

def Rs (c d : Cn) : Prop := stp c = some d
abbrev Rt := ReflTransGen Rs
abbrev Rp := TransGen Rs

theorem bf_ofNat (w : ℕ) : Fin.ofNat 2 (w / 2) = bf (Nat.beq (w / 2 % 2) 1) := by
  rcases Nat.mod_two_eq_zero_or_one (w / 2) with h | h
  · rw [h]; apply Fin.ext; simp [bf, h]; rfl
  · rw [h]; apply Fin.ext; simp [bf, h]; try rfl

theorem bf_val (b : Bool) : (bf b).val = cond b 1 0 := by cases b <;> rfl

theorem step_R {q : ℕ} {b : Bool} (hq : q < 230) (hm : mv q b = true) (l r : List Bool) :
    Rs (C q l (b :: r)) (C (nx q b) (wr q b :: l) r) := by
  have hv : (Fin.ofNat 231 q).val = q := by simp; omega
  unfold Rs stp C
  simp only [hv, hq, dif_pos]
  have h0 : tp l (b :: r) 0 = bf b := rfl
  have hm' : ¬ ((hx >>> (10 * (2 * q + cond b 1 0))) % 1024 % 2 = 0) := by
    have := Nat.eq_of_beq_eq_true hm; unfold wd at this; omega
  simp only [h0, bf_val, if_neg hm', bf_ofNat]
  congr 2
  funext i
  rcases i with n | n
  · have : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    simp only [this]
    rw [Function.update_of_ne (by simp; omega)]
    simp [tp]
  · cases n with
    | zero =>
      have : (Int.negSucc 0 + 1 : ℤ) = 0 := rfl
      simp only [this, Function.update_self]; simp [tp]; rfl
    | succ n =>
      have : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := rfl
      simp only [this]
      rw [Function.update_of_ne (by simp)]
      simp [tp]

theorem step_L {q : ℕ} {b : Bool} (hq : q < 230) (hm : mv q b = false) (l r : List Bool) :
    Rs (C q l (b :: r)) (Z (nx q b) l (wr q b :: r)) := by
  have hv : (Fin.ofNat 231 q).val = q := by simp; omega
  have key : ∀ x l', (∀ n, l.getD n false = (x :: l').getD n false) →
      Rs (C q l (b :: r)) (C (nx q b) l' (x :: wr q b :: r)) := by
    intro x l' hl
    unfold Rs stp C
    simp only [hv, hq, dif_pos]
    have h0 : tp l (b :: r) 0 = bf b := rfl
    have hm' : ((hx >>> (10 * (2 * q + cond b 1 0))) % 1024 % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one (wd q b) with h | h
      · exact h
      · exfalso; unfold mv at hm; rw [h] at hm; simp at hm
    simp only [h0, bf_val, if_pos hm', bf_ofNat]
    congr 2
    funext i
    rcases i with n | n
    · rcases n with _ | _ | n
      · have : (Int.ofNat 0 + -1 : ℤ) = Int.negSucc 0 := rfl
        simp only [this]
        rw [Function.update_of_ne (by simp)]
        have := hl 0
        simp only [tp, this]; rfl
      · have : (Int.ofNat (0 + 1) + -1 : ℤ) = 0 := rfl
        simp only [this, Function.update_self]; simp [tp]; rfl
      · have : (Int.ofNat (n + 1 + 1) + -1 : ℤ) = Int.ofNat (n + 1) := by simp
        simp only [this]
        rw [Function.update_of_ne (by simp; omega)]
        simp [tp]
    · have : (Int.negSucc n + -1 : ℤ) = Int.negSucc (n + 1) := by omega
      simp only [this]
      rw [Function.update_of_ne (by simp)]
      have := hl (n + 1)
      simp only [tp, this]; simp
  cases l with
  | nil => exact key false [] (by intro n; cases n <;> simp)
  | cons x l => exact key x l (fun _ => rfl)

theorem tp_pad (l r : List Bool) (n : ℕ) : tp (l ++ List.replicate n false) r = tp l r := by
  funext i
  rcases i with k | k
  · rfl
  · simp only [tp]; congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (by omega)]
      split <;> rfl

theorem C_pad (q l r n) : C q (l ++ List.replicate n false) r = C q l r := by
  unfold C; rw [tp_pad]

/-- transition facts -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L148-L148 (via LTS Wiki)
def TR (q : ℕ) (b w : Bool) (q' : ℕ) : Prop := q < 230 ∧ mv q b = true ∧ wr q b = w ∧ nx q b = q'
def TL (q : ℕ) (b w : Bool) (q' : ℕ) : Prop := q < 230 ∧ mv q b = false ∧ wr q b = w ∧ nx q b = q'
instance (q b w q') : Decidable (TR q b w q') := by unfold TR; infer_instance
instance (q b w q') : Decidable (TL q b w q') := by unfold TL; infer_instance

theorem sR1 {q b w q'} (h : TR q b w q') (l r) : Rs (C q l (b :: r)) (C q' (w :: l) r) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h; exact step_R h1 h2 l r
theorem sL1 {q b w q'} (h : TL q b w q') (l r) : Rs (C q l (b :: r)) (Z q' l (w :: r)) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h; exact step_L h1 h2 l r

theorem goR {q b w q'} (h : TR q b w q') {l r X} (k : Rt (C q' (w :: l) r) X) :
    Rt (C q l (b :: r)) X := .head (sR1 h l r) k
theorem goL {q b w q'} (h : TL q b w q') {l r X} (k : Rt (Z q' l (w :: r)) X) :
    Rt (C q l (b :: r)) X := .head (sL1 h l r) k

abbrev rp (n : ℕ) (b : Bool) := List.replicate n b
abbrev Cf := Bool × ℕ × List Bool × List Bool
def cf (c : Cf) (L R : List Bool) : Cn :=
  cond c.1 (Z c.2.1 (c.2.2.1 ++ L) (c.2.2.2 ++ R)) (C c.2.1 (c.2.2.1 ++ L) (c.2.2.2 ++ R))

def sx : Cf → Option Cf
  | (true, q, a :: l, r) => some (false, q, l, a :: r)
  | (true, _, [], _) => none
  | (false, q, l, b :: r) =>
    bif Nat.blt q 230 then
      (bif mv q b then some (false, nx q b, wr q b :: l, r) else some (true, nx q b, l, wr q b :: r))
    else none
  | (false, _, _, []) => none

def reach : ℕ → Cf → Cf → Bool
  | 0, c, t => decide (c = t)
  | n + 1, c, t => if c = t then true else match sx c with
    | some d => reach n d t
    | none => false

def fine : ℕ → List Bool → Prop
  | _, [] => True
  | _, true :: l => fine 0 l
  | k, false :: l => k + 1 < 8 ∧ fine (k + 1) l
def fine1 : List Bool → Prop
  | [] => True
  | true :: l => fine 0 l
  | false :: l => fine1 l

theorem fine_mono : ∀ (l : List Bool) {j k : ℕ}, j ≤ k → fine k l → fine j l
  | [], _, _, _, _ => trivial
  | true :: _, _, _, _, h => h
  | false :: l, j, k, hjk, h => ⟨by have := h.1; omega, fine_mono l (by omega) h.2⟩
theorem fine_fine1 : ∀ (l : List Bool) {k : ℕ}, fine k l → fine1 l
  | [], _, _ => trivial
  | true :: _, _, h => h
  | false :: l, _, h => fine_fine1 l h.2
theorem fine_app : ∀ (a l : List Bool) {k : ℕ}, fine k (a ++ l) → fine 0 l
  | [], l, _, h => fine_mono l (by omega) h
  | true :: a, l, _, h => fine_app a l h
  | false :: a, l, _, h => fine_app a l h.2
def cz (k : ℕ) : ℕ := [2, 3, 5, 9, 15, 23, 34, 50].getD k 0
theorem cz_true : ∀ k < 8, TL (cz k) true true 2 := by decide +kernel
theorem cz_false : ∀ k < 7, TL (cz k) false false (cz (k + 1)) := by decide +kernel
def incr : List Bool → List Bool
  | [] => []
  | false :: l => true :: l
  | true :: l => false :: incr l

theorem incr_length : ∀ l, (incr l).length = l.length
  | [] => rfl
  | false :: _ => rfl
  | true :: l => by simp [incr, incr_length l]
def sR : List ℕ → List Bool
  | [] => []
  | v :: vs => false :: true :: (rp v true ++ sR vs)
def sk (r : ℕ) : ℕ := [51, 36, 25, 48, 32, 33, 22, 55, 60].getD r 0

theorem sk_self : ∀ r < 9, TR (sk r) true true (sk r) := by decide +kernel
theorem sk_next : ∀ r < 8, TR (sk (r + 1)) false false (sk r) := by decide +kernel
inductive E | N (n : ℕ) | I (r : ℕ) | D (r : ℕ) | B (k : ℕ) | K (k : ℕ) | H
  deriving DecidableEq

def ndl : List (E × E) := [
  ((.D 8), (.B 1)),
  ((.I 6), (.K 3)),
  ((.I 8), (.N 1)),
  ((.D 0), (.N 2)),
  ((.D 6), (.K 2)),
  ((.I 0), (.N 4)),
  ((.N 3), (.N 5)),
  ((.N 0), (.N 6)),
  ((.D 6), (.B 1)),
  ((.I 6), (.K 2)),
  ((.D 7), (.N 9)),
  ((.N 8), (.N 10)),
  ((.N 11), (.K 3)),
  ((.I 7), (.N 12)),
  ((.D 8), (.N 13)),
  ((.I 8), (.K 2)),
  ((.D 7), (.N 15)),
  ((.N 14), (.N 16)),
  ((.I 3), (.K 2)),
  ((.D 6), (.N 18)),
  ((.N 17), (.N 19)),
  ((.I 4), (.K 2)),
  ((.D 6), (.N 21)),
  ((.N 17), (.N 22)),
  ((.D 1), (.N 9)),
  ((.I 1), (.K 2)),
  ((.D 2), (.N 25)),
  ((.I 7), (.N 1)),
  ((.D 1), (.N 27)),
  ((.D 6), (.N 25)),
  ((.I 7), (.N 29)),
  ((.N 30), (.K 3)),
  ((.D 6), (.N 31)),
  ((.N 28), (.N 32)),
  ((.I 2), (.K 2)),
  ((.D 7), (.N 34)),
  ((.N 33), (.N 35)),
  ((.N 26), (.N 36)),
  ((.N 24), (.N 37)),
  ((.I 1), (.N 1)),
  ((.D 4), (.N 39)),
  ((.N 40), (.N 22)),
  ((.D 5), (.N 39)),
  ((.I 5), (.K 2)),
  ((.D 6), (.N 43)),
  ((.N 42), (.N 44)),
  ((.N 38), (.N 45)),
  ((.N 41), (.N 46)),
  ((.N 38), (.N 47)),
  ((.D 2), (.N 13)),
  ((.N 49), (.N 35)),
  ((.I 1), (.I 1)),
  ((.N 51), (.N 51)),
  ((.N 52), (.K 2)),
  ((.D 7), (.N 53)),
  ((.N 33), (.N 54)),
  ((.N 50), (.N 55)),
  ((.N 56), (.N 51)),
  ((.N 48), (.N 57)),
  ((.N 17), (.N 44)),
  ((.D 3), (.N 39)),
  ((.N 60), (.N 19)),
  ((.N 38), (.N 61)),
  ((.N 62), (.N 38)),
  ((.N 17), (.N 29)),
  ((.N 64), (.N 56)),
  ((.N 63), (.N 65)),
  ((.N 38), (.N 41)),
  ((.N 67), (.N 56)),
  ((.N 66), (.N 68)),
  ((.N 59), (.N 69)),
  ((.N 67), (.N 62)),
  ((.N 71), (.N 56)),
  ((.N 46), (.N 62)),
  ((.N 56), (.N 56)),
  ((.N 73), (.N 74)),
  ((.N 56), (.I 1)),
  ((.N 67), (.N 76)),
  ((.N 62), (.N 77)),
  ((.N 63), (.N 45)),
  ((.N 79), (.N 76)),
  ((.N 51), (.N 80)),
  ((.N 78), (.N 81)),
  ((.N 56), (.N 82)),
  ((.N 75), (.N 83)),
  ((.N 72), (.N 84)),
  ((.N 70), (.N 85)),
  ((.N 58), (.I 1)),
  ((.N 74), (.N 67)),
  ((.N 87), (.N 88)),
  ((.N 51), (.N 89)),
  ((.N 71), (.N 57)),
  ((.N 38), (.I 1)),
  ((.N 92), (.N 56)),
  ((.N 57), (.N 93)),
  ((.N 93), (.N 94)),
  ((.N 95), (.N 62)),
  ((.N 91), (.N 96)),
  ((.N 90), (.N 97)),
  ((.N 48), (.N 76)),
  ((.N 88), (.N 73)),
  ((.N 99), (.N 100)),
  ((.N 57), (.N 56)),
  ((.N 102), (.N 87)),
  ((.N 91), (.N 103)),
  ((.N 46), (.N 104)),
  ((.N 78), (.N 80)),
  ((.N 106), (.N 100)),
  ((.N 105), (.N 107)),
  ((.N 51), (.N 108)),
  ((.N 56), (.N 57)),
  ((.N 109), (.N 110)),
  ((.N 102), (.N 111)),
  ((.N 101), (.N 112)),
  ((.N 83), (.N 113)),
  ((.N 91), (.N 88)),
  ((.N 58), (.N 115)),
  ((.N 87), (.N 96)),
  ((.N 116), (.N 117)),
  ((.N 114), (.N 118)),
  ((.N 98), (.N 119)),
  ((.N 73), (.N 76)),
  ((.N 62), (.N 121)),
  ((.N 46), (.N 121)),
  ((.N 123), (.N 71)),
  ((.N 56), (.N 124)),
  ((.N 71), (.N 106)),
  ((.N 73), (.N 73)),
  ((.N 127), (.N 121)),
  ((.N 110), (.N 128)),
  ((.N 56), (.N 93)),
  ((.N 93), (.N 130)),
  ((.N 131), (.N 95)),
  ((.N 129), (.N 132)),
  ((.N 126), (.N 133)),
  ((.N 125), (.N 134)),
  ((.N 110), (.N 132)),
  ((.N 136), (.N 136)),
  ((.N 110), (.N 137)),
  ((.N 135), (.N 138)),
  ((.N 122), (.N 139)),
  ((.N 99), (.N 103)),
  ((.N 62), (.N 141)),
  ((.N 99), (.N 142)),
  ((.N 62), (.N 87)),
  ((.D 3), (.N 27)),
  ((.N 131), (.N 145)),
  ((.N 131), (.N 146)),
  ((.N 102), (.N 147)),
  ((.N 144), (.N 148)),
  ((.D 5), (.K 2)),
  ((.N 44), (.I 5)),
  ((.N 150), (.N 151)),
  ((.D 6), (.N 152)),
  ((.D 5), (.K 1)),
  ((.N 154), (.B 1)),
  ((.D 5), (.N 155)),
  ((.N 153), (.N 156)),
  ((.D 1), (.K 1)),
  ((.N 157), (.N 158)),
  ((.D 4), (.N 43)),
  ((.N 10), (.N 160)),
  ((.N 159), (.N 161)),
  ((.N 162), (.N 159)),
  ((.N 149), (.N 163)),
  ((.N 143), (.N 164)),
  ((.N 140), (.N 165)),
  ((.N 120), (.N 166)),
  ((.N 86), (.N 167)),
  ((.N 58), (.N 168)),
  ((.N 169), (.B 1)),
  ((.D 3), (.N 170)),
  ((.N 157), (.H)),
  ((.N 50), (.N 44)),
  ((.N 172), (.N 173)),
  ((.I 6), (.N 174)),
  ((.N 171), (.N 175)),
  ((.N 176), (.B 1)),
  ((.D 3), (.N 177)),
  ((.N 178), (.N 46)),
  ((.N 179), (.B 1)),
  ((.D 3), (.N 180)),
  ((.N 68), (.N 24)),
  ((.N 157), (.N 67)),
  ((.N 182), (.N 183)),
  ((.N 181), (.N 184)),
  ((.N 23), (.N 185)),
  ((.N 20), (.N 186)),
  ((.N 7), (.N 187))]

def infl : List (ℕ × List Bool × ℕ × ℕ) := [
  (27, [false], 2, 2),
  (62, [true, true], 37, 0),
  (138, [true, false], 4, 0),
  (127, [false], 3, 1),
  (13, [true], 4, 0),
  (8, [true], 3, 0),
  (110, [], 2, 0),
  (95, [], 1, 1),
  (108, [false], 35, 2),
  (42, [true], 36, 0),
  (109, [], 35, 1),
  (93, [], 34, 1),
  (83, [true, true], 33, 0),
  (73, [true], 32, 0),
  (123, [false], 21, 5),
  (138, [true, true], 22, 0),
  (124, [true], 21, 0),
  (104, [], 20, 4),
  (141, [true], 31, 0),
  (128, [], 30, 0),
  (111, [], 2, 1),
  (126, [true], 32, 0),
  (107, [], 31, 0),
  (92, [], 3, 1),
  (28, [], 32, 5),
  (57, [true], 39, 0),
  (43, [false], 33, 1),
  (79, [true], 36, 0),
  (70, [], 35, 2),
  (81, [true], 38, 0),
  (91, [], 37, 1),
  (80, [true, true], 36, 0),
  (71, [true], 35, 0),
  (58, [], 34, 1),
  (72, [true], 35, 0),
  (59, [], 34, 0),
  (44, [], 33, 0),
  (29, [], 32, 0),
  (19, [], 31, 4),
  (46, [true], 33, 0),
  (130, [false], 31, 2),
  (114, [], 30, 1),
  (30, [], 32, 1),
  (47, [true], 33, 0),
  (31, [], 32, 1),
  (20, [], 31, 0),
  (12, [], 30, 3),
  (65, [], 29, 0),
  (85, [], 28, 3),
  (72, [false, false], 31, 5),
  (105, [false], 30, 4),
  (99, [], 34, 4),
  (160, [], 33, 1),
  (139, [true], 32, 0),
  (125, [], 31, 0),
  (106, [], 30, 0),
  (90, [], 29, 3),
  (86, [], 28, 2),
  (76, [], 27, 2),
  (69, [false], 16, 3),
  (194, [false], 30, 1),
  (179, [], 29, 0),
  (166, [], 28, 3),
  (165, [], 27, 2),
  (89, [], 19, 1),
  (78, [], 18, 0),
  (145, [], 17, 1),
  (98, [], 27, 3),
  (146, [], 17, 2),
  (131, [], 16, 0),
  (115, [], 15, 2),
  (147, [], 26, 2),
  (132, [false], 16, 1),
  (149, [], 25, 2),
  (150, [], 26, 2),
  (201, [], 17, 1),
  (175, [true], 27, 0),
  (188, [true], 26, 0),
  (177, [], 25, 2),
  (188, [false], 26, 1),
  (176, [], 25, 0),
  (181, [], 20, 0),
  (168, [], 19, 0),
  (151, [], 18, 2),
  (202, [], 16, 0),
  (203, [], 15, 0),
  (204, [], 14, 1),
  (182, [], 26, 1),
  (183, [], 25, 1),
  (134, [], 18, 0),
  (205, [], 17, 3),
  (186, [], 25, 1),
  (175, [false], 25, 3),
  (184, [], 24, 2),
  (153, [true], 23, 0),
  (180, [], 22, 1),
  (199, [], 19, 0),
  (206, [], 17, 0),
  (207, [], 16, 2),
  (155, [], 20, 2),
  (171, [], 24, 0),
  (152, [], 19, 1),
  (153, [false], 26, 1),
  (173, [], 25, 0),
  (117, [], 24, 0),
  (136, [], 23, 1),
  (158, [], 24, 1),
  (154, [], 23, 0),
  (148, [], 22, 0),
  (169, [], 21, 1),
  (157, [], 22, 2),
  (170, [], 20, 0),
  (101, [], 19, 0),
  (119, [], 18, 0),
  (174, [], 17, 1),
  (187, [], 19, 0),
  (133, [], 18, 1),
  (208, [], 18, 0),
  (209, [], 17, 0),
  (210, [], 16, 0),
  (211, [], 15, 1),
  (189, [true], 23, 0),
  (212, [], 17, 2),
  (190, [], 21, 1),
  (213, [], 20, 0),
  (214, [], 19, 2),
  (215, [], 20, 1),
  (189, [false], 23, 1),
  (178, [], 22, 0),
  (216, [], 21, 1),
  (185, [], 23, 0),
  (172, [], 22, 1),
  (167, [], 21, 0),
  (217, [], 20, 0),
  (218, [], 19, 0),
  (219, [], 18, 1),
  (200, [], 20, 1),
  (220, [], 19, 0),
  (221, [], 18, 0),
  (222, [], 17, 0),
  (223, [], 16, 1),
  (118, [], 19, 0),
  (159, [], 18, 0),
  (224, [], 17, 1),
  (191, [], 19, 2),
  (194, [true], 22, 0),
  (192, [], 21, 0),
  (116, [], 20, 0),
  (100, [], 19, 0),
  (135, [], 18, 1),
  (120, [false, true], 24, 1),
  (121, [], 24, 0),
  (102, [true], 23, 0),
  (87, [], 22, 4),
  (122, [false], 24, 1),
  (103, [true, true, false], 23, 0),
  (88, [true, false], 22, 0),
  (77, [false], 21, 3),
  (122, [true], 21, 0),
  (196, [], 20, 2),
  (130, [true], 21, 0),
  (197, [], 20, 0),
  (195, [], 19, 1),
  (193, [], 18, 0),
  (225, [], 17, 0),
  (226, [], 16, 0),
  (227, [], 15, 0),
  (228, [], 14, 0),
  (229, [], 13, 0),
  (67, [], 12, 1),
  (52, [true, false], 11, 0),
  (37, [false], 10, 2),
  (68, [], 12, 1),
  (69, [true], 12, 0),
  (53, [], 11, 0),
  (38, [], 10, 0),
  (26, [], 9, 1),
  (18, [true, false], 8, 0),
  (11, [false], 7, 2),
  (7, [], 6, 1),
  (162, [true, false], 5, 0),
  (142, [false], 4, 1),
  (163, [], 5, 1),
  (164, [], 5, 0),
  (143, [], 4, 0),
  (129, [], 3, 0),
  (112, [], 2, 0),
  (96, [], 1, 0),
  (84, [], 0, 0)]
def nd (n : ℕ) : E × E := ndl.getD n (.H, .H)
def inf (n : ℕ) : ℕ × List Bool × ℕ × ℕ := infl.getD n (0, [], 0, 0)
def stt (n : ℕ) : ℕ := (inf n).1
def lbk (n : ℕ) : List Bool := (inf n).2.1
def dep (n : ℕ) : ℕ := (inf n).2.2.1
def zr (n : ℕ) : ℕ := (inf n).2.2.2
def phys (r : ℕ) : ℕ := [6, 2, 0, 4, 3, 7, 8, 5, 1].getD r 0

def strip (b : Bool) : ℕ → List Bool → List Bool
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: l => if x = b then strip b k l else strip b (k + 1) l
/-- strip inside a window -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L906-L909 (via LTS Wiki)
def sw (b : Bool) : ℕ → List Bool → Option (List Bool)
  | 0, l => some l
  | _ + 1, [] => none
  | k + 1, x :: l => if x = b then sw b k l else sw b (k + 1) l

theorem sw_strip (b : Bool) : ∀ (l : List Bool) (k : ℕ) (s L : List Bool), sw b k l = some s →
    strip b k (l ++ L) = s ++ L
  | l, 0, s, L, h => by
    have : l = s := by cases l <;> simpa [sw] using h
    subst this; cases l <;> cases L <;> rfl
  | [], k + 1, s, L, h => by simp [sw] at h
  | x :: l, k + 1, s, L, h => by
    simp only [sw] at h
    simp only [List.cons_append, strip]
    split
    · rename_i e; rw [if_pos e] at h; exact sw_strip b l k s L h
    · rename_i e; rw [if_neg e] at h; exact sw_strip b l (k + 1) s L h

theorem strip_len (b : Bool) : ∀ (l : List Bool) (k : ℕ), (strip b k l).length ≤ l.length
  | l, 0 => by cases l <;> simp [strip]
  | [], k + 1 => by simp [strip]
  | x :: l, k + 1 => by
    simp only [strip]; split
    · exact (strip_len b l k).trans (by simp)
    · exact (strip_len b l (k + 1)).trans (by simp)

def z8 := rp 8 false
def chk (n : ℕ) (b : Bool) : E → Bool
  | .N m => reach 60 (false, stt n, lbk n, [b]) (false, stt m, b :: lbk n, []) &&
      decide ((b :: lbk n).take (lbk m).length = lbk m) && decide (dep n + 1 ≤ dep m) &&
      (b || decide (zr n + 1 ≤ zr m)) && decide (m < 189)
  | .I r => decide (r < 9) &&
      reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) &&
      reach 60 (false, stt n, lbk n, b :: rp 8 true) (false, sk (phys r), false :: b :: lbk n, rp 7 true) &&
      reach 60 (false, stt n, lbk n, b :: false :: rp 7 true) (false, 64, false :: false :: b :: lbk n, rp 6 true)
  | .D r => decide (r < 9) && !b &&
      reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) &&
      reach 60 (false, stt n, lbk n, b :: rp 8 true) (false, sk (phys r), false :: b :: lbk n, rp 7 true) &&
      reach 60 (false, stt n, lbk n, b :: false :: rp 7 true) (false, 0, false :: false :: b :: lbk n, rp 6 true)
  | .B k => match sw false k (b :: lbk n) with
    | some s => reach 60 (false, stt n, lbk n, b :: z8) (true, 4, s, rp (9 + (lbk n).length - s.length) false)
        && decide (s.length ≤ 9 + (lbk n).length)
    | none => false
  | .K k => match sw true k (b :: lbk n) with
    | some s => (List.range 4).any fun i =>
        reach 60 (false, stt n, lbk n, b :: z8) (true, 1, rp i false ++ s, rp (9 + (lbk n).length - s.length - i) false)
        && decide (s.length + i ≤ 9 + (lbk n).length)
    | none => false
  | .H => true

theorem chk_all : ∀ n < 189, (chk n false (nd n).1 && chk n true (nd n).2 &&
    decide (dep n ≤ 39) && decide (zr n ≤ 5)) = true := by decide +kernel

inductive W : List Bool → E → Prop
  | root : W [] (.N 188)
  | car {l n} : W l (.N n) → W (false :: l) (nd n).1
  | cdr {l n} : W l (.N n) → W (true :: l) (nd n).2

theorem fine1b (b : Bool) {l} (h : fine 2 l) : fine 1 (b :: l) := by
  cases b with
  | true => exact fine_mono l (by omega) h
  | false => exact ⟨by omega, h⟩

theorem phys_lt : ∀ r < 9, phys r < 9 := by decide
inductive X | n | b (k : ℕ) | c (k : ℕ)
def ex : X → List Bool → List Bool
  | .n, p => incr p
  | .b k, p => incr (strip false k p)
  | .c k, p => strip true k p
/- the bootstrap, on tapes packed into numbers -/
def bw (q R : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight hx (Nat.mul (nat_lit 10) (Nat.add (Nat.mul (nat_lit 2) q)
    (Nat.mod R (nat_lit 2))))) (nat_lit 1024)
def bone (q L R : ℕ) : Option (ℕ × ℕ × ℕ) :=
  Bool.rec none
    ((fun w => Bool.rec
      (some (Nat.div w (nat_lit 4), Nat.div L (nat_lit 2),
        Nat.add (Nat.mul (nat_lit 2) (Nat.add (Nat.mul (nat_lit 2) (Nat.div R (nat_lit 2)))
          (Nat.mod (Nat.div w (nat_lit 2)) (nat_lit 2)))) (Nat.mod L (nat_lit 2))))
      (some (Nat.div w (nat_lit 4),
        Nat.add (Nat.mul (nat_lit 2) L) (Nat.mod (Nat.div w (nat_lit 2)) (nat_lit 2)),
        Nat.div R (nat_lit 2)))
      (Nat.beq (Nat.mod w (nat_lit 2)) (nat_lit 1))) (bw q R))
    (Nat.ble (Nat.succ q) (nat_lit 230))
def brun (n : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ) :=
  Nat.rec bone (fun _ ih q L R =>
    Option.rec none (fun c => Prod.rec (fun q c => Prod.rec (fun L R => ih q L R) c) c) (ih q L R)) n

def nt (L R : ℕ) : ℤ → Fin 2
  | .ofNat n => bf (R.testBit n)
  | .negSucc n => bf (L.testBit n)
def Nc (q L R : ℕ) : Cn := (Fin.ofNat 231 q, nt L R)
def ofL : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * ofL l + b.toNat

theorem ofL_tb : ∀ (l : List Bool) (n : ℕ), (ofL l).testBit n = l.getD n false
  | [], n => by simp [ofL]
  | b :: l, 0 => by cases b <;> simp [ofL, Nat.testBit_zero]
  | b :: l, n + 1 => by
    rw [Nat.testBit_succ, show ofL (b :: l) / 2 = ofL l by cases b <;> simp [ofL]; omega, ofL_tb l n]
    simp

theorem ofL_surj (n : ℕ) : ∃ l, ofL l = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact ⟨[], rfl⟩
    · obtain ⟨l, hl⟩ := ih (n / 2) (by omega)
      refine ⟨Nat.beq (n % 2) 1 :: l, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · rw [e]; show 2 * ofL l + 0 = n; omega
      · rw [e]; show 2 * ofL l + 1 = n; omega

theorem Nc_ofL (q l r) : Nc q (ofL l) (ofL r) = C q l r := by
  unfold Nc C; congr 1; funext i
  rcases i with n | n <;> simp only [nt, tp, ofL_tb]

theorem bone_sound {q L R q' L' R'} (h : bone q L R = some (q', L', R')) :
    Rs (Nc q L R) (Nc q' L' R') := by
  obtain ⟨l, rfl⟩ := ofL_surj L
  obtain ⟨r, hr⟩ := ofL_surj (R / 2)
  obtain ⟨b, hb⟩ : ∃ b : Bool, R % 2 = b.toNat := by
    rcases Nat.mod_two_eq_zero_or_one R with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  have hR : R = ofL (b :: r) := by simp only [ofL, hr, ← hb]; omega
  have hw : bw q R = wd q b := by
    show (hx >>> (10 * (2 * q + R % 2))) % 1024 = _
    rw [hb]; cases b <;> rfl
  have hw2 : wd q b / 2 % 2 = (wr q b).toNat := by
    unfold wr; rcases Nat.mod_two_eq_zero_or_one (wd q b / 2) with e | e <;> rw [e] <;> rfl
  unfold bone at h
  rw [hw] at h
  cases hq : Nat.ble (Nat.succ q) 230 with
  | false => rw [hq] at h; simp at h
  | true =>
    have hq' : q < 230 := Nat.le_of_ble_eq_true hq
    rw [hq] at h
    cases hm : Nat.beq (Nat.mod (wd q b) 2) 1 with
    | true =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := step_R hq' (b := b) hm l r
      rw [← Nc_ofL, ← Nc_ofL, ← hR] at h1
      simp only [ofL, hr, ← hw2] at h1
      exact h1
    | false =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 := step_L hq' (b := b) hm l r
      have h2 : ∃ x l', Z (nx q b) l (wr q b :: r) = C (nx q b) l' (x :: wr q b :: r) ∧
          ofL l / 2 = ofL l' ∧ ofL l % 2 = x.toNat := by
        cases l with
        | nil => exact ⟨false, [], rfl, rfl, rfl⟩
        | cons x l => exact ⟨x, l, rfl, by cases x <;> simp [ofL]; omega,
            by cases x <;> simp [ofL]⟩
      obtain ⟨x, l', e1, e2, e3⟩ := h2
      rw [e1, ← Nc_ofL, ← Nc_ofL, ← hR, ← e2] at h1
      simp only [ofL, hr, ← hw2, ← e3] at h1
      exact h1

theorem brun_sound : ∀ (n : ℕ) {q L R q' L' R'}, brun n q L R = some (q', L', R') →
    Rt (Nc q L R) (Nc q' L' R')
  | 0, _, _, _, _, _, _, h => .single (bone_sound h)
  | n + 1, q, L, R, q', L', R', h => by
    have e : brun (n + 1) q L R = Option.rec none
      (fun c => Prod.rec (fun q c => Prod.rec (fun L R => brun n q L R) c) c) (brun n q L R) := rfl
    rw [e] at h
    cases h1 : brun n q L R with
    | none => rw [h1] at h; simp at h
    | some c =>
      obtain ⟨q1, L1, R1⟩ := c
      rw [h1] at h
      exact (brun_sound n h1).trans (brun_sound n h)

def bootR : List Bool := rp 181 false ++ true :: sR ([0, 0, 0, 3, 0, 0, 3, 0, 0] ++ List.replicate 167 1)

-- Each checkpoint advances by a power of two machine steps.
-- The final shorter blocks consume the binary remainder.

theorem bootPart0 : Rt (Nc 0 0 0) (Nc 1 0x17 0x36db6db6db6db6db6db57abaea00000000) :=
  brun_sound 15 (by decide +kernel)

theorem bootPart1 : Rt (Nc 0 0 0) (Nc 2 0x1f30ff 0x36db6db6db6db6db6db6db6db6db6db6db75eebd2bffffffff) :=
  bootPart0.trans (brun_sound 15 (by decide +kernel))

theorem bootPart2 : Rt (Nc 0 0 0) (Nc 0 0x1f3d9ffffffffffffd5ff7aff7ab6db6d 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6) :=
  bootPart1.trans (brun_sound 15 (by decide +kernel))

theorem bootPart3 : Rt (Nc 0 0 0) (Nc 0 0x1f3d9ffffffffffffff57fffffffdeb7ab6db6db6db6db6db6db6db6db6db6db6db6db6db6db6 0x36db6db6db6db6db6db6db6d) :=
  bootPart2.trans (brun_sound 15 (by decide +kernel))

theorem bootPart4 : Rt (Nc 0 0 0) (Nc 66 0x7d1ffffffffffffffffffea 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbffd7abdffffff) :=
  bootPart3.trans (brun_sound 15 (by decide +kernel))

theorem bootPart5 : Rt (Nc 0 0 0) (Nc 2 0x7dbfffffffffffffffffffff 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffd7abdffeaf) :=
  bootPart4.trans (brun_sound 15 (by decide +kernel))

theorem bootPart6 : Rt (Nc 0 0 0) (Nc 1 0x1f800 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffffffff5eaf5500000000000000000000000) :=
  bootPart5.trans (brun_sound 15 (by decide +kernel))

theorem bootPart7 : Rt (Nc 0 0 0) (Nc 2 0x1f99ffffffff 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db7fffffeffef57aafffffffffffffffffff) :=
  bootPart6.trans (brun_sound 15 (by decide +kernel))

theorem bootPart8 : Rt (Nc 0 0 0) (Nc 1 0x1f9b000000000000000000 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dfffefffffbd5eaa00000000000) :=
  bootPart7.trans (brun_sound 15 (by decide +kernel))

theorem bootPart9 : Rt (Nc 0 0 0) (Nc 2 0x1f98fffffffffffffffff 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dbf3fffffff7abd57ffffffffffffff) :=
  bootPart8.trans (brun_sound 15 (by decide +kernel))

theorem bootPart10 : Rt (Nc 0 0 0) (Nc 137 0x1fb 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fffffffbd5eabffffffffffffffffffffffffffffffffffc) :=
  bootPart9.trans (brun_sound 15 (by decide +kernel))

theorem bootPart11 : Rt (Nc 0 0 0) (Nc 54 0x1fb0ffffffffffffffffffffffffffffffff 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d7fdeaf55ffffffff) :=
  bootPart10.trans (brun_sound 15 (by decide +kernel))

theorem bootPart12 : Rt (Nc 0 0 0) (Nc 1 0x7ed0000000000000000000000000000000000 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db5ef57aa80000000) :=
  bootPart11.trans (brun_sound 13 (by decide +kernel))

theorem bootPart13 : Rt (Nc 0 0 0) (Nc 2 0x7ec7fffffffffffffffffffff 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db53d5eabffffffffffffffffffff) :=
  bootPart12.trans (brun_sound 12 (by decide +kernel))

theorem bootPart14 : Rt (Nc 0 0 0) (Nc 97 0x7ec3fffffffffffffffffffff 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd57ffffffffffffffffffff) :=
  bootPart13.trans (brun_sound 11 (by decide +kernel))

theorem bootPart15 : Rt (Nc 0 0 0) (Nc 6 0x20000000 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf5500000000000000000000000000000000000000) :=
  bootPart14.trans (brun_sound 9 (by decide +kernel))

theorem bootPart16 : Rt (Nc 0 0 0) (Nc 1 0x80000000000000000000 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd540000000000000000000000000) :=
  bootPart15.trans (brun_sound 8 (by decide +kernel))

theorem bootPart17 : Rt (Nc 0 0 0) (Nc 1 0x8000 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd5400000000000000000000000000000000000000000) :=
  bootPart16.trans (brun_sound 6 (by decide +kernel))

theorem bootPart18 : Rt (Nc 0 0 0) (Nc 75 0x0 0x36db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6d5eaf550000000000000000000000000000000000000000000004) :=
  bootPart17.trans (brun_sound 5 (by decide +kernel))

theorem bootPart19 : Rt (Nc 0 0 0) (Nc 75 0x0 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db57abd54000000000000000000000000000000000000000000001) :=
  bootPart18.trans (brun_sound 1 (by decide +kernel))

theorem bootPart20 : Rt (Nc 0 0 0) (Nc 84 0x1 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabd5eaa000000000000000000000000000000000000000000000) :=
  bootPart19.trans (brun_sound 0 (by decide +kernel))

theorem bootR_eq : ofL bootR = 0x6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6dabd5eaa000000000000000000000000000000000000000000000 := by decide +kernel
theorem boot : Rt ((0, fun _ => 0) : Cn) (C 84 [true] bootR) := by
  have e0 : ((0, fun _ => 0) : Cn) = Nc 0 0 0 := by
    unfold Nc; congr 1; funext i; rcases i with n | n <;> simp [nt, bf]
  rw [e0]
  rw [← Nc_ofL, bootR_eq]
  exact bootPart20

end K230
end C14External
end

section
-- RegZF
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L1-L1001 (via LTS Wiki)
namespace RegZF
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h; rw [ev_all] at h; intro x
  have hx := h x; rw [ev_exs] at hx; obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h; rw [ev_all] at h; intro x hx
  have h1 := h x; rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩; rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin; exact hmin

lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3; refine ⟨Y, fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {x y : V} (hxy : mem x y) :
    ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩; rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

lemma exists_insert {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (a A : V) :
    ∃ B : V, ∀ z : V, mem z B ↔ z = a ∨ mem z A := by
  obtain ⟨s, hs⟩ := zf_pair hZF a a
  obtain ⟨d, hd⟩ := zf_pair hZF s A
  obtain ⟨B, hB⟩ := zf_union hZF d
  refine ⟨B, fun z => ?_⟩; rw [hB]
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzA)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩

end RegZF
end

section
-- RegDefs
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean#L1-L148 (via LTS Wiki)
namespace RegDefs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
open C14Cert (exEv)
open scoped Classical

/-- Glazer's 230-state machine. -/
lemma exTab : ∃ M : Machine (Fin 2) (Fin 230), M = fun q b =>
    let w := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b >>> (10 * (2 * q.val + b.val)) % 1024
    some (if h : w / 4 % 231 < 230 then some ⟨_, h⟩ else none,
      .write (Fin.ofNat 2 (w / 2)) (if w % 2 = 0 then .left else .right)) := ⟨_, rfl⟩

/-- The natural numbers of a structure: the elements of each inductive set. -/
lemma exN : ∃ N : ∀ {V : Type}, (V → V → Prop) → V → Prop, ∀ {V : Type} (m : V → V → Prop) (x : V),
    N m x ↔ ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I :=
  ⟨fun m x => ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I, fun _ _ => Iff.rfl⟩

/-- The calculus. `g 0`, `g 1`, `g 2`, `g 3` are the codes of implication, membership, quantification and
equality, and `D` is the class of the derivable codes. Variables are arbitrary numbers. -/
lemma exCal : ∃ C : ∀ {W : Type}, (W → W → Prop) → (Fin 4 → W → W → W) → (W → Prop) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (g : Fin 4 → W → W → W) (D : W → Prop), C lt g D ↔
      ∃ o, (∀ x, ¬ lt x o) ∧
        (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨ (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) ∧
        (∀ x, ∃ i a b, g i a b = x) ∧
        let im := g 0; let el := g 1; let al := g 2; let eq := g 3
        let f := el o o; let n := fun x => im x f
        let an := fun x y => n (im x (n y)); let ex := fun v x => n (al v (n x))
        D o ∧ ¬ D f ∧ (∀ a b, D (im a b) → D a → D b) ∧ (∀ a b, D b → D (al a b)) ∧
        (∀ a b, D (n (al a (n (eq a b))))) ∧
        (∀ a b c, D (im (al a (im b c)) (im (al a b) (al a c)))) ∧
        (∀ a b c, D (im (eq a b) (im (el c a) (el c b)))) ∧
        (∀ a b c, D (im (al a (al b c)) (al b (al a c)))) ∧
        (∀ a b c, D (im (eq c a) (im (el c b) (el a b)))) ∧
        (∀ a c, D (im (n (al a (n (al a c)))) c)) ∧
        (∀ a b c, D (im (eq c a) (im (eq c b) (eq a b)))) ∧
        (∀ a b c u, D (im (im (im c u) a) (im (im a c) (im b c)))) ∧
        ∀ a b c, c ≠ a → c ≠ b → D (an (ex c (an (im c (el b c)) (al b (im (el b c) (ex a (an c (al a (im (al c (im (el c a) (el c b)))
          (al b (im c (ex b (an c (el b c)))))))))))))
          (an (im (el a b) (al c (el a b))) (im (eq a b) (al c (eq a b))))) :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

/-- The register program. `Q n t w a b p` says that the machine reaches the top of the main loop with
the plan counter `n`, the current formula `t`, the stack `w`, the registers `a`, `b` and the plan `p`. -/
lemma exReg : ∃ C : ∀ {W : Type}, (W → W → Prop) → (Fin 4 → W → W → W) → (W → W → W) →
      (W → W → W → W → W → W → Prop) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (g : Fin 4 → W → W → W) (P : W → W → W)
      (Q : W → W → W → W → W → W → Prop), C lt g P Q ↔
      ∃ (o : W) (s : W → W), (∀ x, ¬ lt x o) ∧ (∀ x z, lt z (s x) ↔ lt z x ∨ z = x) ∧
        (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨ (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) ∧
        (∀ x, ∃ i a b, g i a b = x) ∧ (∀ z, ∃ a b, P a b = z) ∧ (∀ a b, b = P a b ∨ lt b (P a b)) ∧
        let im := g 0; let el := g 1; let al := g 2; let eq := g 3
        let f := el o o; let n := fun x => im x f
        let an := fun x y => n (im x (n y)); let ex := fun v x => n (al v (n x))
        let St := fun k p k' c d r => (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨ (p = s (P c (P d r)) ∧ k' = k)
        let Ad := fun x d x' => (x = o ∧ x' = d) ∨ (d = o ∧ x' = x)
        (∃ k t w a b p, Q k t w a b p) ∧
        ∀ k t w a b p, Q k t w a b p →
          (∃ k' c d r t' w' a' b' r', St k p k' c d r ∧ Q k' t' w' a' b' r' ∧ (r' = r ∨ lt r' r)) ∧
          ∀ k' d r a', Ad a d a' →
            (St k p k' o d r → b = im t a' → Q k' a' (P o w) a' o r) ∧
            (St k p k' (s o) d r → Q k' b (P t w) a' b r) ∧
            (St k p k' (s (s o)) d r → b ≠ f ∧ ∀ x w', w = P x w' → Q k' t w' a' x r) ∧
            ∀ c e u b', Ad b e b' → St k p k' (s (s (s c))) d (P e (P u r)) → ∃ t',
              Q k' t' (P (n (al a' (n (eq a' b')))) (P (im (al a' (im b' c)) (im (al a' b') (al a' c)))
                (P (im (eq a' b') (im (el c a') (el c b'))) (P (im (al a' (al b' c)) (al b' (al a' c)))
                (P (im (eq c a') (im (el c b') (el a' b'))) (P (im (n (al a' (n (al a' c)))) c)
                (P (im (eq c a') (im (eq c b') (eq a' b'))) (P (im (im (im c u) a') (im (im a' c) (im b' c)))
                (P (al a' b) (P t w)))))))))) o o r ∧
              (c ≠ a' → c ≠ b' → t' = an (ex c (an (im c (el b' c)) (al b' (im (el b' c) (ex a' (an c (al a' (im (al c (im (el c a') (el c b')))
          (al b' (im c (ex b' (an c (el b' c)))))))))))))
                (an (im (el a' b') (al c (el a' b'))) (im (eq a' b') (al c (eq a' b'))))) :=
  ⟨_, fun _ _ _ _ => Iff.rfl⟩

/-- The machine. The registers and the plan are natural numbers of `V`, possibly nonstandard. -/
def H1 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∃ (κ : Fin 4 → SetTheorySemisentence 3) (π : SetTheorySemisentence 3) (ρ : SetTheorySemisentence 6),
    ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) → T m ![] (∼halts exTab.choose) →
      ∃ (g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x})
        (P : {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x}),
        (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) ∧
        (∀ a b c, P a b = c ↔ T m ![a.1, b.1, c.1] π) ∧
        exReg.choose (fun x y => m x.1 y.1) g P
          (fun k t w a b p => T m ![k.1, t.1, w.1, a.1, b.1, p.1] ρ)

/-- The register program gives the calculus. -/
def H2 : Prop :=
  let T {V : Type} {n} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) : Prop :=
    exEv.choose m e Empty.elim φ
  ∀ (κ : Fin 4 → SetTheorySemisentence 3) (π : SetTheorySemisentence 3) (ρ : SetTheorySemisentence 6),
    ∃ θ : SetTheorySemisentence 1, ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙, T m ![] φ) →
      ∀ (g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x})
        (P : {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x}),
        (∀ i a b c, g i a b = c ↔ T m ![a.1, b.1, c.1] (κ i)) →
        (∀ a b c, P a b = c ↔ T m ![a.1, b.1, c.1] π) →
        exReg.choose (fun x y => m x.1 y.1) g P
          (fun k t w a b p => T m ![k.1, t.1, w.1, a.1, b.1, p.1] ρ) →
        exCal.choose (fun x y => m x.1 y.1) g (fun x => T m ![x.1] θ)

end RegDefs
end

section
-- RegMachine
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean#L1-L349 (via LTS Wiki)
namespace RegMachine

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
open C14Cert (exEv)
open RegDefs (exTab exN exReg)
open scoped Classical

lemma exArithmetic :
    ∃ C : ∀ {W : Type}, (W → W → Prop) → W → (W → W) → (W → W → W) →
      (W → W → W) → (W → W → W) → (Fin 4 → W → W → W) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (o : W) (s : W → W)
      (add mul P : W → W → W) (g : Fin 4 → W → W → W), C lt o s add mul P g ↔
      (∀ x, ¬ lt x o) ∧ (∀ x z, lt z (s x) ↔ lt z x ∨ z = x) ∧
      (∀ x y z, lt x y → lt y z → lt x z) ∧ (∀ x, x = o ∨ ∃ y, x = s y) ∧
      (∀ x, add o x = x) ∧ (∀ x, add x o = x) ∧
      (∀ x y, add x (s y) = s (add x y)) ∧
      (∀ x, mul x o = o) ∧ (∀ x y, mul x (s y) = add (mul x y) x) ∧
      (∀ a b, mul (s (s o)) (P a b) =
        add (mul (add a b) (s (add a b))) (mul (s (s o)) b)) ∧
      (∀ i a b, g i a b = add (mul (s (s (s (s o)))) (P a b))
        (Nat.rec o (fun _ x => s x) i.val)) ∧
      (∀ z, ∃ a b, P a b = z) ∧ (∀ a b, b = P a b ∨ lt b (P a b)) ∧
      (∀ z, ∃ i a b, g i a b = z) ∧
      (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨
        (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) :=
  ⟨_, fun _ _ _ _ _ _ _ => Iff.rfl⟩

lemma exAx :
    ∃ A : ∀ {W : Type}, W → (W → W → W) → (Fin 4 → W → W → W) →
      W → W → W → W → W → W → W → W × W,
    ∀ {W : Type} (o : W) (P : W → W → W) (g : Fin 4 → W → W → W)
      (a h b c j t w : W), A o P g a h b c j t w =
      let im := g 0; let el := g 1; let al := g 2; let eq := g 3
      let f := el o o
      let n := fun x => im x f
      let an := fun x y => n (im x (n y))
      let ex := fun x y => n (al x (n y))
      let stack := fun a h b c j t w =>
        P (n (al a (n (eq a b)))) (P (im (al a (im b c)) (im (al a b) (al a c)))
          (P (im (eq a b) (im (el c a) (el c b))) (P (im (al a (al b c)) (al b (al a c)))
          (P (im (eq c a) (im (el c b) (el a b))) (P (im (n (al a (n (al a c)))) c)
          (P (im (eq c a) (im (eq c b) (eq a b))) (P (im (im (im c j) a) (im (im a c) (im b c)))
          (P (al a h) (P t w)))))))))
      let bundle := fun a b c =>
        an (ex c (an (im c (el b c)) (al b (im (el b c) (ex a (an c (al a (im (al c (im (el c a) (el c b)))
          (al b (im c (ex b (an c (el b c)))))))))))))
          (an (im (el a b) (al c (el a b))) (im (eq a b) (al c (eq a b))))
      ((if c = a ∨ c = b then o else bundle a b c), stack a h b c j t w) :=
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

lemma exAdvance :
    ∃ S : ∀ {W : Type}, W → (W → W) → (W → W → W) → (W → W → W) →
      (Fin 4 → W → W → W) → (Fin 6 → W) → (Fin 6 → W) → Prop,
    ∀ {W : Type} (o : W) (s : W → W) (add P : W → W → W)
      (g : Fin 4 → W → W → W) (u v : Fin 6 → W), S o s add P g u v ↔
      let fetch := fun k c d r =>
        (u 5 = o ∧ k = s (u 0) ∧ u 0 = P c (P d r)) ∨
        (u 5 = s (P c (P d r)) ∧ k = u 0)
      let im := g 0
      let f := g 1 o o
      (∃ k c d r, fetch k c d r ∧
        let a := add (u 3) d
        (c = o ∧ v = (if u 4 = im (u 1) a then ![k, a, P o (u 2), a, o, r]
          else ![k, o, u 2, a, o, r])) ∨
        (c = s o ∧ v = ![k, u 4, P (u 1) (u 2), a, u 4, r]) ∨
        (c = s (s o) ∧ u 4 ≠ f ∧ ∃ x w, u 2 = P x w ∧ v = ![k, u 1, w, a, x, r])) ∨
      (∃ k c d e j r, fetch k (s (s (s c))) d (P e (P j r)) ∧
        let a := add (u 3) d
        let b := add (u 4) e
        let out := exAx.choose o P g a (u 4) b c j (u 1) (u 2)
        v = ![k, out.1, out.2, o, o, r]) :=
  ⟨_, fun _ _ _ _ _ _ _ => Iff.rfl⟩

lemma exClosed :
    ∃ C : ∀ {W : Type}, W → (W → W) → (W → W → W) → (W → W → W) →
      (Fin 4 → W → W → W) → ((Fin 6 → W) → Prop) → Prop,
    ∀ {W : Type} (o : W) (s : W → W) (add P : W → W → W)
      (g : Fin 4 → W → W → W) (Q : (Fin 6 → W) → Prop), C o s add P g Q ↔
      Q ![s (s (s o)), o, o, s (s (s o)), o, o] ∧
      ∀ u v, Q u → exAdvance.choose o s add P g u v → Q v :=
  ⟨_, fun _ _ _ _ _ _ => Iff.rfl⟩

lemma exStop :
    ∃ B : ∀ {W : Type}, W → (W → W) → (W → W → W) →
      (Fin 4 → W → W → W) → (Fin 6 → W) → Prop,
    ∀ {W : Type} (o : W) (s : W → W) (P : W → W → W)
      (g : Fin 4 → W → W → W) (u : Fin 6 → W), B o s P g u ↔
      u 4 = g 1 o o ∧
      ∃ d r, (u 5 = o ∧ u 0 = P (s (s o)) (P d r)) ∨
        u 5 = s (P (s (s o)) (P d r)) :=
  ⟨_, fun _ _ _ _ _ => Iff.rfl⟩
end RegMachine
end

section
-- RegArithmetic
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1-L1012 (via LTS Wiki)
namespace RegArithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open C14Cert
open RegZF (zf_rep no_two_cycle exists_insert)
open RegDefs (exN)
open RegMachine (exArithmetic exAx exAdvance)
/- ## Definability -/
/-- uniform parameter-free definability -/
def Un (k : ℕ) (R : ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m e, exEv.choose m e Empty.elim φ ↔ R V m e

/-- terms: a variable or a parameter -/
def Tm {V : Type} {k : ℕ} (t : (Fin k → V) → V) : Prop :=
  (∃ i, t = fun e => e i) ∨ ∃ c, t = fun _ => c

/-- definability with parameters in a structure -/
def Df {V : Type} (m : V → V → Prop) {k : ℕ} (R : (Fin k → V) → Prop) : Prop :=
  ∃ (φ : SetTheorySemiproposition k) (ε : ℕ → V), ∀ e, exEv.choose m e ε φ ↔ R e

lemma cons_eta {V : Type} {k : ℕ} (e : Fin (k + 1) → V) : (e 0 :> fun i => e i.succ) = e := by
  funext i; cases i using Fin.cases <;> rfl

lemma Un.and {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∧ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m e => by rw [ev_and, ha, hb]⟩
lemma Un.or {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∨ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋎ b, fun V m e => by rw [ev_or, ha, hb]⟩
lemma Un.imp {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e → S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡒 b, fun V m e => by rw [ev_imp, ha, hb]⟩
lemma Un.iff {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ↔ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡘 b, fun V m e => by rw [ev_iff, ha, hb]⟩
lemma Un.not {k R} (h1 : Un k R) : Un k (fun V m e => ¬ R V m e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m e => by rw [ev_neg, ha]⟩
lemma Un.fls {k} : Un k (fun _ _ _ => False) := ⟨⊥, fun V m e => by rw [ev_falsum]⟩
lemma Un.tru {k} : Un k (fun _ _ _ => True) := ⟨⊤, fun V m e => by rw [ev_verum]⟩
lemma Un.mem {k} (i j : Fin k) : Un k (fun _ m e => m (e i) (e j)) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#i, #j], fun V m e => by
    rw [ev_mem_op, tv_bvar, tv_bvar]⟩
lemma Un.eq {k} (i j : Fin k) : Un k (fun _ _ e => e i = e j) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#i, #j], fun V m e => by
    rw [ev_eq_op, tv_bvar, tv_bvar]⟩
lemma Un.all {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∀ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∀¹ a, fun V m e => by rw [ev_all]; exact forall_congr' fun d => ha V m (d :> e)⟩
lemma Un.ex {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∃ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∃¹ a, fun V m e => by rw [ev_exs]; exact exists_congr fun d => ha V m (d :> e)⟩
lemma Un.exFin {k} : ∀ {n : ℕ} {R : Fin n → ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop},
    (∀ i, Un k (R i)) → Un k (fun V m e => ∃ i, R i V m e)
  | 0, R, _ => ⟨⊥, fun V m e => by rw [ev_falsum]; simp⟩
  | n + 1, R, h => by
    obtain ⟨a, ha⟩ := (h 0).or (Un.exFin (R := fun i => R i.succ) fun i => h i.succ)
    exact ⟨a, fun V m e => (ha V m e).trans (Fin.exists_fin_succ (P := fun i => R i V m e)).symm⟩
lemma Un.allFin {k} {n : ℕ} {R : Fin n → ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop}
    (h : ∀ i, Un k (R i)) : Un k (fun V m e => ∀ i, R i V m e) := by
  obtain ⟨a, ha⟩ := (Un.exFin fun i => (h i).not).not
  exact ⟨a, fun V m e => by rw [ha]; push Not; rfl⟩
lemma Un.rw {k n} {R} (h : Un n R) (s : Fin n → Fin k) : Un k (fun V m e => R V m (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩
lemma Un.of {k R S} (h : Un k R) (he : ∀ V m e, R V m e ↔ S V m e) : Un k S := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun V m e => (ha V m e).trans (he V m e)⟩

section
variable {V : Type} {m : V → V → Prop}
lemma Tm.v {k} (i : Fin k) : Tm (fun e : Fin k → V => e i) := Or.inl ⟨i, rfl⟩
lemma Tm.c {k} (c : V) : Tm (fun _ : Fin k → V => c) := Or.inr ⟨c, rfl⟩
lemma Df.two {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) :
    ∃ (φ ψ : SetTheorySemiproposition k) (ε : ℕ → V),
      (∀ e, exEv.choose m e ε φ ↔ R e) ∧ ∀ e, exEv.choose m e ε ψ ↔ S e := by
  obtain ⟨a, x, ha⟩ := h1; obtain ⟨b, y, hb⟩ := h2
  refine ⟨(Rew.bind (fun i => #i) (fun n => &(2 * n)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ a,
    (Rew.bind (fun i => #i) (fun n => &(2 * n + 1)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ b,
    fun n => if n % 2 = 0 then x (n / 2) else y (n / 2), fun e => ?_, fun e => ?_⟩
  · rw [ev_rew, ← ha]
    refine ev_congr m a (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_pos (by omega)]; congr 1; omega
  · rw [ev_rew, ← hb]
    refine ev_congr m b (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_neg (by omega)]; congr 1; omega
lemma Df.and {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∧ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋏ b, ε, fun e => by rw [ev_and, ha, hb]⟩
lemma Df.or {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∨ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋎ b, ε, fun e => by rw [ev_or, ha, hb]⟩
lemma Df.imp {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e → S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡒 b, ε, fun e => by rw [ev_imp, ha, hb]⟩
lemma Df.iff {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ↔ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡘 b, ε, fun e => by rw [ev_iff, ha, hb]⟩
lemma Df.not {k} {R : (Fin k → V) → Prop} (h1 : Df m R) : Df m (fun e => ¬ R e) := by
  obtain ⟨a, ε, ha⟩ := h1
  exact ⟨∼a, ε, fun e => by rw [ev_neg, ha]⟩
lemma Df.all {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∀ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∀¹ a, ε, fun e => by rw [ev_all]; exact forall_congr' fun d => ha (d :> e)⟩
lemma Df.ex {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∃ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∃¹ a, ε, fun e => by rw [ev_exs]; exact exists_congr fun d => ha (d :> e)⟩
lemma Un.df [Nonempty V] {n k} {R} (h : Un n R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R V m (fun i => t i e)) := by
  obtain ⟨a, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else Classical.arbitrary V, fun i e => ?_⟩
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hτ⟩ := this
  refine ⟨(Rew.bind τ Empty.elim : Rew ℒₛₑₜ Empty n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _ _ _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => x.elim)
  exact hτ i e
/-- substitution into a definable relation -/
lemma Df.sub {n k} {R : (Fin n → V) → Prop} (h : Df m R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R (fun i => t i e)) := by
  obtain ⟨a, δ, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), (∀ x, ε (x + n) = δ x) ∧
      ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else δ (x - n), fun x => ?_, fun i e => ?_⟩
    · have : ¬ ∃ (hx : x + n < n) (c : V), t ⟨x + n, hx⟩ = fun _ => c := by rintro ⟨hx, -⟩; omega
      dsimp only; rw [dif_neg this, Nat.add_sub_cancel]
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hδ, hτ⟩ := this
  refine ⟨(Rew.bind τ (fun x => &(x + n)) : Rew ℒₛₑₜ ℕ n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => ?_)
  · exact hτ i e
  · exact (tv_fvar _ _ _).trans (hδ x)
lemma Df.sub1 {k} {R : V → Prop} (h : Df m (fun e : Fin 1 → V => R (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => R (a e)) :=
  h.sub ![a] (by intro i; fin_cases i; exact ha)
lemma Df.sub2 {k} {R : V → V → Prop} (h : Df m (fun e : Fin 2 → V => R (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => R (a e) (b e)) :=
  h.sub ![a, b] (by intro i; fin_cases i <;> assumption)
variable [Nonempty V]
lemma Df.cst {k} (p : Prop) : Df m (fun _ : Fin k → V => p) := by
  by_cases h : p
  · exact ⟨⊤, fun _ => Classical.arbitrary V, fun e => by rw [ev_verum]; simp [h]⟩
  · exact ⟨⊥, fun _ => Classical.arbitrary V, fun e => by rw [ev_falsum]; simp [h]⟩
lemma Un.df1 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → Prop} (h : Un 1 (fun V m e => p V m (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => p V m (a e)) :=
  h.df ![a] (by intro i; fin_cases i; exact ha)
lemma Un.df2 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → Prop} (h : Un 2 (fun V m e => p V m (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => p V m (a e) (b e)) :=
  h.df ![a, b] (by intro i; fin_cases i <;> assumption)
lemma Df.mem {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => m (s e) (t e)) :=
  Un.df2 (p := fun _ m a b => m a b) (Un.mem 0 1) h1 h2
lemma Df.eq {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => s e = t e) :=
  Un.df2 (p := fun _ _ a b => a = b) (Un.eq 0 1) h1 h2
lemma Un.df3 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → Prop} (h : Un 3 (fun V m e => p V m (e 0) (e 1) (e 2)))
    {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) : Df m (fun e => p V m (a e) (b e) (c e)) :=
  h.df ![a, b, c] (by intro i; fin_cases i <;> assumption)
lemma Un.df4 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → V → Prop} (h : Un 4 (fun V m e => p V m (e 0) (e 1) (e 2) (e 3)))
    {a b c d : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) (hd : Tm d) : Df m (fun e => p V m (a e) (b e) (c e) (d e)) :=
  h.df ![a, b, c, d] (by intro i; fin_cases i <;> assumption)

/-- `𝗭𝗙` holds in `(V, m)` -/
def Z (V : Type) (m : V → V → Prop) : Prop := ∀ ψ ∈ 𝗭𝗙, exEv.choose m Fin.elim0 Empty.elim ψ

end

/- ## Set theory inside a model -/
/-- `q` is the Kuratowski pair of `a`, `b` -/
def isP {V : Type} (m : V → V → Prop) (q a b : V) : Prop :=
  ∃ s d, (∀ w, m w s ↔ w = a) ∧ (∀ w, m w d ↔ w = a ∨ w = b) ∧ ∀ w, m w q ↔ w = s ∨ w = d

lemma un_isP : Un 3 (fun _ m e => isP m (e 0) (e 1) (e 2)) := by
  unfold isP; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma Un.pair {k} (i j l : Fin k) : Un k (fun _ m e => isP m (e i) (e j) (e l)) := un_isP.rw ![i, j, l]
lemma Df.pair {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => isP m (a e) (b e) (c e)) := un_isP.df3 (p := fun _ m => isP m) ha hb hc

lemma Z.ne {V : Type} {m : V → V → Prop} (h : Z V m) : Nonempty V := (zf_empty h).nonempty
lemma Z.kp {V : Type} {m : V → V → Prop} (h : Z V m) {q a b : V} :
    exEv.choose m ![q, a, b] Empty.elim SetTheory.kpair.dfn ↔ isP m q a b := kpair_eval_iff h q a b

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.pex (a b : V) : ∃ q, isP m q a b := by
  obtain ⟨q, hq⟩ := kpair_exists h a b; exact ⟨q, h.kp.1 hq⟩
lemma Z.pinj {q a b c d : V} (h1 : isP m q a b) (h2 : isP m q c d) : a = c ∧ b = d :=
  kpair_inj h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.puq {q r a b : V} (h1 : isP m q a b) (h2 : isP m r a b) : q = r :=
  kpair_uniq h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.ext {x y : V} (hh : ∀ z, m z x ↔ m z y) : x = y := (zf_ext h x y).2 hh
lemma Z.irr (x : V) : ¬ m x x := no_self_mem h x
lemma Z.sep {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) :
    ∃ y, ∀ z, m z y ↔ m z x ∧ p z := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨y, hy⟩ := zf_sep h φ ε x
  exact ⟨y, fun z => (hy z).trans (and_congr Iff.rfl (hφ ![z]))⟩
/-- a definable class inside a set is a set -/
lemma Z.sep' {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) (hx : ∀ z, p z → m z x) :
    ∃ y, ∀ z, m z y ↔ p z := by
  obtain ⟨y, hy⟩ := h.sep hp x
  exact ⟨y, fun z => (hy z).trans ⟨fun a => a.2, fun a => ⟨hx z a, a⟩⟩⟩
lemma Z.rep {p : V → V → Prop} (hp : Df m (fun e : Fin 2 → V => p (e 0) (e 1))) (hf : ∀ x, ∃! y, p x y) (X : V) :
    ∃ Y, ∀ y, m y Y ↔ ∃ x, m x X ∧ p x y := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨Y, hY⟩ := zf_rep h φ ε (fun x => by
    obtain ⟨y, h1, h2⟩ := hf x
    exact ⟨y, (hφ ![x, y]).2 h1, fun z hz => h2 z ((hφ ![x, z]).1 hz)⟩) X
  exact ⟨Y, fun y => (hY y).trans (exists_congr fun x => and_congr Iff.rfl (hφ ![x, y]))⟩
lemma Z.un2 (a b : V) : ∃ c, ∀ z, m z c ↔ m z a ∨ m z b := by
  obtain ⟨d, hd⟩ := zf_pair h a b
  obtain ⟨c, hc⟩ := zf_union h d
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hz⟩; rcases (hd w).1 hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, (hd a).2 (Or.inl rfl), hz⟩
    · exact ⟨b, (hd b).2 (Or.inr rfl), hz⟩
/-- a set containing all components of the pairs in `a` -/
lemma Z.comp (a : V) : ∃ u, ∀ q x y, m q a → isP m q x y → m x u ∧ m y u := by
  obtain ⟨b, hb⟩ := zf_union h a
  obtain ⟨u, hu⟩ := zf_union h b
  refine ⟨u, fun q x y hq hp => ?_⟩
  obtain ⟨s, d, hs, hd, hw⟩ := hp
  have : m d b := (hb d).2 ⟨q, hq, (hw d).2 (Or.inr rfl)⟩
  exact ⟨(hu x).2 ⟨d, this, (hd x).2 (Or.inl rfl)⟩, (hu y).2 ⟨d, this, (hd y).2 (Or.inr rfl)⟩⟩
lemma Z.pow (x : V) : ∃ y, ∀ z, m z y ↔ ∀ w, m w z → m w x := by
  have h0 := h Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h0; rw [ev_all] at h0
  have h1 := h0 x; rw [ev_exs] at h1; obtain ⟨y, hy⟩ := h1
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  unfold isSubsetOf at hz
  rw [ev_iff, ev_mem_op, ev_subst, ev_ballMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (forall_congr' fun w => ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]
  change m w (exTv.choose _ _ #0) → m w (exTv.choose _ _ #2) ↔ _
  rw [tv_bvar, tv_bvar]; exact Iff.rfl
end

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.prod (a b : V) : ∃ c, ∀ q, m q c ↔ ∃ x y, m x a ∧ m y b ∧ isP m q x y := by
  have := h.ne
  obtain ⟨u, hu⟩ := h.un2 a b
  obtain ⟨p, hp⟩ := h.pow u
  obtain ⟨r, hr⟩ := h.pow p
  refine h.sep' (p := fun q => ∃ x y, m x a ∧ m y b ∧ isP m q x y) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) r ?_
  rintro q ⟨x, y, hx, hy, s, d, hs, hd, hw⟩
  rw [hr]; intro w hq; rw [hp]; intro t ht
  rcases (hw w).1 hq with rfl | rfl
  · rw [(hs t).1 ht]; exact (hu x).2 (Or.inl hx)
  · rcases (hd t).1 ht with rfl | rfl
    · exact (hu _).2 (Or.inl hx)
    · exact (hu _).2 (Or.inr hy)
/-- a definable total functional relation has a set closed under it -/
lemma Z.closed {G : V → V → Prop} (hG : Df m (fun e : Fin 2 → V => G (e 0) (e 1))) (hf : ∀ x, ∃! y, G x y) (a : V) :
    ∃ C, m a C ∧ ∀ x y, m x C → G x y → m y C := by
  have := h.ne
  obtain ⟨o, ho⟩ := zf_empty h
  let sc : V → V → Prop := fun k j => ∀ z, m z k ↔ z = j ∨ m z j
  let Att : V → Prop := fun f => ∀ p, m p f → ∃ k y, isP m p k y ∧ ((k = o ∧ y = a) ∨
    ∃ j z r, sc k j ∧ G z y ∧ isP m r j z ∧ m r f)
  let Val : V → V → Prop := fun n c => ∃ f, Att f ∧ ∃ p, isP m p n c ∧ m p f
  have hinf : ∃ I, m o I ∧ ∀ x, m x I → ∀ y, sc y x → m y I := by
    have h0 := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
    unfold Axiom.infinity at h0; rw [ev_exs] at h0; obtain ⟨I, hI⟩ := h0
    rw [ev_and, ev_all, ev_ballMem] at hI
    refine ⟨I, ?_, fun x hx y hy => ?_⟩
    · have := hI.1 o; rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at this; exact this ho
    · have := hI.2 x (by rw [tv_bvar]; exact hx)
      rw [ev_all] at this; have := this y
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this; exact this hy
  obtain ⟨I, hI0, hI1⟩ := hinf
  have scinj : ∀ k j j', sc k j → sc k j' → j = j' := by
    intro k j j' h1 h2
    rcases (h2 j).1 ((h1 j).2 (Or.inl rfl)) with e | e
    · exact e
    rcases (h1 j').1 ((h2 j').2 (Or.inl rfl)) with e' | e'
    · exact e'.symm
    · exact absurd e' (no_two_cycle h e)
  have hins : ∀ f n c, Att f → ((n = o ∧ c = a) ∨ ∃ j z r, sc n j ∧ G z c ∧ isP m r j z ∧ m r f) → Val n c := by
    intro f n c hA hc
    obtain ⟨p, hp⟩ := h.pex n c
    obtain ⟨f', hf'⟩ := exists_insert h p f
    refine ⟨f', fun q hq => ?_, p, hp, (hf' p).2 (Or.inl rfl)⟩
    rcases (hf' q).1 hq with rfl | hq
    · refine ⟨n, c, hp, hc.imp id ?_⟩
      rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
    · obtain ⟨k, y, h1, h2⟩ := hA q hq
      refine ⟨k, y, h1, h2.imp id ?_⟩
      rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
  have v0 : Val o a := hins o o a (fun p hp => absurd hp (ho p)) (Or.inl ⟨rfl, rfl⟩)
  have v1 : ∀ n n' c d, Val n c → sc n' n → G c d → Val n' d := by
    rintro n n' c d ⟨f, hA, p, hp, hpf⟩ hs hg
    exact hins f n' d hA (Or.inr ⟨n, c, p, hs, hg, hp, hpf⟩)
  have vu : ∀ n c c', Val n c → Val n c' → c = c' := by
    rintro n c c' ⟨f, hA, p, hp, hpf⟩ ⟨f', hA', p', hp', hpf'⟩
    obtain ⟨u, hu⟩ := h.comp f
    by_contra hne
    obtain ⟨B, hB⟩ := h.sep (p := fun k => ∃ y y' q q', isP m q k y ∧ m q f ∧ isP m q' k y' ∧ m q' f' ∧ ¬ y = y')
      (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) u
    obtain ⟨k, hk, hmin⟩ := zf_found h B ⟨n, (hB n).2 ⟨(hu p n c hpf hp).1, c, c', p, p', hp, hpf, hp', hpf', hne⟩⟩
    obtain ⟨-, y, y', q, q', h1, h2, h3, h4, h5⟩ := (hB k).1 hk
    obtain ⟨k1, y1, a1, a2⟩ := hA q h2
    obtain ⟨rfl, rfl⟩ := h.pinj h1 a1
    obtain ⟨k2, y2, b1, b2⟩ := hA' q' h4
    obtain ⟨rfl, rfl⟩ := h.pinj h3 b1
    rcases a2 with ⟨rfl, rfl⟩ | ⟨j, z, r, c1, c2, c3, c4⟩
    · rcases b2 with ⟨-, rfl⟩ | ⟨j, z, r, c1, -⟩
      · exact h5 rfl
      · exact ho j ((c1 j).2 (Or.inl rfl))
    · rcases b2 with ⟨rfl, rfl⟩ | ⟨j', z', r', d1, d2, d3, d4⟩
      · exact ho j ((c1 j).2 (Or.inl rfl))
      · obtain rfl := scinj _ _ _ c1 d1
        have : z = z' := by
          by_contra hz
          exact hmin j ((hB j).2 ⟨(hu r j z c4 c3).1, z, z', r, r', c3, c4, d3, d4, hz⟩) ((c1 j).2 (Or.inl rfl))
        subst this
        exact h5 ((hf z).unique c2 d2)
  obtain ⟨C, hC⟩ := h.rep (p := fun n y => Val n y ∨ ((¬ ∃ y', Val n y') ∧ y = a))
    (by simp only [Val, Att, sc]; repeat first | with_reducible refine hG.sub2 ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) (fun n => by
      by_cases hv : ∃ y, Val n y
      · obtain ⟨y, hy⟩ := hv
        exact ⟨y, Or.inl hy, fun z hz => vu n z y (hz.resolve_right fun hh => hh.1 ⟨y, hy⟩) hy⟩
      · exact ⟨a, Or.inr ⟨hv, rfl⟩, fun z hz => (hz.resolve_left fun hh => hv ⟨z, hh⟩).2⟩) I
  refine ⟨C, (hC a).2 ⟨o, hI0, Or.inl v0⟩, fun x y hx hg => ?_⟩
  obtain ⟨n, hn, hv⟩ := (hC x).1 hx
  rcases hv with hv | ⟨-, rfl⟩
  · obtain ⟨n', hn'⟩ := exists_succ h n
    exact (hC y).2 ⟨n', hI1 n hn n' hn', Or.inl (v1 n n' x y hv hn' hg)⟩
  · obtain ⟨n', hn'⟩ := exists_succ h o
    exact (hC y).2 ⟨n', hI1 o hI0 n' hn', Or.inl (v1 o n' x y v0 hn' hg)⟩
end

lemma Df.of {k} {R S : (Fin k → V) → Prop} (hR : Df m R) (hh : ∀ e, R e ↔ S e) : Df m S := by
  rwa [← funext fun e => propext (hh e)]
section
variable {V : Type} {m : V → V → Prop}
/-- the numbers of a structure -/
def Nn (m : V → V → Prop) (x : V) : Prop := ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I
lemma un_Nn : Un 1 (fun _ m e => Nn m (e 0)) := by
  unfold Nn; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma Un.nn {k} (i : Fin k) : Un k (fun _ m e => Nn m (e i)) := un_Nn.rw ![i]
lemma Df.nn [Nonempty V] {k} {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => Nn m (a e)) := un_Nn.df1 ha

lemma Nn.zero {e : V} (he : ∀ z, ¬ m z e) : Nn m e := fun _ h _ => h e he
lemma Nn.succ {x y : V} (hx : Nn m x) (hy : ∀ z, m z y ↔ m z x ∨ z = x) : Nn m y := fun I h1 h2 => h2 x y (hx I h1 h2) hy

variable (h : Z V m)
include h
lemma Z.ind {R : V → Prop} (hR : Df m (fun e : Fin 1 → V => R (e 0))) (h0 : ∀ e, (∀ z, ¬ m z e) → R e)
    (hs : ∀ x y, Nn m x → R x → (∀ z, m z y ↔ m z x ∨ z = x) → R y) {x : V} (hx : Nn m x) : R x := by
  have := h.ne
  have h0' := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  have hI : ∃ I, (∀ e, (∀ z, ¬ m z e) → m e I) ∧ (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) := by
    unfold Axiom.infinity at h0'; rw [ev_exs] at h0'; obtain ⟨I, hI⟩ := h0'
    rw [ev_and, ev_all, ev_ballMem] at hI
    refine ⟨I, fun e he => ?_, fun x y hx hy => ?_⟩
    · have := hI.1 e; rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at this; exact this he
    · have := hI.2 x (by rw [tv_bvar]; exact hx)
      rw [ev_all] at this; have := this y
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this
      exact this fun z => (hy z).trans or_comm
  obtain ⟨I, hI1, hI2⟩ := hI
  obtain ⟨J, hJ⟩ := h.sep (p := fun z => Nn m z ∧ R z) (Df.and (Df.nn (Tm.v _)) hR) I
  exact ((hJ x).1 (hx J (fun e he => (hJ e).2 ⟨hI1 e he, .zero he, h0 e he⟩) fun x y hx hy =>
    (hJ y).2 ⟨hI2 x y ((hJ x).1 hx).1 hy, ((hJ x).1 hx).2.1.succ hy, hs x y ((hJ x).1 hx).2.1 ((hJ x).1 hx).2.2 hy⟩)).2.2
lemma Z.ntr {x : V} (hx : Nn m x) : ∀ y, m y x → Nn m y ∧ ∀ z, m z y → m z x := by
  have := h.ne
  refine h.ind (R := fun x => ∀ y, m y x → Nn m y ∧ ∀ z, m z y → m z x) ?_ (fun e he y hy => (he y hy).elim) ?_ hx
  · repeat first | with_reducible refine Df.nn ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro x y hx ih hy z hz
    rcases (hy z).1 hz with h1 | rfl
    · exact ⟨(ih z h1).1, fun u hu => (hy u).2 (Or.inl ((ih z h1).2 u hu))⟩
    · exact ⟨hx, fun u hu => (hy u).2 (Or.inl hu)⟩
/-- strong induction -/
lemma Z.sind {R : V → Prop} (hR : Df m (fun e : Fin 1 → V => R (e 0)))
    (hs : ∀ x, Nn m x → (∀ y, m y x → R y) → R x) {x : V} (hx : Nn m x) : R x := by
  have := h.ne
  refine hs x hx (h.ind (R := fun x => ∀ y, m y x → R y) ?_ (fun e he y hy => (he y hy).elim) ?_ hx)
  · repeat first | with_reducible refine hR.sub1 ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro x y hx ih hy z hz
    rcases (hy z).1 hz with h1 | rfl
    · exact ih z h1
    · exact hs _ hx ih
end

/- ## Recursion on the numbers of a model -/
/-- `k` is the successor of `j` -/
def sc {V : Type} (m : V → V → Prop) (k j : V) : Prop := ∀ z, m z k ↔ m z j ∨ z = j
/-- the relation that recursion with the start `B` and the step `G` gives -/
def Rc {V : Type} (m : V → V → Prop) (B : V → Prop) (G : V → V → Prop) (n c : V) : Prop :=
  ∃ f, (∀ q, m q f → ∃ k y, isP m q k y ∧ (((∀ z, ¬ m z k) ∧ B y) ∨
    ∃ j z r, sc m k j ∧ G z y ∧ isP m r j z ∧ m r f)) ∧ ∃ q, isP m q n c ∧ m q f

section
variable {V : Type} {m : V → V → Prop} (h : Z V m) {B : V → Prop} {G : V → V → Prop}
include h
lemma sc_inj {k j j' : V} (h1 : sc m k j) (h2 : sc m k j') : j = j' := by
  rcases (h2 j).1 ((h1 j).2 (Or.inr rfl)) with e | e
  · rcases (h1 j').1 ((h2 j').2 (Or.inr rfl)) with e' | e'
    · exact absurd e' (no_two_cycle h e)
    · exact e'.symm
  · exact e
lemma Rc.ins {f n c : V} (hA : ∀ q, m q f → ∃ k y, isP m q k y ∧ (((∀ z, ¬ m z k) ∧ B y) ∨
    ∃ j z r, sc m k j ∧ G z y ∧ isP m r j z ∧ m r f))
    (hc : ((∀ z, ¬ m z n) ∧ B c) ∨ ∃ j z r, sc m n j ∧ G z c ∧ isP m r j z ∧ m r f) : Rc m B G n c := by
  obtain ⟨p, hp⟩ := h.pex n c
  obtain ⟨f', hf'⟩ := exists_insert h p f
  refine ⟨f', fun q hq => ?_, p, hp, (hf' p).2 (Or.inl rfl)⟩
  rcases (hf' q).1 hq with rfl | hq
  · refine ⟨n, c, hp, hc.imp id ?_⟩
    rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
  · obtain ⟨k, y, h1, h2⟩ := hA q hq
    refine ⟨k, y, h1, h2.imp id ?_⟩
    rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
lemma Rc.zero {e c : V} (he : ∀ z, ¬ m z e) (hc : B c) : Rc m B G e c := by
  obtain ⟨o, ho⟩ := zf_empty h
  exact Rc.ins h (f := o) (fun p hp => absurd hp (ho p)) (Or.inl ⟨he, hc⟩)
lemma Rc.succ {n n' c d : V} (h1 : Rc m B G n c) (hs : sc m n' n) (hg : G c d) : Rc m B G n' d := by
  obtain ⟨f, hA, p, hp, hpf⟩ := h1
  exact Rc.ins h hA (Or.inr ⟨n, c, p, hs, hg, hp, hpf⟩)
lemma Rc.inv {n c : V} (h1 : Rc m B G n c) : ((∀ z, ¬ m z n) ∧ B c) ∨ ∃ j z, sc m n j ∧ G z c ∧ Rc m B G j z := by
  obtain ⟨f, hA, p, hp, hpf⟩ := h1
  obtain ⟨k, y, h1, h2⟩ := hA p hpf
  obtain ⟨rfl, rfl⟩ := h.pinj hp h1
  refine h2.imp id ?_
  rintro ⟨j, z, r, h3, h4, h5, h6⟩; exact ⟨j, z, h3, h4, f, hA, r, h5, h6⟩
lemma Z.rc (dB : Df m (fun e : Fin 1 → V => B (e 0))) (dG : Df m (fun e : Fin 2 → V => G (e 0) (e 1)))
    (hB : ∃ c, Nn m c ∧ B c ∧ ∀ c', B c' → c' = c)
    (hG : ∀ z, Nn m z → ∃ c, Nn m c ∧ G z c ∧ ∀ c', G z c' → c' = c) {n : V} (hn : Nn m n) :
    ∃ c, Nn m c ∧ Rc m B G n c ∧ ∀ c', Rc m B G n c' → c' = c := by
  have := h.ne
  refine h.ind (R := fun n => ∃ c, Nn m c ∧ Rc m B G n c ∧ ∀ c', Rc m B G n c' → c' = c) ?_ ?_ ?_ hn
  · unfold Rc sc
    repeat first | with_reducible refine Df.nn ?_ | with_reducible refine dB.sub1 ?_ | with_reducible refine dG.sub2 ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro e he
    obtain ⟨c, h1, h2, h3⟩ := hB
    refine ⟨c, h1, Rc.zero h he h2, fun c' h4 => ?_⟩
    rcases Rc.inv h h4 with h5 | ⟨j, z, h5, -⟩
    · exact h3 _ h5.2
    · exact (he j ((h5 j).2 (Or.inr rfl))).elim
  · rintro x y hx ⟨c, h1, h2, h3⟩ hy
    obtain ⟨d, h4, h5, h6⟩ := hG c h1
    refine ⟨d, h4, h2.succ h hy h5, fun d' h7 => ?_⟩
    rcases Rc.inv h h7 with h8 | ⟨j, z, h8, h9, h10⟩
    · exact (h8.1 x ((hy x).2 (Or.inr rfl))).elim
    · obtain rfl := sc_inj h hy h8
      obtain rfl := h3 _ h10
      exact h6 _ h9
end

/-- the graph of addition -/
def aG {V : Type} (m : V → V → Prop) (p n c : V) : Prop := Rc m (fun y => y = p) (fun z y => sc m y z) n c
/-- the graph of multiplication -/
def mG {V : Type} (m : V → V → Prop) (p n c : V) : Prop :=
  Rc m (fun y => ∀ z, ¬ m z y) (fun z y => aG m z p y) n c
lemma un_aG : Un 3 (fun _ m e => aG m (e 0) (e 1) (e 2)) := by
  unfold aG Rc sc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma un_mG : Un 3 (fun _ m e => mG m (e 0) (e 1) (e 2)) := by
  have ih : ∀ {n : ℕ} (i j l : Fin n), Un n (fun _ m e => aG m (e i) (e j) (e l)) := fun i j l => un_aG.rw ![i, j, l]
  unfold mG Rc sc; repeat first | with_reducible exact ih _ _ _ | (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)

/-- the numbers of a structure, as a type -/
abbrev Wn {V : Type} (m : V → V → Prop) : Type := {x // Nn m x}

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.scx (x : V) : ∃ y, sc m y x := by
  obtain ⟨y, hy⟩ := exists_succ h x
  exact ⟨y, fun z => (hy z).trans or_comm⟩
lemma sc_uniq {x y y' : V} (h1 : sc m y x) (h2 : sc m y' x) : y' = y := h.ext fun z => (h2 z).trans (h1 z).symm
lemma Z.adx (p n : Wn m) : ∃ c, Nn m c ∧ aG m p.1 n.1 c ∧ ∀ c', aG m p.1 n.1 c' → c' = c := by
  have := h.ne
  refine h.rc (B := fun y => y = p.1) (G := fun z y => sc m y z) (Df.eq (Tm.v _) (Tm.c _)) (by unfold sc; repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) ⟨p.1, p.2, rfl, fun _ h => h⟩ (fun z hz => ?_) n.2
  obtain ⟨y, hy⟩ := h.scx z
  exact ⟨y, hz.succ hy, hy, fun c' h1 => sc_uniq h hy h1⟩
noncomputable def zo : Wn m := ⟨(zf_empty h).choose, .zero (zf_empty h).choose_spec⟩
noncomputable def zs (x : Wn m) : Wn m := ⟨(h.scx x.1).choose, x.2.succ (h.scx x.1).choose_spec⟩
noncomputable def zadd (p n : Wn m) : Wn m := ⟨(h.adx p n).choose, (h.adx p n).choose_spec.1⟩
lemma Z.mdx (p n : Wn m) : ∃ c, Nn m c ∧ mG m p.1 n.1 c ∧ ∀ c', mG m p.1 n.1 c' → c' = c := by
  have := h.ne
  refine h.rc (B := fun y => ∀ z, ¬ m z y) (G := fun z y => aG m z p.1 y) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) (un_aG.df3 (p := fun _ m => aG m) (Tm.v _) (Tm.c _) (Tm.v _)) ⟨(zo h).1, (zo h).2, (zf_empty h).choose_spec, fun c' h1 => ?_⟩
    (fun z hz => h.adx ⟨z, hz⟩ p) n.2
  exact h.ext fun z => iff_of_false (h1 z) ((zf_empty h).choose_spec z)
noncomputable def zmul (p n : Wn m) : Wn m := ⟨(h.mdx p n).choose, (h.mdx p n).choose_spec.1⟩

lemma zo_iff (x : Wn m) : x = zo h ↔ ∀ z, ¬ m z x.1 :=
  ⟨fun e => e ▸ (zf_empty h).choose_spec, fun h1 => Subtype.ext (h.ext fun z => iff_of_false (h1 z) ((zf_empty h).choose_spec z))⟩
lemma zs_iff (y x : Wn m) : y = zs h x ↔ sc m y.1 x.1 :=
  ⟨fun e => e ▸ (h.scx x.1).choose_spec, fun h1 => Subtype.ext (sc_uniq h (h.scx x.1).choose_spec h1)⟩
lemma zadd_iff (c p n : Wn m) : c = zadd h p n ↔ aG m p.1 n.1 c.1 :=
  ⟨fun e => e ▸ (h.adx p n).choose_spec.2.1, fun h1 => Subtype.ext ((h.adx p n).choose_spec.2.2 _ h1)⟩
lemma zmul_iff (c p n : Wn m) : c = zmul h p n ↔ mG m p.1 n.1 c.1 :=
  ⟨fun e => e ▸ (h.mdx p n).choose_spec.2.1, fun h1 => Subtype.ext ((h.mdx p n).choose_spec.2.2 _ h1)⟩

lemma zadd_o (p : Wn m) : zadd h p (zo h) = p := ((zadd_iff h _ _ _).2 (Rc.zero h ((zo_iff h _).1 rfl) rfl)).symm
lemma zadd_s (p n : Wn m) : zadd h p (zs h n) = zs h (zadd h p n) :=
  ((zadd_iff h _ _ _).2 (Rc.succ h ((zadd_iff h _ _ _).1 rfl) ((zs_iff h _ _).1 rfl) ((zs_iff h _ _).1 rfl))).symm
lemma zmul_o (p : Wn m) : zmul h p (zo h) = zo h := ((zmul_iff h _ _ _).2 (Rc.zero h ((zo_iff h _).1 rfl) ((zo_iff h _).1 rfl))).symm
lemma zmul_s (p n : Wn m) : zmul h p (zs h n) = zadd h (zmul h p n) p :=
  ((zmul_iff h _ _ _).2 (Rc.succ h ((zmul_iff h _ _ _).1 rfl) ((zs_iff h _ _).1 rfl) ((zadd_iff h _ _ _).1 rfl))).symm
lemma zs_inj {x y : Wn m} (e : zs h x = zs h y) : x = y :=
  Subtype.ext (sc_inj h ((zs_iff h _ _).1 rfl) ((zs_iff h _ _).1 e))
lemma lt_o (x : Wn m) : ¬ m x.1 (zo h).1 := (zo_iff h _).1 rfl x.1
lemma lt_s (x z : Wn m) : m z.1 (zs h x).1 ↔ m z.1 x.1 ∨ z = x :=
  ((zs_iff h _ _).1 rfl z.1).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
end

/- ## Uniform definability on the numbers -/
/-- a relation on the numbers with one definition for all models -/
def UW (k : ℕ) (R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), (Fin k → Wn m) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m h (e : Fin k → Wn m), exEv.choose m (fun i => (e i).1) Empty.elim φ ↔ R V m h e
/-- a function on the numbers with one definition for all models -/
def UF (k : ℕ) (t : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), (Fin k → Wn m) → Wn m) : Prop :=
  UW (k + 1) (fun V m h e => e 0 = t V m h (fun i => e i.succ))

lemma UW.of {k R S} (h : UW k R) (he : ∀ V m h e, R V m h e ↔ S V m h e) : UW k S := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun V m h e => (ha V m h e).trans (he V m h e)⟩
lemma UW.un {k R} (h : Un k R) : UW k (fun V m _ e => R V m (fun i => (e i).1)) := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun V m h e => ha V m _⟩
lemma UW.and {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ∧ S V m h e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m h e => by rw [ev_and, ha V m h, hb V m h]⟩
lemma UW.not {k R} (h1 : UW k R) : UW k (fun V m h e => ¬ R V m h e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m h e => by rw [ev_neg, ha V m h]⟩
lemma UW.or {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ∨ S V m h e) :=
  (h1.not.and h2.not).not.of fun _ _ _ _ => by tauto
lemma UW.imp {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e → S V m h e) :=
  (h1.and h2.not).not.of fun _ _ _ _ => by tauto
lemma UW.iff {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ↔ S V m h e) :=
  ((h1.imp h2).and (h2.imp h1)).of fun _ _ _ _ => by tauto
lemma UW.ex {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop}
    (h : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) :
    UW k (fun V m h e => ∃ d, R V m h d e) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := Un.nn (0 : Fin (k + 1))
  refine ⟨∃¹ (b ⋏ a), fun V m h e => ?_⟩
  rw [ev_exs]
  have key : ∀ d : Wn m, exEv.choose m (d.1 :> fun i => (e i).1) Empty.elim a ↔ R V m h d e := fun d => by
    refine Iff.trans ?_ (ha V m h (d :> e))
    exact ev_congr m a (funext fun i => by cases i using Fin.cases <;> rfl) rfl
  constructor
  · rintro ⟨d, hd⟩; rw [ev_and, hb] at hd; exact ⟨⟨d, hd.1⟩, (key ⟨d, hd.1⟩).1 hd.2⟩
  · rintro ⟨d, hd⟩; refine ⟨d.1, ?_⟩; rw [ev_and, hb]; exact ⟨d.2, (key d).2 hd⟩
lemma UW.all {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop}
    (h : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) :
    UW k (fun V m h e => ∀ d, R V m h d e) :=
  (UW.ex (R := fun V m h d e => ¬ R V m h d e) h.not).not.of fun _ _ _ _ => by push Not; rfl
lemma UW.rw {k n} {R} (h : UW n R) (s : Fin n → Fin k) : UW k (fun V m h e => R V m h (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m h e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩

lemma UF.v {k} (i : Fin k) : UF k (fun _ _ _ e => e i) :=
  (UW.un (Un.eq 0 i.succ)).of fun _ _ _ _ => Subtype.ext_iff.symm
/-- a relation of one term -/
lemma UW.s1 {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Prop} {a}
    (hR : UW 1 (fun V m h e => R V m h (e 0))) (ha : UF k a) : UW k (fun V m h e => R V m h (a V m h e)) :=
  (UW.ex (R := fun V m h x e => x = a V m h e ∧ R V m h x) (UW.and ha (hR.rw ![0]))).of
    fun _ _ _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
/-- a relation of a variable and a term -/
lemma UW.s1' {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop} {a}
    (hR : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) (ha : UF k a) :
    UW k (fun V m h e => R V m h (a V m h e) e) :=
  (UW.ex (R := fun V m h x e => x = a V m h e ∧ R V m h x e) (UW.and ha hR)).of
    fun _ _ _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
lemma UF.wk {k a} (ha : UF k a) : UF (k + 1) (fun V m h e => a V m h (fun i => e i.succ)) :=
  UW.rw ha (Fin.cons 0 fun i => i.succ.succ)
lemma UW.s2 {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Prop} {a b}
    (hR : UW 2 (fun V m h e => R V m h (e 0) (e 1))) (ha : UF k a) (hb : UF k b) :
    UW k (fun V m h e => R V m h (a V m h e) (b V m h e)) :=
  UW.s1' (R := fun V m h x e => R V m h x (b V m h e))
    (UW.s1' (R := fun V m h y e => R V m h (e 0) y) (hR.rw ![1, 0]) hb.wk) ha
lemma UW.eq {k a b} (ha : UF k a) (hb : UF k b) : UW k (fun V m h e => a V m h e = b V m h e) :=
  UW.s2 (R := fun _ _ _ x y => x = y) (UF.v (k := 1) 0) ha hb
lemma UW.mem {k a b} (ha : UF k a) (hb : UF k b) : UW k (fun V m h e => m (a V m h e).1 (b V m h e).1) :=
  UW.s2 (R := fun _ m _ x y => m x.1 y.1) (UW.un (Un.mem 0 1)) ha hb
lemma UF.f1 {k} {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m} {a}
    (hf : UW 2 (fun V m h e => e 0 = f V m h (e 1))) (ha : UF k a) : UF k (fun V m h e => f V m h (a V m h e)) :=
  UW.s2 (R := fun V m h x y => x = f V m h y) hf (UF.v 0) ha.wk
lemma UF.f2 {k} {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Wn m} {a b}
    (hf : UW 3 (fun V m h e => e 0 = f V m h (e 1) (e 2))) (ha : UF k a) (hb : UF k b) :
    UF k (fun V m h e => f V m h (a V m h e) (b V m h e)) :=
  UW.s1' (R := fun V m h x e => e 0 = f V m h x (b V m h fun i => e i.succ))
    (UW.s1' (R := fun V m h y e => e 1 = f V m h (e 0) y) (hf.rw ![2, 1, 0]) hb.wk.wk) ha.wk
lemma UF.zo {k} : UF k (fun _ _ h _ => zo h) :=
  (UW.un (R := fun _ m e => ∀ z, ¬ m z (e 0)) (by repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _))).of fun _ _ h _ => (zo_iff h _).symm
lemma UF.zs {k a} (ha : UF k a) : UF k (fun V m h e => zs h (a V m h e)) :=
  UF.f1 (f := fun _ _ h => RegArithmetic.zs h) ((UW.un (R := fun _ m e => sc m (e 0) (e 1)) (by unfold sc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _))).of fun _ _ h _ => (zs_iff h _ _).symm) ha
lemma UF.zadd {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zadd h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => RegArithmetic.zadd h) ((UW.un (un_aG.rw ![1, 2, 0])).of fun _ _ h _ => (zadd_iff h _ _ _).symm) ha hb
lemma UF.zmul {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zmul h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => RegArithmetic.zmul h) ((UW.un (un_mG.rw ![1, 2, 0])).of fun _ _ h _ => (zmul_iff h _ _ _).symm) ha hb
lemma UF.ite {k R a b} {i : ∀ V m h e, Decidable (R V m h e)} (hR : UW k R) (ha : UF k a) (hb : UF k b) :
    UF k (fun V m h e => if R V m h e then a V m h e else b V m h e) :=
  UW.of (((hR.rw Fin.succ).and ha).or ((hR.rw Fin.succ).not.and hb)) fun V m h e => by
    dsimp only; split_ifs with h1 <;> simp [h1]

/-- induction on the numbers of a model -/
lemma UW.ind {k R} (hR : UW (k + 1) R) {V : Type} {m : V → V → Prop} (h : Z V m) (e : Fin k → Wn m)
    (h0 : R V m h (RegArithmetic.zo h :> e)) (hs : ∀ x, R V m h (x :> e) → R V m h (RegArithmetic.zs h x :> e)) (x : Wn m) : R V m h (x :> e) := by
  have := h.ne
  obtain ⟨a, ha⟩ := hR
  have key : ∀ d : Wn m, exEv.choose m (d.1 :> fun i => (e i).1) Empty.elim a ↔ R V m h (d :> e) := fun d => by
    refine Iff.trans ?_ (ha V m h (d :> e))
    exact ev_congr m a (funext fun i => by cases i using Fin.cases <;> rfl) rfl
  refine (key x).1 (h.ind (R := fun x => exEv.choose m (x :> fun i => (e i).1) Empty.elim a) ?_ ?_ ?_ x.2)
  · refine (Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim a) ⟨a, fun _ _ _ => Iff.rfl⟩
      (Fin.cons (fun e => e 0) fun i _ => (e i).1) (fun i => ?_)).of fun e => ev_congr m a (funext fun i => ?_) rfl
    · cases i using Fin.cases
      · exact Tm.v _
      · exact Tm.c _
    · cases i using Fin.cases <;> rfl
  · intro z hz
    obtain rfl : z = (RegArithmetic.zo h).1 := congrArg Subtype.val ((zo_iff h ⟨z, .zero hz⟩).2 hz)
    exact (key _).2 h0
  · intro x y hx h1 hy
    obtain rfl : y = (RegArithmetic.zs h ⟨x, hx⟩).1 := congrArg Subtype.val ((zs_iff h ⟨y, hx.succ hy⟩ ⟨x, hx⟩).2 hy)
    exact (key _).2 (hs ⟨x, hx⟩ ((key ⟨x, hx⟩).1 h1))

/- ## Cantor pairing in a semiring with an order from induction -/
section
variable {A : Type} [CommSemiring A] {lt : A → A → Prop}
/-- the algebraic facts that the induction gives -/
structure Ar (A : Type) [CommSemiring A] (lt : A → A → Prop) : Prop where
  z0 : ∀ x, ¬ lt x 0
  ls : ∀ x z, lt z (x + 1) ↔ lt z x ∨ z = x
  tr : ∀ x y z, lt x y → lt y z → lt x z
  cs : ∀ x : A, x = 0 ∨ ∃ y, x = y + 1
  ca : ∀ a b c : A, a + c = b + c → a = b
  la : ∀ a d, lt a (a + d + 1)
  tt : ∀ x y : A, (∃ d, y = x + d) ∨ ∃ d, x = y + d + 1
  ev : ∀ n : A, ∃ t, 2 * t = n * (n + 1)

variable (H : Ar A lt)
include H
lemma Ar.ne (d : A) : d + 1 ≠ 0 := fun e => H.z0 d (e ▸ (H.ls d d).2 (Or.inr rfl))
lemma Ar.ca' {a b c : A} (h : c + a = c + b) : a = b := H.ca a b c (by rw [add_comm a, add_comm b, h])
lemma Ar.az {a b : A} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  rcases H.cs b with rfl | ⟨c, rfl⟩
  · exact ⟨by simpa using h, rfl⟩
  · exact (H.ne (a + c) (by rw [← h]; ring)).elim
lemma Ar.two {x y : A} (h : 2 * x = 2 * y) : x = y := by
  have key : ∀ x d : A, 2 * x ≠ 2 * (x + d + 1) := fun x d e =>
    H.ne (2 * d + 1) (H.ca' (c := 2 * x) ((by ring : 2 * x + ((2 * d + 1) + 1) = 2 * (x + d + 1)).trans (e.symm.trans (add_zero _).symm)))
  rcases H.tt x y with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rcases H.cs d with rfl | ⟨e, rfl⟩
    · rw [add_zero]
    · exact (key x e (by rw [h]; ring)).elim
  · exact (key y d h.symm).elim
lemma Ar.le {x y : A} (d : A) (h : y = x + d) : x = y ∨ lt x y := by
  subst h
  rcases H.cs d with rfl | ⟨e, rfl⟩
  · left; rw [add_zero]
  · right; have := H.la x e; rwa [show x + (e + 1) = x + e + 1 by ring]
lemma Ar.pr (a b : A) : ∃ c, 2 * c = (a + b) * (a + b + 1) + 2 * b := by
  obtain ⟨t, ht⟩ := H.ev (a + b)
  exact ⟨t + b, by rw [mul_add, ht]⟩
/-- a pair code is not smaller than the sum of its parts plus nothing -/
lemma Ar.tri (n : A) : ∃ t, 2 * (n + t) = n * (n + 1) := by
  rcases H.cs n with rfl | ⟨k, rfl⟩
  · exact ⟨0, by ring⟩
  · obtain ⟨t, ht⟩ := H.ev k
    refine ⟨t, ?_⟩
    rw [mul_add, ht]; ring
variable {P : A → A → A} (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b)
include hP
lemma Ar.pge (a b : A) : ∃ t, P a b = a + b + t + b := by
  obtain ⟨t, ht⟩ := H.tri (a + b)
  exact ⟨t, H.two (by rw [hP, ← ht]; ring)⟩
lemma Ar.p2 (a b : A) : b = P a b ∨ lt b (P a b) := by
  obtain ⟨t, ht⟩ := H.pge hP a b
  exact H.le (a + b + t) (by rw [ht]; ring)
lemma Ar.ps {z a b : A} (h : P a b = z) : ∃ a' b', P a' b' = z + 1 := by
  subst h
  rcases H.cs a with rfl | ⟨c, rfl⟩
  · exact ⟨b + 1, 0, H.two (by rw [mul_add, hP, hP]; ring)⟩
  · exact ⟨c, b + 1, H.two (by rw [mul_add, hP, hP]; ring)⟩
lemma Ar.p0 : P 0 0 = 0 := H.two (by rw [hP]; ring)
lemma Ar.gr {a b i : A} : (lt a (4 * P a b + i) ∧ lt b (4 * P a b + i)) ∨ (i = 0 ∧ a = 0 ∧ b = 0 ∧ 4 * P a b + i = 0) := by
  obtain ⟨t, ht⟩ := H.pge hP a b
  have key : ∀ q r : A, P a b * 4 + i = q → (∃ d, q = r + d + 1) → lt r (4 * P a b + i) := by
    rintro q r h1 ⟨d, h2⟩; rw [show 4 * P a b + i = r + d + 1 by rw [← h2, ← h1]; ring]; exact H.la r d
  rcases H.cs (P a b) with h0 | ⟨p, hp⟩
  · have h1 := H.az (ht.symm.trans h0)
    have h2 := H.az h1.1
    have h3 := H.az h2.1
    obtain ⟨rfl, rfl⟩ := h3
    rcases H.cs i with rfl | ⟨j, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, by rw [h0]; ring⟩
    · exact Or.inl ⟨key _ _ rfl ⟨j, by rw [h0]; ring⟩, key _ _ rfl ⟨j, by rw [h0]; ring⟩⟩
  · left
    have e : P a b * 4 + i = P a b + (P a b + P a b + p + i) + 1 := by
      calc P a b * 4 + i = P a b + P a b + P a b + P a b + i := by ring
        _ = P a b + P a b + P a b + (p + 1) + i := by nth_rewrite 4 [hp]; rfl
        _ = _ := by ring
    refine ⟨key _ _ e ⟨b + t + b + (P a b + P a b + p + i), ?_⟩, key _ _ e ⟨a + b + t + (P a b + P a b + p + i), ?_⟩⟩
    · nth_rewrite 1 [ht]; ring
    · nth_rewrite 1 [ht]; ring
end

/- ## The semiring of the numbers of a model -/
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma zo_add (x : Wn m) : zadd h (zo h) x = x :=
  UW.ind (k := 0) (R := fun V m h e => zadd h (zo h) (e 0) = e 0) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    (zadd_o h _) (fun x ih => (zadd_s h _ _).trans (congrArg (zs h) ih)) x
lemma zs_add (x y : Wn m) : zadd h (zs h x) y = zs h (zadd h x y) :=
  UW.ind (k := 1) (R := fun V m h e => zadd h (zs h (e 1)) (e 0) = zs h (zadd h (e 1) (e 0))) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zadd_o h _).trans (congrArg (zs h) (zadd_o h _).symm))
    (fun y ih => (zadd_s h _ _).trans (congrArg (zs h) (Eq.trans ih (zadd_s h _ _).symm))) y
lemma zadd_comm (x y : Wn m) : zadd h x y = zadd h y x :=
  UW.ind (k := 1) (R := fun V m h e => zadd h (e 1) (e 0) = zadd h (e 0) (e 1)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zadd_o h _).trans (zo_add h _).symm)
    (fun y ih => (zadd_s h _ _).trans ((congrArg (zs h) ih).trans (zs_add h _ _).symm)) y
lemma zadd_assoc (x y z : Wn m) : zadd h (zadd h x y) z = zadd h x (zadd h y z) :=
  UW.ind (k := 2) (R := fun V m h e => zadd h (zadd h (e 1) (e 2)) (e 0) = zadd h (e 1) (zadd h (e 2) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x, y]
    ((zadd_o h _).trans (congrArg (zadd h x) (zadd_o h y).symm))
    (fun z ih => by
      change zadd h (zadd h x y) (zs h z) = zadd h x (zadd h y (zs h z))
      rw [zadd_s, zadd_s, zadd_s]; exact congrArg (zs h) ih) z
lemma zo_mul (x : Wn m) : zmul h (zo h) x = zo h :=
  UW.ind (k := 0) (R := fun V m h e => zmul h (zo h) (e 0) = zo h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    (zmul_o h _) (fun x ih => by
      change zmul h (zo h) (zs h x) = zo h
      rw [zmul_s, zadd_o]; exact ih) x
lemma zmul_add (a b c : Wn m) : zmul h a (zadd h b c) = zadd h (zmul h a b) (zmul h a c) :=
  UW.ind (k := 2) (R := fun V m h e => zmul h (e 1) (zadd h (e 2) (e 0)) = zadd h (zmul h (e 1) (e 2)) (zmul h (e 1) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
    (by change zmul h a (zadd h b (zo h)) = zadd h (zmul h a b) (zmul h a (zo h)); rw [zadd_o, zmul_o, zadd_o])
    (fun c ih => by
      change zmul h a (zadd h b (zs h c)) = zadd h (zmul h a b) (zmul h a (zs h c))
      rw [zadd_s, zmul_s, zmul_s, ← zadd_assoc]; exact congrArg (fun t => zadd h t a) ih) c
lemma zmul_assoc (a b c : Wn m) : zmul h (zmul h a b) c = zmul h a (zmul h b c) :=
  UW.ind (k := 2) (R := fun V m h e => zmul h (zmul h (e 1) (e 2)) (e 0) = zmul h (e 1) (zmul h (e 2) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
    (by change zmul h (zmul h a b) (zo h) = zmul h a (zmul h b (zo h)); rw [zmul_o, zmul_o, zmul_o])
    (fun c ih => by
      change zmul h (zmul h a b) (zs h c) = zmul h a (zmul h b (zs h c))
      rw [zmul_s, zmul_s, zmul_add]; exact congrArg (fun t => zadd h t (zmul h a b)) ih) c
lemma zs_mul (x y : Wn m) : zmul h (zs h x) y = zadd h (zmul h x y) y :=
  UW.ind (k := 1) (R := fun V m h e => zmul h (zs h (e 1)) (e 0) = zadd h (zmul h (e 1) (e 0)) (e 0)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    (by change zmul h (zs h x) (zo h) = zadd h (zmul h x (zo h)) (zo h); rw [zmul_o, zmul_o, zadd_o])
    (fun y ih => by
      change zmul h (zs h x) (zs h y) = zadd h (zmul h x (zs h y)) (zs h y)
      have ih' : zmul h (zs h x) y = zadd h (zmul h x y) y := ih
      rw [zmul_s, zmul_s, zadd_s, zadd_s, ih', zadd_assoc, zadd_assoc, zadd_comm h y x]) y
lemma zmul_comm (x y : Wn m) : zmul h x y = zmul h y x :=
  UW.ind (k := 1) (R := fun V m h e => zmul h (e 1) (e 0) = zmul h (e 0) (e 1)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zmul_o h _).trans (zo_mul h _).symm)
    (fun y ih => by
      change zmul h x (zs h y) = zmul h (zs h y) x
      rw [zmul_s, zs_mul]; exact congrArg (fun t => zadd h t x) ih) y
lemma zone_mul (x : Wn m) : zmul h (zs h (zo h)) x = x := by rw [zs_mul, zo_mul, zo_add]
end

/-- the semiring of the numbers -/
noncomputable abbrev sr {V : Type} {m : V → V → Prop} (h : Z V m) : CommSemiring (Wn m) where
  add := zadd h
  zero := zo h
  mul := zmul h
  one := zs h (zo h)
  add_assoc := zadd_assoc h
  zero_add := zo_add h
  add_zero := zadd_o h
  add_comm := zadd_comm h
  nsmul := @nsmulRec _ ⟨zo h⟩ ⟨zadd h⟩
  mul_assoc := zmul_assoc h
  one_mul := zone_mul h
  mul_one x := (zmul_comm h _ _).trans (zone_mul h x)
  zero_mul := zo_mul h
  mul_zero := zmul_o h
  left_distrib := zmul_add h
  right_distrib a b c := by
    change zmul h (zadd h a b) c = zadd h (zmul h a c) (zmul h b c)
    rw [zmul_comm h (zadd h a b) c, zmul_add, zmul_comm h c a, zmul_comm h c b]
  mul_comm := zmul_comm h
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma zs_eq (x : Wn m) : letI := sr h; zs h x = x + 1 := by
  let := sr h
  exact ((zadd_s h x (zo h)).trans (congrArg (zs h) (zadd_o h x))).symm
lemma n2 : letI := sr h; zs h (zs h (zo h)) = 2 := by
  let := sr h
  rw [zs_eq h (zs h (zo h))]; exact one_add_one_eq_two
lemma n4 : letI := sr h; zs h (zs h (zs h (zs h (zo h)))) = 4 := by
  let := sr h
  rw [zs_eq h (zs h (zs h (zs h (zo h)))), zs_eq h (zs h (zs h (zo h))), n2 h]; norm_num
lemma arW : letI := sr h; Ar (Wn m) (fun x y => m x.1 y.1) := by
  let := sr h
  refine ⟨lt_o h, fun x z => ?_, fun x y z h1 h2 => (h.ntr z.2 y.1 h2).2 x.1 h1, fun x => ?_, fun a b c => ?_, fun a d => ?_, fun x y => ?_, fun n => ?_⟩
  · rw [← zs_eq h]; exact lt_s h x z
  · have := UW.ind (k := 0) (R := fun V m h e => e 0 = zo h ∨ ∃ y, e 0 = zs h y) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
      (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩) x
    exact this.imp id fun ⟨y, hy⟩ => ⟨y, hy.trans (zs_eq h y)⟩
  · refine UW.ind (k := 2) (R := fun V m h e => zadd h (e 1) (e 0) = zadd h (e 2) (e 0) → e 1 = e 2) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
      (fun e => ?_) (fun c ih e => ih ?_) c
    · exact (zadd_o h a).symm.trans (Eq.trans e (zadd_o h b))
    · exact zs_inj h ((zadd_s h a c).symm.trans (Eq.trans e (zadd_s h b c)))
  · rw [← zs_eq h]
    refine UW.ind (k := 1) (R := fun V m h e => m (e 1).1 (zs h (zadd h (e 1) (e 0))).1) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a] ?_ (fun d ih => ?_) d
    · change m a.1 (zs h (zadd h a (zo h))).1
      rw [zadd_o]; exact (lt_s h _ _).2 (Or.inr rfl)
    · change m a.1 (zs h (zadd h a (zs h d))).1
      rw [zadd_s]; exact (lt_s h _ _).2 (Or.inl ih)
  · have := UW.ind (k := 1) (R := fun V m h e => (∃ d, e 1 = zadd h (e 0) d) ∨ ∃ d, e 0 = zs h (zadd h (e 1) d)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![y]
      (Or.inl ⟨y, (zo_add h y).symm⟩) (fun x ih => ?_) x
    · exact this.imp id fun ⟨d, hd⟩ => ⟨d, Eq.trans hd (zs_eq h _)⟩
    · change (∃ d, y = zadd h (zs h x) d) ∨ ∃ d, zs h x = zs h (zadd h y d)
      have ih' : (∃ d, y = zadd h x d) ∨ ∃ d, x = zs h (zadd h y d) := ih
      rcases ih' with ⟨d, hd⟩ | ⟨d, hd⟩
      · have cs := UW.ind (k := 0) (R := fun V m h e => e 0 = zo h ∨ ∃ y, e 0 = zs h y) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
          (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩) d
        rcases cs with e | ⟨d', e⟩
        · right; refine ⟨zo h, ?_⟩
          obtain rfl : d = zo h := e
          rw [zadd_o] at hd ⊢; rw [hd]
        · left; refine ⟨d', ?_⟩
          obtain rfl : d = zs h d' := e
          rw [hd, zadd_s, zs_add]
      · right; exact ⟨zs h d, by rw [zadd_s, ← hd]⟩
  · have := UW.ind (k := 0) (R := fun V m h e => ∃ t, zmul h (zs h (zs h (zo h))) t = zmul h (e 0) (zs h (e 0))) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
      ⟨zo h, (zmul_o h _).trans (zo_mul h _).symm⟩ (fun n ih => ?_) n
    · obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩; rw [← n2 h, ← zs_eq h]; exact ht
    · obtain ⟨t, ht⟩ := ih
      refine ⟨zadd h t (zs h n), ?_⟩
      have ht' : zmul h (zs h (zs h (zo h))) t = zmul h n (zs h n) := ht
      rw [n2 h, zs_eq h] at ht'
      change zmul h (zs h (zs h (zo h))) (zadd h t (zs h n)) = zmul h (zs h n) (zs h (zs h n))
      rw [n2 h, zs_eq h (zs h n), zs_eq h n]
      change 2 * t = n * (n + 1) at ht'
      change 2 * (t + (n + 1)) = (n + 1) * (n + 1 + 1)
      rw [mul_add, ht']; ring
lemma Px (a b : Wn m) : ∃ c, zmul h (zs h (zs h (zo h))) c =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := by
  let := sr h
  obtain ⟨c, hc⟩ := (arW h).pr a b
  exact ⟨c, by rw [n2 h, zs_eq h]; exact hc⟩
/-- the pair code -/
noncomputable def zP (a b : Wn m) : Wn m := (Px h a b).choose
lemma zP_s (a b : Wn m) : zmul h (zs h (zs h (zo h))) (zP h a b) =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := (Px h a b).choose_spec
lemma zP_r (a b : Wn m) : letI := sr h; 2 * zP h a b = (a + b) * (a + b + 1) + 2 * b := by
  let := sr h
  have := zP_s h a b
  rw [n2 h, zs_eq h] at this; exact this
lemma zP_iff (c a b : Wn m) : c = zP h a b ↔ zmul h (zs h (zs h (zo h))) c =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := by
  let := sr h
  refine ⟨fun e => e ▸ zP_s h a b, fun e => (arW h).two ?_⟩
  have := Eq.trans e (zP_s h a b).symm
  rwa [n2 h] at this
/-- the numerals -/
noncomputable def nm (n : ℕ) : Wn m := Nat.rec (zo h) (fun _ x => zs h x) n
/-- the formula codes -/
noncomputable def zg (i : Fin 4) (a b : Wn m) : Wn m := zadd h (zmul h (zs h (zs h (zs h (zs h (zo h))))) (zP h a b)) (nm h i.val)
end
lemma UF.zP {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zP h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => RegArithmetic.zP h) (UW.of (R := fun V m h e => RegArithmetic.zmul h (RegArithmetic.zs h (RegArithmetic.zs h (RegArithmetic.zo h))) (e 0) =
    RegArithmetic.zadd h (RegArithmetic.zmul h (RegArithmetic.zadd h (e 1) (e 2)) (RegArithmetic.zs h (RegArithmetic.zadd h (e 1) (e 2)))) (RegArithmetic.zmul h (RegArithmetic.zs h (RegArithmetic.zs h (RegArithmetic.zo h))) (e 2)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) fun _ _ h _ => (zP_iff h _ _ _).symm) ha hb
lemma UF.nm {k} : ∀ n, UF k (fun _ _ h _ => nm h n)
  | 0 => UF.zo
  | n + 1 => UF.zs (UF.nm n)
lemma UF.zg {k a b} (i : Fin 4) (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zg h i (a V m h e) (b V m h e)) :=
  UF.zadd (UF.zmul (UF.zs (UF.zs (UF.zs (UF.zs UF.zo)))) (UF.zP ha hb)) (UF.nm _)
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma zP_su (z : Wn m) : ∃ a b, zP h a b = z := by
  let := sr h
  refine UW.ind (k := 0) (R := fun V m h e => ∃ a b, zP h a b = e 0) (by repeat first | with_reducible refine UF.zP ?_ ?_ | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    ⟨zo h, zo h, (arW h).p0 (zP_r h)⟩ (fun z ih => ?_) z
  obtain ⟨a, b, hab⟩ := ih
  obtain ⟨a', b', h1⟩ := (arW h).ps (zP_r h) hab
  exact ⟨a', b', h1.trans (zs_eq h z).symm⟩
lemma zg_su (z : Wn m) : ∃ i a b, zg h i a b = z := by
  have key := UW.ind (k := 0) (R := fun V m h e => ∃ q, let w := zmul h (zs h (zs h (zs h (zs h (zo h))))) q
      e 0 = w ∨ e 0 = zs h w ∨ e 0 = zs h (zs h w) ∨ e 0 = zs h (zs h (zs h w))) (by dsimp only; repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    ⟨zo h, Or.inl (zmul_o h _).symm⟩ (fun z ih => ?_) z
  · obtain ⟨q, hq⟩ := key
    obtain ⟨a, b, rfl⟩ := zP_su h q
    rcases hq with e | e | e | e
    · exact ⟨0, a, b, Eq.trans (zadd_o h _) e.symm⟩
    · exact ⟨1, a, b, Eq.trans (Eq.trans (zadd_s h _ _) (congrArg _ (zadd_o h _))) e.symm⟩
    · refine ⟨2, a, b, Eq.trans ?_ e.symm⟩
      change zadd h _ (zs h (zs h (zo h))) = _
      rw [zadd_s, zadd_s, zadd_o]
    · refine ⟨3, a, b, Eq.trans ?_ e.symm⟩
      change zadd h _ (zs h (zs h (zs h (zo h)))) = _
      rw [zadd_s, zadd_s, zadd_s, zadd_o]
  · obtain ⟨q, hq⟩ := ih
    rcases hq with e | e | e | e
    · exact ⟨q, Or.inr (Or.inl (congrArg (zs h) e))⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inl (congrArg (zs h) e)))⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inr (congrArg (zs h) e)))⟩
    · refine ⟨zs h q, Or.inl ?_⟩
      refine Eq.trans (congrArg (zs h) e) ?_
      rw [zmul_s, zadd_s, zadd_s, zadd_s, zadd_s, zadd_o]
lemma zar : exArithmetic.choose (fun (x y : Wn m) => m x.1 y.1) (zo h) (zs h) (zadd h) (zmul h) (zP h) (zg h) := by
  let := sr h
  refine (exArithmetic.choose_spec _ _ _ _ _ _ _).2 ⟨lt_o h, lt_s h, (arW h).tr, fun x => ?_, zo_add h, zadd_o h, zadd_s h,
    zmul_o h, zmul_s h, zP_s h, fun _ _ _ => rfl, zP_su h, (arW h).p2 (zP_r h), zg_su h, fun i a b => ?_⟩
  · exact ((arW h).cs x).imp id fun ⟨y, hy⟩ => ⟨y, hy.trans (zs_eq h y).symm⟩
  · have e : zg h i a b = 4 * zP h a b + nm h i.val := by unfold zg; rw [n4 h]; rfl
    rw [e]
    refine ((arW h).gr (zP_r h) (a := a) (b := b) (i := nm h i.val)).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨?_, h2, h3, h4⟩
    fin_cases i
    · rfl
    · exact ((arW h).ne _ ((zs_eq h (nm h 0)).symm.trans h1)).elim
    · exact ((arW h).ne _ ((zs_eq h (nm h 1)).symm.trans h1)).elim
    · exact ((arW h).ne _ ((zs_eq h (nm h 2)).symm.trans h1)).elim
end

/- ## The transition relation is definable -/
/-- a list of six registers -/
def V6 {W : Type} (v : Fin 6 → W) (a b c d e f : W) : Prop := v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e ∧ v 5 = f
lemma v6 {W : Type} (v : Fin 6 → W) (a b c d e f : W) : v = ![a, b, c, d, e, f] ↔ V6 v a b c d e f := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩; funext i; fin_cases i <;> assumption
lemma vite {W : Type} (v a b : W) (c : Prop) [Decidable c] : v = (if c then a else b) ↔ (c ∧ v = a) ∨ (¬ c ∧ v = b) := by
  split_ifs with h <;> simp [h]
lemma UF.ax {k a h' b c j t w} (ha : UF k a) (hh : UF k h') (hb : UF k b) (hc : UF k c) (hj : UF k j) (ht : UF k t) (hw : UF k w) :
    UF k (fun V m h e => (exAx.choose (RegArithmetic.zo h) (RegArithmetic.zP h) (RegArithmetic.zg h) (a V m h e) (h' V m h e) (b V m h e) (c V m h e) (j V m h e) (t V m h e) (w V m h e)).1) ∧
    UF k (fun V m h e => (exAx.choose (RegArithmetic.zo h) (RegArithmetic.zP h) (RegArithmetic.zg h) (a V m h e) (h' V m h e) (b V m h e) (c V m h e) (j V m h e) (t V m h e) (w V m h e)).2) := by
  simp only [exAx.choose_spec]
  constructor <;> repeat first | with_reducible assumption | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)
lemma uw_adv : UW 12 (fun _ _ h e => exAdvance.choose (zo h) (zs h) (zadd h) (zP h) (zg h) (fun i => e (Fin.castAdd 6 i)) (fun i => e (Fin.natAdd 6 i))) := by
  simp only [exAdvance.choose_spec, vite, v6, V6, ne_eq]
  repeat first | with_reducible refine (UF.ax ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 | with_reducible refine (UF.ax ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)
lemma uw_seed : UW 6 (fun _ _ h e => e = ![zs h (zs h (zs h (zo h))), zo h, zo h, zs h (zs h (zs h (zo h))), zo h, zo h]) := by
  simp only [v6, V6]
  repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)

end RegArithmetic
end

section
-- TapeLaws
/- Machine simulation, allowing nonstandard run lengths. The transition table
   and finite-window predicates follow @bigdegenenergy, via LTS Wiki
   https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L148-L249 -/
namespace Physical
open C14External.K230 (TR TL)
structure Tape (N : Type) [CommSemiring N] where
  T : Type
  blank : T
  put : Bool → T → T
  rep : N → Bool → T → T
  pad : N → T
  C : ℕ → T → T → Prop
  Z : ℕ → T → T → Prop
  nil : put false blank = blank
  rep0 : ∀ b l, rep 0 b l = l
  repS : ∀ n b l, rep (n+1) b l = put b (rep n b l)
  repA : ∀ n k b l, rep (n+k) b l = rep n b (rep k b l)
  pad0 : pad 0 = blank
  padS : ∀ n, pad (n+1) = put false (put true (put true (pad n)))
  zcons : ∀ q b l r, Z q (put b l) r ↔ C q l (put b r)
  right : ∀ {q b w q'}, TR q b w q' → ∀ l r, C q l (put b r) → C q' (put w l) r
  left : ∀ {q b w q'}, TL q b w q' → ∀ l r, C q l (put b r) → Z q' l (put w r)
  scanR : ∀ {q b w}, TR q b w q → ∀ n l r, C q l (rep n b r) → C q (rep n w l) r
  scanL : ∀ {q b w}, TL q b w q → ∀ n l r, Z q (rep n b l) r → Z q l (rep n w r)
  pad_run : ∀ t l, C 0 l (pad t) → Z 40 (put true l) (pad (t+1))
  nohalt : ∀ l r, C 230 l r → False

end Physical
end

section
-- Blocks
-- Credit: @bigdegenenergy
-- Adapted from the finite run and window proofs via LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L148-L375
namespace Physical
open C14External.K230 (TR TL Cf sx reach mv wr nx rp fine fine1 cz cz_true cz_false incr fine_mono)
def Via (P Q : Prop) : Prop := P → Q
theorem Via.refl {P} : Via P P := fun x => x
theorem Via.trans {P Q R} (h : Via P Q) (k : Via Q R) : Via P R := fun x => k (h x)

variable {N : Type} [CommSemiring N] (M : Tape N)

def pref (p : List Bool) (l : M.T) : M.T := p.foldr M.put l
theorem pref_append (p q : List Bool) (l : M.T) :
    pref M (p ++ q) l = pref M p (pref M q l) := List.foldr_append ..
theorem pref_rp (n : ℕ) (b : Bool) (l : M.T) : pref M (rp n b) l = M.rep n b l := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact (M.rep0 b l).symm
  | succ n ih =>
    rw [Nat.cast_succ, M.repS, ← ih]
    rfl

theorem rep_comm (n : N) (b : Bool) (l : M.T) :
    M.rep n b (M.put b l) = M.put b (M.rep n b l) := by
  have h := M.repA n 1 b l
  rw [M.repS, show M.rep 1 b l = M.put b l by
    simpa only [zero_add,M.rep0] using M.repS 0 b l] at h
  exact h.symm

theorem goR {q b w q'} (h : TR q b w q') {l r X} (k : Via (M.C q' (M.put w l) r) X) :
    Via (M.C q l (M.put b r)) X := fun h0 => k (M.right h l r h0)
theorem goL {q b w q'} (h : TL q b w q') {l r X} (k : Via (M.Z q' l (M.put w r)) X) :
    Via (M.C q l (M.put b r)) X := fun h0 => k (M.left h l r h0)
theorem goZ {q b w q'} (h : TL q b w q') {l r X} (k : Via (M.Z q' l (M.put w r)) X) :
    Via (M.Z q (M.put b l) r) X := by rw [M.zcons]; exact goL M h k
theorem goZR {q b w q'} (h : TR q b w q') {l r X} (k : Via (M.C q' (M.put w l) r) X) :
    Via (M.Z q (M.put b l) r) X := by rw [M.zcons]; exact goR M h k
theorem scanR {q b w} (h : TR q b w q) (n : N) (l r) :
    Via (M.C q l (M.rep n b r)) (M.C q (M.rep n w l) r) := M.scanR h n l r
theorem scanL {q b w} (h : TL q b w q) (n : N) (l r) :
    Via (M.Z q (M.rep n b l) r) (M.Z q l (M.rep n w r)) := M.scanL h n l r

def cf (c : Cf) (L R : M.T) : Prop :=
  cond c.1 (M.Z c.2.1 (pref M c.2.2.1 L) (pref M c.2.2.2 R))
    (M.C c.2.1 (pref M c.2.2.1 L) (pref M c.2.2.2 R))

theorem sx_sound (c d : Cf) (h : sx c = some d) (L R) : Via (cf M c L R) (cf M d L R) := by
  obtain ⟨o,q,l,r⟩ := c
  cases o with
  | true =>
    cases l with
    | nil => simp [sx] at h
    | cons a l =>
      simp only [sx, Option.some.injEq] at h
      subst d
      exact (M.zcons q a (pref M l L) (pref M r R)).mp
  | false =>
    cases r with
    | nil => simp [sx] at h
    | cons b r =>
      simp only [sx] at h
      cases hq : Nat.blt q 230 with
      | false => rw [hq] at h; simp at h
      | true =>
        have hq' : q < 230 := by simpa using hq
        rw [hq] at h
        cases hm : mv q b with
        | true =>
          rw [hm] at h; simp only [cond_true, Option.some.injEq] at h; subst d
          exact M.right ⟨hq',hm,rfl,rfl⟩ (pref M l L) (pref M r R)
        | false =>
          rw [hm] at h; simp only [cond_true,cond_false,Option.some.injEq] at h; subst d
          exact M.left ⟨hq',hm,rfl,rfl⟩ (pref M l L) (pref M r R)

theorem win : ∀ (n : ℕ) (c t : Cf), reach n c t = true → ∀ L R, Via (cf M c L R) (cf M t L R)
  | 0, c, t, h, L, R => by simp only [reach, decide_eq_true_eq] at h; subst t; exact .refl
  | n+1, c, t, h, L, R => by
    unfold reach at h
    split at h
    · rename_i e; subst t; exact .refl
    · split at h
      · rename_i d hd
        exact (sx_sound M c d hd L R).trans (win n d t h L R)
      · simp at h

def leftEnd (p : List Bool) := pref M p (M.put true M.blank)
def A (p : List Bool) (R : M.T) := M.C 84 (M.put true M.blank) (pref M p.reverse R)
theorem A_cons (b : Bool) (p : List Bool) (R : M.T) :
    A M (b :: p) R = A M p (M.put b R) := by
  rw [A,List.reverse_cons,pref_append]; rfl

theorem last (R : M.T) : Via (M.Z 2 M.blank (M.put true R)) (A M [] R) := by
  have h := win M 60 (false, 2, rp 12 false, [false, true]) (false, 84, true :: rp 13 false, [])
    (by decide +kernel) M.blank R
  change Via (M.C 2 (pref M (rp 12 false) M.blank) (M.put false (M.put true R)))
    (M.C 84 (M.put true (pref M (rp 13 false) M.blank)) R) at h
  have z (n : ℕ) : pref M (rp n false) M.blank = M.blank := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (M.put false) ih).trans M.nil
  rw [z,z, ← M.zcons, M.nil] at h
  exact h

theorem ret : ∀ (p : List Bool) (k : ℕ) (R : M.T), k < 8 → fine k p →
    Via (M.Z (cz k) (leftEnd M p) R) (A M p R)
  | [], k, R, hk, _ => goZ M (cz_true k hk) (last M R)
  | true :: p, k, R, hk, h => by
    rw [A_cons]
    exact goZ M (cz_true k hk) (ret p 0 (M.put true R) (by omega) h)
  | false :: p, k, R, hk, h => by
    rw [A_cons]
    exact goZ M (cz_false k (by have := h.1; omega)) (ret p (k+1) (M.put false R) h.1 h.2)

theorem ret1 : ∀ (p : List Bool) (R : M.T), fine1 p →
    Via (M.Z 1 (leftEnd M p) R) (A M p R)
  | [], R, _ => goZ M (b := true) (q' := 2) (w := true) (by decide +kernel) (last M R)
  | true :: p, R, h => by
    rw [A_cons]
    exact goZ M (b := true) (q' := 2) (w := true) (by decide +kernel) (ret M p 0 _ (by omega) h)
  | false :: p, R, h => by
    rw [A_cons]
    exact goZ M (b := false) (q' := 1) (w := false) (by decide +kernel) (ret1 p _ h)

theorem ret1z (n : N) (p : List Bool) (R : M.T) (h : fine1 p) :
    Via (M.Z 1 (M.rep n false (leftEnd M p)) R) (A M p (M.rep n false R)) :=
  (scanL M (q := 1) (b := false) (w := false) (by decide +kernel) n _ _).trans (ret1 M p _ h)
end Physical
end

section
-- PathIncr
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L334-L375 (via LTS Wiki)
namespace Physical
open C14External.K230 (fine fine1 fine_mono incr)
variable {N : Type} [CommSemiring N] (M : Tape N)

theorem tail6 (a m : N) (l R : M.T) :
    Via (M.C 6 l (M.rep a false (M.rep (m+1) true (M.put false R))))
      (M.Z 1 (M.rep (a+m) false l) (M.put true (M.put false R))) := by
  refine (scanR M (q := 6) (b := false) (w := false) (by decide +kernel) a _ _).trans ?_
  rw [M.repS]
  refine goR M (w := false) (q' := 10) (by decide +kernel) ?_
  refine (scanR M (q := 10) (b := true) (w := false) (by decide +kernel) m _ _).trans ?_
  refine goL M (w := false) (q' := 16) (by decide +kernel) ?_
  rw [rep_comm]
  refine goZ M (w := true) (q' := 1) (by decide +kernel) ?_
  rw [← M.repA, add_comm m a]
  exact .refl

theorem inc4 : ∀ (q : List Bool) (a m : N) (R : M.T), fine 0 q → ∃ d : N,
    Via (M.Z 4 (leftEnd M q) (M.rep a false (M.rep (m+1) true (M.put false R))))
      (A M (incr q) (M.rep (a+m+d) false (M.put true (M.put false R))))
  | [], a, m, R, _ => by
    refine ⟨1, ?_⟩
    change Via (M.Z 4 (M.put true M.blank) _) (A M [] _)
    refine goZ M (w := false) (q' := 4) (by decide +kernel) ?_
    have h0 : Via (M.Z 4 M.blank (M.put false (M.rep a false (M.rep (m+1) true (M.put false R)))))
        (M.C 6 (M.put true M.blank) (M.rep (a+1) false (M.rep (m+1) true (M.put false R)))) := by
      rw [M.repS a false]
      have h := M.right (q := 4) (b := false) (w := true) (q' := 6) (by decide +kernel)
        M.blank (M.put false (M.rep a false (M.rep (m+1) true (M.put false R))))
      rw [← M.zcons,M.nil] at h
      exact h
    refine h0.trans ((tail6 M (a+1) m _ R).trans ?_)
    rw [show a + m + 1 = a + 1 + m by ring]
    exact ret1z M (a+1+m) [] _ trivial
  | false :: q, a, m, R, h => by
    refine ⟨0, ?_⟩
    rw [incr,add_zero]
    change Via (M.Z 4 (M.put false (leftEnd M q)) _) _
    refine goZR M (w := true) (q' := 6) (by decide +kernel) ?_
    refine (tail6 M a m _ R).trans ?_
    exact ret1z M (a+m) (true :: q) _ (fine_mono q (by omega) h.2)
  | true :: q, a, m, R, h => by
    obtain ⟨d,k⟩ := inc4 q (a+1) m R h
    refine ⟨d, ?_⟩
    change Via (M.Z 4 (M.put true (leftEnd M q)) _) _
    refine goZ M (w := false) (q' := 4) (by decide +kernel) ?_
    rw [incr,A_cons,← M.repS,← M.repS,show a+m+d+1 = a+1+m+d by ring]
    exact k
end Physical
end

section
-- GateClosure
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean#L1-L395 (via LTS Wiki)
namespace GateClosure

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open C14Cert
open RegZF (zf_rep no_two_cycle exists_insert)
open RegDefs (exN)
open scoped Classical
open RegArithmetic
private theorem Un.empty {k : ℕ} (i : Fin k) :
    Un k (fun _ m e => ∀ x, ¬ m x (e i)) :=
  Un.all (R := fun _ m x e => ¬ m x (e i)) (Un.mem 0 i.succ).not

private theorem Un.natural {k : ℕ} (i : Fin k) :
    Un k (fun _ m e => exN.choose m (e i)) := by
  have h : Un k (fun V m e => ∀ I : V,
      (∀ z, (∀ x, ¬ m x z) → m z I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m (e i) I) := by
    repeat first
      | with_reducible exact Un.empty _
      | with_reducible exact Un.mem _ _
      | with_reducible exact Un.eq _ _
      | with_reducible refine Un.all ?_
      | with_reducible refine Un.imp ?_ ?_
      | with_reducible refine Un.iff ?_ ?_
      | with_reducible refine Un.or ?_ ?_
  exact h.of fun V m e => (exN.choose_spec m (e i)).symm

private theorem naturalBound {V : Type} {m : V → V → Prop} (h : Z V m) :
    ∃ I, ∀ x, exN.choose m x → m x I := by
  have hi := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at hi
  rw [ev_exs] at hi
  obtain ⟨I, hI⟩ := hi
  rw [ev_and, ev_all, ev_ballMem] at hI
  refine ⟨I, fun x hx => (exN.choose_spec m x).1 hx I (fun z hz => ?_) (fun y z hy hz => ?_)⟩
  · have he := hI.1 z
    rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at he
    exact he hz
  · have hy' := hI.2 y (by rw [tv_bvar]; exact hy)
    rw [ev_all] at hy'
    have hs := hy' z
    rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at hs
    exact hs fun v => (hz v).trans or_comm

private def Tuple {V : Type} (m : V → V → Prop) : (n : ℕ) → V → (Fin n → V) → Prop
  | 0, q, _ => ∀ z, ¬ m z q
  | n + 1, q, u => ∃ p, isP m q (u 0) p ∧ Tuple m n p (fun i => u i.succ)

private theorem Un.tuple {n k : ℕ} (z : Fin k) (u : Fin n → Fin k) :
    Un k (fun _ m e => Tuple m n (e z) (fun i => e (u i))) := by
  induction n generalizing k with
  | zero => exact Un.empty z
  | succ n ih =>
    exact Un.ex (R := fun _ m p e =>
      isP m (e z) (e (u 0)) p ∧ Tuple m n p (fun i => e (u i.succ)))
      ((Un.pair z.succ (u 0).succ 0).and (ih 0 fun i => (u i.succ).succ))

private theorem tupleExists {V : Type} {m : V → V → Prop} (h : Z V m) {n : ℕ}
    (u : Fin n → V) : ∃ q, Tuple m n q u := by
  induction n with
  | zero => exact zf_empty h
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (fun i => u i.succ)
    obtain ⟨q, hq⟩ := Z.pex h (u 0) p
    exact ⟨q, p, hq, hp⟩

private theorem tupleInjective {V : Type} {m : V → V → Prop} (h : Z V m) {n : ℕ}
    {q : V} {u v : Fin n → V} (hu : Tuple m n q u) (hv : Tuple m n q v) : u = v := by
  induction n generalizing q with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨p, hp, ht⟩ := hu
    obtain ⟨p', hp', ht'⟩ := hv
    obtain ⟨h0, rfl⟩ := Z.pinj h hp hp'
    have hs := ih ht ht'
    funext i
    refine Fin.cases h0 (fun j => congrFun hs j) i

private theorem tupleBound {V : Type} {m : V → V → Prop} (h : Z V m) (I : V) (n : ℕ) :
    ∃ X, ∀ q (u : Fin n → V), (∀ i, m (u i) I) → Tuple m n q u → m q X := by
  induction n with
  | zero =>
    obtain ⟨o, ho⟩ := zf_empty h
    obtain ⟨X, hX⟩ := zf_pair h o o
    refine ⟨X, fun q u _ hq => (hX q).2 (Or.inl ?_)⟩
    exact (zf_ext h q o).2 fun x => ⟨fun hx => False.elim (hq x hx),
      fun hx => False.elim (ho x hx)⟩
  | succ n ih =>
    obtain ⟨Y, hY⟩ := ih
    obtain ⟨B, hB⟩ := Z.un2 h I Y
    obtain ⟨C, hC⟩ := Z.pow h B
    obtain ⟨X, hX⟩ := Z.pow h C
    refine ⟨X, ?_⟩
    rintro q u hu ⟨p, hp, hq⟩
    have hb : m p B := (hB p).2 (Or.inr (hY p _ (fun i => hu i.succ) hq))
    have ha : m (u 0) B := (hB _).2 (Or.inl (hu 0))
    obtain ⟨s, d, hs, hd, hpair⟩ := hp
    apply (hX q).2
    intro z hz
    rcases (hpair z).1 hz with hz | hz
    · subst z
      exact (hC s).2 fun v hv => ((hs v).1 hv).symm ▸ ha
    · subst z
      refine (hC d).2 fun v hv => ?_
      rcases (hd v).1 hv with rfl | rfl
      · exact ha
      · exact hb

private theorem Un.allSix {k : ℕ}
    {R : ∀ (V : Type) (_ : V → V → Prop), (Fin 6 → V) → (Fin k → V) → Prop}
    (h : Un (k + 6) (fun V m e =>
      R V m ![e 0, e 1, e 2, e 3, e 4, e 5] (fun i => e i.succ.succ.succ.succ.succ.succ))) :
    Un k (fun V m e => ∀ u, R V m u e) := by
  have h' : Un k (fun V m e => ∀ a b c d f g : V, R V m ![g, f, d, c, b, a] e) :=
    Un.all (Un.all (Un.all (Un.all (Un.all (Un.all h)))))
  apply h'.of
  intro V m e
  constructor
  · intro hs u
    have hu : ![u 0, u 1, u 2, u 3, u 4, u 5] = u := by
      funext i
      fin_cases i <;> rfl
    simpa only [hu] using hs (u 5) (u 4) (u 3) (u 2) (u 1) (u 0)
  · intro hs a b c d f g
    exact hs _

private theorem Un.exSix {k : ℕ}
    {R : ∀ (V : Type) (_ : V → V → Prop), (Fin 6 → V) → (Fin k → V) → Prop}
    (h : Un (k + 6) (fun V m e =>
      R V m ![e 0, e 1, e 2, e 3, e 4, e 5] (fun i => e i.succ.succ.succ.succ.succ.succ))) :
    Un k (fun V m e => ∃ u, R V m u e) :=
  (Un.allSix (R := fun V m u e => ¬ R V m u e) h.not).not.of
    (fun _ _ _ => not_forall_not)

private theorem Un.naturals {k : ℕ} (a : Fin 6 → Fin k) :
    Un k (fun _ m e => ∀ i, exN.choose m (e (a i))) :=
  Un.allFin (fun i => Un.natural (a i))

private theorem Un.sentenceAt {n k : ℕ} (φ : SetTheorySemisentence n) (a : Fin n → Fin k) :
    Un k (fun _ m e => exEv.choose m (fun i => e (a i)) Empty.elim φ) :=
  (show Un n (fun _ m e => exEv.choose m e Empty.elim φ) from ⟨φ, fun _ _ _ => Iff.rfl⟩).rw a

private theorem appendProject {V : Type} {n k l : ℕ} (e : Fin l → V) (a : Fin n → Fin l) (b : Fin k → Fin l) :
    (fun i => e (Fin.append a b i)) = Fin.append (fun i => e (a i)) (fun i => e (b i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem Un.edge {k : ℕ} (σ : SetTheorySemisentence 12) (a b : Fin 6 → Fin k) :
    Un k (fun _ m e =>
      exEv.choose m (Fin.append (fun i => e (a i)) (fun i => e (b i))) Empty.elim σ) :=
  (Un.sentenceAt σ (Fin.append a b)).of fun _ _ e => by rw [appendProject e a b]

private def InSet {V : Type} (m : V → V → Prop) (D : V) (u : Fin 6 → V) : Prop :=
  ∃ q, Tuple m 6 q u ∧ m q D

private theorem Un.inSet {k : ℕ} (D : Fin k) (u : Fin 6 → Fin k) :
    Un k (fun _ m e => InSet m (e D) (fun i => e (u i))) :=
  Un.ex (R := fun _ m q e => Tuple m 6 q (fun i => e (u i)) ∧ m q (e D))
    ((Un.tuple (n := 6) 0 (fun i => (u i).succ)).and (Un.mem 0 D.succ))

private theorem vecSix {V : Type} {k : ℕ} (x : Fin k → V) (a : Fin 6 → Fin k) :
    ![x (a 0), x (a 1), x (a 2), x (a 3), x (a 4), x (a 5)] = fun i => x (a i) := by
  funext i
  fin_cases i <;> rfl

private def SeedClosed {V : Type} (m : V → V → Prop) (ι : SetTheorySemisentence 6)
    (D : V) : Prop :=
  ∀ u : Fin 6 → V, (∀ i, exN.choose m (u i)) →
    exEv.choose m u Empty.elim ι → InSet m D u

private theorem Un.seedClosed {k : ℕ} (ι : SetTheorySemisentence 6) (D : Fin k) :
    Un k (fun _ m e => SeedClosed m ι (e D)) := by
  unfold SeedClosed
  apply Un.allSix
  let a : Fin 6 → Fin (k + 6) := ![0, 1, 2, 3, 4, 5]
  let d := D.succ.succ.succ.succ.succ.succ
  have h := (Un.naturals a).imp ((Un.sentenceAt ι a).imp (Un.inSet d a))
  apply h.of
  intro V m e
  have hv : ![e 0, e 1, e 2, e 3, e 4, e 5] = fun i => e (a i) := vecSix e a
  rw [hv]

private def StepClosed {V : Type} (m : V → V → Prop) (σ : SetTheorySemisentence 12)
    (D : V) : Prop :=
  ∀ u v : Fin 6 → V, (∀ i, exN.choose m (u i)) → (∀ i, exN.choose m (v i)) →
    InSet m D u → exEv.choose m (Fin.append u v) Empty.elim σ → InSet m D v

private theorem Un.stepClosed {k : ℕ} (σ : SetTheorySemisentence 12) (D : Fin k) :
    Un k (fun _ m e => StepClosed m σ (e D)) := by
  unfold StepClosed
  apply Un.allSix
  apply Un.allSix
  let a : Fin 6 → Fin (k + 6 + 6) := ![6, 7, 8, 9, 10, 11]
  let b : Fin 6 → Fin (k + 6 + 6) := ![0, 1, 2, 3, 4, 5]
  let d := D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have h := (Un.naturals a).imp ((Un.naturals b).imp
    ((Un.inSet d a).imp ((Un.edge σ a b).imp (Un.inSet d b))))
  apply h.of
  intro V m e
  have ha : ![e 6, e 7, e 8, e 9, e 10, e 11] = fun i => e (a i) := vecSix e a
  have hb : ![e 0, e 1, e 2, e 3, e 4, e 5] = fun i => e (b i) := vecSix e b
  change _ ↔ ((∀ i, exN.choose m (![e 6, e 7, e 8, e 9, e 10, e 11] i)) →
      (∀ i, exN.choose m (![e 0, e 1, e 2, e 3, e 4, e 5] i)) →
      InSet m (e d) ![e 6, e 7, e 8, e 9, e 10, e 11] →
      exEv.choose m (Fin.append ![e 6, e 7, e 8, e 9, e 10, e 11] ![e 0, e 1, e 2, e 3, e 4, e 5])
        Empty.elim σ → InSet m (e d) ![e 0, e 1, e 2, e 3, e 4, e 5])
  rw [ha, hb]

private def Least {V : Type} (m : V → V → Prop)
    (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12) (u : Fin 6 → V) : Prop :=
  ∀ D : V, SeedClosed m ι D → StepClosed m σ D → InSet m D u

private theorem unLeast (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12) :
    Un 6 (fun _ m => Least m ι σ) :=
  Un.all (R := fun _ m D u => SeedClosed m ι D → StepClosed m σ D → InSet m D u)
    ((Un.seedClosed ι 0).imp ((Un.stepClosed σ 0).imp (Un.inSet 0 Fin.succ)))

open RegArithmetic (Df Tm)
private theorem dfSix {V : Type} {m : V → V → Prop} {k : ℕ}
    {R : (Fin 6 → V) → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k+6) → V =>
      R ![e 0,e 1,e 2,e 3,e 4,e 5] (fun i => e i.succ.succ.succ.succ.succ.succ))) :
    Df m (fun e => ∃ u, R u e) := by
  have h' : Df m (fun e : Fin k → V => ∃ a b c d f g : V, R ![g,f,d,c,b,a] e) :=
    Df.ex (Df.ex (Df.ex (Df.ex (Df.ex (Df.ex h)))))
  apply h'.of
  intro e
  constructor
  · rintro ⟨a,b,c,d,f,g,hg⟩
    exact ⟨_,hg⟩
  · rintro ⟨u,hu⟩
    refine ⟨u 5,u 4,u 3,u 2,u 1,u 0,?_⟩
    rwa [show ![u 0,u 1,u 2,u 3,u 4,u 5] = u by funext i; fin_cases i <;> rfl]

private theorem setRepresents {V : Type} {m : V → V → Prop} (h : Z V m)
    (τ : (Fin 6 → V) → Prop) (dτ : Df m τ) : ∃ D, ∀ u : Fin 6 → V,
    (∀ i, exN.choose m (u i)) → (InSet m D u ↔ τ u) := by
  obtain ⟨I, hI⟩ := naturalBound h
  obtain ⟨X, hX⟩ := tupleBound h I 6
  obtain ⟨o, _⟩ := zf_empty h
  let : Nonempty V := ⟨o⟩
  have dc : Df m (fun e : Fin 1 → V => ∃ u, Tuple m 6 (e 0) u ∧ τ u) := by
    apply dfSix (R := fun u e => Tuple m 6 (e 0) u ∧ τ u)
    let a : Fin 6 → Fin 7 := ![0,1,2,3,4,5]
    have dt : RegArithmetic.Un 7 (fun _ m e => Tuple m 6 (e 6) (fun i => e (a i))) :=
      Un.tuple 6 a
    have dp := (dt.df (m := m) (fun i (e : Fin 7 → V) => e i) Tm.v).and
      (dτ.sub (fun i (e : Fin 7 → V) => e (a i)) (fun i => Tm.v (a i)))
    apply dp.of
    intro e
    have hv : ![e 0,e 1,e 2,e 3,e 4,e 5] = fun i => e (a i) := vecSix e a
    rw [hv]
    rfl
  obtain ⟨D,hCode⟩ := RegArithmetic.Z.sep (m := m) h
    (p := fun q => ∃ u, Tuple m 6 q u ∧ τ u) dc X
  refine ⟨D, fun u hu => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hmem⟩
    obtain ⟨_, v, hv, hp⟩ := (hCode q).1 hmem
    exact (tupleInjective h hv hq) ▸ hp
  · intro hp
    obtain ⟨q, hq⟩ := tupleExists h u
    exact ⟨q, hq, (hCode q).2 ⟨hX q u (fun i => hI _ (hu i)) hq, u, hq, hp⟩⟩

private theorem appendCoerce {V : Type} {P : V → Prop} {n k : ℕ}
    (u : Fin n → Subtype P) (v : Fin k → Subtype P) :
    (fun i => (Fin.append u v i).val) = Fin.append (fun i => (u i).val) (fun i => (v i).val) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem proveClosure : (
  let T {V : Type} {n : ℕ} (m : V → V → Prop) (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
  let N {V : Type} (m : V → V → Prop) := {x // exN.choose m x}
  ∀ (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12),
    ∃ ρ : SetTheorySemisentence 6, ∀ (V : Type) (m : V → V → Prop),
      let R := fun φ (u : Fin 6 → N m) => T m (fun i => (u i).1) φ
      let E := fun u v : Fin 6 → N m => T m (fun i => (Fin.append u v i).1) σ
      let C := fun Q => (∀ u, R ι u → Q u) ∧ ∀ u v, Q u → E u v → Q v
      (∀ φ ∈ 𝗭𝗙, T m ![] φ) → C (R ρ) ∧
        ∀ τ : (Fin 6 → V) → Prop, Df m τ → C (fun u => τ (fun i => (u i).1)) →
          ∀ u, R ρ u → τ (fun i => (u i).1)) := by
  intro T N ι σ
  obtain ⟨ρ, hρ⟩ := unLeast ι σ
  refine ⟨ρ, fun V m hm => ?_⟩
  have hZF : Z V m := fun φ hφ => by
    simpa only [show (Fin.elim0 : Fin 0 → V) = ![] from Subsingleton.elim _ _] using hm φ hφ
  let val := fun (u : Fin 6 → {x // exN.choose m x}) i => (u i).1
  have closed (u : Fin 6 → {x // exN.choose m x}) :
      exEv.choose m (val u) Empty.elim ρ ↔ Least m ι σ (val u) :=
    hρ V m (val u)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu
    exact (closed u).2 (fun D hd _ => hd (val u) (fun i => (u i).2) hu)
  · intro u v hu huv
    exact (closed v).2 (fun D hd he => he (val u) (val v)
      (fun i => (u i).2) (fun i => (v i).2) ((closed u).1 hu D hd he)
      ((appendCoerce u v) ▸ huv))
  · intro τ dτ hτ u hu
    obtain ⟨D, hD⟩ := setRepresents hZF τ dτ
    apply (hD (val u) (fun i => (u i).2)).1
    apply (closed u).1 hu D
    · intro v hv hs
      exact (hD v hv).2 (hτ.1 (fun i => ⟨v i, hv i⟩) hs)
    · intro v w hv hw hmem hs
      let v' : Fin 6 → {x // exN.choose m x} := fun i => ⟨v i, hv i⟩
      let w' : Fin 6 → {x // exN.choose m x} := fun i => ⟨w i, hw i⟩
      apply (hD w hw).2 (hτ.2 v' w' ((hD v hv).1 hmem) ?_)
      change exEv.choose m (fun i => (Fin.append v' w' i).val) Empty.elim σ
      rw [appendCoerce v' w']
      exact hs

end GateClosure
end

section
-- GateContract
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean#L1-L349 (via LTS Wiki)
namespace GateContract
open RegMachine RegDefs
open scoped Classical
section

private theorem selectCommand {W : Type} (o : W) (s : W → W)
    (hs : ∀ x, x = o ∨ ∃ y, x = s y) (c : W) :
    c = o ∨ c = s o ∨ c = s (s o) ∨ ∃ j, c = s (s (s j)) := by
  rcases hs c with rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  rcases hs b with rfl | ⟨a, rfl⟩
  · exact Or.inr (Or.inl rfl)
  rcases hs a with rfl | ⟨j, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

private theorem nestedTail {W : Type} {lt : W → W → Prop} {P : W → W → W}
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (tail : ∀ x y, y = P x y ∨ lt y (P x y)) (e j r : W) :
    r = P e (P j r) ∨ lt r (P e (P j r)) := by
  rcases tail j r with h | h
  · simpa only [← h] using tail e (P j r)
  · rcases tail e (P j r) with h' | h'
    · exact Or.inr (h' ▸ h)
    · exact Or.inr (trans _ _ _ h h')

private theorem fetchCommand {W : Type} (o : W) (s : W → W) (P : W → W → W)
    (hs : ∀ x, x = o ∨ ∃ y, x = s y) (hP : ∀ z, ∃ a b, P a b = z) (k p : W) :
    ∃ k' c d r, (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨
      (p = s (P c (P d r)) ∧ k' = k) := by
  rcases hs p with hp | ⟨z, hp⟩
  · obtain ⟨c, e, he⟩ := hP k
    obtain ⟨d, r, hr⟩ := hP e
    exact ⟨s k, c, d, r, Or.inl ⟨hp, rfl, ((congrArg (P c) hr).trans he).symm⟩⟩
  · obtain ⟨c, e, he⟩ := hP z
    obtain ⟨d, r, hr⟩ := hP e
    exact ⟨k, c, d, r, Or.inr ⟨hp.trans (congrArg s ((congrArg (P c) hr).trans he).symm), rfl⟩⟩

private theorem addField {W : Type} (o : W) (add : W → W → W)
    (left : ∀ x, add o x = x) (right : ∀ x, add x o = x)
    {x d x' : W} (h : x = o ∧ x' = d ∨ d = o ∧ x' = x) : add x d = x' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact left _
  · exact right _

theorem registerContract {W : Type} (lt : W → W → Prop) (o : W) (s : W → W)
    (add mul P : W → W → W) (g : Fin 4 → W → W → W) (Q : (Fin 6 → W) → Prop)
    (har : exArithmetic.choose lt o s add mul P g) (hc : exClosed.choose o s add P g Q)
    (hSafe : ∀ u, Q u → ¬ exStop.choose o s P g u) :
    exReg.choose lt g P (fun k t w a b p => Q ![k, t, w, a, b, p]) := by
  obtain ⟨hzero, hsucc, htrans, hcases, hleft, hright, _, _, _, _, _,
    hpair, htail, hcode, hgrow⟩ := (exArithmetic.choose_spec lt o s add mul P g).1 har
  obtain ⟨hseed, hstep⟩ := (exClosed.choose_spec o s add P g Q).1 hc
  rw [exReg.choose_spec]
  refine ⟨o, s, hzero, hsucc, hgrow, hcode, hpair, htail, ?_⟩
  dsimp only
  refine ⟨⟨_, _, _, _, _, _, hseed⟩, ?_⟩
  intro k t w a b p hQ
  let u : Fin 6 → W := ![k, t, w, a, b, p]
  let fetch := fun (k' c d r : W) =>
    (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨ (p = s (P c (P d r)) ∧ k' = k)
  have advance : ∀ v, exAdvance.choose o s add P g u v → Q v := fun v hv => hstep u v hQ hv
  have safe : ∀ k' d r, fetch k' (s (s o)) d r → b ≠ g 1 o o := by
    intro k' d r hf hb
    apply hSafe u hQ
    apply (exStop.choose_spec o s P g u).2
    refine ⟨hb, d, r, ?_⟩
    rcases hf with ⟨hp, _, hk⟩ | ⟨hp, _⟩
    · exact Or.inl ⟨hp, hk⟩
    · exact Or.inr hp
  refine ⟨?_, ?_⟩
  · obtain ⟨k', c, d, r, hf⟩ := fetchCommand o s P hcases hpair k p
    rcases selectCommand o s hcases c with hsel | hsel | hsel | ⟨j, hsel⟩
    · subst c
      by_cases hb : b = g 0 t (add a d)
      · refine ⟨k', o, d, r, add a d, P o w, add a d, o, r, hf, ?_, Or.inl rfl⟩
        apply advance
        apply (exAdvance.choose_spec o s add P g u _).2
        exact Or.inl ⟨k', o, d, r, hf, Or.inl ⟨rfl, (if_pos hb).symm⟩⟩
      · refine ⟨k', o, d, r, o, w, add a d, o, r, hf, ?_, Or.inl rfl⟩
        apply advance
        apply (exAdvance.choose_spec o s add P g u _).2
        exact Or.inl ⟨k', o, d, r, hf, Or.inl ⟨rfl, (if_neg hb).symm⟩⟩
    · subst c
      refine ⟨k', s o, d, r, b, P t w, add a d, b, r, hf, ?_, Or.inl rfl⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s o, d, r, hf, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · subst c
      obtain ⟨x, w', hw⟩ := hpair w
      refine ⟨k', s (s o), d, r, t, w', add a d, x, r, hf, ?_, Or.inl rfl⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s (s o), d, r, hf, Or.inr (Or.inr ⟨rfl, safe k' d r hf, x, w', hw.symm, rfl⟩)⟩
    · subst c
      obtain ⟨e, i, hi⟩ := hpair r
      obtain ⟨j', tail, ht⟩ := hpair i
      subst i
      subst r
      let out := exAx.choose o P g (add a d) b (add b e) j j' t w
      refine ⟨k', s (s (s j)), d, P e (P j' tail), out.1, out.2, o, o, tail, hf, ?_,
        nestedTail htrans htail e j' tail⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inr ⟨k', j, d, e, j', tail, hf, rfl⟩
  · intro k' d r a' ha
    have hAdd : add a d = a' := addField o add hleft hright ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hf hb
      have he : b = g 0 t (add a d) := hAdd ▸ hb
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      refine Or.inl ⟨k', o, d, r, hf, Or.inl ⟨rfl, ?_⟩⟩
      change ![k', a', P o w, a', o, r] =
        (if b = g 0 t (add a d) then ![k', add a d, P o w, add a d, o, r]
          else ![k', o, w, add a d, o, r])
      rw [if_pos he, hAdd]
    · intro hf
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s o, d, r, hf, Or.inr (Or.inl ⟨rfl, by
        change ![k', b, P t w, a', b, r] = ![k', b, P t w, add a d, b, r]
        rw [hAdd]⟩)⟩
    · intro hf
      have hb := safe k' d r hf
      refine ⟨hb, fun x w' hw => ?_⟩
      apply advance
      apply (exAdvance.choose_spec o s add P g u _).2
      exact Or.inl ⟨k', s (s o), d, r, hf, Or.inr (Or.inr ⟨rfl, hb, x, w', hw, by
        change ![k', t, w', a', x, r] = ![k', t, w', add a d, x, r]
        rw [hAdd]⟩)⟩
    · intro c e j b' hbe hf
      have hB : add b e = b' := addField o add hleft hright hbe
      let out := exAx.choose o P g a' b b' c j t w
      have hout := exAx.choose_spec o P g a' b b' c j t w
      have hNext : Q ![k', out.1, out.2, o, o, r] := by
        apply advance
        apply (exAdvance.choose_spec o s add P g u _).2
        refine Or.inr ⟨k', c, d, e, j, r, hf, ?_⟩
        let raw := exAx.choose o P g (add a d) b (add b e) c j t w
        change ![k', out.1, out.2, o, o, r] = ![k', raw.1, raw.2, o, o, r]
        have heq : raw = out := by
          dsimp only [raw, out]
          rw [hAdd, hB]
        rw [heq]
      refine ⟨out.1, ?_, ?_⟩
      · simpa only [out, hout] using hNext
      · intro ha hb
        simp only [out, hout, if_neg (not_or.mpr ⟨ha, hb⟩)]

end
end GateContract
end

section
-- RegCalc
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1-L725 (via LTS Wiki)
namespace RegCalc
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open C14Cert
open RegZF (zf_rep no_two_cycle exists_insert)
open RegDefs (exN exCal exReg)
open RegArithmetic
/-- the operation that a plan or the counter selects -/
def St {W : Type} (P : W → W → W) (o : W) (s : W → W) (k p k' c d r : W) : Prop :=
  (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨ (p = s (P c (P d r)) ∧ k' = k)
/-- a register load -/
def Ad {W : Type} (o x d x' : W) : Prop := (x = o ∧ x' = d) ∨ (d = o ∧ x' = x)
/-- a stack with a given top part -/
def stk {W : Type} (P : W → W → W) (l : List W) (w : W) : W := l.foldr P w

structure RP {W : Type} (lt : W → W → Prop) (P : W → W → W) (Q : W → W → W → W → W → W → Prop) (o : W) (s : W → W)
    (im al : W → W → W) (f : W) (Xs : W → W → W → W → List W) (BN : W → W → W → W) : Prop where
  h0 : ∀ x, ¬ lt x o
  hs : ∀ x z, lt z (s x) ↔ lt z x ∨ z = x
  hP : ∀ a b, b = P a b ∨ lt b (P a b)
  ht : ∀ x y z, lt x y → lt y z → lt x z
  len : ∀ a b c u, (Xs a b c u).length = 8
  op0 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → St P o s k p k' o d r → b = im t a' → Q k' a' (P o w) a' o r
  op1 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → St P o s k p k' (s o) d r → Q k' b (P t w) a' b r
  op2 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → St P o s k p k' (s (s o)) d r →
    b ≠ f ∧ ∀ x w', w = P x w' → Q k' t w' a' x r
  op3 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → ∀ c e u b', Ad o b e b' →
    St P o s k p k' (s (s (s c))) d (P e (P u r)) → ∃ t', Q k' t' (stk P (Xs a' b' c u ++ [al a' b]) (P t w)) o o r ∧
      (c ≠ a' → c ≠ b' → t' = BN a' b' c)
  cof : ∃ k0, ∀ n, (k0 = n ∨ lt k0 n) → ∃ t w a b, Q n t w a b o

/-- the derivable codes: a plan makes `x` the current formula, and a second plan restores the first formula -/
def DD {W : Type} (lt : W → W → Prop) (Q : W → W → W → W → W → W → Prop) (o x : W) : Prop :=
  ∀ r', ∃ v, (r' = v ∨ lt r' v) ∧ ∀ r, ∃ w, (r = w ∨ lt r w) ∧ ∀ k t st b, Q k t st o b w → ∃ st' b', Q k x st' o b' r ∧
    ∀ y b'', Q k y st' o b'' v → Q k y st o t r'

namespace RP
variable {W : Type} {lt : W → W → Prop} {P : W → W → W} {Q : W → W → W → W → W → W → Prop} {o : W} {s : W → W}
    {im al : W → W → W} {f : W} {Xs : W → W → W → W → List W} {BN : W → W → W → W}

/-- a plan with a given first operation -/
def pl (P : W → W → W) (s : W → W) (c d r : W) : W := s (P c (P d r))
def pop (P : W → W → W) (o : W) (s : W → W) (r : W) : W := pl P s (s (s o)) o r
def popn (P : W → W → W) (o : W) (s : W → W) : ℕ → W → W
  | 0, r => r
  | n + 1, r => pop P o s (popn P o s n r)
def push (P : W → W → W) (o : W) (s : W → W) (r : W) : W := pl P s (s o) o r
def gn (P : W → W → W) (s : W → W) (a b c u r : W) : W := pl P s (s (s (s c))) a (P b (P u r))

variable (H : RP lt P Q o s im al f Xs BN)
include H

omit H in
lemma stpl (k c d r : W) : St P o s k (pl P s c d r) k c d r := Or.inr ⟨rfl, rfl⟩
omit H in
lemma ad0 (x : W) : Ad o x o x := Or.inr ⟨rfl, rfl⟩
omit H in
lemma ad1 (x : W) : Ad o o x x := Or.inl ⟨rfl, rfl⟩

lemma le_P {r x : W} (a : W) (h : r = x ∨ lt r x) : r = P a x ∨ lt r (P a x) := by
  rcases H.hP a x with e | e
  · rw [← e]; exact h
  · rcases h with rfl | h
    · exact Or.inr e
    · exact Or.inr (H.ht _ _ _ h e)
lemma lt_s {r x : W} (h : r = x ∨ lt r x) : lt r (s x) := (H.hs _ _).2 h.symm
lemma lt_pl {r x : W} (c d : W) (h : r = x ∨ lt r x) : lt r (pl P s c d x) := H.lt_s (H.le_P _ (H.le_P _ h))
lemma lt_gn {r x : W} (a b c u : W) (h : r = x ∨ lt r x) : lt r (gn P s a b c u x) := H.lt_pl _ _ (H.le_P _ (H.le_P _ h))
lemma le_popn {r x : W} (h : r = x ∨ lt r x) : ∀ n, r = popn P o s n x ∨ lt r (popn P o s n x)
  | 0 => h
  | n + 1 => Or.inr (H.lt_pl _ _ (le_popn h n))
lemma lt_push {r x : W} (h : r = x ∨ lt r x) : lt r (push P o s x) := H.lt_pl _ _ h
lemma le_tr {x y z : W} (h : lt x y) (h2 : y = z ∨ lt y z) : lt x z := by
  rcases h2 with rfl | h2
  · exact h
  · exact H.ht _ _ _ h h2

lemma qpop {k y x w a b r : W} (h : Q k y (P x w) a b (pop P o s r)) : Q k y w a x r :=
  (H.op2 _ _ _ _ _ _ h k o r a (ad0 a) (stpl _ _ _ _)).2 x w rfl
lemma qpopn {k y r a : W} : ∀ (l : List W) (x w b : W), Q k y (stk P l (P x w)) a b (popn P o s (l.length + 1) r) → Q k y w a x r
  | [], _, _, _, h => H.qpop h
  | c :: l, x, w, _, h => qpopn l x w c (H.qpop (x := c) (w := stk P l (P x w)) h)
lemma qpopk {k y r a : W} (l : List W) (x w b : W) (n : ℕ) (hl : l.length + 1 = n) (h : Q k y (stk P l (P x w)) a b (popn P o s n r)) :
    Q k y w a x r := by
  subst hl; exact H.qpopn l x w b h
lemma qpush {k t w a b r : W} (h : Q k t w a b (push P o s r)) : Q k b (P t w) a b r :=
  H.op1 _ _ _ _ _ _ h k o r a (ad0 a) (stpl _ _ _ _)
/-- reset of the two registers -/
lemma qres {k t w a b r : W} (h : Q k t w a b (gn P s o o o o r)) :
    ∃ t', Q k t' (stk P (Xs a b o o ++ [al a b]) (P t w)) o o r := by
  obtain ⟨t', h1, -⟩ := H.op3 _ _ _ _ _ _ h k o r a (ad0 a) o o o b (ad0 b) (stpl _ _ _ _)
  exact ⟨t', h1⟩
lemma qgn {k t w a b c u r : W} (h : Q k t w o o (gn P s a b c u r)) :
    ∃ t', Q k t' (stk P (Xs a b c u ++ [al a o]) (P t w)) o o r ∧ (c ≠ a → c ≠ b → t' = BN a b c) :=
  H.op3 _ _ _ _ _ _ h k a r a (ad1 a) c b u b (ad1 b) (stpl _ _ _ _)
/-- reset, then the first formula is in the second register -/
lemma qres' {k t w a b r : W} (h : Q k t w a b (gn P s o o o o (popn P o s 10 r))) : ∃ t', Q k t' w o t r := by
  obtain ⟨t', h1⟩ := H.qres h
  exact ⟨t', H.qpopk _ t w o 10 (by simp [H.len]) h1⟩

lemma grab (a b c u x : W) (l1 l2 : List W) (hx : Xs a b c u = l1 ++ x :: l2) : DD lt Q o x := by
  intro r'
  refine ⟨pop P o s (popn P o s (l2.length + 1 + 1) (popn P o s 10 r')), Or.inr (H.lt_pl _ _ (H.le_popn (H.le_popn (Or.inl rfl) _) _)), fun r =>
    ⟨gn P s o o o o (gn P s a b c u (popn P o s (l1.length + 1) (push P o s r))), ?_, fun k t st b0 h => ?_⟩⟩
  · exact Or.inr (H.lt_gn _ _ _ _ (Or.inr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_push (Or.inl rfl))) _))))
  · obtain ⟨t1, h1⟩ := H.qres h
    obtain ⟨t2, h2, -⟩ := H.qgn h1
    generalize hS : stk P (Xs o b0 o o ++ [al o b0]) (P t st) = S at h1 h2
    have e : stk P (Xs a b c u ++ [al a o]) (P t1 S) = stk P l1 (P x (stk P (l2 ++ [al a o]) (P t1 S))) := by
      rw [hx]; simp [stk]
    rw [e] at h2
    refine ⟨_, _, H.qpush (H.qpopn _ _ _ _ h2), fun y b' h3 => ?_⟩
    have h4 := H.qpopn (l2 ++ [al a o]) t1 S _ (by simpa using H.qpop h3)
    rw [← hS] at h4
    exact H.qpopk _ t st _ 10 (by simp [H.len]) h4

lemma bun (a b c : W) (h1 : c ≠ a) (h2 : c ≠ b) : DD lt Q o (BN a b c) := by
  intro r'
  refine ⟨popn P o s 10 (popn P o s 10 r'), H.le_popn (H.le_popn (Or.inl rfl) _) _, fun r => ⟨gn P s o o o o (gn P s a b c o r), ?_, fun k t st b0 h => ?_⟩⟩
  · exact Or.inr (H.lt_gn _ _ _ _ (Or.inr (H.lt_gn _ _ _ _ (Or.inl rfl))))
  · obtain ⟨t1, h3⟩ := H.qres h
    obtain ⟨t2, h4, h5⟩ := H.qgn h3
    rw [h5 h1 h2] at h4
    refine ⟨_, _, h4, fun y b' h6 => ?_⟩
    have h7 := H.qpopk _ t1 _ _ 10 (by simp [H.len]) h6
    exact H.qpopk _ t st _ 10 (by simp [H.len]) h7

lemma gen (a b : W) (h : DD lt Q o b) : DD lt Q o (al a b) := by
  intro r'
  obtain ⟨v, hv, h⟩ := h r'
  refine ⟨pop P o s (pop P o s v), Or.inr (H.lt_pl _ _ (Or.inr (H.lt_pl _ _ hv))), fun r => ?_⟩
  obtain ⟨w, hw, h⟩ := h (gn P s o o o o (popn P o s 10 (gn P s a o o o (popn P o s 9 (push P o s r)))))
  refine ⟨w, Or.inr (H.le_tr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_push (Or.inl rfl))) _))) _)) hw),
    fun k t st b0 hq => ?_⟩
  obtain ⟨st1, b1, h1, h2⟩ := h k t st b0 hq
  obtain ⟨t1, h3⟩ := H.qres' h1
  obtain ⟨t2, h4, -⟩ := H.op3 _ _ _ _ _ _ h3 k a _ a (ad1 a) o o o b (ad0 b) (stpl _ _ _ _)
  have e : stk P (Xs a b o o ++ [al a b]) (P t1 st1) = stk P (Xs a b o o) (P (al a b) (P t1 st1)) := by simp [stk]
  rw [e] at h4
  have h5 := H.qpopk _ (al a b) _ _ 9 (by simp [H.len]) h4
  exact ⟨_, _, H.qpush h5, fun y b' h6 => h2 y _ (H.qpop (H.qpop h6))⟩

lemma mp (a b : W) (h : DD lt Q o (im a b)) (h' : DD lt Q o a) : DD lt Q o b := by
  intro r'
  obtain ⟨v, hv, h⟩ := h r'
  refine ⟨pop P o s (pop P o s v), Or.inr (H.lt_pl _ _ (Or.inr (H.lt_pl _ _ hv))), fun r => ?_⟩
  obtain ⟨v2, hv2, h'⟩ := h' (pl P s o b (gn P s o o o o (popn P o s 10 (push P o s r))))
  obtain ⟨w2, hw2, h'⟩ := h' v2
  obtain ⟨w, hw, h⟩ := h w2
  have h1 : lt r v2 := H.le_tr (H.lt_pl _ _ (Or.inr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_push (Or.inl rfl))) _)))) hv2
  refine ⟨w, Or.inr (H.le_tr (H.le_tr h1 hw2) hw), fun k t st b0 hq => ?_⟩
  obtain ⟨st1, b1, h3, h4⟩ := h k t st b0 hq
  obtain ⟨st2, b2, h5, h6⟩ := h' k _ st1 b1 h3
  have h7 := h6 _ _ h5
  have h8 := H.op0 _ _ _ _ _ _ h7 k b _ b (ad1 b) (stpl _ _ _ _) rfl
  obtain ⟨t1, h9⟩ := H.qres' h8
  exact ⟨_, _, H.qpush h9, fun y b' h10 => h4 y _ (H.qpop (H.qpop h10))⟩

lemma nf : ¬ DD lt Q o f := by
  intro h
  obtain ⟨k0, hk⟩ := H.cof
  obtain ⟨v, -, h⟩ := h o
  obtain ⟨w, hw, h⟩ := h (push P o s (pop P o s (pop P o s k0)))
  have h1 : lt k0 w := H.le_tr (H.lt_push (Or.inr (H.lt_pl _ _ (Or.inr (H.lt_pl _ _ (Or.inl rfl)))))) hw
  obtain ⟨t, st, a, b, h2⟩ := hk (P (s (s (s o))) (P o (P o (P o w)))) (H.le_P _ (H.le_P _ (H.le_P _ (H.le_P _ (Or.inr h1)))))
  obtain ⟨t', h3, -⟩ := H.op3 _ _ _ _ _ _ h2 _ o w a (ad0 a) o o o b (ad0 b) (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨st', b', h4, -⟩ := h _ _ _ _ h3
  have h5 := H.qpop (H.qpush h4)
  exact (H.op2 _ _ _ _ _ _ h5 _ o k0 o (ad0 o) (stpl _ _ _ _)).1 rfl
end RP

/-- the graph of the register program -/
def qr (ρ : SetTheorySemisentence 6) {V : Type} (m : V → V → Prop) (a b c d e f : V) : Prop :=
  exEv.choose m ![a, b, c, d, e, f] Empty.elim ρ
lemma Un.qv {k} (ρ : SetTheorySemisentence 6) (a b c d e f : Fin k) :
    Un k (fun _ m x => qr ρ m (x a) (x b) (x c) (x d) (x e) (x f)) :=
  (Un.rw (R := fun _ m e => exEv.choose m e Empty.elim ρ) ⟨ρ, fun _ _ _ => Iff.rfl⟩ ![a, b, c, d, e, f]).of fun V m x => by
    unfold qr
    rw [show (fun i => x (![a, b, c, d, e, f] i)) = ![x a, x b, x c, x d, x e, x f] from
      funext fun i => by fin_cases i <;> rfl]
lemma Df.qv {V : Type} {m : V → V → Prop} [Nonempty V] {k} (ρ : SetTheorySemisentence 6) {a b c d e f : (Fin k → V) → V}
    (ha : Tm a) (hb : Tm b) (hc : Tm c) (hd : Tm d) (he : Tm e) (hf : Tm f) :
    Df m (fun x => qr ρ m (a x) (b x) (c x) (d x) (e x) (f x)) := by
  obtain ⟨φ, ε, hh⟩ := (Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim ρ) ⟨ρ, fun _ _ _ => Iff.rfl⟩ ![a, b, c, d, e, f]
    (by intro i; fin_cases i <;> assumption))
  refine ⟨φ, ε, fun x => (hh x).trans ?_⟩
  change exEv.choose m _ Empty.elim ρ ↔ exEv.choose m _ Empty.elim ρ
  exact ev_congr m ρ (funext fun i => by fin_cases i <;> rfl) rfl

/-- the derivable codes, as a class of the structure -/
def Dv (ρ : SetTheorySemisentence 6) {V : Type} (m : V → V → Prop) (x : V) : Prop :=
  ∃ o, Nn m o ∧ (∀ z, ¬ m z o) ∧ ∀ r', Nn m r' → ∃ v, Nn m v ∧ (r' = v ∨ m r' v) ∧ ∀ r, Nn m r → ∃ w, Nn m w ∧ (r = w ∨ m r w) ∧
    ∀ k, Nn m k → ∀ t, Nn m t → ∀ st, Nn m st → ∀ b, Nn m b → qr ρ m k t st o b w → ∃ st', Nn m st' ∧ ∃ b', Nn m b' ∧
      qr ρ m k x st' o b' r ∧ ∀ y, Nn m y → ∀ b'', Nn m b'' → qr ρ m k y st' o b'' v → qr ρ m k y st o t r'
lemma un_Dv (ρ : SetTheorySemisentence 6) : Un 1 (fun _ m e => Dv ρ m (e 0)) := by
  unfold Dv; repeat first | with_reducible exact Un.nn _ | with_reducible exact Un.qv _ _ _ _ _ _ _ | (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)

theorem h2 (ρ : SetTheorySemisentence 6) {V : Type} {m : V → V → Prop} (h : Z V m)
    (g : Fin 4 → {x // Nn m x} → {x // Nn m x} → {x // Nn m x}) (P : {x // Nn m x} → {x // Nn m x} → {x // Nn m x})
    (hR : exReg.choose (fun x y : {x // Nn m x} => m x.1 y.1) g P (fun k t w a b p => qr ρ m k.1 t.1 w.1 a.1 b.1 p.1)) :
    exCal.choose (fun x y : {x // Nn m x} => m x.1 y.1) g (fun x => Dv ρ m x.1) := by
  have := h.ne
  rw [exReg.choose_spec] at hR
  obtain ⟨o, s, h0, hs, hg, hsur, -, hP, ⟨k0, t0, w0, a0, b0, p0, hi⟩, hr⟩ := hR
  have o0 : ∀ z, ¬ m z o.1 := fun z hz => h0 ⟨z, (h.ntr o.2 z hz).1⟩ hz
  have s0 : ∀ (x : {x // Nn m x}) z, m z (s x).1 ↔ m z x.1 ∨ z = x.1 := fun x z =>
    ⟨fun hz => ((hs x ⟨z, (h.ntr (s x).2 z hz).1⟩).1 hz).imp id (congrArg Subtype.val), fun hz => by
      rcases hz with hz | rfl
      · exact (hs x ⟨z, (h.ntr x.2 z hz).1⟩).2 (Or.inl hz)
      · exact (hs x x).2 (Or.inr rfl)⟩
  have ht : ∀ x y z : {x // Nn m x}, m x.1 y.1 → m y.1 z.1 → m x.1 z.1 := fun x y z h1 h2 => (h.ntr z.2 _ h2).2 _ h1
  have leP : ∀ (a x r : {x // Nn m x}), (r = x ∨ m r.1 x.1) → (r = P a x ∨ m r.1 (P a x).1) := fun a x r h1 => by
    rcases hP a x with e | e
    · rw [← e]; exact h1
    · rcases h1 with rfl | h1
      · exact Or.inr e
      · exact Or.inr (ht _ _ _ h1 e)
  have hA : ∀ (k p : {x // Nn m x}), (∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 p.1) →
      ∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 o.1 := by
    intro k p
    refine h.sind (R := fun p => (∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 p) →
      ∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 o.1) ?_ ?_ p.2
    · simp only [Subtype.exists, exists_prop]
      repeat first | with_reducible refine Df.nn ?_ | with_reducible refine Df.qv _ ?_ ?_ ?_ ?_ ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
    · rintro p hp ih ⟨t, w, a, b, hq⟩
      obtain ⟨⟨k', c, d, r, t', w', a', b', r', h1, h2, h3⟩, -⟩ := hr k t w a b ⟨p, hp⟩ hq
      rcases h1 with ⟨h1, -⟩ | ⟨h1, h4⟩
      · rw [← h1]; exact ⟨t, w, a, b, hq⟩
      · subst h4
        refine ih r'.1 ?_ ⟨t', w', a', b', h2⟩
        have h5 := leP c _ _ (leP d r r' h3)
        have h6 := (hs _ _).2 h5.symm
        rw [← h1] at h6; exact h6
  have hB : ∀ n : {x // Nn m x}, (k0 = n ∨ m k0.1 n.1) → ∃ t w a b : {x // Nn m x}, qr ρ m n.1 t.1 w.1 a.1 b.1 o.1 := by
    intro n
    have := h.ind (R := fun n => (k0.1 = n ∨ m k0.1 n) → ∃ t w a b : {x // Nn m x}, qr ρ m n t.1 w.1 a.1 b.1 o.1) ?_ ?_ ?_ n.2
    · exact fun h1 => this (h1.imp (congrArg Subtype.val) id)
    · simp only [Subtype.exists, exists_prop]
      repeat first | with_reducible refine Df.nn ?_ | with_reducible refine Df.qv _ ?_ ?_ ?_ ?_ ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
    · intro e he h1
      rcases h1 with rfl | h1
      · exact hA k0 p0 ⟨_, _, _, _, hi⟩
      · exact (he _ h1).elim
    · intro x y hx ih hy h1
      have e : y = (s ⟨x, hx⟩).1 := h.ext fun z => (hy z).trans (s0 ⟨x, hx⟩ z).symm
      by_cases h2 : k0.1 = y
      · subst h2; exact hA k0 p0 ⟨_, _, _, _, hi⟩
      · have h3 := h1.resolve_left h2
        obtain ⟨t, w, a, b, hq⟩ := ih (((hy _).1 h3).symm)
        obtain ⟨⟨k', c, d, r, t', w', a', b', r', h1, h2, h3⟩, -⟩ := hr ⟨x, hx⟩ t w a b o hq
        rcases h1 with ⟨-, h1, -⟩ | ⟨h1, -⟩
        · rw [e, ← h1]; exact hA k' r' ⟨_, _, _, _, h2⟩
        · exact absurd ((hs _ _).2 (Or.inr rfl)) (by rw [← h1]; exact h0 _)
  have H : RP (fun x y : {x // Nn m x} => m x.1 y.1) P (fun k t w a b p => qr ρ m k.1 t.1 w.1 a.1 b.1 p.1) o s (g 0) (g 2) (g 1 o o)
      (fun a b c u => let n := fun x => (g 0) x ((g 1) o o); let an := fun x y => n ((g 0) x (n y)); let ex := fun v x => n ((g 2) v (n x)); [n ((g 2) a (n ((g 3) a b))), (g 0) ((g 2) a ((g 0) b c)) ((g 0) ((g 2) a b) ((g 2) a c)), (g 0) ((g 3) a b) ((g 0) ((g 1) c a) ((g 1) c b)), (g 0) ((g 2) a ((g 2) b c)) ((g 2) b ((g 2) a c)), (g 0) ((g 3) c a) ((g 0) ((g 1) c b) ((g 1) a b)), (g 0) (n ((g 2) a (n ((g 2) a c)))) c, (g 0) ((g 3) c a) ((g 0) ((g 3) c b) ((g 3) a b)), (g 0) ((g 0) ((g 0) c u) a) ((g 0) ((g 0) a c) ((g 0) b c))]) (fun a b c => let n := fun x => (g 0) x ((g 1) o o); let an := fun x y => n ((g 0) x (n y)); let ex := fun v x => n ((g 2) v (n x)); an (ex c (an ((g 0) c ((g 1) b c)) ((g 2) b ((g 0) ((g 1) b c) (ex a (an c ((g 2) a ((g 0) ((g 2) c ((g 0) ((g 1) c a) ((g 1) c b))) ((g 2) b ((g 0) c (ex b (an c ((g 1) b c))))))))))))) (an ((g 0) ((g 1) a b) ((g 2) c ((g 1) a b))) ((g 0) ((g 3) a b) ((g 2) c ((g 3) a b))))) :=
    { h0 := h0, hs := hs, hP := hP, ht := ht, len := fun _ _ _ _ => rfl
      op0 := fun k t w a b p hq k' d r a' ha hS hb => ((hr k t w a b p hq).2 k' d r a' ha).1 hS hb
      op1 := fun k t w a b p hq k' d r a' ha hS => ((hr k t w a b p hq).2 k' d r a' ha).2.1 hS
      op2 := fun k t w a b p hq k' d r a' ha hS => ((hr k t w a b p hq).2 k' d r a' ha).2.2.1 hS
      op3 := fun k t w a b p hq k' d r a' ha c e u b' hb hS => ((hr k t w a b p hq).2 k' d r a' ha).2.2.2 c e u b' hb hS
      cof := ⟨k0, hB⟩ }
  have hD : (fun x : {x // Nn m x} => Dv ρ m x.1) =
      DD (fun x y : {x // Nn m x} => m x.1 y.1) (fun k t w a b p => qr ρ m k.1 t.1 w.1 a.1 b.1 p.1) o := by
    funext x
    refine propext ⟨?_, fun hx => ?_⟩
    · rintro ⟨o', -, ho', hx⟩
      obtain rfl : o' = o.1 := h.ext fun z => ⟨fun a => (ho' z a).elim, fun a => (o0 z a).elim⟩
      simpa only [DD, Subtype.forall, Subtype.exists, exists_prop, Subtype.mk.injEq, Subtype.ext_iff] using hx
    · refine ⟨o.1, o.2, o0, ?_⟩
      simpa only [DD, Subtype.forall, Subtype.exists, exists_prop, Subtype.mk.injEq, Subtype.ext_iff] using hx
  rw [hD, exCal.choose_spec]
  refine ⟨o, h0, hg, hsur, ?_, H.nf, H.mp, H.gen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : g 0 o o = o := by
      rcases hg 0 o o with e | e
      · obtain ⟨i, a, b, e2⟩ := hsur o
        rcases hg i a b with e3 | e3
        · rw [e2] at e3; exact (h0 _ e3.1).elim
        · rw [e3.1, e3.2.1, e3.2.2.1] at e2; exact e2
      · exact e.2.2.2
    have := H.grab o o o o _ [_, _, _, _, _, _, _] [] rfl
    simp only [e] at this
    exact this
  · exact fun a b => H.grab a b o o _ [] _ rfl
  · exact fun a b c => H.grab a b c o _ [_] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _, _] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _, _, _] _ rfl
  · exact fun a c => H.grab a o c o _ [_, _, _, _, _] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _, _, _, _, _] _ rfl
  · exact fun a b c u => H.grab a b c u _ [_, _, _, _, _, _, _] _ rfl
  · exact fun a b c h1 h2 => H.bun a b c h1 h2
theorem final : RegDefs.H2 := by
  unfold RegDefs.H2
  have hN : @exN.choose = @Nn := by
    funext V m x; exact propext (exN.choose_spec m x)
  rw [hN]
  intro T κ π ρ
  obtain ⟨θ, hθ⟩ := un_Dv ρ
  refine ⟨θ, fun V m hV g P _ _ hR => ?_⟩
  have h : Z V m := fun ψ hψ => by
    have := hV ψ hψ; rwa [show (![] : Fin 0 → V) = Fin.elim0 from Subsingleton.elim _ _] at this
  have := h2 ρ h g P hR
  have e : (fun x : {x // Nn m x} => T m ![x.1] θ) = fun x => Dv ρ m x.1 :=
    funext fun x => propext (hθ V m ![x.1])
  rw [e]; exact this

end RegCalc
end

section
-- Gate
namespace Gate
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
open scoped Classical

def Sim : Prop :=
  ∀ (V : Type) (m : V → V → Prop)
    (H : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ),
    exEv.choose m ![] Empty.elim (∼Constant14.halts exTab.choose) →
    let h : Z V m := fun φ hφ => by
      simpa only [show (Fin.elim0 : Fin 0 → V) = ![] from Subsingleton.elim _ _] using H φ (Or.inl hφ)
    ∃ R : (Fin 6 → Wn m) → Prop,
      (∃ p : (Fin 6 → V) → Prop, Df m p ∧ ∀ u, R u ↔ p (fun i => (u i).val)) ∧
      RegMachine.exClosed.choose (zo h) (zs h) (zadd h) (zP h) (zg h) R ∧
      ∀ u, R u → ¬ RegMachine.exStop.choose (zo h) (zs h) (zP h) (zg h) u

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1-L1012 (via LTS Wiki)
theorem bridge (sim : Sim) : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H2 := by
  unfold H2
  have hn : @exN.choose = @Nn := by
    funext V m x; exact propext (exN.choose_spec m x)
  have ho : @RegDefs.exN.choose = @Nn := by
    funext V m x; exact propext (RegDefs.exN.choose_spec m x)
  intro T V m H hhalt
  rw [hn]
  have hm : ∀ φ ∈ 𝗭𝗙, exEv.choose m ![] Empty.elim φ := fun φ hp => H φ (Or.inl hp)
  have h : Z V m := fun φ hp => by
    simpa only [show (Fin.elim0 : Fin 0 → V) = ![] from Subsingleton.elim _ _] using hm φ hp
  obtain ⟨R,⟨p,dp,hp⟩,hc,hs⟩ := sim V m H hhalt
  have u3 : ∀ {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Wn m},
      UW 3 (fun V m h e => f V m h (e 0) (e 1) = e 2) → ∃ φ : SetTheorySemisentence 3, ∀ V m (h : Z V m) (a b c : Wn m),
        f V m h a b = c ↔ exEv.choose m ![a.1, b.1, c.1] Empty.elim φ := by
    rintro f ⟨φ, hφ⟩
    refine ⟨φ, fun V m h a b c => ((hφ V m h ![a, b, c]).symm.trans ?_)⟩
    exact ev_congr m φ (funext fun i => by fin_cases i <;> rfl) rfl
  choose κ hκ using fun i => u3 (f := fun _ _ h => zg h i) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_))
  obtain ⟨π, hπ⟩ := u3 (f := fun _ _ h => zP h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_))
  obtain ⟨ι,hi⟩ := uw_seed
  obtain ⟨σ,he⟩ := uw_adv
  have cl := GateClosure.proveClosure
  rw [ho] at cl
  obtain ⟨ρ,hρ⟩ := cl ι σ
  obtain ⟨hcl,hmin⟩ := hρ V m hm
  let Q := fun u : Fin 6 → Wn m => exEv.choose m (fun i => (u i).val) Empty.elim ρ
  have step (u v : Fin 6 → Wn m) :
      exEv.choose m (fun i => (Fin.append u v i).val) Empty.elim σ ↔
      RegMachine.exAdvance.choose (zo h) (zs h) (zadd h) (zP h) (zg h) u v := by
    refine (he V m h (Fin.append u v)).trans ?_
    simp only [Fin.append_left,Fin.append_right]
  have hQ := (RegMachine.exClosed.choose_spec (zo h) (zs h) (zadd h) (zP h) (zg h) Q).2
    ⟨hcl.1 _ ((hi V m h _).2 rfl),fun u v hu hv => hcl.2 u v hu ((step u v).2 hv)⟩
  obtain ⟨hseed,hnext⟩ := (RegMachine.exClosed.choose_spec _ _ _ _ _ R).1 hc
  have sub : ∀ u, Q u → R u := by
    intro u hu
    apply (hp u).2
    refine hmin p dp ⟨?_,?_⟩ u hu
    · intro v hv
      apply (hp v).1
      rwa [(hi V m h v).1 hv]
    · intro v w hv hw
      exact (hp w).1 (hnext v w ((hp v).2 hv) ((step v w).1 hw))
  have hr := GateContract.registerContract _ _ _ _ _ _ _ Q (zar h) hQ
    (fun u hu => hs u (sub u hu))
  have hcalc := RegCalc.final
  unfold RegDefs.H2 at hcalc
  rw [ho] at hcalc
  obtain ⟨θ,hθ⟩ := hcalc κ π ρ
  refine ⟨κ,θ,zg h,fun i => hκ i V m h,?_⟩
  rw [exCal.choose_spec]
  apply (RegDefs.exCal.choose_spec _ _ _).1
  apply hθ V m hm (zg h) (zP h) (fun i => hκ i V m h) (hπ V m h)
  have vec (k t w a b r : Wn m) :
      (fun i : Fin 6 => (![k,t,w,a,b,r] i).val) = ![k.val,t.val,w.val,a.val,b.val,r.val] := by
    funext i; fin_cases i <;> rfl
  simpa only [Q,vec] using hr
end Gate
end

section
-- CounterSpec
namespace Counter
open C14External.K230 (E X W ex nd strip incr)
open RegArithmetic
open scoped Classical
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1144-L1183 (via LTS Wiki)
structure S (N : Type) where
  (np tw ws ac p1 p2 s1 s2 pl : N)

variable {N : Type}

def S.vec (s : S N) : Fin 9 → N := ![s.np,s.tw,s.ws,s.ac,s.p1,s.p2,s.s1,s.s2,s.pl]
def Sem (St : List Bool → S N → Prop) (e : E) (m : S N) (x : X) (m' : S N) : Prop :=
  ∀ p, W p e → St p m → St (ex x p) m'

variable [CommSemiring N]
noncomputable def pred (x : N) : N := if h : ∃ y, x = y + 1 then h.choose else 0
def S.get (m : S N) : ℕ → N
  | 0 => m.np | 1 => m.tw | 2 => m.ws | 3 => m.ac | 4 => m.p1 | 5 => m.p2
  | 6 => m.s1 | 7 => m.s2 | 8 => m.pl | _ => 0
def S.inc (m : S N) : ℕ → S N
  | 0 => { m with np := m.np + 1 } | 1 => { m with tw := m.tw + 1 } | 2 => { m with ws := m.ws + 1 }
  | 3 => { m with ac := m.ac + 1 } | 4 => { m with p1 := m.p1 + 1 } | 5 => { m with p2 := m.p2 + 1 }
  | 6 => { m with s1 := m.s1 + 1 } | 7 => { m with s2 := m.s2 + 1 } | 8 => { m with pl := m.pl + 1 }
  | _ => m
noncomputable def S.dec (m : S N) : ℕ → S N
  | 0 => { m with np := pred m.np } | 1 => { m with tw := pred m.tw } | 2 => { m with ws := pred m.ws }
  | 3 => { m with ac := pred m.ac } | 4 => { m with p1 := pred m.p1 } | 5 => { m with p2 := pred m.p2 }
  | 6 => { m with s1 := pred m.s1 } | 7 => { m with s2 := pred m.s2 } | 8 => { m with pl := pred m.pl }
  | _ => m

structure Rules (St : List Bool → S N → Prop) : Prop where
  St_car : ∀ {p n m}, W p (.N n) → St p m → St (false :: p) m
  St_zero : ∀ {p m}, St (false :: p) m → St p m
  sem_I : ∀ r m, Sem St (.I r) m .n (m.inc r)
  sem_D : ∀ r m, m.get r ≠ 0 → Sem St (.D r) m .n (m.dec r)
  sem_D0 : ∀ r m, m.get r = 0 → Sem St (.D r) m (.b 1) m
  sem_B : ∀ k m, Sem St (.B k) m (.b k) m
  sem_K : ∀ k m, Sem St (.K k) m (.c k) m
  halt : ∀ p, W p .H → ∀ m, ¬St p m
  seed : St [] ⟨3,0,0,0,3,0,0,0,0⟩

def Defined {V : Type} {m : V → V → Prop} (St : List Bool → S (Wn m) → Prop) :=
  ∀ p, ∃ d : (Fin 9 → V) → Prop, Df m d ∧ ∀ s, St p s ↔ d (fun i => (s.vec i).val)
end Counter
end

section
-- Registers
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L383-L503 (via LTS Wiki)
namespace Physical
open C14External.K230 (sk sk_self sk_next TL)
open RegArithmetic (Ar)
variable {N : Type} [CommSemiring N] (M : Tape N)

def sR : List N → N → M.T
  | [], t => M.pad t
  | v :: vs, t => M.put false (M.put true (M.rep v true (sR vs t)))

def sM : ℕ → List N → N → M.T
  | _, [], t => M.pad t
  | 0, v :: vs, t => M.put false (M.put false (M.rep v true (sR M vs t)))
  | r+1, v :: vs, t => M.put false (M.put true (M.rep v true (sM r vs t)))

def incL : ℕ → List N → List N
  | _, [] => []
  | 0, v :: vs => (v+1) :: vs
  | r+1, v :: vs => v :: incL r vs

noncomputable def decL : ℕ → List N → List N
  | _, [] => []
  | 0, v :: vs => Counter.pred v :: vs
  | r+1, v :: vs => v :: decL r vs

theorem mark : ∀ (r : ℕ) (vs : List N), r < 9 → r < vs.length → ∀ t l,
    ∃ s, (s = 1 ∨ s = 3) ∧ Via (M.C (sk r) l (sR M vs t)) (M.Z s l (sM M r vs t))
  | _, [], _, h, _, _ => by simp at h
  | 0, v :: vs, _, _, t, l => by
    refine ⟨1,.inl rfl,?_⟩
    rw [sR,sM]
    refine goR M (w := false) (q' := 16) (by decide +kernel) ?_
    refine goL M (w := false) (q' := 1) (by decide +kernel) ?_
    exact goZ M (w := false) (q' := 1) (by decide +kernel) .refl
  | r+1, v :: vs, h9, h, t, l => by
    obtain ⟨s,hs,h1⟩ := mark r vs (by omega) (by simpa using h) t
      (M.rep (v+1) true (M.put false l))
    refine ⟨3,.inr rfl,?_⟩
    rw [sR,sM]
    refine goR M (sk_next r (by omega)) ?_
    rw [← M.repS v]
    refine (scanR M (sk_self r (by omega)) (v+1) _ _).trans (h1.trans ?_)
    have h2 : TL s true true 2 := by rcases hs with rfl | rfl <;> decide +kernel
    rw [M.repS]
    refine goZ M h2 ?_
    refine (scanL M (q := 2) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine goZ M (w := false) (q' := 3) (by decide +kernel) ?_
    rw [rep_comm]; exact .refl

theorem back40 (v : N) (l Y : M.T) :
    Via (M.Z 40 (M.rep (v+1) true (M.put false l)) Y)
      (M.Z 40 l (M.put false (M.put true (M.rep v true Y)))) := by
  rw [M.repS]
  refine goZ M (w := true) (q' := 54) (by decide +kernel) ?_
  refine (scanL M (q := 54) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
  refine goZ M (w := false) (q' := 40) (by decide +kernel) ?_
  rw [rep_comm]; exact .refl

theorem carry1 (v : N) (l X : M.T) :
    Via (M.C 0 l (M.put false (M.put true (M.rep v true X))))
      (M.C 0 (M.rep v true (M.put false (M.put true l))) X) := by
  refine goR M (w := true) (q' := 94) (by decide +kernel) ?_
  refine goR M (w := false) (q' := 0) (by decide +kernel) ?_
  exact scanR M (q := 0) (b := true) (w := true) (by decide +kernel) v _ _

theorem tailI : ∀ (vs : List N) (t : N) (l : M.T),
    Via (M.C 0 l (sR M vs t)) (M.Z 40 (M.put true l) (sR M vs (t+1)))
  | [], t, l => M.pad_run t l
  | v :: vs, t, l => by
    refine (carry1 M v l _).trans ((tailI vs t _).trans ?_)
    rw [← M.repS v]
    exact back40 M v (M.put true l) (sR M vs (t+1))

theorem boxI : ∀ (r : ℕ) (vs : List N), r < vs.length → ∀ t l,
    Via (M.C 64 l (sM M r vs t)) (M.Z 40 l (sR M (incL r vs) (t+1)))
  | _, [], h, _, _ => by simp at h
  | 0, v :: vs, _, t, l => by
    rw [sM,incL,sR]
    refine goR M (w := false) (q' := 74) (by decide +kernel) ?_
    refine goR M (w := true) (q' := 0) (by decide +kernel) ?_
    refine (scanR M (q := 0) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine (tailI M vs t _).trans ?_
    rw [rep_comm,← M.repS v,← M.repS (v+1)]
    exact back40 M (v+1) l _
  | r+1, v :: vs, h, t, l => by
    rw [sM,incL,sR]
    refine goR M (w := false) (q' := 74) (by decide +kernel) ?_
    refine goR M (w := true) (q' := 64) (by decide +kernel) ?_
    refine (scanR M (q := 64) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine (boxI r vs (by simpa using h) t _).trans ?_
    rw [rep_comm,← M.repS v]
    exact back40 M v l _

theorem predSucc {lt : N → N → Prop} (H : Ar N lt) (v : N) : Counter.pred (v+1) = v := by
  have h : ∃ x, v+1 = x+1 := ⟨v,rfl⟩
  rw [Counter.pred,dif_pos h]
  exact H.ca _ _ 1 h.choose_spec.symm

theorem boxP {lt : N → N → Prop} (H : Ar N lt) :
    ∀ (r : ℕ) (vs : List N), r < vs.length → vs.getD r 0 ≠ 0 → ∀ t l,
    Via (M.C 0 l (sM M r vs t)) (M.Z 40 (M.put true l) (sR M (decL r vs) t))
  | _, [], h, _, _, _ => by simp at h
  | 0, v :: vs, _, h0, t, l => by
    obtain ⟨u,rfl⟩ := (H.cs v).resolve_left (by simpa using h0)
    rw [sM, decL, predSucc H, sR, M.repS]
    refine goR M (w := true) (q' := 94) (by decide +kernel) ?_
    refine goR M (w := false) (q' := 66) (by decide +kernel) ?_
    refine goL M (w := true) (q' := 54) (by decide +kernel) ?_
    exact goZ M (w := false) (q' := 40) (by decide +kernel) .refl
  | r+1, v :: vs, h, h0, t, l => by
    refine (carry1 M v l _).trans ((boxP H r vs (by simpa using h) (by simpa using h0) t _).trans ?_)
    rw [← M.repS v]
    exact back40 M v (M.put true l) _

theorem boxZ : ∀ (r : ℕ) (vs : List N), r+1 < vs.length → vs.getD r 0 = 0 → ∀ t l,
    Via (M.C 0 l (sM M r vs t)) (M.Z 97 l (sR M vs t))
  | _, [], h, _, _, _ => by simp at h
  | 0, [v], h, _, _, _ => by simp at h
  | 0, v :: w :: vs, _, h0, t, l => by
    have : v = 0 := by simpa using h0
    subst v
    simp only [sM,sR,M.rep0]
    exact win M 20 (false, 0, [], [false,false,false,true]) (true, 97, [], [false,true,false,true])
      (by decide +kernel) l (M.rep w true (sR M vs t))
  | r+1, v :: vs, h, h0, t, l => by
    refine (carry1 M v l _).trans ((boxZ r vs (by simpa using h) (by simpa using h0) t _).trans ?_)
    refine (scanL M (q := 97) (b := true) (w := true) (by decide +kernel) v _ _).trans ?_
    refine goZ M (w := true) (q' := 113) (by decide +kernel) ?_
    exact goZ M (w := false) (q' := 97) (by decide +kernel) .refl
end Physical
end

section
-- Windows
/- Validation of the finite program against arbitrary stack suffixes. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L960-L1043 (via LTS Wiki)
namespace Physical
open C14External.K230 (Cf E W nd stt chk chk_all lbk dep zr fine fine_mono reach TR)
variable {N : Type} [CommSemiring N] (M : Tape N)

theorem pref_cons (b p R) : pref M (b :: p) R = M.put b (pref M p R) := rfl
theorem pref_nil (R) : pref M [] R = R := rfl
theorem left_cons (b p) : leftEnd M (b :: p) = M.put b (leftEnd M p) := rfl
theorem left_app (p q) : leftEnd M (p ++ q) = pref M p (leftEnd M q) := pref_append M p q _

def WI (l : List Bool) (n : ℕ) : Prop :=
  n < 189 ∧ (∃ L, l = lbk n ++ L) ∧ l.length ≤ dep n ∧ fine (7 - zr n) l ∧
    ∀ R, Via (A M l R) (M.C (stt n) (leftEnd M l) R)

theorem WI_root : WI M [] 188 :=
  ⟨by omega, ⟨[], by decide +kernel⟩, by simp, trivial, fun R => by
    have : stt 188 = 84 := by decide +kernel
    rw [this]; exact .refl⟩

theorem local_run {l n} (h : WI M l n) {t : Cf} {w : List Bool} {k : ℕ}
    (hr : reach k (false, stt n, lbk n, w) t = true) :
    ∃ L, l = lbk n ++ L ∧ ∀ R, Via (A M l (pref M w R)) (cf M t (leftEnd M L) R) := by
  obtain ⟨-,⟨L,rfl⟩,-,-,h5⟩ := h
  refine ⟨L,rfl,fun R => (h5 _).trans ?_⟩
  rw [left_app]
  exact win M _ _ _ hr (leftEnd M L) R

theorem WI_step {l n m b} (h : WI M l n) (hc : chk n b (.N m) = true) : WI M (b :: l) m := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩ := hc
  obtain ⟨L,hl,hr⟩ := local_run M h c1
  obtain ⟨-,-,h3,h4,-⟩ := h
  refine ⟨c5, ⟨(b :: lbk n).drop (lbk m).length ++ L, ?_⟩, ?_, ?_, ?_⟩
  · have e := List.take_append_drop (lbk m).length (b :: lbk n)
    rw [c2] at e
    rw [← List.append_assoc,e,hl]; rfl
  · simp; omega
  · cases b with
    | true => exact fine_mono l (by omega) h4
    | false =>
      simp at c4
      have hz := chk_all m c5
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hz
      have hz := hz.2
      exact ⟨by omega,fine_mono l (by omega) h4⟩
  · intro R
    rw [A_cons, left_cons]
    have := hr R
    rw [hl,left_app]
    rw [hl] at this
    exact this

theorem W_inv : ∀ {l e}, W l e → ∀ n, e = .N n → WI M l n := by
  intro l e h
  induction h with
  | root => intro n hn; cases hn; exact WI_root M
  | @car l n _ ih =>
    intro m hm
    have h := ih n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact WI_step M h (hm ▸ hc.1.1.1)
  | @cdr l n _ ih =>
    intro m hm
    have h := ih n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact WI_step M h (hm ▸ hc.1.1.2)

theorem W_leaf {p e} (h : W p e) : (∃ n, e = .N n) ∨
    ∃ b l n, p = b :: l ∧ WI M l n ∧ chk n b e = true := by
  cases h with
  | root => exact .inl ⟨_,rfl⟩
  | @car l n h =>
    have h := W_inv M h n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨_,_,_,rfl,h,hc.1.1.1⟩
  | @cdr l n h =>
    have h := W_inv M h n rfl
    have hc := chk_all n h.1
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨_,_,_,rfl,h,hc.1.1.2⟩

theorem WI_bounds {l n} (h : WI M l n) : l.length ≤ 39 ∧ fine 2 l := by
  have hc := chk_all n h.1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨h.2.2.1.trans hc.1.2,fine_mono l (by have := hc.2; omega) h.2.2.2.1⟩

theorem halt_entry : ∀ n < 189, (nd n).1 ≠ .H ∧ ((nd n).2 = .H → stt n = 68) := by decide +kernel

theorem noHaltPath {p e} (h : W p e) (he : e = .H) (R : M.T) : ¬ A M p R := by
  cases h with
  | root => cases he
  | @car l n h => exact ((halt_entry n (W_inv M h n rfl).1).1 he).elim
  | @cdr l n h =>
    have hn := W_inv M h n rfl
    have hs := (halt_entry n hn.1).2 he
    rw [A_cons]
    have hh := hn.2.2.2.2 (M.put true R)
    rw [hs] at hh
    intro ha
    exact M.nohalt _ _ (M.right (q := 68) (b := true) (w := true) (q' := 230)
      (by decide +kernel) _ R (hh ha))
end Physical
end

section
-- Pass
/- Dispatch a register instruction through the three sweeps of the gap. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1045-L1137 (via LTS Wiki)
namespace Physical
open C14External.K230 (reach stt lbk z8 rp sk sk_self fine fine_mono fine1b TR TL incr)
variable {N : Type} [CommSemiring N] (M : Tape N)

theorem rep_split (k : ℕ) {a z : N} (e : a = k + z) (b : Bool) (R : M.T) :
    M.rep a b R = pref M (rp k b) (M.rep z b R) := by rw [pref_rp,←M.repA,e]

theorem rep8 (z : N) (b : Bool) (R : M.T) :
    M.rep (z+8) b R = pref M (rp 8 b) (M.rep z b R) :=
  rep_split M 8 (by push_cast; ring) b R

theorem backOnes {s} (hs : s = 1 ∨ s = 3) {p} (hf : fine 0 p) (z : N) (R : M.T) :
    Via (M.Z s (M.rep (z+8) true (leftEnd M p)) R) (A M p (M.rep (z+8) true R)) := by
  have e : TL s true true 2 := by rcases hs with rfl|rfl <;> decide +kernel
  rw [show z + 8 = z + 7 + 1 by ring,M.repS,M.repS]
  refine goZ M e ?_
  refine (scanL M (q := 2) (b := true) (w := true) (by decide +kernel) (z+7) _ _).trans ?_
  rw [rep_comm]
  exact ret M p 0 _ (by omega) hf

theorem pass12 {l n b r} (h : WI M l n) (hr : r < 9)
    (c1 : reach 60 (false, stt n, lbk n, b :: z8) (false, 35, b :: lbk n, z8) = true)
    (c2 : reach 60 (false, stt n, lbk n, b :: rp 8 true)
      (false, sk r, false :: b :: lbk n, rp 7 true) = true)
    (z : N) (vs : List N) (hv : r < vs.length) (t : N) :
    Via (A M (b :: l) (M.rep (z+8) false (M.put true (sR M vs t))))
      (A M (b :: l) (M.put false (M.rep (z+8) true (sM M r vs t)))) := by
  have hf := (WI_bounds M h).2
  have hfb := fine1b b hf
  obtain ⟨L,hl,r1⟩ := local_run M h c1
  obtain ⟨L',hl',r2⟩ := local_run M h c2
  have eL : L' = L := by rw [hl] at hl'; exact (List.append_cancel_left hl').symm
  subst L'
  have s1 : Via (A M (b :: l) (M.rep (z+8) false (M.put true (sR M vs t))))
      (M.C 35 (leftEnd M (b :: l)) (M.rep (z+8) false (M.put true (sR M vs t)))) := by
    have := r1 (M.rep z false (M.put true (sR M vs t)))
    rw [A_cons,rep8,left_cons,hl,left_app]
    rw [hl] at this
    exact this
  have s2 : Via (M.C 35 (leftEnd M (b :: l)) (M.rep (z+8) false (M.put true (sR M vs t))))
      (A M (b :: l) (M.rep (z+9) true (sR M vs t))) := by
    refine (scanR M (q := 35) (b := false) (w := true) (by decide +kernel) (z+8) _ _).trans ?_
    refine goL M (w := true) (q' := 1) (by decide +kernel) ?_
    rw [show z+9 = z+8+1 by ring,M.repS (z+8),← rep_comm]
    exact backOnes M (.inl rfl) (fine_mono _ (by omega) hfb) z _
  have s3 : Via (A M (b :: l) (M.rep (z+9) true (sR M vs t)))
      (M.C (sk r) (leftEnd M (false :: b :: l)) (M.rep (z+8) true (sR M vs t))) := by
    have := r2 (M.rep (z+1) true (sR M vs t))
    rw [A_cons,rep_split M 8 (a := z+9) (z := z+1) (by push_cast; ring),
      rep_split M 7 (a := z+8) (z := z+1) (by push_cast; ring),left_cons,left_cons,hl,left_app]
    rw [hl] at this
    exact this
  obtain ⟨s,hs,r4⟩ := mark M r vs hr hv t (M.rep (z+8) true (leftEnd M (false :: b :: l)))
  have hf2 : fine 0 (false :: b :: l) := ⟨by omega,hfb⟩
  refine s1.trans (s2.trans (s3.trans ((scanR M (sk_self r hr) _ _ _).trans (r4.trans ?_))))
  exact (backOnes M hs hf2 z _).trans (by rw [A_cons]; exact .refl)

theorem pass3 {l n b q} (h : WI M l n) (hq : TR q true true q)
    (c3 : reach 60 (false, stt n, lbk n, b :: false :: rp 7 true)
      (false, q, false :: false :: b :: lbk n, rp 6 true) = true) (z : N) (X : M.T) :
    Via (A M (b :: l) (M.put false (M.rep (z+8) true X)))
      (M.C q (M.rep (z+7) true (leftEnd M (false :: false :: b :: l))) X) := by
  obtain ⟨L,hl,r1⟩ := local_run M h c3
  have h1 := r1 (M.rep (z+1) true X)
  refine Via.trans ?_ (scanR M hq (z+7) (leftEnd M (false :: false :: b :: l)) X)
  rw [A_cons,rep_split M 7 (a := z+8) (z := z+1) (by push_cast; ring),
    rep_split M 6 (a := z+7) (z := z+1) (by push_cast; ring),left_cons,left_cons,left_cons,hl,left_app]
  rw [hl] at h1
  exact h1

theorem rep2 (b : Bool) (R : M.T) : M.rep 2 b R = M.put b (M.put b R) := by
  have h : (2 : N) = 0+1+1 := by ring
  rw [h,M.repS,M.repS,M.rep0]

theorem finish (p : List Bool) (hf : fine 0 p) (k : N) (R : M.T) :
    ∃ d : N, Via (M.Z 40 (M.rep (k+1) true (leftEnd M (false :: false :: p))) (M.put false R))
      (A M (incr p) (M.rep (k+2+d) false (M.put true (M.put false R)))) := by
  obtain ⟨d,h1⟩ := inc4 M p 2 k R hf
  refine ⟨d,?_⟩
  rw [left_cons, left_cons,add_comm k 2]
  refine (back40 M k (M.put false (leftEnd M p)) (M.put false R)).trans ?_
  refine goZ M (w := false) (q' := 4) (by decide +kernel) ?_
  rw [rep2,M.repS k] at h1
  exact h1

theorem finish0 (p : List Bool) (hf : fine 0 p) (k : N) (R : M.T) :
    ∃ d : N, Via (M.Z 97 (M.rep k true (leftEnd M (false :: false :: false :: p))) (M.put false R))
      (A M (incr p) (M.rep (k+2+d) false (M.put true (M.put false R)))) := by
  obtain ⟨d,h1⟩ := inc4 M p 2 k R hf
  refine ⟨d,?_⟩
  rw [left_cons,left_cons,left_cons,add_comm k 2]
  refine (scanL M (q := 97) (b := true) (w := true) (by decide +kernel) k _ _).trans ?_
  refine goZ M (w := true) (q' := 113) (by decide +kernel) ?_
  refine goZ M (w := false) (q' := 40) (by decide +kernel) ?_
  refine goZ M (w := false) (q' := 4) (by decide +kernel) ?_
  rw [rep2,M.repS k] at h1
  exact h1
end Physical
end

section
-- Representation
/- The physical order differs from the order used in the program. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1144-L1184 (via LTS Wiki)
namespace Physical
open Counter (S)
open C14External.K230 (phys)
variable {N : Type} [CommSemiring N] (M : Tape N)

def vr (m : S N) : List N := [m.ws,m.pl,m.tw,m.p1,m.ac,m.s2,m.np,m.p2,m.s1,1]
theorem vr_inc (m : S N) : ∀ r < 9, incL (phys r) (vr m) = vr (m.inc r) := by
  intro r hr; interval_cases r <;> rfl
theorem vr_dec (m : S N) : ∀ r < 9, decL (phys r) (vr m) = vr (m.dec r) := by
  intro r hr; interval_cases r <;> rfl
theorem vr_get (m : S N) : ∀ r < 9, (vr m).getD (phys r) 0 = m.get r := by
  intro r hr; interval_cases r <;> rfl

def St (p : List Bool) (m : S N) : Prop :=
  ∃ z t d : N, z + (p.length : N) = 64 + d ∧
    A M p (M.rep z false (M.put true (sR M (vr m) t)))
end Physical
end

section
-- Instructions
/- The register instructions preserve the internal invariant. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1184-L1267 (via LTS Wiki)
namespace Physical
open Counter (S Sem)
open RegArithmetic (Ar)
open C14External.K230 (W ex strip incr incr_length phys phys_lt chk fine fine_mono fine1b)
variable {N : Type} [CommSemiring N] {lt : N → N → Prop} (M : Tape N) (H : Ar N lt)

theorem vr_head (m : S N) (t : N) : ∃ R, sR M (vr m) t = M.put false R := ⟨_,rfl⟩

include H in
theorem gap8 {l : ℕ} {z d : N} (hl : l ≤ 40) (h : z + l = 64 + d) : ∃ y, z = y + 8 := by
  let k : ℕ := 64 - (8 + l)
  have hk : k + 8 + l = 64 := by dsimp [k]; omega
  have he : (k : N) + 8 + (l : N) = 64 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → N) hk
  exact ⟨(k : N) + d, H.ca _ _ (l : N) (by rw [h,← he]; ring)⟩

include H in
theorem St_car {p n m} (h : W p (.N n)) : St M p m → St M (false :: p) m := by
  rintro ⟨z,t,d,hz,k⟩
  have := (WI_bounds M (W_inv M h n rfl)).1
  obtain ⟨x,rfl⟩ := gap8 H (by omega) hz
  refine ⟨x+7,t,d,?_,?_⟩
  · rw [List.length_cons,Nat.cast_add,Nat.cast_one,←hz]; ring
  · rw [A_cons,←M.repS,show x+7+1=x+8 by ring]
    exact k

theorem St_zero {p m} : St M (false :: p) m → St M p m := by
  rintro ⟨z,t,d,hz,k⟩
  refine ⟨z+1,t,d,?_,?_⟩
  · rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hz
    rw [←hz]; ring
  · rw [M.repS]
    rw [A_cons] at k
    exact k

theorem halt (p) (h : W p .H) (m) : ¬St M p m := by
  rintro ⟨_,_,_,_,a⟩
  exact noHaltPath M h rfl _ a

include H
theorem sem_I (r : ℕ) (m : S N) : Sem (St M) (.I r) m .n (m.inc r) := by
  rintro p hW ⟨z,t,d,hz,k⟩
  obtain ⟨n,hn⟩ | ⟨b,l,n,rfl,h,hc⟩ := W_leaf M hW
  · simp at hn
  simp only [chk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hr,c1⟩,c2⟩,c3⟩ := hc
  obtain ⟨hb,hf⟩ := WI_bounds M h
  obtain ⟨z,rfl⟩ := gap8 H (by simp; omega) hz
  have hlen : phys r < (vr m).length := by have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 M h (phys_lt r hr) c1 c2 z (vr m) hlen t
  have r2 := pass3 M h (by decide +kernel) c3 z (sM M (phys r) (vr m) t)
  have r3 := boxI M (phys r) (vr m) hlen t (M.rep (z+7) true (leftEnd M (false::false::b::l)))
  rw [vr_inc m r hr,show z+7=z+6+1 by ring] at r3
  obtain ⟨R,hR⟩ := vr_head M (m.inc r) (t+1)
  rw [hR] at r3
  obtain ⟨w,r4⟩ := finish M (b::l) (fine_mono _ (by omega) (fine1b b hf)) (z+6) R
  refine ⟨z+6+2+w,t+1,d+w,?_,?_⟩
  · rw [ex,incr_length]; rw [← add_assoc,← hz]; ring
  · rw [ex,hR]
    have h3 := r2 (r1 k)
    rw [show z+7=z+6+1 by ring] at h3
    exact r4 (r3 h3)

theorem sem_D (r : ℕ) (m : S N) (h0 : m.get r ≠ 0) :
    Sem (St M) (.D r) m .n (m.dec r) := by
  rintro p hW ⟨z,t,d,hz,k⟩
  obtain ⟨n,hn⟩ | ⟨b,l,n,rfl,h,hc⟩ := W_leaf M hW
  · simp at hn
  simp only [chk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr,-⟩,c1⟩,c2⟩,c3⟩ := hc
  obtain ⟨hb,hf⟩ := WI_bounds M h
  obtain ⟨z,rfl⟩ := gap8 H (by simp; omega) hz
  have hlen : phys r < (vr m).length := by have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 M h (phys_lt r hr) c1 c2 z (vr m) hlen t
  have r2 := pass3 M h (by decide +kernel) c3 z (sM M (phys r) (vr m) t)
  have r3 := boxP M H (phys r) (vr m) hlen (by rwa [vr_get m r hr]) t
    (M.rep (z+7) true (leftEnd M (false::false::b::l)))
  obtain ⟨R,hR⟩ := vr_head M (m.dec r) t
  have h3 := r3 (r2 (r1 k))
  rw [vr_dec m r hr,hR,← M.repS (z+7)] at h3
  obtain ⟨w,r4⟩ := finish M (b::l) (fine_mono _ (by omega) (fine1b b hf)) (z+7) R
  refine ⟨z+7+2+w,t,d+1+w,?_,?_⟩
  · rw [ex,incr_length]; rw [← add_assoc,← add_assoc,← hz]; ring
  · rw [ex,hR]; exact r4 h3

theorem sem_D0 (r : ℕ) (m : S N) (h0 : m.get r = 0) :
    Sem (St M) (.D r) m (.b 1) m := by
  rintro p hW ⟨z,t,d,hz,k⟩
  obtain ⟨n,hn⟩ | ⟨b,l,n,rfl,h,hc⟩ := W_leaf M hW
  · simp at hn
  simp only [chk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hr,hb'⟩,c1⟩,c2⟩,c3⟩ := hc
  have : b = false := by simpa using hb'
  subst b
  obtain ⟨hb,hf⟩ := WI_bounds M h
  obtain ⟨z,rfl⟩ := gap8 H (by simp; omega) hz
  have hlen : phys r + 1 < (vr m).length := by have := phys_lt r hr; simp [vr]; omega
  have r1 := pass12 M h (phys_lt r hr) c1 c2 z (vr m) (by omega) t
  have r2 := pass3 M h (by decide +kernel) c3 z (sM M (phys r) (vr m) t)
  have r3 := boxZ M (phys r) (vr m) hlen (by rwa [vr_get m r hr]) t
    (M.rep (z+7) true (leftEnd M (false::false::false::l)))
  obtain ⟨R,hR⟩ := vr_head M m t
  have h3 := r3 (r2 (r1 k))
  rw [hR] at h3
  obtain ⟨w,r4⟩ := finish0 M l (fine_mono _ (by omega) hf) (z+7) R
  refine ⟨z+7+2+w,t,d+w,?_,?_⟩
  · simp only [ex,strip,if_true,incr_length]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hz
    rw [← add_assoc,← hz]; ring
  · simp only [ex,strip,if_true,hR]; exact r4 h3
end Physical
end

section
-- Branches
/- The two branch instructions consume a suffix of the path and restore the gap. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1268-L1358 (via LTS Wiki)
namespace Physical
open Counter (S Sem)
open RegArithmetic (Ar)
open C14External.K230 (W ex strip incr incr_length chk fine fine_app fine1b fine_fine1 lbk sw_strip z8 rp)
variable {N : Type} [CommSemiring N] {lt : N → N → Prop} (M : Tape N) (H : Ar N lt)

theorem stripFine (b : Bool) (p : List Bool) (k : ℕ) (h : fine 1 p) :
    fine 0 (strip b k p) := by
  have hsuf : ∀ (l : List Bool) (k : ℕ), ∃ a, l = a ++ strip b k l := by
    intro l
    induction l with
    | nil => intro k; exact ⟨[], by cases k <;> rfl⟩
    | cons x l ih =>
      intro n
      cases n with
      | zero => exact ⟨[], rfl⟩
      | succ n =>
        simp only [strip]; split
        · obtain ⟨a,ha⟩ := ih n; exact ⟨x::a,by rw [List.cons_append,←ha]⟩
        · obtain ⟨a,ha⟩ := ih (n+1); exact ⟨x::a,by rw [List.cons_append,←ha]⟩
  obtain ⟨a,ha⟩ := hsuf p k
  exact fine_app a _ (k := 1) (by rw [←ha]; exact h)

theorem balance {b : Bool} {l r L s : List Bool} {z d : N} (hl : l = r ++ L)
    (hs : s.length ≤ 9 + r.length)
    (h : z + 8 + ((b::l).length : N) = 64 + d) :
    ((9 + r.length - s.length : ℕ) : N) + z + ((s ++ L).length : N) = 64 + d := by
  have he : ((9 + r.length - s.length : ℕ) : N) + s.length = 9 + (r.length : N) := by
    rw [←Nat.cast_add,Nat.sub_add_cancel hs,Nat.cast_add,Nat.cast_ofNat]
  rw [←h,hl,List.length_cons,List.length_append,List.length_append]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ = ((9+r.length-s.length : ℕ) : N) + s.length + (z + L.length) := by ring
    _ = _ := by rw [he]; ring

include H
theorem sem_B (k : ℕ) (m : S N) : Sem (St M) (.B k) m (.b k) m := by
  rintro p hW ⟨z,t,d,hz,a⟩
  obtain ⟨n,hn⟩ | ⟨b,l,n,rfl,h,hc⟩ := W_leaf M hW
  · simp at hn
  simp only [chk] at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨c1,c2⟩ := hc
    obtain ⟨hb,hf⟩ := WI_bounds M h
    obtain ⟨z,rfl⟩ := gap8 H (by simp;omega) hz
    obtain ⟨L,hl,r1⟩ := local_run M h c1
    have hst : strip false k (b::l) = s ++ L := by rw [hl]; exact sw_strip _ _ _ _ _ hs
    have hfs : fine 0 (s ++ L) := hst ▸ stripFine false (b::l) k (fine1b b hf)
    let j := 9 + (lbk n).length - s.length
    obtain ⟨R,hR⟩ := vr_head M m t
    obtain ⟨w,r4⟩ := inc4 M (s++L) ((j : N)+z) 0 R hfs
    refine ⟨(j : N)+z+0+w,t,d+w,?_,?_⟩
    · rw [ex,incr_length,hst,←add_assoc (64 : N) d w,← balance hl c2 hz]
      dsimp only [j]
      ring
    · rw [ex,hst,hR]
      apply r4
      rw [M.repS,M.rep0,M.repA,←pref_rp,left_app,← hR]
      rw [A_cons,rep8] at a
      exact r1 _ a
  · simp at hc

theorem sem_K (k : ℕ) (m : S N) : Sem (St M) (.K k) m (.c k) m := by
  rintro p hW ⟨z,t,d,hz,a⟩
  obtain ⟨n,hn⟩ | ⟨b,l,n,rfl,h,hc⟩ := W_leaf M hW
  · simp at hn
  simp only [chk] at hc
  split at hc
  · rename_i s hs
    simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨i,_,c1,c2⟩ := hc
    obtain ⟨hb,hf⟩ := WI_bounds M h
    obtain ⟨z,rfl⟩ := gap8 H (by simp;omega) hz
    obtain ⟨L,hl,r1⟩ := local_run M h c1
    have hst : strip true k (b::l) = s ++ L := by rw [hl]; exact sw_strip _ _ _ _ _ hs
    have hfs : fine 0 (s ++ L) := hst ▸ stripFine true (b::l) k (fine1b b hf)
    let j := 9 + (lbk n).length - s.length
    refine ⟨(j : N)+z,t,d,?_,?_⟩
    · rw [ex,hst]; exact balance hl (by omega) hz
    · rw [A_cons,rep8] at a
      have r2 := r1 (M.rep z false (M.put true (sR M (vr m) t))) a
      change M.Z 1 (pref M (rp i false ++ s) (leftEnd M L))
        (pref M (rp (j-i) false) (M.rep z false (M.put true (sR M (vr m) t)))) at r2
      rw [pref_append,←left_app,pref_rp,pref_rp] at r2
      have r3 := ret1z M i (s++L) _ (fine_fine1 _ hfs) r2
      rw [←M.repA,←Nat.cast_add,Nat.add_sub_of_le (show i ≤ j by dsimp [j]; omega),←M.repA] at r3
      rw [ex,hst]
      exact r3
  · simp at hc
end Physical
end

section
-- CounterBootLift
/- Lift the finite K230 transition relation to a physical tape with a blank tail. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L16-L164 (via LTS Wiki)
namespace Physical
open C14External.K230 (tp bf Cn C Rs Rt step_R step_L nx mv wr C_nil_r Z_nil Z_cons)
variable {N : Type} [CommSemiring N] (M : Tape N)

lemma bootPref {l r : List Bool} (he : ∀ i, bf (l.getD i false) = bf (r.getD i false)) :
    pref M l M.blank = pref M r M.blank := by
  induction l generalizing r with
  | nil =>
    induction r with
    | nil => rfl
    | cons b r ih =>
      have hb : b = false := by
        have hh : bf false = bf b := he 0
        cases b <;> first | rfl | contradiction
      subst b
      rw [pref_cons,← ih (fun i => he (i+1)),pref_nil,M.nil]
  | cons a l ih =>
    cases r with
    | nil =>
      have ha : a = false := by
        have hh : bf a = bf false := he 0
        cases a <;> first | rfl | contradiction
      subst a
      rw [pref_cons,ih (r := []) (fun i => he (i+1)),pref_nil,M.nil]
    | cons b r =>
      have hab : a = b := by
        have hh : bf a = bf b := he 0
        cases a <;> cases b <;> first | rfl | contradiction
      subst b
      rw [pref_cons,pref_cons,ih (r := r) (fun i => he (i+1))]

lemma bootPrefEq {l r a b : List Bool} (he : tp l r = tp a b) :
    pref M l M.blank = pref M a M.blank ∧ pref M r M.blank = pref M b M.blank :=
  ⟨bootPref M fun i => congrFun he (.negSucc i),bootPref M fun i => congrFun he (.ofNat i)⟩

set_option maxHeartbeats 2000000 in
lemma bootBound : ∀ q : Fin 230, ∀ b : Bool, nx q.val b < 231 := by decide +kernel

def BootLift (c : Cn) := ∃ q l r, c = C q l r ∧ q < 231 ∧ M.C q (pref M l M.blank) (pref M r M.blank)

lemma bootStep {c d : Cn} (hc : BootLift M c) (hd : Rs c d) : BootLift M d := by
  obtain ⟨q,l,r,rfl,hq,hl⟩ := hc
  have hq' : q < 230 := by
    by_contra hn
    have eq : q = 230 := by omega
    exact M.nohalt _ _ (eq ▸ hl)
  obtain ⟨b,t,he,hp⟩ : ∃ b t, C q l r = C q l (b :: t) ∧
      pref M r M.blank = M.put b (pref M t M.blank) := by
    cases r with
    | nil => exact ⟨false,[],C_nil_r _ _,M.nil.symm⟩
    | cons b t => exact ⟨b,t,rfl,rfl⟩
  rw [he] at hd
  rw [hp] at hl
  have hn := bootBound ⟨q,hq'⟩ b
  cases hm : mv q b with
  | true =>
    have eq := Option.some.inj (hd.symm.trans (step_R hq' hm l t))
    exact ⟨nx q b,wr q b :: l,t,eq,hn,M.right ⟨hq',hm,rfl,rfl⟩ _ _ hl⟩
  | false =>
    have eq := Option.some.inj (hd.symm.trans (step_L hq' hm l t))
    have hz := M.left (q' := nx q b) (w := wr q b) ⟨hq',hm,rfl,rfl⟩ _ _ hl
    cases l with
    | nil =>
      rw [Z_nil] at eq
      rw [pref_nil] at hz
      nth_rw 1 [← M.nil] at hz
      exact ⟨nx q b,[],false :: wr q b :: t,eq,hn,(M.zcons _ _ _ _).mp hz⟩
    | cons x xs =>
      rw [Z_cons] at eq
      rw [pref_cons] at hz
      exact ⟨nx q b,xs,x :: wr q b :: t,eq,hn,(M.zcons _ _ _ _).mp hz⟩
end Physical
end

section
-- CounterBoot
/- The finite K230 bootstrap supplies the physical register seed. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L2295-L2716 (via LTS Wiki)
namespace Physical
open C14External.K230 (tp bf Cn C Rs Rt bootR boot rp)
variable {N : Type} [CommSemiring N] (M : Tape N)

lemma bootRun (init : M.C 0 M.blank M.blank) {c : Cn} (path : Rt ((0,fun _ => 0) : Cn) c) :
    BootLift M c := by
  induction path with
  | refl =>
    refine ⟨0,[],[],?_,by decide,init⟩
    apply Prod.ext
    · rfl
    · funext i
      cases i <;> simp [C,tp,bf]
  | tail _ step ih => exact bootStep M ih step

lemma bootRead {q : ℕ} {l r : List Bool} (hq : q < 231) (hc : BootLift M (C q l r)) :
    M.C q (pref M l M.blank) (pref M r M.blank) := by
  obtain ⟨a,b,c,he,ha,hs⟩ := hc
  have eq : q = a := by
    have e := congrArg (fun x : Cn => x.1.val) he
    simpa [C,Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt ha] using e
  obtain ⟨hl,hr⟩ := bootPrefEq M (l := l) (r := r) (a := b) (b := c) (congrArg Prod.snd he)
  rwa [eq,hl,hr]

lemma bootPad (n : ℕ) :
    pref M (C14External.K230.sR (List.replicate n 1)) M.blank = M.pad n := by
  induction n with
  | zero => rw [Nat.cast_zero,M.pad0]; rfl
  | succ n ih =>
    rw [List.replicate_succ,Nat.cast_succ,M.padS,← ih]
    rfl

lemma bootRegisters (vs : List ℕ) (n : ℕ) :
    pref M (C14External.K230.sR (vs ++ List.replicate n 1)) M.blank =
      sR M (vs.map (fun x : ℕ => (x : N))) n := by
  induction vs with
  | nil => exact bootPad M n
  | cons v vs ih =>
    rw [List.cons_append,C14External.K230.sR,pref_cons,pref_cons,pref_append,pref_rp,
      ih,List.map_cons,sR]

theorem seedOfRun (init : M.C 0 M.blank M.blank)
    (path : Rt ((0,fun _ => 0) : Cn) (C 84 [true] bootR)) :
    St M [] ⟨3,0,0,0,3,0,0,0,0⟩ := by
  have hc := bootRead M (q := 84) (l := [true]) (r := bootR) (by decide) (bootRun M init path)
  refine ⟨181,166,117,by simp; ring,?_⟩
  let vs : List ℕ := [0,0,0,3,0,0,3,0,0,1]
  have hr : bootR = rp 181 false ++ true :: C14External.K230.sR (vs ++ List.replicate 166 1) := by
    rfl
  rw [hr,pref_append,pref_rp,pref_cons,pref_cons,bootRegisters] at hc
  simpa only [A,List.reverse_nil,pref_nil,pref_cons,vr,vs,List.map_cons,List.map_nil,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hc

theorem seed (init : M.C 0 M.blank M.blank) :
    St M [] ⟨3,0,0,0,3,0,0,0,0⟩ := seedOfRun M init boot
end Physical
end

section
-- CounterRules
namespace Counter
open C14External.K230 (E X W ex nd strip incr)
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1372-L1411 (via LTS Wiki)
variable {N : Type} [CommSemiring N] {St : List Bool → S N → Prop} (L : Rules St)
include L
section rules
variable {n : ℕ} {a b : E} {m m1 m2 m3 : S N}

theorem car_b1 (ha : (nd n).1 = a) (h : Sem St a m (.b 1) m1) : Sem St (.N n) m .n m1 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  simpa [ex, strip] using h2
theorem car_b (k : ℕ) (ha : (nd n).1 = a) (h : Sem St a m (.b (k + 2)) m1) : Sem St (.N n) m (.b (k + 1)) m1 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  simpa [ex, strip] using h2
theorem car_c (k : ℕ) (ha : (nd n).1 = a) (h : Sem St a m (.c (k + 1)) m1) : Sem St (.N n) m (.c (k + 1)) m1 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  simpa [ex, strip] using h2
theorem cdr_n (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem St a m .n m1) (k : Sem St b m1 .n m2) :
    Sem St (.N n) m .n m2 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  have h4 := k _ (hb ▸ hW.cdr) h2
  exact L.St_zero h4
theorem cdr_b (j : ℕ) (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem St a m .n m1)
    (k : Sem St b m1 (.b (j + 1)) m2) : Sem St (.N n) m (.b (j + 1)) m2 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  have h4 := k _ (hb ▸ hW.cdr) h2
  simpa [ex, strip, incr] using h4
theorem cdr_c (j : ℕ) (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem St a m .n m1)
    (k : Sem St b m1 (.c (j + 2)) m2) : Sem St (.N n) m (.c (j + 1)) m2 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  have h4 := k _ (hb ▸ hW.cdr) h2
  simpa [ex, strip, incr] using h4
theorem cdr_l {x} (ha : (nd n).1 = a) (hb : (nd n).2 = b) (h : Sem St a m .n m1)
    (k : Sem St b m1 (.c 1) m2) (l : Sem St (.N n) m2 x m3) : Sem St (.N n) m x m3 := by
  intro p hW hc
  have h2 := h _ (ha ▸ hW.car) (L.St_car hW hc)
  have h4 := k _ (hb ▸ hW.cdr) h2
  exact l _ hW (by simpa [ex, strip, incr] using h4)

end rules

end Counter
end

section
-- CounterInd
namespace Counter
open RegArithmetic C14Cert
open C14External.K230 (E X W ex nd)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)

def state {N : Type} (e : Fin 9 → N) : S N :=
  ⟨e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8⟩

lemma pred_add (x : Wn m) : letI := sr h; pred (x+1) = x := by
  let := sr h
  have e : ∃ y, x+1 = y+1 := ⟨x,rfl⟩
  rw [pred,dif_pos e]
  exact (arW h).ca _ _ 1 e.choose_spec.symm

lemma add_pred (x : Wn m) : letI := sr h; x ≠ 0 → pred x + 1 = x := by
  let := sr h
  intro hx
  obtain ⟨y,rfl⟩ := ((arW h).cs x).resolve_left hx
  rw [pred_add h]

lemma allNine {R : (Fin 9 → V) → V → Prop}
    (d : Df m (fun e : Fin 10 → V => R ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8] (e 9))) :
    Df m (fun e : Fin 1 → V => ∀ u, R u (e 0)) := by
  have a : Df m (fun e : Fin 1 → V => ∀ i j k l n o p q r : V,
      R ![r,q,p,o,n,l,k,j,i] (e 0)) :=
    Df.all (Df.all (Df.all (Df.all (Df.all (Df.all (Df.all (Df.all (Df.all d))))))))
  apply a.of
  intro e
  constructor
  · intro H u
    have hu : ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8] = u := by funext i; fin_cases i <;> rfl
    simpa only [hu] using H (u 8) (u 7) (u 6) (u 5) (u 4) (u 3) (u 2) (u 1) (u 0)
  · exact fun H _ _ _ _ _ _ _ _ _ => H _

def Guard (m : V → V → Prop) (G : S (Wn m) → Wn m → Prop) :=
  ∃ d : (Fin 9 → V) → V → Prop,
    Df m (fun e : Fin 10 → V => d ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8] (e 9)) ∧
    ∀ s k, G s k ↔ d (fun i => (s.vec i).val) k.val

include h in
lemma stateInd {St : List Bool → S (Wn m) → Prop} (D : Defined St)
    (p : List Bool) (G : S (Wn m) → Wn m → Prop) (dg : Guard m G) (B : Prop)
    (base : ∀ s, G s (zo h) → St p s → B)
    (step : ∀ k, (∀ s, G s k → St p s → B) → ∀ s, G s (zs h k) → St p s → B)
    (k : Wn m) : ∀ s, G s k → St p s → B := by
  have := h.ne
  obtain ⟨d,dd,hd⟩ := D p
  obtain ⟨g,dg,hg⟩ := dg
  let R (x : V) := ∀ u : Fin 9 → V, (∀ i, Nn m (u i)) → g u x → d u → B
  have dr : Df m (fun e : Fin 1 → V => R (e 0)) := by
    apply allNine (R := fun u x => (∀ i, Nn m (u i)) → g u x → d u → B)
    let a : Fin 9 → Fin 10 := ![0,1,2,3,4,5,6,7,8]
    have nn : Un 10 (fun _ m e => ∀ i, Nn m (e (a i))) := Un.allFin (fun i => Un.nn (a i))
    have hv (e : Fin 10 → V) : ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8] = fun i => e (a i) := by
      funext i; fin_cases i <;> rfl
    refine Df.imp ?_ (dg.imp (Df.imp ?_ (Df.cst B)))
    · exact (nn.df (m := m) (fun i (e : Fin 10 → V) => e i) Tm.v).of fun e => by rw [hv]
    · exact (dd.sub (fun i (e : Fin 10 → V) => e (a i)) (fun i => Tm.v (a i))).of fun e => by rw [hv]
  have key (x : Wn m) : R x.val ↔ ∀ s, G s x → St p s → B := by
    constructor
    · exact fun H s hg' hs => H _ (fun i => (s.vec i).2) ((hg s x).1 hg') ((hd s).1 hs)
    · intro H u hu gu du
      let s := state (fun i => (⟨u i,hu i⟩ : Wn m))
      have eq : (fun i => (s.vec i).val) = u := by funext i; fin_cases i <;> rfl
      exact H s ((hg s x).2 (by rwa [eq])) ((hd s).2 (by rwa [eq]))
  apply (key k).1
  refine h.ind dr ?_ ?_ k.2
  · intro z hz
    obtain rfl : z = (zo h).1 := congrArg Subtype.val ((zo_iff h ⟨z,.zero hz⟩).2 hz)
    exact (key _).2 base
  · intro x y hx ih hy
    obtain rfl : y = (zs h ⟨x,hx⟩).1 := congrArg Subtype.val ((zs_iff h ⟨y,hx.succ hy⟩ ⟨x,hx⟩).2 hy)
    exact (key _).2 (step _ ((key ⟨x,hx⟩).1 ih))
end Counter
end

section
-- CounterLoop
namespace Counter
open RegArithmetic C14Cert
open C14External.K230 (E X W ex nd)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)

def src {N : Type} (e : Fin 19 → N) : S N := ⟨e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8⟩
def dst {N : Type} (e : Fin 19 → N) : S N := ⟨e 10,e 11,e 12,e 13,e 14,e 15,e 16,e 17,e 18⟩
def pack {N : Type} (u : Fin 9 → N) (k : N) (t : Fin 9 → N) : Fin 19 → N :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,k,t 0,t 1,t 2,t 3,t 4,t 5,t 6,t 7,t 8]

set_option maxHeartbeats 1600000 in
lemma guardUW (G : ∀ (V : Type) (m : V → V → Prop), Z V m → S (Wn m) → Wn m → S (Wn m) → Prop)
    (d : UW 19 (fun V m h e => G V m h (src e) (e 9) (dst e))) (t : S (Wn m)) :
    Guard m (fun s k => G V m h s k t) := by
  have := h.ne
  obtain ⟨a,ha⟩ := d
  let v := fun i => (t.vec i).val
  refine ⟨fun u k => exEv.choose m (pack u k v) Empty.elim a,?_,?_⟩
  · let f := fun i (e : Fin 10 → V) => pack ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8] (e 9) v i
    refine Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim a)
      ⟨a,fun _ _ _ => Iff.rfl⟩ f ?_
    intro i
    fin_cases i <;> first | exact Tm.v _ | exact Tm.c _
  · intro s k
    refine (ha V m h (pack s.vec k t.vec)).symm.trans ?_
    exact ev_congr m a (funext fun i => by fin_cases i <;> rfl) rfl

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1413-L1426 (via LTS Wiki)
theorem loop {St : List Bool → S (Wn m) → Prop} (D : Defined St) :
    letI := sr h
    ∀ (_ : Rules St) {n r : ℕ} {b : E}, (nd n).1 = .D r → (nd n).2 = b →
    ∀ g Q : S (Wn m) → S (Wn m),
    (∀ s, Sem St b s (.c 1) (g s)) →
    (∀ s : S (Wn m), (g (s.dec r)).get r = pred (s.get r)) →
    (∀ s : S (Wn m), s.get r = 0 → Q s = s) →
    (∀ s : S (Wn m), s.get r ≠ 0 → Q (g (s.dec r)) = Q s) →
    (∀ t, Guard m (fun s k => s.get r = k ∧ Q s = t)) →
    ∀ s, Sem St (.N n) s .n (Q s) := by
  let := sr h
  intro L n r b ha hb g Q hg hr h0 hS dg s p hw hs
  refine stateInd h D p _ (dg (Q s)) (St (ex .n p) (Q s)) ?_ ?_ (s.get r) s ⟨rfl,rfl⟩ hs
  · rintro u ⟨hu,eq⟩ hu'
    rw [← eq,h0 u hu]
    exact car_b1 L ha (L.sem_D0 r u hu) p hw hu'
  · rintro k ih u ⟨hu,eq⟩ hu'
    rw [zs_eq h] at hu
    have hn' : u.get r ≠ 0 := hu.symm ▸ (arW h).ne k
    have a := L.sem_D r u hn' _ (ha ▸ hw.car) (L.St_car hw hu')
    have c := hg _ _ (hb ▸ hw.cdr) a
    apply ih (g (u.dec r)) ⟨by rw [hr,hu,pred_add h],(hS _ hn').trans eq⟩
    simpa [ex,C14External.K230.strip,C14External.K230.incr] using c
end Counter
end

section
-- CounterPair
namespace Counter
open RegArithmetic
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)
theorem pairInj {a b c d : Wn m} (e : zP h a b = zP h c d) : a = c ∧ b = d := by
  let := sr h
  have H := arW h
  have lt (x y u v t : Wn m) (ht : u + v = x+y+t+1) (he : zP h x y = zP h u v) : False := by
    have bad : 2*zP h x y + (2*x + 1 + t*(2*(x+y)+t+3) + 2*v + 1) = 2*zP h x y + 0 := by
      rw [add_zero,show 2*zP h x y + (2*x + 1 + t*(2*(x+y)+t+3) + 2*v + 1) = 2*zP h u v by
        rw [zP_r h,zP_r h,ht]; ring,he]
    exact H.ne _ (H.ca' bad)
  have eq : a+b = c+d := by
    rcases H.tt (a+b) (c+d) with ⟨t,ht⟩ | ⟨t,ht⟩
    · rcases H.cs t with rfl | ⟨u,rfl⟩
      · simpa using ht.symm
      · exact (lt a b c d u (by rw [ht]; ring) e).elim
    · exact (lt c d a b t ht e.symm).elim
  have h2 := congrArg (fun z => 2*z) e
  rw [zP_r h,zP_r h,eq] at h2
  have hb : b = d := H.two (H.ca' h2)
  subst d
  exact ⟨H.ca _ _ _ eq,rfl⟩

noncomputable def unP (x : Wn m) : Wn m × Wn m :=
  ((zP_su h x).choose,(zP_su h x).choose_spec.choose)
lemma pair_unP (x : Wn m) : zP h (unP h x).1 (unP h x).2 = x :=
  (zP_su h x).choose_spec.choose_spec
lemma unP_pair (a b : Wn m) : unP h (zP h a b) = (a,b) := by
  obtain ⟨h1,h2⟩ := pairInj h (pair_unP h (zP h a b))
  exact Prod.ext h1 h2
lemma pair_zero : letI := sr h; zP h 0 0 = 0 := by
  let := sr h
  exact (arW h).p0 (zP_r h)
lemma pair_next (a b : Wn m) : letI := sr h; zP h a (b+1) = zP h (a+1) b + 1 := by
  let := sr h
  apply (arW h).two
  rw [mul_add,zP_r h,zP_r h]; ring
lemma pair_turn (b : Wn m) : letI := sr h; zP h (b+1) 0 = zP h 0 b + 1 := by
  let := sr h
  apply (arW h).two
  rw [mul_add,zP_r h,zP_r h]; ring
end Counter
end

section
-- CounterMoves
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd)
open scoped Classical
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1428-L1518 (via LTS Wiki)
section
variable {N : Type} [CommSemiring N] {St : List Bool → S N → Prop} (L : Rules St)
include L
theorem b1 (m : S N) : Sem St (.N 1) m (.c 2) (m.inc 6) := cdr_c L 1 (n := 1) rfl rfl (L.sem_I 6 _) (L.sem_K 3 _)
theorem b9 (m : S N) : Sem St (.N 9) m (.c 1) (m.inc 6) := cdr_c L 0 (n := 9) rfl rfl (L.sem_I 6 _) (L.sem_K 2 _)
theorem b15 (m : S N) : Sem St (.N 15) m (.c 1) (m.inc 8) := cdr_c L 0 (n := 15) rfl rfl (L.sem_I 8 _) (L.sem_K 2 _)
theorem b18 (m : S N) : Sem St (.N 18) m (.c 1) (m.inc 3) := cdr_c L 0 (n := 18) rfl rfl (L.sem_I 3 _) (L.sem_K 2 _)
theorem b21 (m : S N) : Sem St (.N 21) m (.c 1) (m.inc 4) := cdr_c L 0 (n := 21) rfl rfl (L.sem_I 4 _) (L.sem_K 2 _)
theorem b25 (m : S N) : Sem St (.N 25) m (.c 1) (m.inc 1) := cdr_c L 0 (n := 25) rfl rfl (L.sem_I 1 _) (L.sem_K 2 _)
theorem b34 (m : S N) : Sem St (.N 34) m (.c 1) (m.inc 2) := cdr_c L 0 (n := 34) rfl rfl (L.sem_I 2 _) (L.sem_K 2 _)
theorem b43 (m : S N) : Sem St (.N 43) m (.c 1) (m.inc 5) := cdr_c L 0 (n := 43) rfl rfl (L.sem_I 5 _) (L.sem_K 2 _)
theorem b39 (m : S N) : Sem St (.N 39) m (.c 1) ((m.inc 1).inc 6) := cdr_c L 0 (n := 39) rfl rfl (L.sem_I 1 _) (b1 L _)
theorem b2 (m : S N) : Sem St (.N 2) m (.c 1) ((m.inc 8).inc 6) := cdr_c L 0 (n := 2) rfl rfl (L.sem_I 8 _) (b1 L _)
theorem b27 (m : S N) : Sem St (.N 27) m (.c 1) ((m.inc 7).inc 6) := cdr_c L 0 (n := 27) rfl rfl (L.sem_I 7 _) (b1 L _)
theorem n51 (m : S N) : Sem St (.N 51) m .n ((m.inc 1).inc 1) := cdr_n L (n := 51) rfl rfl (L.sem_I 1 _) (L.sem_I 1 _)
theorem n52 (m : S N) : Sem St (.N 52) m .n ((((m.inc 1).inc 1).inc 1).inc 1) := cdr_n L (n := 52) rfl rfl (n51 L _) (n51 L _)
theorem b53 (m : S N) : Sem St (.N 53) m (.c 1) ((((m.inc 1).inc 1).inc 1).inc 1) := cdr_c L 0 (n := 53) rfl rfl (n52 L _) (L.sem_K 2 _)
end
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)
structure Moves {N : Type} [CommSemiring N] (St : List Bool → S N → Prop) : Prop where
  n3 : ∀ m, Sem St (.N 3) m .n { m with pl := m.pl + m.np, s1 := m.s1 + m.np, np := 0 }
  n10 : ∀ m, Sem St (.N 10) m .n { m with s1 := m.s1 + m.s2, s2 := 0 }
  n16 : ∀ m, Sem St (.N 16) m .n { m with pl := m.pl + m.s2, s2 := 0 }
  n19 : ∀ m, Sem St (.N 19) m .n { m with ac := m.ac + m.s1, s1 := 0 }
  n22 : ∀ m, Sem St (.N 22) m .n { m with p1 := m.p1 + m.s1, s1 := 0 }
  n24 : ∀ m, Sem St (.N 24) m .n { m with s1 := m.s1 + m.tw, tw := 0 }
  n26 : ∀ m, Sem St (.N 26) m .n { m with tw := m.tw + m.ws, ws := 0 }
  n28 : ∀ m, Sem St (.N 28) m .n { m with s2 := m.s2 + m.tw, s1 := m.s1 + m.tw, tw := 0 }
  n29 : ∀ m, Sem St (.N 29) m .n { m with tw := m.tw + m.s1, s1 := 0 }
  n35 : ∀ m, Sem St (.N 35) m .n { m with ws := m.ws + m.s2, s2 := 0 }
  n40 : ∀ m, Sem St (.N 40) m .n { m with tw := m.tw + m.p1, s1 := m.s1 + m.p1, p1 := 0 }
  n42 : ∀ m, Sem St (.N 42) m .n { m with tw := m.tw + m.p2, s1 := m.s1 + m.p2, p2 := 0 }
  n44 : ∀ m, Sem St (.N 44) m .n { m with p2 := m.p2 + m.s1, s1 := 0 }
  n60 : ∀ m, Sem St (.N 60) m .n { m with tw := m.tw + m.ac, s1 := m.s1 + m.ac, ac := 0 }
  n145 : ∀ m, Sem St (.N 145) m .n { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }
  n160 : ∀ m, Sem St (.N 160) m .n { m with p2 := m.p2 + m.p1, p1 := 0 }
  n158 : ∀ m, Sem St (.N 158) m .n { m with tw := 0 }
  n154 : ∀ m, Sem St (.N 154) m .n { m with p2 := 0 }

include D
set_option maxHeartbeats 6000000 in
theorem moves : letI := sr h; ∀ _ : Rules St, Moves St := by
  let := sr h
  intro L
  refine ⟨
    loop h D L (n := 3) (r := 0) rfl rfl (fun m => (m.inc 8).inc 6) (fun m => { m with pl := m.pl + m.np, s1 := m.s1 + m.np, np := 0 }) (b2 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.np = k ∧ { s with pl := zadd h s.pl s.np, s1 := zadd h s.s1 s.np, np := zo h } = t) ?_ t),
    loop h D L (n := 10) (r := 7) rfl rfl (fun m => m.inc 6) (fun m => { m with s1 := m.s1 + m.s2, s2 := 0 }) (b9 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s2 = k ∧ { s with s1 := zadd h s.s1 s.s2, s2 := zo h } = t) ?_ t),
    loop h D L (n := 16) (r := 7) rfl rfl (fun m => m.inc 8) (fun m => { m with pl := m.pl + m.s2, s2 := 0 }) (b15 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s2 = k ∧ { s with pl := zadd h s.pl s.s2, s2 := zo h } = t) ?_ t),
    loop h D L (n := 19) (r := 6) rfl rfl (fun m => m.inc 3) (fun m => { m with ac := m.ac + m.s1, s1 := 0 }) (b18 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s1 = k ∧ { s with ac := zadd h s.ac s.s1, s1 := zo h } = t) ?_ t),
    loop h D L (n := 22) (r := 6) rfl rfl (fun m => m.inc 4) (fun m => { m with p1 := m.p1 + m.s1, s1 := 0 }) (b21 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s1 = k ∧ { s with p1 := zadd h s.p1 s.s1, s1 := zo h } = t) ?_ t),
    loop h D L (n := 24) (r := 1) rfl rfl (fun m => m.inc 6) (fun m => { m with s1 := m.s1 + m.tw, tw := 0 }) (b9 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.tw = k ∧ { s with s1 := zadd h s.s1 s.tw, tw := zo h } = t) ?_ t),
    loop h D L (n := 26) (r := 2) rfl rfl (fun m => m.inc 1) (fun m => { m with tw := m.tw + m.ws, ws := 0 }) (b25 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.ws = k ∧ { s with tw := zadd h s.tw s.ws, ws := zo h } = t) ?_ t),
    loop h D L (n := 28) (r := 1) rfl rfl (fun m => (m.inc 7).inc 6) (fun m => { m with s2 := m.s2 + m.tw, s1 := m.s1 + m.tw, tw := 0 }) (b27 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.tw = k ∧ { s with s2 := zadd h s.s2 s.tw, s1 := zadd h s.s1 s.tw, tw := zo h } = t) ?_ t),
    loop h D L (n := 29) (r := 6) rfl rfl (fun m => m.inc 1) (fun m => { m with tw := m.tw + m.s1, s1 := 0 }) (b25 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s1 = k ∧ { s with tw := zadd h s.tw s.s1, s1 := zo h } = t) ?_ t),
    loop h D L (n := 35) (r := 7) rfl rfl (fun m => m.inc 2) (fun m => { m with ws := m.ws + m.s2, s2 := 0 }) (b34 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s2 = k ∧ { s with ws := zadd h s.ws s.s2, s2 := zo h } = t) ?_ t),
    loop h D L (n := 40) (r := 4) rfl rfl (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.p1, s1 := m.s1 + m.p1, p1 := 0 }) (b39 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.p1 = k ∧ { s with tw := zadd h s.tw s.p1, s1 := zadd h s.s1 s.p1, p1 := zo h } = t) ?_ t),
    loop h D L (n := 42) (r := 5) rfl rfl (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.p2, s1 := m.s1 + m.p2, p2 := 0 }) (b39 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.p2 = k ∧ { s with tw := zadd h s.tw s.p2, s1 := zadd h s.s1 s.p2, p2 := zo h } = t) ?_ t),
    loop h D L (n := 44) (r := 6) rfl rfl (fun m => m.inc 5) (fun m => { m with p2 := m.p2 + m.s1, s1 := 0 }) (b43 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.s1 = k ∧ { s with p2 := zadd h s.p2 s.s1, s1 := zo h } = t) ?_ t),
    loop h D L (n := 60) (r := 3) rfl rfl (fun m => (m.inc 1).inc 6) (fun m => { m with tw := m.tw + m.ac, s1 := m.s1 + m.ac, ac := 0 }) (b39 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.ac = k ∧ { s with tw := zadd h s.tw s.ac, s1 := zadd h s.s1 s.ac, ac := zo h } = t) ?_ t),
    loop h D L (n := 145) (r := 3) rfl rfl (fun m => (m.inc 7).inc 6) (fun m => { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }) (b27 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.ac = k ∧ { s with s2 := zadd h s.s2 s.ac, s1 := zadd h s.s1 s.ac, ac := zo h } = t) ?_ t),
    loop h D L (n := 160) (r := 4) rfl rfl (fun m => m.inc 5) (fun m => { m with p2 := m.p2 + m.p1, p1 := 0 }) (b43 L)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.p1 = k ∧ { s with p2 := zadd h s.p2 s.p1, p1 := zo h } = t) ?_ t),
    loop h D L (n := 158) (r := 1) rfl rfl (fun m => m) (fun m => { m with tw := 0 }) (fun m => L.sem_K 1 m)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.tw = k ∧ { s with tw := zo h } = t) ?_ t),
    loop h D L (n := 154) (r := 5) rfl rfl (fun m => m) (fun m => { m with p2 := 0 }) (fun m => L.sem_K 1 m)
      ?_ ?_ ?_ (fun t => guardUW h (fun V m h s k t => letI := sr h; s.p2 = k ∧ { s with p2 := zo h } = t) ?_ t)⟩
  all_goals
    first
    | intro s; rfl
    | intro s hn; rfl
    | rintro ⟨⟩ hz; simp [S.get] at hz; simp [hz]; done
    | intro s hn
      simp only [S.get] at hn
      have hp := add_pred h _ hn
      simp only [S.inc,S.dec,S.mk.injEq]
      all_goals simp [add_assoc,(add_comm 1 _).trans hp]
    | simp only [src,dst,S.mk.injEq]
      repeat first
        | with_reducible refine UW.and ?_ ?_
        | with_reducible refine UW.eq ?_ ?_
        | with_reducible refine UF.v _
        | with_reducible refine UF.zo
        | with_reducible refine UF.zadd ?_ ?_
set_option maxHeartbeats 1000000 in
theorem n54 : letI := sr h; ∀ (_ : Rules St) (m : S (Wn m)), Sem St (.N 54) m .n { m with tw := m.tw + 4 * m.s2, s2 := 0 } := by
  let := sr h
  intro L m
  exact loop h D L (show (nd 54).1 = _ from rfl) (show (nd 54).2 = _ from rfl) (fun m => (((m.inc 1).inc 1).inc 1).inc 1) (fun m => { m with tw := m.tw + 4 * m.s2, s2 := 0 }) (b53 L)
    (by intro m; rfl) (by rintro ⟨⟩ h; simp [S.get] at h; simp [h])
    (by
      intro s hn; simp only [S.get] at hn; have hp := add_pred h _ hn; simp only [S.inc,S.dec,S.mk.injEq]; simp only [and_true,true_and]
      all_goals calc
        _ = s.tw + 4 * (pred s.s2 + 1) := by ring
        _ = _ := by rw [hp])
    (fun t => by
      have q := (guardUW h (fun V m h s k t => letI := sr h; s.s2 = k ∧ { s with tw := zadd h s.tw (zmul h (zs h (zs h (zs h (zs h (zo h))))) s.s2), s2 := zo h } = t)
      (by
        simp only [src,dst,S.mk.injEq]
        repeat first | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.eq ?_ ?_ | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zs ?_) t)
      rw [n4 h] at q
      exact q) m
end Counter
end

section
-- CounterDecode
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma leftUF {k a} (ha : UF k a) : UF k (fun V m h e => (unP h (a V m h e)).1) := by
  refine (UW.ex (R := fun V m h y e => zP h (e 0) y = a V m h (fun i => e i.succ))
    (UW.eq (UF.zP (UF.v 1) (UF.v 0)) ha.wk.wk)).of ?_
  intro V m h e
  constructor
  · rintro ⟨y,hy⟩
    dsimp only; rw [← hy,unP_pair]
  · intro he
    exact ⟨_,(congrArg (fun z => zP h z (unP h (a V m h (fun i => e i.succ))).2) he).trans (pair_unP h _)⟩
lemma rightUF {k a} (ha : UF k a) : UF k (fun V m h e => (unP h (a V m h e)).2) := by
  refine (UW.ex (R := fun V m h y e => zP h y (e 0) = a V m h (fun i => e i.succ))
    (UW.eq (UF.zP (UF.v 0) (UF.v 1)) ha.wk.wk)).of ?_
  intro V m h e
  constructor
  · rintro ⟨y,hy⟩
    dsimp only; rw [← hy,unP_pair]
  · intro he
    exact ⟨_,(congrArg (zP h (unP h (a V m h (fun i => e i.succ))).1) he).trans (pair_unP h _)⟩

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1570-L1600 (via LTS Wiki)
noncomputable def decode (s : S (Wn m)) (x : Wn m) : S (Wn m) :=
  let u := unP h (zadd h (zP h s.s1 s.s2) x)
  {s with s1 := u.1,s2 := u.2}
variable {St : List Bool → S (Wn m) → Prop} (D : Defined St)
include D
theorem b13 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)), Sem St (.N 13) s (.c 1) (decode h s 1) := by
  let := sr h
  intro L s
  refine cdr_c L 0 (n := 13) rfl rfl (L.sem_I 7 s)
    (cdr_c L 1 (n := 12) rfl rfl ?_ (L.sem_K 3 _))
  rcases s with ⟨a,b,c,d,e,f,x,y,z⟩
  change Sem St (.N 11) _ .n ⟨a,b,c,d,e,f,(unP h (zP h x y + 1)).1,(unP h (zP h x y + 1)).2,z⟩
  rcases (arW h).cs x with rfl | ⟨u,rfl⟩
  · rw [← pair_turn h,unP_pair]
    have a1 := (moves h D L).n10 ((⟨a,b,c,d,e,f,0,y,z⟩ : S (Wn m)).inc 7)
    have a2 := cdr_n L (n := 11) rfl rfl
      (car_b1 L (n := 8) rfl (L.sem_D0 6 ((⟨a,b,c,d,e,f,0,y,z⟩ : S (Wn m)).inc 7) rfl)) a1
    simpa [S.inc] using a2
  · rw [← pair_next h,unP_pair]
    have a1 := car_b1 L (n := 11) rfl (cdr_b L 0 (n := 8) rfl rfl (L.sem_D 6 ((⟨a,b,c,d,e,f,u+1,y,z⟩ : S (Wn m)).inc 7) ((arW h).ne u)) (L.sem_B 1 _))
    simpa [S.dec,S.inc,pred_add h] using a1
set_option maxHeartbeats 1500000 in
theorem n14 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)), Sem St (.N 14) s .n
    {decode h s s.pl with pl := 0} := by
  let := sr h
  intro L s
  refine loop h D L (show (nd 14).1 = _ from rfl) (show (nd 14).2 = _ from rfl)
    (fun u => decode h u 1) (fun u => {decode h u u.pl with pl := 0}) (b13 h D L)
    (fun _ => rfl) ?_ ?_ ?_ s
  · rintro ⟨⟩ hz
    simp only [S.get] at hz
    have hz0 : ∀ x, zadd h x 0 = x := zadd_o h
    simp [decode,hz,hz0,unP_pair]
  · intro u hn
    simp only [S.get] at hn
    have eq : zadd h (zadd h (zP h u.s1 u.s2) 1) (pred u.pl) = zadd h (zP h u.s1 u.s2) u.pl := by
      change zP h u.s1 u.s2 + 1 + pred u.pl = zP h u.s1 u.s2 + u.pl
      rw [add_assoc,add_comm 1,add_pred h _ hn]
    simp only [S.dec,decode,pair_unP,eq]
  · intro t
    exact guardUW h (fun V m h s k t => s.pl = k ∧ {decode h s s.pl with pl := zo h} = t)
      (by
        simp only [src,dst,decode,S.mk.injEq]
        repeat first | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.eq ?_ ?_ | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine leftUF ?_ | with_reducible refine rightUF ?_) t
set_option maxHeartbeats 1500000 in
theorem n49 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)), Sem St (.N 49) s .n
    {decode h s s.ws with ws := 0} := by
  let := sr h
  intro L s
  refine loop h D L (show (nd 49).1 = _ from rfl) (show (nd 49).2 = _ from rfl)
    (fun u => decode h u 1) (fun u => {decode h u u.ws with ws := 0}) (b13 h D L)
    (fun _ => rfl) ?_ ?_ ?_ s
  · rintro ⟨⟩ hz
    simp only [S.get] at hz
    have hz0 : ∀ x, zadd h x 0 = x := zadd_o h
    simp [decode,hz,hz0,unP_pair]
  · intro u hn
    simp only [S.get] at hn
    have eq : zadd h (zadd h (zP h u.s1 u.s2) 1) (pred u.ws) = zadd h (zP h u.s1 u.s2) u.ws := by
      change zP h u.s1 u.s2 + 1 + pred u.ws = zP h u.s1 u.s2 + u.ws
      rw [add_assoc,add_comm 1,add_pred h _ hn]
    simp only [S.dec,decode,pair_unP,eq]
  · intro t
    exact guardUW h (fun V m h s k t => s.ws = k ∧ {decode h s s.ws with ws := zo h} = t)
      (by
        simp only [src,dst,decode,S.mk.injEq]
        repeat first | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.eq ?_ ?_ | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine leftUF ?_ | with_reducible refine rightUF ?_) t
end Counter
end

section
-- CounterEncode
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1601-L1632 (via LTS Wiki)
theorem cycle {N : Type} [CommSemiring N] {T : List Bool → S N → Prop} (L : Rules T)
    {n a b s u v} (ha : (nd n).1 = a) (hb : (nd n).2 = b)
    (h1 : Sem T a s .n u) (h2 : Sem T b u (.c 1) v) {p} (hw : W p (.N n)) (hs : T p s) : T p v := by
  have e := h2 _ (hb ▸ hw.cdr) (h1 _ (ha ▸ hw.car) (L.St_car hw hs))
  simpa [ex,strip,incr] using e
include D
set_option maxHeartbeats 1200000 in
theorem n33 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)),
    Sem St (.N 33) s .n {s with tw := 0,s1 := 0,s2 := s.s2 + zP h s.s1 s.tw} := by
  let := sr h
  intro L s p hw hs
  let Q := fun u : S (Wn m) => {u with tw := 0,s1 := 0,s2 := u.s2 + zP h u.s1 u.tw}
  have dg : Guard m (fun u k => u.s1 + u.tw = k ∧ Q u = Q s) :=
    guardUW h (fun V m h u k t => zadd h u.s1 u.tw = k ∧
      {u with tw := zo h,s1 := zo h,s2 := zadd h u.s2 (zP h u.s1 u.tw)} = t)
      (by simp only [src,dst,S.mk.injEq]; repeat first | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.eq ?_ ?_ | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zs ?_ | with_reducible refine UW.iff ?_ ?_) (Q s)
  refine stateInd h D p _ dg (St (ex .n p) (Q s)) ?_ ?_ _ s ⟨rfl,rfl⟩ hs
  · rintro ⟨a,b,c,d,e,f,x,y,z⟩ ⟨hz,he⟩ hu
    obtain ⟨rfl,rfl⟩ := (arW h).az (a := x) (b := b) hz
    rw [← he]
    have h3 := (moves h D L).n28 ⟨a,0,c,d,e,f,0,y,z⟩
    simp only [add_zero] at h3
    have h4 := cdr_n L (n := 33) rfl rfl h3
      (car_b1 L (n := 32) rfl (L.sem_D0 6 _ rfl))
    simpa [Q,pair_zero h] using h4 p hw hu
  · rintro k ih ⟨a,b,c,d,e,f,x,y,z⟩ ⟨hk,he⟩ hu
    change x+b = zs h k at hk
    rw [zs_eq h] at hk
    have h3 := (moves h D L).n28 ⟨a,b,c,d,e,f,x,y,z⟩
    simp only [hk] at h3
    have h4 : Sem St (.N 32) ⟨a,0,c,d,e,f,k+1,y+b,z⟩ (.c 1) ⟨a,k,c,d,e,f,0,y+b+1,z⟩ := by
      refine cdr_c L 0 (n := 32) rfl rfl (L.sem_D 6 _ ((arW h).ne k)) ?_
      refine cdr_c L 1 (n := 31) rfl rfl
        (cdr_n L (n := 30) rfl rfl (L.sem_I 7 _) ?_) (L.sem_K 3 _)
      show Sem St (.N 29) _ .n _
      simpa [S.dec,S.inc,pred_add h] using (moves h D L).n29 (((⟨a,0,c,d,e,f,k+1,y+b,z⟩ : S (Wn m)).dec 6).inc 7)
    refine ih _ ⟨zero_add k,?_⟩ (cycle L (n := 33) rfl rfl h3 h4 hw hu)
    have eq : y+b+1+zP h 0 k = y+zP h x b := by
      apply (arW h).two
      rw [mul_add,mul_add 2 y,zP_r h,zP_r h,hk]; ring
    rw [← he]
    simp only [Q,eq]
end Counter
end

section
-- CounterEq
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1633-L1674 (via LTS Wiki)
include D
set_option maxHeartbeats 1500000 in
theorem n153 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)) p, W p (.N 153) → St p s →
    ∃ r, (r = 0 ↔ s.s1 = s.p2) ∧ St (incr p) {s with s1 := 0,p2 := r} := by
  let := sr h
  intro L s p hw hs
  let Q := fun u : S (Wn m) => {u with s1 := (0 : Wn m),p2 := 0}
  have dg : Guard m (fun u k => u.s1 = k ∧ Q u = Q s ∧ (u.s1 = u.p2 ↔ s.s1 = s.p2)) :=
    guardUW h (fun V m h u k t => u.s1 = k ∧
      {u with s1 := zo h,p2 := zo h} = {t with s1 := zo h,p2 := zo h} ∧ (u.s1 = u.p2 ↔ t.s1 = t.p2))
      (by simp only [src,dst,S.mk.injEq,true_and]; repeat first | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.eq ?_ ?_ | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zs ?_ | with_reducible refine UW.iff ?_ ?_) s
  refine stateInd h D p _ dg (∃ r, (r = 0 ↔ s.s1 = s.p2) ∧ St (incr p) {s with s1 := 0,p2 := r}) ?_ ?_ _ s ⟨rfl,rfl,Iff.rfl⟩ hs
  · rintro u ⟨hz,eq,iff⟩ hu
    change u.s1 = 0 at hz
    refine ⟨u.p2,by rw [← iff,hz,eq_comm],?_⟩
    have e := car_b1 L (n := 153) rfl (L.sem_D0 6 u hz) p hw hu
    change St (incr p) {Q s with p2 := u.p2}
    rw [← eq]
    have eq0 : {Q u with p2 := u.p2} = u := by cases u; simp_all only [Q,S.mk.injEq,eq_self,true_and]
    rw [eq0]; exact e
  · rintro k ih ⟨a,b,c,d,e,f,x,y,z⟩ ⟨hk,eq,iff⟩ hu
    change x = zs h k at hk
    rw [zs_eq h] at hk
    subst x
    rcases (arW h).cs f with rfl | ⟨j,rfl⟩
    · have a1 := L.sem_D 6 ⟨a,b,c,d,e,0,k+1,y,z⟩ ((arW h).ne k)
      simp only [S.dec,pred_add h] at a1
      have a2 : Sem St (.N 152) ⟨a,b,c,d,e,0,k,y,z⟩ .n ⟨a,b,c,d,e,k+1,0,y,z⟩ := by
        refine cdr_n L (n := 152) rfl rfl
          (car_b1 L (n := 150) rfl (L.sem_D0 5 _ rfl)) ?_
        refine cdr_n L (n := 151) rfl rfl ((moves h D L).n44 _) ?_
        show Sem St (.I 5) _ .n _
        simpa [S.inc] using L.sem_I 5 ⟨a,b,c,d,e,0+k,0,y,z⟩
      refine ⟨k+1,iff,?_⟩
      change St (incr p) {Q s with p2 := k+1}
      rw [← eq]
      exact cdr_n L (n := 153) rfl rfl a1 a2 p hw hu
    · have a1 := L.sem_D 6 ⟨a,b,c,d,e,j+1,k+1,y,z⟩ ((arW h).ne k)
      simp only [S.dec,pred_add h] at a1
      have a2 := car_c L 0 (n := 152) rfl (cdr_c L 0 (n := 150) rfl rfl (L.sem_D 5 ⟨a,b,c,d,e,j+1,k,y,z⟩ ((arW h).ne j)) (L.sem_K 2 _))
      simp only [S.dec,pred_add h] at a2
      have eq' : k = j ↔ k+1 = j+1 := ⟨fun e => by rw [e],(arW h).ca _ _ _⟩
      exact ih ⟨a,b,c,d,e,j,k,y,z⟩ ⟨rfl,eq,eq'.trans iff⟩ (cycle L (n := 153) rfl rfl a1 a2 hw hu)

theorem eq157 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)), s.s1 = s.p2 →
    Sem St (.N 157) s .n {s with s1 := 0,p2 := 0} := by
  let := sr h
  intro L s he p hw hs
  obtain ⟨r,hr,hp⟩ := n153 h D L s _ hw.car (L.St_car hw hs)
  rw [hr.mpr he] at hp
  exact L.St_zero (car_b1 L (n := 156) rfl (L.sem_D0 5 _ rfl) _ hw.cdr hp)

theorem ne157 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)), s.s1 ≠ s.p2 →
    Sem St (.N 157) s (.b 1) {s with s1 := 0,p2 := 0} := by
  let := sr h
  intro L s he p hw hs
  obtain ⟨r,hr,hp⟩ := n153 h D L s _ hw.car (L.St_car hw hs)
  have t := cdr_b L 0 (n := 156) rfl rfl
    (L.sem_D 5 {s with s1 := 0,p2 := r} (mt hr.mp he))
    (cdr_b L 0 (n := 155) rfl rfl ((moves h D L).n154 _) (L.sem_B 1 _))
  simpa [ex,strip,incr,S.dec] using t _ hw.cdr hp
end Counter
end

section
-- CounterChain
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd)
open scoped Classical
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L1676-L1997 (via LTS Wiki)
section
variable {N : Type} [CommSemiring N]
def Cl (St : List Bool → S N → Prop) (e : E) (f : S N → S N) : Prop := ∀ m, m.s1 = 0 → m.s2 = 0 →
  Sem St e m .n (f m) ∧ (f m).s1 = 0 ∧ (f m).s2 = 0
def Cs (St : List Bool → S N → Prop) (e : E) (f : S N → S N) : Prop := ∀ m, m.s1 = 0 → m.s2 = 0 → Sem St e m .n (f m)

variable {St : List Bool → S N → Prop} (L : Rules St)
include L
theorem Cl.seq (n : ℕ) {a b f g} (h : Cl St a f) (k : Cl St b g) (ha : (nd n).1 = a) (hb : (nd n).2 = b) :
    Cl St (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  ⟨cdr_n L ha hb (h m h1 h2).1 (k _ (h m h1 h2).2.1 (h m h1 h2).2.2).1,
    (k _ (h m h1 h2).2.1 (h m h1 h2).2.2).2⟩
theorem Cl.tail (n : ℕ) {a b f g} (h : Cl St a f) (k : Cs St b g) (ha : (nd n).1 = a) (hb : (nd n).2 = b) :
    Cs St (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  cdr_n L ha hb (h m h1 h2).1 (k _ (h m h1 h2).2.1 (h m h1 h2).2.2)

theorem Cs.last {a b f} {g : S N → S N} (n : ℕ) (h : Cs St a f) (k : ∀ m, Sem St b m .n (g m))
    (ha : (nd n).1 = a) (hb : (nd n).2 = b) :
    Cs St (.N n) (fun m => g (f m)) := fun m h1 h2 =>
  cdr_n L ha hb (h m h1 h2) (k _)
end
variable {V : Type} {rel : V → V → Prop} (h : Z V rel) {St : List Bool → S (Wn rel) → Prop} (D : Defined St)
include D
noncomputable def fI (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := m.tw + 1 }
noncomputable def f51 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := m.tw + 2 }
noncomputable def f38 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with ws := zP h m.tw m.ws, tw := 0 }
noncomputable def f41 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := m.tw + m.p1 }
noncomputable def f45 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := m.tw + m.p2 }
noncomputable def f61 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := m.tw + m.ac }
noncomputable def f56 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := 4 * zP h (unP h m.ws).1 m.tw, ws := (unP h m.ws).2 }
noncomputable def f20 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with ac := m.ac + (unP h m.pl).1, pl := (unP h m.pl).2 }
noncomputable def f23 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with p1 := m.p1 + (unP h m.pl).1, pl := (unP h m.pl).2 }
noncomputable def f59 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with p2 := m.p2 + (unP h m.pl).1, pl := (unP h m.pl).2 }
noncomputable def f64 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := m.tw + (unP h m.pl).1, pl := (unP h m.pl).2 }
noncomputable def f173 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with p2 := m.p2 + (unP h m.ws).1, ws := (unP h m.ws).2 }
omit D in
theorem cI : letI := sr h; ∀ (_ : Rules St), Cl St (.I 1) (fI h) := by
  let := sr h
  intro L
  exact fun m h1 h2 => ⟨L.sem_I 1 m, h1, h2⟩
omit D in
theorem c51 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 51) (f51 h) := by
  let := sr h
  intro L
  exact fun m h1 h2 => ⟨by simpa [f51,S.inc,add_assoc,one_add_one_eq_two] using n51 L m, h1, h2⟩
theorem c38 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 38) (f38 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 38) rfl rfl (((moves h D L).n24) _) (cdr_n L (n := 37) rfl rfl (((moves h D L).n26) _) (cdr_n L (n := 36) rfl rfl ((n33 h D L) _) (((moves h D L).n35) _)))
    (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f38] using this
theorem c41 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 41) (f41 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 41) rfl rfl (((moves h D L).n40) _) (((moves h D L).n22) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f41] using this
theorem c45 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 45) (f45 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 45) rfl rfl (((moves h D L).n42) _) (((moves h D L).n44) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f45] using this
theorem c61 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 61) (f61 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 61) rfl rfl (((moves h D L).n60) _) (((moves h D L).n19) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f61] using this
theorem n50 : letI := sr h; ∀ (_ : Rules St) (m : S (Wn rel)) (_ : m.s1 = 0) (_ : m.s2 = 0), Sem St (.N 50) m .n { m with s1 := (unP h m.ws).1, ws := (unP h m.ws).2 } := by
  let := sr h
  intro L m h1 h2
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h1 h2; subst h1; subst h2
  have := cdr_n L (n := 50) rfl rfl ((n49 h D L) _) (((moves h D L).n35) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  have p0 : zP h 0 0 = 0 := pair_zero h
  have z0 : ∀ x, zadd h 0 x = x := zo_add h
  simpa [decode,p0,z0] using this
theorem n17 : letI := sr h; ∀ (_ : Rules St) (m : S (Wn rel)) (_ : m.s1 = 0) (_ : m.s2 = 0), Sem St (.N 17) m .n { m with s1 := (unP h m.pl).1, pl := (unP h m.pl).2 } := by
  let := sr h
  intro L m h1 h2
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only at h1 h2; subst h1; subst h2
  have := cdr_n L (n := 17) rfl rfl ((n14 h D L) _) (((moves h D L).n16) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  have p0 : zP h 0 0 = 0 := pair_zero h
  have z0 : ∀ x, zadd h 0 x = x := zo_add h
  simpa [decode,p0,z0] using this
theorem c56 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 56) (f56 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 56) rfl rfl ((n50 h D L) _ rfl rfl) (cdr_n L (n := 55) rfl rfl ((n33 h D L) _) ((n54 h D L) _))
    (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f56] using this
theorem c20 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 20) (f20 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 20) rfl rfl ((n17 h D L) _ rfl rfl) (((moves h D L).n19) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f20] using this
theorem c23 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 23) (f23 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 23) rfl rfl ((n17 h D L) _ rfl rfl) (((moves h D L).n22) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f23] using this
theorem c59 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 59) (f59 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 59) rfl rfl ((n17 h D L) _ rfl rfl) (((moves h D L).n44) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f59] using this
theorem c64 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 64) (f64 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 64) rfl rfl ((n17 h D L) _ rfl rfl) (((moves h D L).n29) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f64] using this
theorem c173 : letI := sr h; ∀ (_ : Rules St), Cl St (.N 173) (f173 h) := by
  let := sr h
  intro L
  rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ h1 h2
  simp only at h1 h2; subst h1; subst h2
  refine ⟨?_, rfl, rfl⟩
  have := cdr_n L (n := 173) rfl rfl ((n50 h D L) _ rfl rfl) (((moves h D L).n44) _) (m := ⟨a0, a1, a2, a3, a4, a5, 0, 0, a8⟩)
  simpa [f173] using this
noncomputable def f145 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with s2 := m.s2 + m.ac, s1 := m.s1 + m.ac, ac := 0 }
theorem t145 : letI := sr h; ∀ (_ : Rules St), Cs St (.N 145) (f145 h) := by
  let := sr h
  intro L
  exact fun m _ _ => ((moves h D L).n145) m
noncomputable def f163 (m : S (Wn rel)) : S (Wn rel) := letI := sr h; { m with tw := if m.s1 = m.p2 ∨ m.s2 = m.p1 then 0 else m.tw, s1 := 0, s2 := 0, p1 := 0, p2 := 0 }
theorem n159 : letI := sr h; ∀ (_ : Rules St) (m : S (Wn rel)), Sem St (.N 159) m .n
    { m with tw := if m.s1 = m.p2 then 0 else m.tw, s1 := 0, p2 := 0 } := by
  let := sr h
  intro L m
  by_cases he : m.s1 = m.p2
  · rw [if_pos he]; exact cdr_n L (n := 159) rfl rfl ((eq157 h D L) m he) (((moves h D L).n158) _)
  · rw [if_neg he]; exact car_b1 L (n := 159) rfl ((ne157 h D L) m he)
theorem n163 : letI := sr h; ∀ (_ : Rules St) (m : S (Wn rel)), Sem St (.N 163) m .n ((f163 h) m) := by
  let := sr h
  intro L m
  have := cdr_n L (n := 163) rfl rfl (cdr_n L (n := 162) rfl rfl ((n159 h D L) m) (cdr_n L (n := 161) rfl rfl (((moves h D L).n10) _) (((moves h D L).n160) _))) ((n159 h D L) _)
  refine cast ?_ this
  congr 1
  rcases m with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only [f163, S.mk.injEq, zero_add]
  by_cases h1 : a6 = a5 <;> by_cases h2 : a7 = a4 <;> simp [h1, h2]
noncomputable def f46 (m : S (Wn rel)) := f45 h (f38 h m)
theorem c46 : letI := sr h; ∀ _ : Rules St, Cl St (.N 46) (f46 h) := by
  let := sr h
  exact fun L => Cl.seq (f := f38 h) (g := f45 h) L 46 (c38 h D L) (c45 h D L) rfl rfl
noncomputable def f67 (m : S (Wn rel)) := f41 h (f38 h m)
theorem c67 : letI := sr h; ∀ _ : Rules St, Cl St (.N 67) (f67 h) := by
  let := sr h
  exact fun L => Cl.seq (f := f38 h) (g := f41 h) L 67 (c38 h D L) (c41 h D L) rfl rfl
noncomputable def f68 (m : S (Wn rel)) := f56 h (f67 h m)
theorem c68 : letI := sr h; ∀ _ : Rules St, Cl St (.N 68) (f68 h) := by
  let := sr h
  exact fun L => Cl.seq (f := f67 h) (g := f56 h) L 68 (c67 h D L) (c56 h D L) rfl rfl

-- The axiom branch, in execution order.
set_option maxRecDepth 10000 in
noncomputable def f169 (m : S (Wn rel)) :=
  m
    |> f38 h |> f41 h |> f46 h |> f56 h |> f51 h |> f59 h |> f38 h
    |> f61 h |> f38 h |> f64 h |> f56 h |> f68 h |> f67 h |> f38 h
    |> f61 h |> f56 h |> f46 h |> f38 h |> f61 h |> f56 h |> f56 h
    |> f56 h |> f38 h |> f61 h |> f67 h |> f56 h |> fI h |> f51 h
    |> f38 h |> f61 h |> f38 h |> f45 h |> f56 h |> fI h |> f51 h
    |> f38 h |> f41 h |> f46 h |> f56 h |> f51 h |> fI h |> f56 h
    |> f56 h |> f67 h |> f67 h |> f38 h |> f61 h |> f56 h |> f51 h
    |> f38 h |> fI h |> f56 h |> f56 h |> f51 h |> f38 h |> fI h
    |> f56 h |> f38 h |> f61 h |> f56 h |> f38 h |> f61 h |> f67 h
    |> f56 h |> fI h |> f51 h |> f38 h |> f61 h |> f38 h |> f45 h
    |> f56 h |> fI h |> f38 h |> f41 h |> f46 h |> f56 h |> fI h
    |> f56 h |> f56 h |> f67 h |> f46 h |> f38 h |> f61 h |> f56 h
    |> f51 h |> f56 h |> f51 h |> f46 h |> f67 h |> f38 h |> f61 h
    |> f56 h |> f51 h |> f56 h |> f51 h |> f56 h |> f38 h |> f41 h
    |> f46 h |> f56 h |> f51 h |> fI h |> f38 h |> f61 h |> f67 h
    |> f56 h |> fI h |> f38 h |> f61 h |> f38 h |> f45 h |> f56 h
    |> fI h |> f56 h |> f56 h |> f67 h |> f46 h |> f38 h |> f61 h
    |> f56 h |> f56 h |> f51 h |> f38 h |> f41 h |> f46 h |> f56 h
    |> f51 h |> f67 h |> f38 h |> f61 h |> f56 h |> f51 h |> f56 h
    |> f56 h |> f67 h |> f38 h |> f41 h |> f46 h |> f56 h |> f51 h
    |> fI h |> f38 h |> fI h |> f56 h |> f56 h |> f51 h |> f38 h
    |> fI h |> f56 h |> f38 h |> f61 h |> f38 h |> f61 h |> f46 h
    |> f38 h |> f61 h |> f56 h |> fI h |> f56 h |> f46 h |> f46 h
    |> f38 h |> f61 h |> f56 h |> fI h |> f67 h |> f38 h |> f61 h
    |> f67 h |> f38 h |> f61 h |> f38 h |> f61 h |> f67 h |> f56 h
    |> fI h |> f38 h |> f61 h |> f38 h |> f45 h |> f56 h |> fI h
    |> f56 h |> f56 h |> f51 h |> f46 h |> f38 h |> f61 h |> f46 h
    |> f38 h |> f61 h |> f46 h |> f38 h |> f61 h |> f56 h |> fI h
    |> f38 h |> fI h |> f56 h |> f56 h |> f38 h |> fI h |> f56 h
    |> f38 h |> fI h |> f56 h |> f56 h |> f51 h |> f38 h |> fI h
    |> f56 h |> f56 h |> f56 h |> f51 h |> f56 h |> f56 h |> f51 h
    |> f38 h |> fI h |> f56 h |> f56 h |> f38 h |> fI h |> f56 h
    |> f38 h |> fI h |> f56 h |> f56 h |> f51 h |> f38 h |> fI h
    |> f56 h |> f56 h |> f56 h |> f51 h |> f38 h |> fI h |> f56 h
    |> f56 h |> f38 h |> fI h |> f56 h |> f38 h |> fI h |> f56 h
    |> f56 h |> f51 h |> f38 h |> fI h |> f56 h |> f38 h |> f41 h
    |> f46 h |> f56 h |> fI h |> f38 h |> f61 h |> f38 h |> f41 h
    |> f46 h |> f56 h |> fI h |> f56 h |> f51 h |> f56 h |> f38 h
    |> f41 h |> f46 h |> f56 h |> f51 h |> fI h |> f38 h |> f61 h
    |> f38 h |> f41 h |> f46 h |> f56 h |> f51 h |> fI h |> f56 h
    |> f51 h |> f56 h |> f38 h |> fI h |> f56 h |> f56 h |> f38 h
    |> fI h |> f56 h |> f38 h |> fI h |> f56 h |> f56 h |> f38 h
    |> fI h |> f56 h |> f145 h |> f163 h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem t169 : letI := sr h; ∀ _ : Rules St, Cs St (.N 169) (f169 h) := by
  let := sr h
  intro L
  have p145 := t145 h D L
  have p38 := c38 h D L
  have p41 := c41 h D L
  have p45 := c45 h D L
  have p46 := c46 h D L
  have p51 := c51 h L
  have p56 := c56 h D L
  have p59 := c59 h D L
  have p61 := c61 h D L
  have p64 := c64 h D L
  have p67 := c67 h D L
  have p68 := c68 h D L
  have pI := cI h L
  have p47 := Cl.seq L 47 p41 p46 rfl rfl
  have p48 := Cl.seq L 48 p38 p47 rfl rfl
  have p57 := Cl.seq L 57 p56 p51 rfl rfl
  have p58 := Cl.seq L 58 p48 p57 rfl rfl
  have p62 := Cl.seq L 62 p38 p61 rfl rfl
  have p63 := Cl.seq L 63 p62 p38 rfl rfl
  have p65 := Cl.seq L 65 p64 p56 rfl rfl
  have p66 := Cl.seq L 66 p63 p65 rfl rfl
  have p69 := Cl.seq L 69 p66 p68 rfl rfl
  have p70 := Cl.seq L 70 p59 p69 rfl rfl
  have p71 := Cl.seq L 71 p67 p62 rfl rfl
  have p72 := Cl.seq L 72 p71 p56 rfl rfl
  have p73 := Cl.seq L 73 p46 p62 rfl rfl
  have p74 := Cl.seq L 74 p56 p56 rfl rfl
  have p75 := Cl.seq L 75 p73 p74 rfl rfl
  have p76 := Cl.seq L 76 p56 pI rfl rfl
  have p77 := Cl.seq L 77 p67 p76 rfl rfl
  have p78 := Cl.seq L 78 p62 p77 rfl rfl
  have p79 := Cl.seq L 79 p63 p45 rfl rfl
  have p80 := Cl.seq L 80 p79 p76 rfl rfl
  have p81 := Cl.seq L 81 p51 p80 rfl rfl
  have p82 := Cl.seq L 82 p78 p81 rfl rfl
  have p83 := Cl.seq L 83 p56 p82 rfl rfl
  have p84 := Cl.seq L 84 p75 p83 rfl rfl
  have p85 := Cl.seq L 85 p72 p84 rfl rfl
  have p86 := Cl.seq L 86 p70 p85 rfl rfl
  have p87 := Cl.seq L 87 p58 pI rfl rfl
  have p88 := Cl.seq L 88 p74 p67 rfl rfl
  have p89 := Cl.seq L 89 p87 p88 rfl rfl
  have p90 := Cl.seq L 90 p51 p89 rfl rfl
  have p91 := Cl.seq L 91 p71 p57 rfl rfl
  have p92 := Cl.seq L 92 p38 pI rfl rfl
  have p93 := Cl.seq L 93 p92 p56 rfl rfl
  have p94 := Cl.seq L 94 p57 p93 rfl rfl
  have p95 := Cl.seq L 95 p93 p94 rfl rfl
  have p96 := Cl.seq L 96 p95 p62 rfl rfl
  have p97 := Cl.seq L 97 p91 p96 rfl rfl
  have p98 := Cl.seq L 98 p90 p97 rfl rfl
  have p99 := Cl.seq L 99 p48 p76 rfl rfl
  have p100 := Cl.seq L 100 p88 p73 rfl rfl
  have p101 := Cl.seq L 101 p99 p100 rfl rfl
  have p102 := Cl.seq L 102 p57 p56 rfl rfl
  have p103 := Cl.seq L 103 p102 p87 rfl rfl
  have p104 := Cl.seq L 104 p91 p103 rfl rfl
  have p105 := Cl.seq L 105 p46 p104 rfl rfl
  have p106 := Cl.seq L 106 p78 p80 rfl rfl
  have p107 := Cl.seq L 107 p106 p100 rfl rfl
  have p108 := Cl.seq L 108 p105 p107 rfl rfl
  have p109 := Cl.seq L 109 p51 p108 rfl rfl
  have p110 := Cl.seq L 110 p56 p57 rfl rfl
  have p111 := Cl.seq L 111 p109 p110 rfl rfl
  have p112 := Cl.seq L 112 p102 p111 rfl rfl
  have p113 := Cl.seq L 113 p101 p112 rfl rfl
  have p114 := Cl.seq L 114 p83 p113 rfl rfl
  have p115 := Cl.seq L 115 p91 p88 rfl rfl
  have p116 := Cl.seq L 116 p58 p115 rfl rfl
  have p117 := Cl.seq L 117 p87 p96 rfl rfl
  have p118 := Cl.seq L 118 p116 p117 rfl rfl
  have p119 := Cl.seq L 119 p114 p118 rfl rfl
  have p120 := Cl.seq L 120 p98 p119 rfl rfl
  have p121 := Cl.seq L 121 p73 p76 rfl rfl
  have p122 := Cl.seq L 122 p62 p121 rfl rfl
  have p123 := Cl.seq L 123 p46 p121 rfl rfl
  have p124 := Cl.seq L 124 p123 p71 rfl rfl
  have p125 := Cl.seq L 125 p56 p124 rfl rfl
  have p126 := Cl.seq L 126 p71 p106 rfl rfl
  have p127 := Cl.seq L 127 p73 p73 rfl rfl
  have p128 := Cl.seq L 128 p127 p121 rfl rfl
  have p129 := Cl.seq L 129 p110 p128 rfl rfl
  have p130 := Cl.seq L 130 p56 p93 rfl rfl
  have p131 := Cl.seq L 131 p93 p130 rfl rfl
  have p132 := Cl.seq L 132 p131 p95 rfl rfl
  have p133 := Cl.seq L 133 p129 p132 rfl rfl
  have p134 := Cl.seq L 134 p126 p133 rfl rfl
  have p135 := Cl.seq L 135 p125 p134 rfl rfl
  have p136 := Cl.seq L 136 p110 p132 rfl rfl
  have p137 := Cl.seq L 137 p136 p136 rfl rfl
  have p138 := Cl.seq L 138 p110 p137 rfl rfl
  have p139 := Cl.seq L 139 p135 p138 rfl rfl
  have p140 := Cl.seq L 140 p122 p139 rfl rfl
  have p141 := Cl.seq L 141 p99 p103 rfl rfl
  have p142 := Cl.seq L 142 p62 p141 rfl rfl
  have p143 := Cl.seq L 143 p99 p142 rfl rfl
  have p144 := Cl.seq L 144 p62 p87 rfl rfl
  have p146 := Cl.tail L 146 p131 p145 rfl rfl
  have p147 := Cl.tail L 147 p131 p146 rfl rfl
  have p148 := Cl.tail L 148 p102 p147 rfl rfl
  have p149 := Cl.tail L 149 p144 p148 rfl rfl
  have p164 := Cs.last (g := f163 h) L 164 p149 (n163 h D L) rfl rfl
  have p165 := Cl.tail L 165 p143 p164 rfl rfl
  have p166 := Cl.tail L 166 p140 p165 rfl rfl
  have p167 := Cl.tail L 167 p120 p166 rfl rfl
  have p168 := Cl.tail L 168 p86 p167 rfl rfl
  have p169 := Cl.tail L 169 p58 p168 rfl rfl
  exact p169
end Counter
end

section
-- CounterFetch
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L2748-L2775 (via LTS Wiki)
include D
set_option maxHeartbeats 1000000 in
theorem n5 : letI := sr h; ∀ (_ : Rules St) (s : S (Wn m)), Sem St (.N 5) s .n
    {s with np := s.np+s.s1+1,s1 := 0} := by
  let := sr h
  intro L s p hw hs
  let Q := fun u : S (Wn m) => {u with np := u.np+u.s1+1,s1 := 0}
  have dg : Guard m (fun u k => u.s1 = k ∧ Q u = Q s) :=
    guardUW h (fun V m h u k t => u.s1 = k ∧
      {u with np := zadd h (zadd h u.np u.s1) (zs h (zo h)),s1 := zo h} = t)
      (by simp only [src,dst,S.mk.injEq]; repeat first | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.eq ?_ ?_ | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zs ?_ | with_reducible refine UW.iff ?_ ?_) (Q s)
  refine stateInd h D p _ dg (St (ex .n p) (Q s)) ?_ ?_ _ s ⟨rfl,rfl⟩ hs
  · rintro ⟨a,b,c,d,e,f,x,y,z⟩ ⟨hx,he⟩ hu
    change x = 0 at hx
    subst x
    rw [← he]
    have t := cdr_n L (n := 5) rfl rfl
      (L.sem_I 0 ⟨a,b,c,d,e,f,0,y,z⟩) (car_b1 L (n := 4) rfl (L.sem_D0 6 _ rfl))
    simpa [S.inc,Q] using t p hw hu
  · rintro k ih ⟨a,b,c,d,e,f,x,y,z⟩ ⟨hx,he⟩ hu
    change x = zs h k at hx
    rw [zs_eq h] at hx
    subst x
    have tr := cycle L (n := 5) rfl rfl
      (L.sem_I 0 ⟨a,b,c,d,e,f,k+1,y,z⟩) (cdr_c L 0 (n := 4) rfl rfl (L.sem_D 6 _ ((arW h).ne k)) (L.sem_K 2 _)) hw hu
    simp only [S.dec,S.inc,pred_add h] at tr
    refine ih ⟨a+1,b,c,d,e,f,k,y,z⟩ ⟨rfl,?_⟩ tr
    rw [← he]
    simp only [Q,show a+1+k+1 = a+(k+1)+1 by ring]

theorem fetch : letI := sr h; ∀ (_ : Rules St) (n t w a b l k q : Wn m),
    (l = 0 ∧ k = n+1 ∧ n = q) ∨ (l = q+1 ∧ k = n) →
    Sem St (.N 7) ⟨n,t,w,0,a,b,0,0,l⟩ .n ⟨k,t,w,0,a,b,0,0,q⟩ := by
  let := sr h
  intro L n t w a b l k q hf
  rcases hf with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have tr := cdr_n L (n := 7) rfl rfl
      (car_b1 L (n := 0) rfl (L.sem_D0 8 ⟨n,t,w,0,a,b,0,0,0⟩ rfl))
      (cdr_n L (n := 6) rfl rfl ((moves h D L).n3 _) (n5 h D L _))
    simpa using tr
  · have tr := car_b1 L (n := 7) rfl (cdr_b L 0 (n := 0) rfl rfl (L.sem_D 8 ⟨k,t,w,0,a,b,0,0,q+1⟩ ((arW h).ne q)) (L.sem_B 1 _))
    simpa [S.dec,pred_add h] using tr
end Counter
end

section
-- CounterAx
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L2789-L2794 (via LTS Wiki)
lemma g0 : letI := sr h; ∀ a b, zg h 0 a b = 4 * zP h a b := by
  let := sr h
  intro a b
  unfold zg
  rw [n4 h]
  exact zadd_o h _
lemma g1 : letI := sr h; ∀ a b, zg h 1 a b = 4 * zP h a b + 1 := by
  let := sr h
  intro a b
  unfold zg
  rw [n4 h]
  rfl
lemma g2 : letI := sr h; ∀ a b, zg h 2 a b = 4 * zP h a b + 2 := by
  let := sr h
  intro a b
  unfold zg
  rw [n4 h]
  exact congrArg (zadd h _) (n2 h)
lemma g3 : letI := sr h; ∀ a b, zg h 3 a b = 4 * zP h a b + 2 + 1 := by
  let := sr h
  intro a b
  unfold zg
  rw [n4 h,add_assoc]
  exact congrArg (zadd h _) ((zs_eq h _).trans (congrArg (· + 1) (n2 h)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ax : letI := sr h; ∀ k t w c a b e j r : Wn m,
    f169 h ⟨k,t,w,c,a,b,0,0,zP h e (zP h j r)⟩ =
      let out := RegMachine.exAx.choose 0 (zP h) (zg h) a b (b+e) c j t w
      ⟨k,out.1,out.2,0,0,0,0,0,r⟩ := by
  let := sr h
  intro k t w c a b e j r
  rw [RegMachine.exAx.choose_spec]
  simp only [f169, f68, f67, f46, fI, f51, f38, f41, f45, f61, f56, f59, f64, f145, f163, unP_pair,zero_add,g0 h,g1 h,g2 h,g3 h,pair_zero h,mul_zero]
  have swap (x : Wn m) : x + 1 + 2 = x + 2 + 1 := by ring
  simp only [swap,@or_comm (c = b+e) (c = a)]
end Counter
end

section
-- CounterPath
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

def Here {N : Type} (St : List Bool → S N → Prop) (n : ℕ) (s : S N) : Prop :=
  ∃ p, W p (.N n) ∧ St p s ∧ ∀ t, St (incr p) t → St [] t

section
variable {N : Type} [CommSemiring N] {T : List Bool → S N → Prop} (L : Rules T)
variable {n j d b : ℕ} {s t : S N}
include L
lemma next {a : E} (ha : (nd n).1 = a) (hb : (nd n).2 = .N j)
    (hs : Here T n s) (ht : Sem T a s .n t) : Here T j t := by
  obtain ⟨p,hw,hp,hr⟩ := hs
  exact ⟨true::p,hb ▸ hw.cdr,ht _ (ha ▸ hw.car) (L.St_car hw hp),fun v hv => hr v (L.St_zero hv)⟩

lemma jump (ha : (nd n).1 = .N d) (hd : nd d = (.D 3,.N b))
    (hb : nd b = (.N j,.B 1)) (hs : Here T n s) (hn : s.ac ≠ 0) :
    Here T j (s.dec 3) := by
  obtain ⟨p,hw,hp,hr⟩ := hs
  have wd : W (false::p) (.N d) := ha ▸ hw.car
  have wb : W (true::false::p) (.N b) := by simpa only [hd] using wd.cdr
  have wd' : W (false::false::p) (.D 3) := by simpa only [hd] using wd.car
  have wj : W (false::true::false::p) (.N j) := by simpa only [hb] using wb.car
  have wB : W (true::true::false::p) (.B 1) := by simpa only [hb] using wb.cdr
  refine ⟨_,wj,L.St_car wb (L.sem_D 3 s hn _ wd' (L.St_car wd (L.St_car hw hp))),?_⟩
  intro v hv
  apply hr
  simpa [ex,strip,incr] using L.sem_B 1 v _ wB hv

omit [CommSemiring N] L in
lemma finish (hs : Here T n s) (ht : Sem T (.N n) s .n t) : T [] t := by
  obtain ⟨p,hw,hp,hr⟩ := hs
  exact hr _ (ht _ hw hp)
end

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L2776-L2844 (via LTS Wiki)
include D
lemma enter : letI := sr h; ∀ (_ : Rules St) (n t w a b l k c d r : Wn m),
    (l = 0 ∧ k = n+1 ∧ n = zP h c (zP h d r)) ∨ (l = zP h c (zP h d r)+1 ∧ k = n) →
    St [] ⟨n,t,w,0,a,b,0,0,l⟩ → Here St 185 ⟨k,t,w,c,a+d,b,0,0,r⟩ := by
  let := sr h
  intro L n t w a b l k c d r hf hs
  have root : Here St 188 ⟨n,t,w,0,a,b,0,0,l⟩ := ⟨[],.root,hs,fun _ hv => hv⟩
  have a1 := next L (show (nd 188).1 = .N 7 from rfl) (show (nd 188).2 = .N 187 from rfl) root
    (fetch h D L _ _ _ _ _ _ _ _ hf)
  have a2 := next L (show (nd 187).1 = .N 20 from rfl) (show (nd 187).2 = .N 186 from rfl)
    a1 (c20 h D L _ rfl rfl).1
  have a3 := next L (show (nd 186).1 = .N 23 from rfl) (show (nd 186).2 = .N 185 from rfl)
    a2 (c23 h D L _ rfl rfl).1
  simpa [f20,f23,unP_pair] using a3
omit D in
lemma jump185 : letI := sr h; ∀ (_ : Rules St) (k t w c a b r : Wn m),
    Here St 185 ⟨k,t,w,c+1,a,b,0,0,r⟩ → Here St 179 ⟨k,t,w,c,a,b,0,0,r⟩ := by
  let := sr h
  intro L k t w c a b r hs
  simpa [S.dec,pred_add h] using jump L (show (nd 185).1 = .N 181 from rfl)
    (show nd 181 = (.D 3,.N 180) from rfl) (show nd 180 = (.N 179,.B 1) from rfl) hs ((arW h).ne c)
omit D in
lemma jump179 : letI := sr h; ∀ (_ : Rules St) (k t w c a b r : Wn m),
    Here St 179 ⟨k,t,w,c+1,a,b,0,0,r⟩ → Here St 176 ⟨k,t,w,c,a,b,0,0,r⟩ := by
  let := sr h
  intro L k t w c a b r hs
  simpa [S.dec,pred_add h] using jump L (show (nd 179).1 = .N 178 from rfl)
    (show nd 178 = (.D 3,.N 177) from rfl) (show nd 177 = (.N 176,.B 1) from rfl) hs ((arW h).ne c)
omit D in
lemma jump176 : letI := sr h; ∀ (_ : Rules St) (k t w c a b r : Wn m),
    Here St 176 ⟨k,t,w,c+1,a,b,0,0,r⟩ → Here St 169 ⟨k,t,w,c,a,b,0,0,r⟩ := by
  let := sr h
  intro L k t w c a b r hs
  simpa [S.dec,pred_add h] using jump L (show (nd 176).1 = .N 171 from rfl)
    (show nd 171 = (.D 3,.N 170) from rfl) (show nd 170 = (.N 169,.B 1) from rfl) hs ((arW h).ne c)
end Counter
end

section
-- CounterBranch
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H1.lean#L2776-L2844 (via LTS Wiki)
include D
lemma branch0 : letI := sr h; ∀ (_ : Rules St) (k t w a b r : Wn m),
    Here St 185 ⟨k,t,w,0,a,b,0,0,r⟩ →
    if b = 4 * zP h t a then St [] ⟨k,a,zP h 0 w,0,a,0,0,0,r⟩ else St [] ⟨k,0,w,0,a,0,0,0,r⟩ := by
  let := sr h
  intro L k t w a b r hs
  have a1 := next L (show (nd 185).1 = .N 181 from rfl) (show (nd 185).2 = .N 184 from rfl) hs
    (car_b1 L (n := 181) rfl (L.sem_D0 3 _ rfl))
  have e := cdr_n L (n := 182) rfl rfl
    (c68 h D L ⟨k,t,w,0,a,b,0,0,r⟩ rfl rfl).1 ((moves h D L).n24 _)
  simp only [f68,f67,f38,f41,f56,unP_pair,zero_add] at e
  have a2 := next L (show (nd 184).1 = .N 182 from rfl) (show (nd 184).2 = .N 183 from rfl) a1 e
  split
  · rename_i he
    have a3 := next L (show (nd 183).1 = .N 157 from rfl) (show (nd 183).2 = .N 67 from rfl)
      a2 (eq157 h D L _ he.symm)
    simpa [f67,f41,f38] using finish a3 (c67 h D L _ rfl rfl).1
  · rename_i he
    exact finish a2 (car_b1 L (n := 183) rfl (ne157 h D L _ (Ne.symm he)))

lemma branch1 : letI := sr h; ∀ (_ : Rules St) (k t w a b r : Wn m),
    Here St 179 ⟨k,t,w,0,a,b,0,0,r⟩ → St [] ⟨k,b,zP h t w,0,a,b,0,0,r⟩ := by
  let := sr h
  intro L k t w a b r hs
  have a1 := next L (show (nd 179).1 = .N 178 from rfl) (show (nd 179).2 = .N 46 from rfl) hs
    (car_b1 L (n := 178) rfl (L.sem_D0 3 _ rfl))
  simpa [f46,f45,f38] using finish a1 (c46 h D L _ rfl rfl).1

omit D in
lemma reach174 : letI := sr h; ∀ (_ : Rules St) (k t w a b r : Wn m),
    Here St 176 ⟨k,t,w,0,a,b,0,0,r⟩ → Here St 174 ⟨k,t,w,0,a,b,1,0,r⟩ := by
  let := sr h
  intro L k t w a b r hs
  have a1 := next L (show (nd 176).1 = .N 171 from rfl) (show (nd 176).2 = .N 175 from rfl) hs
    (car_b1 L (n := 171) rfl (L.sem_D0 3 _ rfl))
  simpa [S.inc] using next L (show (nd 175).1 = .I 6 from rfl) (show (nd 175).2 = .N 174 from rfl) a1 (L.sem_I 6 _)

lemma branch2 : letI := sr h; ∀ (_ : Rules St) (k t x w a b r : Wn m),
    Here St 176 ⟨k,t,zP h x w,0,a,b,0,0,r⟩ → b ≠ 1 → St [] ⟨k,t,w,0,a,x,0,0,r⟩ := by
  let := sr h
  intro L k t x w a b r hs hb
  have a1 := reach174 h L _ _ _ _ _ _ hs
  have a2 := next L (show (nd 174).1 = .N 172 from rfl) (show (nd 174).2 = .N 173 from rfl)
    a1 (car_b1 L (n := 172) rfl (ne157 h D L _ (Ne.symm hb)))
  simpa [f173,unP_pair] using finish a2 (c173 h D L _ rfl rfl).1

lemma branch3 : letI := sr h; ∀ (_ : Rules St) (k t w c a b e j r : Wn m),
    Here St 169 ⟨k,t,w,c,a,b,0,0,zP h e (zP h j r)⟩ →
    let out := RegMachine.exAx.choose 0 (zP h) (zg h) a b (b+e) c j t w
    St [] ⟨k,out.1,out.2,0,0,0,0,0,r⟩ := by
  let := sr h
  intro L k t w c a b e j r hs
  have tr := finish hs (t169 h D L _ rfl rfl)
  rw [ax h] at tr
  exact tr

lemma stop : letI := sr h; ∀ (_ : Rules St) (k t w a r : Wn m),
    Here St 176 ⟨k,t,w,0,a,1,0,0,r⟩ → False := by
  let := sr h
  intro L k t w a r hs
  obtain ⟨p,hw,hp,_⟩ := reach174 h L _ _ _ _ _ _ hs
  have hw' : W (false::p) (.N 172) := hw.car
  have hp' := L.St_car hw hp
  have bad := eq157 h D L ⟨k,t,w,0,a,1,1,0,r⟩ rfl _ hw'.car (L.St_car hw' hp')
  exact L.halt _ hw'.cdr _ bad
end Counter
end

section
-- Counter
namespace Counter
open RegArithmetic
open C14External.K230 (E X W ex nd incr strip)
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m) {St : List Bool → S (Wn m) → Prop} (D : Defined St)

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1

def clean (h : Z V m) (St : List Bool → S (Wn m) → Prop) (u : Fin 6 → Wn m) :=
  St [] ⟨u 0,u 1,u 2,zo h,u 3,u 4,zo h,zo h,u 5⟩

lemma falseCode : letI := sr h; zg h 1 0 0 = 1 := by
  let := sr h
  rw [g1 h,pair_zero h,mul_zero,zero_add]

include D
lemma cleanDef : ∃ p : (Fin 6 → V) → Prop, Df m p ∧ ∀ u, clean h St u ↔ p (fun i => (u i).val) := by
  have := h.ne
  obtain ⟨d,dd,hd⟩ := D []
  let f : Fin 9 → (Fin 6 → V) → V := ![fun e => e 0,fun e => e 1,fun e => e 2,
    fun _ => (zo h).val,fun e => e 3,fun e => e 4,fun _ => (zo h).val,fun _ => (zo h).val,fun e => e 5]
  refine ⟨_,dd.sub f (by intro i; fin_cases i <;> first | exact Tm.v _ | exact Tm.c _),?_⟩
  intro u
  unfold clean
  rw [hd]
  apply iff_of_eq
  apply congrArg d
  funext i; fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
lemma closed : letI := sr h; Rules St →
    RegMachine.exClosed.choose (zo h) (zs h) (zadd h) (zP h) (zg h) (clean h St) := by
  let := sr h
  intro L
  rw [RegMachine.exClosed.choose_spec]
  constructor
  · have e : zs h (zs h (zs h (zo h))) = 3 := by rw [zs_eq h,n2 h]; norm_num
    rw [e]
    exact L.seed
  intro u v hu hv
  rw [RegMachine.exAdvance.choose_spec] at hv
  dsimp only at hv
  simp only [zs_eq h] at hv
  rcases hv with ⟨k,c,d,r,hf,cmd⟩ | ⟨k,c,d,e,j,r,hf,rfl⟩
  · have at185 := enter h D L (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) k c d r hf hu
    rcases cmd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hb,x,w,hw,rfl⟩
    · have tr := branch0 h D L _ _ _ _ _ _ at185
      rw [g0 h]
      split <;> rename_i he
      · change u 4 = 4 * zP h (u 1) (u 3 + d) at he; rw [if_pos he] at tr; exact tr
      · change u 4 ≠ 4 * zP h (u 1) (u 3 + d) at he; rw [if_neg he] at tr; exact tr
    · exact branch1 h D L _ _ _ _ _ _ (jump185 h L _ _ _ _ _ _ _ at185)
    · have a1 := jump185 h L _ _ _ _ _ _ _ at185
      have a2 := jump179 h L _ _ _ _ _ _ _ a1
      rw [hw] at a2
      change u 4 ≠ zg h 1 0 0 at hb
      rw [falseCode h] at hb
      exact branch2 h D L _ _ _ _ _ _ _ a2 hb
  · have a0 := enter h D L (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) k (c+1+1+1) d (zP h e (zP h j r)) hf hu
    have a1 := jump185 h L _ _ _ _ _ _ _ a0
    have a2 := jump179 h L _ _ _ _ _ _ _ a1
    have a3 := jump176 h L _ _ _ _ _ _ _ a2
    exact branch3 h D L _ _ _ _ _ _ _ _ _ a3

lemma safe : letI := sr h; Rules St →
    ∀ u, clean h St u → ¬ RegMachine.exStop.choose (zo h) (zs h) (zP h) (zg h) u := by
  let := sr h
  intro L u hu hstop
  rw [RegMachine.exStop.choose_spec] at hstop
  obtain ⟨hb,d,r,hf⟩ := hstop
  change u 4 = zg h 1 0 0 at hb
  rw [falseCode h] at hb
  simp only [zs_eq h] at hf
  obtain ⟨k,hk⟩ : ∃ k, (u 5 = 0 ∧ k = u 0+1 ∧ u 0 = zP h (0+1+1) (zP h d r)) ∨
      (u 5 = zP h (0+1+1) (zP h d r)+1 ∧ k = u 0) := by
    rcases hf with ⟨hz,he⟩ | he
    · exact ⟨_,.inl ⟨hz,rfl,he⟩⟩
    · exact ⟨_,.inr ⟨he,rfl⟩⟩
  have a0 := enter h D L (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) k (0+1+1) d r hk hu
  rw [hb] at a0
  exact stop h D L _ _ _ _ _ (jump179 h L _ _ _ _ _ _ _ (jump185 h L _ _ _ _ _ _ _ a0))

omit D in
def Physical : Prop :=
  ∀ (V : Type) (m : V → V → Prop)
    (H : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ),
    exEv.choose m ![] Empty.elim (∼Constant14.halts exTab.choose) →
    let h : Z V m := fun φ hφ => by
      simpa only [show (Fin.elim0 : Fin 0 → V) = ![] from Subsingleton.elim _ _] using H φ (Or.inl hφ)
    letI := sr h
    ∃ St : List Bool → S (Wn m) → Prop, Rules St ∧ Defined St

omit D in
theorem sim (A : Physical) : Gate.Sim := by
  intro V m H halt h
  obtain ⟨St,L,D⟩ := A V m H halt
  exact ⟨clean h St,cleanDef h D,closed h D L,safe h D L⟩

omit D in
theorem bridge (A : Physical) : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H2 :=
  Gate.bridge (sim A)
end Counter
end

section
-- OrbitBase
/- Internal orbit and binary transition invariant, adapted from @GusEllerm.
The ambient evaluation and ZF rules are supplied by C14Cert. -/
-- Credit: @oneski
-- Credit: @GusEllerm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R2.H1.lean
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14

namespace Orbit

-- ## Layer 1: Syntax helpers and Tarski semantics for `ℒₛₑₜ`
def evalTerm {V : Type} {ξ : Type} {n : ℕ}
    (b : Fin n → V) (e : ξ → V) : Semiterm ℒₛₑₜ ξ n → V
  | .bvar i => b i
  | .fvar x => e x
  | .func f _ => f.elim

def evalForm {V : Type} {ξ : Type} (eqR memR : V → V → Prop) :
    {n : ℕ} → (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, .verum => True
  | _, _, _, .falsum => False
  | _, b, e, .rel .eq v => eqR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .rel .mem v => memR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .nrel .eq v => ¬ eqR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .nrel .mem v => ¬ memR (evalTerm b e (v 0)) (evalTerm b e (v 1))
  | _, b, e, .and φ ψ => evalForm eqR memR b e φ ∧ evalForm eqR memR b e ψ
  | _, b, e, .or φ ψ => evalForm eqR memR b e φ ∨ evalForm eqR memR b e ψ
  | _, b, e, .all φ => ∀ x : V, evalForm eqR memR (x :> b) e φ
  | _, b, e, .exs φ => ∃ x : V, evalForm eqR memR (x :> b) e φ

open C14Cert
section
variable {V ξ : Type} {m : V → V → Prop}
lemma termBridge {n} (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose e ε t = evalTerm e ε t := by
  cases t with
  | bvar i => exact tv_bvar e ε i
  | fvar x => exact tv_fvar e ε x
  | func f _ => exact f.elim

lemma semantics (m : V → V → Prop) {n} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose m e ε φ ↔ evalForm Eq m e ε φ := by
  induction φ with
  | verum => exact ev_verum m e ε
  | falsum => exact ev_falsum m e ε
  | rel r v => cases r <;> simp only [ev_rel_eq,ev_rel_mem,termBridge,evalForm]
  | nrel r v => cases r <;> simp only [ev_nrel_eq,ev_nrel_mem,termBridge,evalForm]
  | and _ _ i j => exact (ev_and m e ε _ _).trans (and_congr (i e) (j e))
  | or _ _ i j => exact (ev_or m e ε _ _).trans (or_congr (i e) (j e))
  | all _ i => exact (ev_all m e ε _).trans (forall_congr' fun x => i (x :> e))
  | exs _ i => exact (ev_exs m e ε _).trans (exists_congr fun x => i (x :> e))

end
section
variable {V ξ : Type} (m : V → V → Prop) {n : ℕ} (b : Fin n → V) (e : ξ → V)
lemma eval_neg (φ : Semiformula ℒₛₑₜ ξ n) :
    evalForm Eq m b e (∼φ) ↔ ¬ evalForm Eq m b e φ := by
  rw [← semantics, ev_neg, semantics]
lemma eval_imply (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalForm Eq m b e (φ 🡒 ψ) ↔ (evalForm Eq m b e φ → evalForm Eq m b e ψ) := by
  simp only [← semantics, ev_imp]
lemma eval_iff (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalForm Eq m b e (φ 🡘 ψ) ↔ (evalForm Eq m b e φ ↔ evalForm Eq m b e ψ) := by
  simp only [← semantics, ev_iff]
lemma eval_subst {k} (φ : Semiformula ℒₛₑₜ ξ k) (w : Fin k → Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq m b e (φ ⇜ w) ↔ evalForm Eq m (fun i => evalTerm b e (w i)) e φ := by
  simp only [← semantics, ev_subst,termBridge]
lemma eval_emb (φ : Semisentence ℒₛₑₜ n) :
    evalForm Eq m b e (Rewriting.emb φ) ↔ evalForm Eq m b Empty.elim φ := by
  rw [← semantics, ← semantics, ev_rew]
  simp only [termBridge]
  apply ev_congr m φ
  · rfl
  · funext x; exact x.elim
lemma eval_existsUnique (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq m b e (∃¹! φ) ↔ ∃! x : V, evalForm Eq m (x :> b) e φ := by
  simp only [← semantics,ev_existsUnique]
end
lemma evalTerm_bShift {V ξ : Type} {n : ℕ} (x : V) (b : Fin n → V) (e : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    evalTerm (x :> b) e (Rew.bShift t) = evalTerm b e t := by
  cases t with
  | bvar i => rfl
  | fvar y => rfl
  | func f _ => exact f.elim

/-- Normal semantics of a set-theory sentence in `(M, mem)`. -/
def ModelsSentence (M : Type) (mem : M → M → Prop) (σ : SetTheorySentence) : Prop :=
  evalForm Eq mem Fin.elim0 Empty.elim σ

def ModelsZFC (M : Type) (mem : M → M → Prop) : Prop :=
  ∀ σ ∈ 𝗭𝗙𝗖, ModelsSentence M mem σ

-- ## Layer 3: Formula-as-function semantics & ZFC model toolkit

lemma eval_conj {M ξ : Type} (mem : M → M → Prop) {m : ℕ}
    (b : Fin m → M) (e : ξ → M) :
    ∀ {n : ℕ} (v : Fin n → Semiformula ℒₛₑₜ ξ m),
      evalForm Eq mem b e (Matrix.conj v) ↔ ∀ i : Fin n, evalForm Eq mem b e (v i)
  | 0, _ => by
    simp only [Matrix.conj, evalForm, true_iff]
    intro i; exact i.elim0
  | n + 1, v => by
    change evalForm Eq mem b e (v 0) ∧ evalForm Eq mem b e (Matrix.conj (Matrix.vecTail v)) ↔ _
    rw [eval_conj mem b e (Matrix.vecTail v)]
    constructor
    · rintro ⟨h0, ht⟩ i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact ht j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

def vecAppend {M : Type} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) : Fin (m + k) → M :=
  fun p => if h : p.val < k then v ⟨p.val, h⟩ else b ⟨p.val - k, by omega⟩

lemma vecAppend_addCast {M : Type} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) (i : Fin k) :
    vecAppend v b (i.addCast m) = v i := by
  simp only [vecAppend, Fin.addCast, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

lemma vecAppend_addNat {M : Type} {m k : ℕ} (v : Fin k → M) (b : Fin m → M) (j : Fin m) :
    vecAppend v b (j.addNat k) = b j := by
  have hlt : ¬ (j.val + k < k) := by omega
  simp only [vecAppend, Fin.val_addNat, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

lemma vecCons_vecAppend {M : Type} {m k : ℕ} (x : M) (w : Fin k → M) (b : Fin m → M) :
    (x :> vecAppend w b) = vecAppend (x :> w) b := by
  funext p
  cases p using Fin.cases with
  | zero => simp [vecAppend]
  | succ q =>
    simp only [Matrix.cons_val_succ, vecAppend, Fin.val_succ]
    by_cases hq : q.val < k
    · have hq' : q.val + 1 < k + 1 := by omega
      simp only [hq, hq', ↓reduceDIte]
      rfl
    · have hq' : ¬ (q.val + 1 < k + 1) := by omega
      simp only [hq, hq', ↓reduceDIte]
      have hsub : q.val - k = q.val + 1 - (k + 1) := by omega
      congr 1; exact Fin.ext hsub

lemma eval_allItr {M ξ : Type} (mem : M → M → Prop) {m : ℕ}
    (b : Fin m → M) (e : ξ → M) :
    ∀ {k : ℕ} (σ : Semiformula ℒₛₑₜ ξ (m + k)),
      evalForm Eq mem b e (∀¹^[k] σ) ↔ ∀ v : Fin k → M, evalForm Eq mem (vecAppend v b) e σ
  | 0, σ => by
    change evalForm Eq mem b e σ ↔ ∀ v : Fin 0 → M, evalForm Eq mem (vecAppend v b) e σ
    have h0 : ∀ v : Fin 0 → M, vecAppend v b = b := fun v => by
      funext p; simp [vecAppend]
    constructor
    · intro h v; rw [h0]; exact h
    · intro h; rw [← h0 Fin.elim0]; exact h Fin.elim0
  | k + 1, σ => by
    change evalForm Eq mem b e (∀¹^[k] (∀¹ σ)) ↔ _
    rw [eval_allItr mem b e (∀¹ σ)]
    constructor
    · intro h v
      have h1 := h (fun i => v i.succ) (v 0)
      rw [vecCons_vecAppend] at h1
      have hv : (v 0 :> fun i => v i.succ) = v := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hv] at h1
    · intro h w x
      rw [vecCons_vecAppend]
      exact h (x :> w)

lemma eval_nestFormulae {M ξ : Type} (mem : M → M → Prop) {n m : ℕ}
    (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ n) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1)) :
    evalForm Eq mem b e (φ.nestFormulae Ψ) ↔
      ∀ v : Fin n → M, (∀ i, evalForm Eq mem (v i :> b) e (Ψ i)) → evalForm Eq mem v e φ := by
  unfold Semiformula.nestFormulae
  rw [eval_allItr]
  apply forall_congr'
  intro v
  rw [eval_imply, eval_conj, eval_subst]
  have hφ : (fun i => evalTerm (vecAppend v b) e #(i.addCast m)) = v := by
    funext i; exact vecAppend_addCast v b i
  rw [hφ]
  refine imp_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [eval_subst]
  have hψ : (fun k => evalTerm (vecAppend v b) e ((#(i.addCast m) :> fun j => #(j.addNat n)) k)) =
      (v i :> b) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addCast v b i
    | succ j => exact vecAppend_addNat v b j
  rw [hψ]

lemma evalNested {M ξ : Type} (mem : M → M → Prop) {n m : ℕ}
    (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ n) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1))
    (a : Fin n → M) (ha : ∀ i x, evalForm Eq mem (x :> b) e (Ψ i) ↔ x = a i) :
    evalForm Eq mem b e (φ.nestFormulae Ψ) ↔ evalForm Eq mem a e φ := by
  rw [eval_nestFormulae]
  constructor
  · intro h
    exact h a (fun i => (ha i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext fun i => (ha i (v i)).mp (hv i)
    rwa [hva]

lemma eval_nestFormulaeFunc {M ξ : Type} (mem : M → M → Prop) {n m : ℕ}
    (z : M) (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1)) :
    evalForm Eq mem (z :> b) e (φ.nestFormulaeFunc Ψ) ↔
      ∀ v : Fin n → M, (∀ i, evalForm Eq mem (v i :> b) e (Ψ i)) →
        evalForm Eq mem (z :> v) e φ := by
  unfold Semiformula.nestFormulaeFunc
  rw [eval_allItr]
  apply forall_congr'
  intro v
  rw [eval_imply, eval_conj, eval_subst]
  have hφ : (fun k => evalTerm (vecAppend v (z :> b)) e
      ((#((0 : Fin (m + 1)).addNat n) :> fun i => #(i.addCast m.succ)) k)) = (z :> v) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addNat v (z :> b) 0
    | succ i => exact vecAppend_addCast v (z :> b) i
  rw [hφ]
  refine imp_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [eval_subst]
  have hψ : (fun k => evalTerm (vecAppend v (z :> b)) e
      ((#(i.addCast m.succ) :> fun j => #(j.succ.addNat n)) k)) = (v i :> b) := by
    funext k
    cases k using Fin.cases with
    | zero => exact vecAppend_addCast v (z :> b) i
    | succ j => exact vecAppend_addNat v (z :> b) j.succ
  rw [hψ]

lemma evalNestedFn {M ξ : Type} (mem : M → M → Prop) {n m : ℕ}
    (z : M) (b : Fin m → M) (e : ξ → M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ : Fin n → Semiformula ℒₛₑₜ ξ (m + 1))
    (a : Fin n → M) (ha : ∀ i x, evalForm Eq mem (x :> b) e (Ψ i) ↔ x = a i) :
    evalForm Eq mem (z :> b) e (φ.nestFormulaeFunc Ψ) ↔ evalForm Eq mem (z :> a) e φ := by
  rw [eval_nestFormulaeFunc]
  constructor
  · intro h
    exact h a (fun i => (ha i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext fun i => (ha i (v i)).mp (hv i)
    rwa [hva]

lemma evalOp_eq {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t u : Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq mem b e (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      evalTerm b e t = evalTerm b e u := by
  unfold Semiformula.Operator.operator
  rw [eval_subst, eval_emb]
  rfl

lemma evalOp_mem {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t u : Semiterm ℒₛₑₜ ξ n) :
    evalForm Eq mem b e (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (evalTerm b e t) (evalTerm b e u) := by
  unfold Semiformula.Operator.operator
  rw [eval_subst, eval_emb]
  rfl

lemma eval_ballMem {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (Semiformula.ballMem t φ) ↔
      ∀ x : M, mem x (evalTerm b e t) → evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.ballMem
  change (∀ x : M, evalForm Eq mem (x :> b) e (_ 🡒 φ)) ↔ _
  apply forall_congr'; intro x
  rw [eval_imply, evalOp_mem, evalTerm_bShift]
  rfl

lemma eval_bexsMem {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalForm Eq mem b e (Semiformula.bexsMem t φ) ↔
      ∃ x : M, mem x (evalTerm b e t) ∧ evalForm Eq mem (x :> b) e φ := by
  unfold Semiformula.bexsMem
  change (∃ x : M, evalForm Eq mem (x :> b) e _ ∧ evalForm Eq mem (x :> b) e φ) ↔ _
  apply exists_congr; intro x
  rw [evalOp_mem, evalTerm_bShift]
  rfl

lemma evalF_eq {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 = #0”))) ↔ a₁ = a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 = #0”))) ↔ _
  simp only [eval_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 = #0”)) ↔ _
  simp only [eval_imply, h₂, forall_eq, evalOp_eq]
  rfl

lemma evalF_ne {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ≠ #0”))) ↔ a₁ ≠ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ≠ #0”))) ↔ _
  simp only [eval_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ≠ #0”)) ↔ _
  simp only [eval_imply, h₂, forall_eq, eval_neg, evalOp_eq]
  rfl

lemma evalF_mem {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∈ #0”))) ↔ mem a₁ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∈ #0”))) ↔ _
  simp only [eval_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ∈ #0”)) ↔ _
  simp only [eval_imply, h₂, forall_eq, evalOp_mem]
  rfl

lemma evalF_not_mem {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ₁ : Semiformula ℒₛₑₜ ξ (n + 1)) (Ψ₂ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a₁ a₂ : M)
    (h₁ : ∀ x, evalForm Eq mem (x :> b) e Ψ₁ ↔ x = a₁)
    (h₂ : ∀ x, evalForm Eq mem (x :> a₁ :> b) e Ψ₂ ↔ x = a₂) :
    evalForm Eq mem b e (∀¹ (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∉ #0”))) ↔ ¬ mem a₁ a₂ := by
  change (∀ x₁, evalForm Eq mem (x₁ :> b) e (Ψ₁ 🡒 ∀¹ (Ψ₂ 🡒 “#1 ∉ #0”))) ↔ _
  simp only [eval_imply, h₁, forall_eq]
  change (∀ x₂, evalForm Eq mem (x₂ :> a₁ :> b) e (Ψ₂ 🡒 “#1 ∉ #0”)) ↔ _
  simp only [eval_imply, h₂, forall_eq, eval_neg, evalOp_mem]
  rfl

lemma evalF_ball {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ : Semiformula ℒₛₑₜ ξ (n + 1)) (φ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a : M) (ha : ∀ x, evalForm Eq mem (x :> b) e Ψ ↔ x = a) :
    evalForm Eq mem b e (∀¹ (Ψ 🡒 Semiformula.ballMem #0 φ)) ↔
      ∀ x : M, mem x a → evalForm Eq mem (x :> a :> b) e φ := by
  change (∀ v, evalForm Eq mem (v :> b) e (Ψ 🡒 Semiformula.ballMem #0 φ)) ↔ _
  simp only [eval_imply, ha, forall_eq, eval_ballMem]
  rfl

lemma evalF_bexs {M ξ : Type} (mem : M → M → Prop) {n : ℕ}
    (b : Fin n → M) (e : ξ → M)
    (Ψ : Semiformula ℒₛₑₜ ξ (n + 1)) (φ : Semiformula ℒₛₑₜ ξ (n + 2))
    (a : M) (ha : ∀ x, evalForm Eq mem (x :> b) e Ψ ↔ x = a) :
    evalForm Eq mem b e (∀¹ (Ψ 🡒 Semiformula.bexsMem #0 φ)) ↔
      ∃ x : M, mem x a ∧ evalForm Eq mem (x :> a :> b) e φ := by
  change (∀ v, evalForm Eq mem (v :> b) e (Ψ 🡒 Semiformula.bexsMem #0 φ)) ↔ _
  simp only [eval_imply, ha, forall_eq, eval_bexsMem]
  rfl

-- Unpacking ZFC axioms in an arbitrary normal model `(M, mem) ⊧ 𝗭𝗙𝗖`.
section ZFCModel

variable {M : Type} {mem : M → M → Prop}

lemma modelZF (H : ModelsZFC M mem) : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ :=
  fun ψ hψ => (semantics mem _ _ ψ).mpr (H ψ (Or.inl hψ))
lemma zfc_ext (H : ModelsZFC M mem) {x y : M}
    (h : ∀ z, mem z x ↔ mem z y) : x = y := (zf_ext (modelZF H) x y).mpr h
lemma zfc_empty (H : ModelsZFC M mem) :
    ∃ e : M, ∀ y : M, ¬ mem y e :=
  zf_empty (modelZF H)
lemma zfc_pairing (H : ModelsZFC M mem) :
    ∀ x y : M, ∃ z : M, ∀ w : M, mem w z ↔ w = x ∨ w = y :=
  zf_pair (modelZF H)
lemma zfc_union (H : ModelsZFC M mem) :
    ∀ x : M, ∃ y : M, ∀ z : M, mem z y ↔ ∃ w : M, mem w x ∧ mem z w :=
  zf_union (modelZF H)
lemma zfc_power (H : ModelsZFC M mem) :
    ∀ x : M, ∃ y : M, ∀ z : M, mem z y ↔ ∀ u : M, mem u z → mem u x :=
  zf_power (modelZF H)
lemma zfc_foundation (H : ModelsZFC M mem) {x a : M} (ha : mem a x) :
    ∃ y : M, mem y x ∧ ∀ z, mem z x → ¬ mem z y := zf_found (modelZF H) x ⟨a,ha⟩
lemma zfc_sep (H : ModelsZFC M mem) (φ : SetTheorySemiproposition 1)
    (e : ℕ → M) (x : M) :
    ∃ y : M, ∀ z, mem z y ↔ mem z x ∧ evalForm Eq mem ![z] e φ := by
  simp only [← semantics]
  exact zf_sep (modelZF H) φ e x
lemma zfc_infinity (H : ModelsZFC M mem) :
    ∃ I : M, (∀ e, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x, mem x I → ∀ x', (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have hax := H Axiom.infinity (Or.inl ZermeloFraenkel.axiom_of_infinity)
  obtain ⟨I, h0, hs⟩ := hax
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := h0 e
    rw [eval_imply, eval_subst] at h1
    exact h1 he
  · rw [eval_ballMem] at hs
    intro x hx x' hx'
    have h2 := hs x hx x'
    rw [eval_imply, eval_subst] at h2
    apply h2
    intro z
    rw [eval_iff]
    exact hx' z

-- Canonical set constructors inside `(M, mem) ⊧ 𝗭𝗙𝗖`
noncomputable def emptySet (H : ModelsZFC M mem) : M :=
  (zfc_empty H).choose

lemma not_mem_emptySet (H : ModelsZFC M mem) (y : M) : ¬ mem y (emptySet H) :=
  (zfc_empty H).choose_spec y

lemma eq_emptySet_iff (H : ModelsZFC M mem) (e : M) :
    (∀ y, ¬ mem y e) ↔ e = emptySet H := by
  constructor
  · intro h; exact zfc_ext H fun z => ⟨fun hz => (h z hz).elim, fun hz => (not_mem_emptySet H z hz).elim⟩
  · rintro rfl; exact not_mem_emptySet H

noncomputable def doubletonSet (H : ModelsZFC M mem) (x y : M) : M :=
  (zfc_pairing H x y).choose

lemma mem_doubletonSet (H : ModelsZFC M mem) (x y z : M) :
    mem z (doubletonSet H x y) ↔ z = x ∨ z = y :=
  (zfc_pairing H x y).choose_spec z

lemma eval_doubleton_dfn (H : ModelsZFC M mem) (p x y : M) :
    evalForm Eq mem ![p, x, y] Empty.elim doubleton.dfn ↔ p = doubletonSet H x y := by
  unfold doubleton.dfn
  constructor
  · intro h
    apply zfc_ext H
    intro z
    have hz := h z
    rw [eval_iff] at hz
    exact hz.trans (mem_doubletonSet H x y z).symm
  · rintro rfl z
    rw [eval_iff]
    exact mem_doubletonSet H x y z

noncomputable def singletonSet (H : ModelsZFC M mem) (x : M) : M :=
  doubletonSet H x x

lemma mem_singletonSet (H : ModelsZFC M mem) (x z : M) :
    mem z (singletonSet H x) ↔ z = x := by
  simp [singletonSet, mem_doubletonSet]

lemma eval_singleton_dfn (H : ModelsZFC M mem) (p x : M) :
    evalForm Eq mem ![p, x] Empty.elim singleton.dfn ↔ p = singletonSet H x := by
  unfold singleton.dfn
  rw [eval_subst]
  have hb : (fun i : Fin 3 => evalTerm ![p, x] Empty.elim ((#0 :> #1 :> #1 :> ![]) i)) = ![p, x, x] := by
    funext i; fin_cases i <;> rfl
  rw [hb]
  exact eval_doubleton_dfn H p x x

noncomputable def sUnionSet (H : ModelsZFC M mem) (x : M) : M :=
  (zfc_union H x).choose

lemma mem_sUnionSet (H : ModelsZFC M mem) (x z : M) :
    mem z (sUnionSet H x) ↔ ∃ w, mem w x ∧ mem z w :=
  (zfc_union H x).choose_spec z

lemma eval_sUnion_dfn (H : ModelsZFC M mem) (u x : M) :
    evalForm Eq mem ![u, x] Empty.elim sUnion.dfn ↔ u = sUnionSet H x := by
  unfold sUnion.dfn
  constructor
  · intro h
    apply zfc_ext H
    intro z
    have hz := h z
    rw [eval_iff, evalOp_mem, eval_bexsMem] at hz
    exact hz.trans (mem_sUnionSet H x z).symm
  · rintro rfl z
    rw [eval_iff, evalOp_mem, eval_bexsMem]
    exact mem_sUnionSet H x z

noncomputable def unionSet (H : ModelsZFC M mem) (x y : M) : M :=
  sUnionSet H (doubletonSet H x y)

lemma mem_unionSet (H : ModelsZFC M mem) (x y z : M) :
    mem z (unionSet H x y) ↔ mem z x ∨ mem z y := by
  simp only [unionSet, mem_sUnionSet, mem_doubletonSet]
  constructor
  · rintro ⟨w, rfl | rfl, hzw⟩ <;> [exact Or.inl hzw; exact Or.inr hzw]
  · rintro (h | h)
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩

lemma eval_union_dfn (H : ModelsZFC M mem) (u x y : M) :
    evalForm Eq mem ![u, x, y] Empty.elim union.dfn ↔ u = unionSet H x y := by
  unfold union.dfn
  change (∀ d, evalForm Eq mem (d :> ![u, x, y]) Empty.elim _) ↔ _
  simp only [eval_imply, eval_subst]
  have h1 : ∀ d, evalForm Eq mem (fun i => evalTerm (d :> ![u, x, y]) Empty.elim ((#0 :> #2 :> #3 :> ![]) i))
      Empty.elim doubleton.dfn ↔ d = doubletonSet H x y := fun d => by
    have hb : (fun i : Fin 3 => evalTerm (d :> ![u, x, y]) Empty.elim ((#0 :> #2 :> #3 :> ![]) i)) =
        ![d, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_doubleton_dfn H d x y
  have h2 : ∀ d, evalForm Eq mem (fun i => evalTerm (d :> ![u, x, y]) Empty.elim ((#1 :> #0 :> ![]) i))
      Empty.elim sUnion.dfn ↔ u = sUnionSet H d := fun d => by
    have hb : (fun i : Fin 2 => evalTerm (d :> ![u, x, y]) Empty.elim ((#1 :> #0 :> ![]) i)) =
        ![u, d] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_sUnion_dfn H u d
  simp only [h1, h2, forall_eq]
  rfl

noncomputable def insertSet (H : ModelsZFC M mem) (x y : M) : M :=
  unionSet H (singletonSet H x) y

lemma mem_insertSet (H : ModelsZFC M mem) (x y z : M) :
    mem z (insertSet H x y) ↔ z = x ∨ mem z y := by
  simp [insertSet, mem_unionSet, mem_singletonSet]

lemma eval_insert_dfn (H : ModelsZFC M mem) (u x y : M) :
    evalForm Eq mem ![u, x, y] Empty.elim insert.dfn ↔ u = insertSet H x y := by
  unfold insert.dfn
  change (∀ s, evalForm Eq mem (s :> ![u, x, y]) Empty.elim _) ↔ _
  simp only [eval_imply, eval_subst]
  have h1 : ∀ s, evalForm Eq mem (fun i => evalTerm (s :> ![u, x, y]) Empty.elim ((#0 :> #2 :> ![]) i))
      Empty.elim singleton.dfn ↔ s = singletonSet H x := fun s => by
    have hb : (fun i : Fin 2 => evalTerm (s :> ![u, x, y]) Empty.elim ((#0 :> #2 :> ![]) i)) =
        ![s, x] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_singleton_dfn H s x
  have h2 : ∀ s, evalForm Eq mem (fun i => evalTerm (s :> ![u, x, y]) Empty.elim ((#1 :> #0 :> #3 :> ![]) i))
      Empty.elim union.dfn ↔ u = unionSet H s y := fun s => by
    have hb : (fun i : Fin 3 => evalTerm (s :> ![u, x, y]) Empty.elim ((#1 :> #0 :> #3 :> ![]) i)) =
        ![u, s, y] := by funext i; fin_cases i <;> rfl
    rw [hb]; exact eval_union_dfn H u s y
  simp only [h1, h2, forall_eq]
  rfl

lemma exists_sInterSet (H : ModelsZFC M mem) (x : M) :
    ∃ u : M, ∀ z, mem z u ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := by
  let φ : SetTheorySemiproposition 1 := “z. ∀ y ∈ &0, z ∈ y”
  obtain ⟨u, hu⟩ := zfc_sep H φ (fun _ => x) (sUnionSet H x)
  refine ⟨u, fun z => (hu z).trans ?_⟩
  have hφ : evalForm Eq mem ![z] (fun _ => x) φ ↔ ∀ y, mem y x → mem z y := by
    dsimp only [φ]
    rw [eval_ballMem]
    apply forall_congr'; intro y
    exact imp_congr Iff.rfl (evalOp_mem mem _ _ _ _)
  rw [hφ, mem_sUnionSet H]
  constructor
  · rintro ⟨⟨w, hwx, _⟩, hall⟩
    exact ⟨⟨w, hwx⟩, hall⟩
  · rintro ⟨⟨w, hwx⟩, hall⟩
    exact ⟨⟨w, hwx, hall w hwx⟩, hall⟩

noncomputable def sInterSet (H : ModelsZFC M mem) (x : M) : M :=
  (exists_sInterSet H x).choose

lemma mem_sInterSet (H : ModelsZFC M mem) (x z : M) :
    mem z (sInterSet H x) ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y :=
  (exists_sInterSet H x).choose_spec z

lemma eval_sInter_dfn (H : ModelsZFC M mem) (u x : M) :
    evalForm Eq mem ![u, x] Empty.elim sInter.dfn ↔ u = sInterSet H x := by
  unfold sInter.dfn
  have hbody : ∀ z, evalForm Eq mem (z :> ![u, x]) Empty.elim
      (“!isNonempty #2 ∧ ∀ y ∈ #2, #1 ∈ y”) ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := by
    intro z
    change evalForm Eq mem (z :> ![u, x]) Empty.elim (isNonempty ⇜ ![#2]) ∧
      evalForm Eq mem (z :> ![u, x]) Empty.elim (Semiformula.ballMem #2 _) ↔ _
    rw [eval_subst, eval_ballMem]
    refine and_congr ?_ ?_
    · rfl
    · apply forall_congr'; intro y
      exact imp_congr Iff.rfl (evalOp_mem mem _ _ _ _)
  constructor
  · intro h
    apply zfc_ext H
    intro z
    have hz := h z
    rw [eval_iff, evalOp_mem] at hz
    have h1 : mem z u ↔ (∃ a, mem a x) ∧ ∀ y, mem y x → mem z y := hz.trans (hbody z)
    exact h1.trans (mem_sInterSet H x z).symm
  · rintro rfl z
    rw [eval_iff, evalOp_mem]
    exact (mem_sInterSet H x z).trans (hbody z).symm

noncomputable def kpairSet (H : ModelsZFC M mem) (x y : M) : M :=
  doubletonSet H (singletonSet H x) (doubletonSet H x y)

lemma pairGraph (H : ModelsZFC M mem) (x y : M) :
    exEv.choose mem ![kpairSet H x y,x,y] Empty.elim kpair.dfn :=
  (kpair_eval_iff (modelZF H) _ _ _).mpr
    ⟨_,_,mem_singletonSet H x,mem_doubletonSet H x y,mem_doubletonSet H _ _⟩

lemma kpairSet_inj (H : ModelsZFC M mem) {x₁ y₁ x₂ y₂ : M}
    (h : kpairSet H x₁ y₁ = kpairSet H x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx := pairGraph H x₁ y₁
  rw [h] at hx
  exact kpair_inj (modelZF H) hx (pairGraph H x₂ y₂)
lemma eval_kpair_dfn (H : ModelsZFC M mem) (k x y : M) :
    evalForm Eq mem ![k, x, y] Empty.elim kpair.dfn ↔ k = kpairSet H x y := by
  rw [← semantics]
  exact ⟨fun e => kpair_uniq (modelZF H) e (pairGraph H x y),fun e => e.symm ▸ pairGraph H x y⟩

noncomputable def pi1Set (H : ModelsZFC M mem) (x : M) : M :=
  sUnionSet H (sInterSet H x)

lemma eval_pi1_dfn (H : ModelsZFC M mem) (p₁ x : M) :
    evalForm Eq mem ![p₁, x] Empty.elim kpair.π₁.dfn ↔ p₁ = pi1Set H x := by
  unfold kpair.π₁.dfn
  change (∀ i, evalForm Eq mem (i :> ![p₁, x]) Empty.elim _) ↔ _
  simp only [eval_imply, eval_subst]
  have h1 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> ![p₁, x]) Empty.elim ((#0 :> #2 :> ![]) j))
      Empty.elim sInter.dfn ↔ i = sInterSet H x := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> ![p₁, x]) Empty.elim ((#0 :> #2 :> ![]) j)) =
        ![i, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sInter_dfn H i x
  have h2 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> ![p₁, x]) Empty.elim ((#1 :> #0 :> ![]) j))
      Empty.elim sUnion.dfn ↔ p₁ = sUnionSet H i := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> ![p₁, x]) Empty.elim ((#1 :> #0 :> ![]) j)) =
        ![p₁, i] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn H p₁ i
  simp only [h1, h2, forall_eq]
  rfl

lemma pi1Set_kpair (H : ModelsZFC M mem) (x y : M) :
    pi1Set H (kpairSet H x y) = x := by
  have hint : sInterSet H (kpairSet H x y) = singletonSet H x := by
    apply zfc_ext H
    intro z
    rw [mem_sInterSet H, mem_singletonSet H]
    constructor
    · rintro ⟨_, hall⟩
      exact (mem_singletonSet H x z).mp (hall _ ((mem_doubletonSet H _ _ _).mpr (Or.inl rfl)))
    · rintro hzx
      subst hzx
      refine ⟨⟨singletonSet H z, (mem_doubletonSet H _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
      intro w hw
      rcases (mem_doubletonSet H _ _ _).mp hw with rfl | rfl
      · exact (mem_singletonSet H z z).mpr rfl
      · exact (mem_doubletonSet H z y z).mpr (Or.inl rfl)
  apply zfc_ext H
  intro z
  rw [pi1Set, hint, mem_sUnionSet H]
  simp [mem_singletonSet H]

lemma exists_pi2Aux (H : ModelsZFC M mem) (u i : M) :
    ∃ s : M, ∀ z, mem z s ↔ mem z u ∧ (mem z i → u = i) := by
  let φ : SetTheorySemiproposition 1 := “z. z ∈ &0 → &1 = &0”
  obtain ⟨s, hs⟩ := zfc_sep H φ (fun k => if k = 0 then i else u) u
  refine ⟨s, fun z => (hs z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only [φ]
  rw [eval_imply, evalOp_mem, evalOp_eq]
  rfl

noncomputable def pi2Set (H : ModelsZFC M mem) (x : M) : M :=
  sUnionSet H (exists_pi2Aux H (sUnionSet H x) (sInterSet H x)).choose

lemma eval_pi2_dfn (H : ModelsZFC M mem) (p₂ x : M) :
    evalForm Eq mem ![p₂, x] Empty.elim kpair.π₂.dfn ↔ p₂ = pi2Set H x := by
  unfold kpair.π₂.dfn
  change (∀ u, evalForm Eq mem (u :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [eval_imply, eval_subst]
  have h1 : ∀ u, evalForm Eq mem (fun j => evalTerm (u :> ![p₂, x]) Empty.elim ((#0 :> #2 :> ![]) j))
      Empty.elim sUnion.dfn ↔ u = sUnionSet H x := fun u => by
    have hb : (fun j : Fin 2 => evalTerm (u :> ![p₂, x]) Empty.elim ((#0 :> #2 :> ![]) j)) =
        ![u, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn H u x
  simp only [h1, forall_eq]
  change (∀ i, evalForm Eq mem (i :> sUnionSet H x :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [eval_imply, eval_subst]
  have h2 : ∀ i, evalForm Eq mem (fun j => evalTerm (i :> sUnionSet H x :> ![p₂, x]) Empty.elim ((#0 :> #3 :> ![]) j))
      Empty.elim sInter.dfn ↔ i = sInterSet H x := fun i => by
    have hb : (fun j : Fin 2 => evalTerm (i :> sUnionSet H x :> ![p₂, x]) Empty.elim ((#0 :> #3 :> ![]) j)) =
        ![i, x] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sInter_dfn H i x
  simp only [h2, forall_eq]
  change (∀ s, evalForm Eq mem (s :> sInterSet H x :> sUnionSet H x :> ![p₂, x]) Empty.elim _) ↔ _
  simp only [eval_imply, eval_subst]
  have hs_uniq : ∀ s, evalForm Eq mem (s :> sInterSet H x :> sUnionSet H x :> ![p₂, x])
      Empty.elim (“∀ z, z ∈ #1 ↔ z ∈ #3 ∧ (z ∈ #2 → #3 = #2)”) ↔
      s = (exists_pi2Aux H (sUnionSet H x) (sInterSet H x)).choose := by
    intro s
    have hstep : ∀ z, evalForm Eq mem (z :> s :> sInterSet H x :> sUnionSet H x :> ![p₂, x])
        Empty.elim (“#0 ∈ #1 ↔ #0 ∈ #3 ∧ (#0 ∈ #2 → #3 = #2)”) ↔
        (mem z s ↔ mem z (sUnionSet H x) ∧ (mem z (sInterSet H x) → sUnionSet H x = sInterSet H x)) := by
      intro z
      rw [eval_iff, evalOp_mem]
      refine iff_congr Iff.rfl (and_congr (evalOp_mem mem _ _ _ _) ?_)
      rw [eval_imply, evalOp_mem, evalOp_eq]
      rfl
    change (∀ z, _) ↔ _
    simp only [hstep]
    constructor
    · intro hs
      apply zfc_ext H
      intro z
      exact (hs z).trans ((exists_pi2Aux H (sUnionSet H x) (sInterSet H x)).choose_spec z).symm
    · rintro rfl z
      exact (exists_pi2Aux H (sUnionSet H x) (sInterSet H x)).choose_spec z
  have h3 : ∀ s, evalForm Eq mem (fun j => evalTerm (s :> sInterSet H x :> sUnionSet H x :> ![p₂, x]) Empty.elim ((#3 :> #0 :> ![]) j))
      Empty.elim sUnion.dfn ↔ p₂ = sUnionSet H s := fun s => by
    have hb : (fun j : Fin 2 => evalTerm (s :> sInterSet H x :> sUnionSet H x :> ![p₂, x]) Empty.elim ((#3 :> #0 :> ![]) j)) =
        ![p₂, s] := by funext j; fin_cases j <;> rfl
    rw [hb]; exact eval_sUnion_dfn H p₂ s
  simp only [hs_uniq, h3, forall_eq]
  rfl

lemma pi2Set_kpair (H : ModelsZFC M mem) (x y : M) :
    pi2Set H (kpairSet H x y) = y := by
  have hun : sUnionSet H (kpairSet H x y) = doubletonSet H x y := by
    apply zfc_ext H
    intro z
    rw [mem_sUnionSet H, mem_doubletonSet H]
    constructor
    · rintro ⟨w, hw, hzw⟩
      rcases (mem_doubletonSet H _ _ _).mp hw with rfl | rfl
      · exact Or.inl ((mem_singletonSet H x z).mp hzw)
      · exact (mem_doubletonSet H x y z).mp hzw
    · rintro (hzx | hzy)
      · subst hzx
        exact ⟨doubletonSet H z y, (mem_doubletonSet H _ _ _).mpr (Or.inr rfl),
          (mem_doubletonSet H z y z).mpr (Or.inl rfl)⟩
      · subst hzy
        exact ⟨doubletonSet H x z, (mem_doubletonSet H _ _ _).mpr (Or.inr rfl),
          (mem_doubletonSet H x z z).mpr (Or.inr rfl)⟩
  have hint : sInterSet H (kpairSet H x y) = singletonSet H x := by
    apply zfc_ext H
    intro z
    rw [mem_sInterSet H, mem_singletonSet H]
    constructor
    · rintro ⟨_, hall⟩
      exact (mem_singletonSet H x z).mp (hall _ ((mem_doubletonSet H _ _ _).mpr (Or.inl rfl)))
    · rintro hzx
      subst hzx
      refine ⟨⟨singletonSet H z, (mem_doubletonSet H _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
      intro w hw
      rcases (mem_doubletonSet H _ _ _).mp hw with rfl | rfl
      · exact (mem_singletonSet H z z).mpr rfl
      · exact (mem_doubletonSet H z y z).mpr (Or.inl rfl)
  have hs : (exists_pi2Aux H (sUnionSet H (kpairSet H x y))
      (sInterSet H (kpairSet H x y))).choose = singletonSet H y := by
    apply zfc_ext H
    intro z
    rw [(exists_pi2Aux H _ _).choose_spec z, hun, hint, mem_doubletonSet H, mem_singletonSet H,
      mem_singletonSet H]
    constructor
    · rintro ⟨hzx | hzy, himp⟩
      · subst hzx
        have hEq := himp rfl
        have hyx : mem y (singletonSet H z) := hEq ▸ (mem_doubletonSet H z y y).mpr (Or.inr rfl)
        exact ((mem_singletonSet H z y).mp hyx).symm
      · exact hzy
    · rintro hzy
      subst hzy
      refine ⟨Or.inr rfl, fun hyx => ?_⟩
      subst hyx
      rfl
  apply zfc_ext H
  intro z
  rw [pi2Set, hs, mem_sUnionSet H]
  simp [mem_singletonSet H]

noncomputable def powerSet (H : ModelsZFC M mem) (x : M) : M :=
  (zfc_power H x).choose

lemma mem_powerSet (H : ModelsZFC M mem) (x z : M) :
    mem z (powerSet H x) ↔ ∀ w, mem w z → mem w x :=
  (zfc_power H x).choose_spec z

lemma exists_prodSet (H : ModelsZFC M mem) (X Y : M) :
    ∃ p : M, ∀ z, mem z p ↔ ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet H x y := by
  let φ : SetTheorySemiproposition 1 :=
    “z. ∃ x ∈ &0, ∃ y ∈ &1, !(Rewriting.emb kpair.dfn) z x y”
  obtain ⟨p, hp⟩ := zfc_sep H φ (fun k => if k = 0 then X else Y)
    (powerSet H (powerSet H (unionSet H X Y)))
  refine ⟨p, fun z => (hp z).trans ?_⟩
  have hφ : evalForm Eq mem ![z] (fun k => if k = 0 then X else Y) φ ↔
      ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet H x y := by
    dsimp only [φ]
    rw [eval_bexsMem]
    apply exists_congr; intro x
    apply and_congr_right; intro _
    rw [eval_bexsMem]
    apply exists_congr; intro y
    apply and_congr_right; intro _
    rw [eval_subst, eval_emb]
    have hb : (fun i : Fin 3 => evalTerm (y :> x :> ![z]) (fun k => if k = 0 then X else Y) ((#2 :> #1 :> #0 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_kpair_dfn H z x y
  rw [hφ]
  constructor
  · exact And.right
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨?_, x, hx, y, hy, rfl⟩
    rw [mem_powerSet H]
    intro w hw
    rw [mem_powerSet H]
    intro a ha
    rw [mem_unionSet H]
    rcases (mem_doubletonSet H _ _ _).mp hw with rfl | rfl
    · exact Or.inl (((mem_singletonSet H x a).mp ha) ▸ hx)
    · rcases (mem_doubletonSet H x y a).mp ha with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy

noncomputable def prodSet (H : ModelsZFC M mem) (X Y : M) : M :=
  (exists_prodSet H X Y).choose

lemma mem_prodSet (H : ModelsZFC M mem) (X Y z : M) :
    mem z (prodSet H X Y) ↔ ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet H x y :=
  (exists_prodSet H X Y).choose_spec z

lemma eval_prod_dfn (H : ModelsZFC M mem) (p X Y : M) :
    evalForm Eq mem ![p, X, Y] Empty.elim prod.dfn ↔ p = prodSet H X Y := by
  unfold prod.dfn
  have hbody : ∀ z, evalForm Eq mem (z :> ![p, X, Y]) Empty.elim
      (“∃ x ∈ #2, ∃ y ∈ #4, !kpair.dfn #2 x y”) ↔
      ∃ x, mem x X ∧ ∃ y, mem y Y ∧ z = kpairSet H x y := by
    intro z
    rw [eval_bexsMem]
    apply exists_congr; intro x; apply and_congr_right; intro _
    rw [eval_bexsMem]
    apply exists_congr; intro y; apply and_congr_right; intro _
    rw [eval_subst]
    have hb : (fun i : Fin 3 => evalTerm (y :> x :> z :> ![p, X, Y]) Empty.elim ((#2 :> #1 :> #0 :> ![]) i)) =
        ![z, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_kpair_dfn H z x y
  constructor
  · intro h
    apply zfc_ext H
    intro z
    have hz := h z
    rw [eval_iff, evalOp_mem] at hz
    exact (hz.trans (hbody z)).trans (mem_prodSet H X Y z).symm
  · rintro rfl z
    rw [eval_iff, evalOp_mem]
    exact (mem_prodSet H X Y z).trans (hbody z).symm

noncomputable def succSet (H : ModelsZFC M mem) (x : M) : M :=
  insertSet H x x

lemma mem_succSet (H : ModelsZFC M mem) (x z : M) :
    mem z (succSet H x) ↔ z = x ∨ mem z x :=
  mem_insertSet H x x z

lemma eval_succ_dfn (H : ModelsZFC M mem) (y x : M) :
    evalForm Eq mem ![y, x] Empty.elim succ.dfn ↔ y = succSet H x := by
  unfold succ.dfn isSucc
  constructor
  · intro h
    apply zfc_ext H
    intro z
    have hz := h z
    rw [eval_iff] at hz
    exact hz.trans (mem_succSet H x z).symm
  · rintro rfl z
    rw [eval_iff]
    exact mem_succSet H x z

def IsInductiveModel (H : ModelsZFC M mem) (I : M) : Prop :=
  mem (emptySet H) I ∧ ∀ y, mem y I → mem (succSet H y) I

lemma eval_IsInductive_dfn (H : ModelsZFC M mem) (I : M) :
    evalForm Eq mem ![I] Empty.elim IsInductive.dfn ↔ IsInductiveModel H I := by
  unfold IsInductive.dfn IsInductiveModel
  change (∀ e, evalForm Eq mem (e :> ![I]) Empty.elim _) ∧
    evalForm Eq mem ![I] Empty.elim (Semiformula.ballMem #0 _) ↔ _
  rw [eval_ballMem]
  refine and_congr ?_ ?_
  · simp only [eval_imply, eval_subst, evalOp_mem]
    have h1 : ∀ e, evalForm Eq mem (fun i => evalTerm (e :> ![I]) Empty.elim ((#0 :> ![]) i))
        Empty.elim isEmpty ↔ e = emptySet H := fun e => by
      have hb : (fun i : Fin 1 => evalTerm (e :> ![I]) Empty.elim ((#0 :> ![]) i)) = ![e] := by
        funext i; fin_cases i; rfl
      rw [hb]; exact eq_emptySet_iff H e
    simp only [h1, forall_eq]; rfl
  · apply forall_congr'; intro y
    apply imp_congr Iff.rfl
    change (∀ y', evalForm Eq mem (y' :> y :> ![I]) Empty.elim _) ↔ _
    simp only [eval_imply, eval_subst, evalOp_mem]
    have h2 : ∀ y', evalForm Eq mem (fun i => evalTerm (y' :> y :> ![I]) Empty.elim ((#0 :> #1 :> ![]) i))
        Empty.elim succ.dfn ↔ y' = succSet H y := fun y' => by
      have hb : (fun i : Fin 2 => evalTerm (y' :> y :> ![I]) Empty.elim ((#0 :> #1 :> ![]) i)) = ![y', y] := by
        funext i; fin_cases i <;> rfl
      rw [hb]; exact eval_succ_dfn H y' y
    simp only [h2, forall_eq]; rfl

lemma exists_ωSet (H : ModelsZFC M mem) :
    ∃ ω : M, ∀ x, mem x ω ↔ ∀ I, IsInductiveModel H I → mem x I := by
  obtain ⟨I₀, h0, hs⟩ := zfc_infinity H
  have hI₀ : IsInductiveModel H I₀ :=
    ⟨h0 (emptySet H) (not_mem_emptySet H),
     fun y hy => hs y hy (succSet H y) (mem_succSet H y)⟩
  let φ : SetTheorySemiproposition 1 := “x. ∀ I, !(Rewriting.emb IsInductive.dfn) I → x ∈ I”
  obtain ⟨ω, hω⟩ := zfc_sep H φ (fun _ => I₀) I₀
  refine ⟨ω, fun x => (hω x).trans ?_⟩
  have hφ : evalForm Eq mem ![x] (fun _ => I₀) φ ↔ ∀ I, IsInductiveModel H I → mem x I := by
    dsimp only [φ]
    change (∀ I, evalForm Eq mem (I :> ![x]) (fun _ => I₀) _) ↔ _
    apply forall_congr'; intro I
    rw [eval_imply, eval_subst, eval_emb, evalOp_mem]
    have hb : (fun i : Fin 1 => evalTerm (I :> ![x]) (fun _ : ℕ => I₀) (((#0 : Semiterm ℒₛₑₜ ℕ 2) :> ![]) i)) = ![I] := by
      funext i; fin_cases i; rfl
    rw [hb]
    exact imp_congr (eval_IsInductive_dfn H I) Iff.rfl
  rw [hφ]
  exact ⟨And.right, fun h => ⟨h I₀ hI₀, h⟩⟩

noncomputable def ωSet (H : ModelsZFC M mem) : M :=
  (exists_ωSet H).choose

lemma mem_ωSet (H : ModelsZFC M mem) (x : M) :
    mem x (ωSet H) ↔ ∀ I, IsInductiveModel H I → mem x I :=
  (exists_ωSet H).choose_spec x

lemma eval_isω (H : ModelsZFC M mem) (ω : M) :
    evalForm Eq mem ![ω] Empty.elim isω ↔ ω = ωSet H := by
  unfold isω
  have hbody : ∀ x, evalForm Eq mem (x :> ![ω]) Empty.elim
      (“∀ I, !IsInductive.dfn I → #1 ∈ I”) ↔ ∀ I, IsInductiveModel H I → mem x I := by
    intro x
    change (∀ I, evalForm Eq mem (I :> x :> ![ω]) Empty.elim _) ↔ _
    apply forall_congr'; intro I
    rw [eval_imply, eval_subst, evalOp_mem]
    have hb : (fun i : Fin 1 => evalTerm (I :> x :> ![ω]) Empty.elim ((#0 :> ![]) i)) = ![I] := by
      funext i; fin_cases i; rfl
    rw [hb]
    exact imp_congr (eval_IsInductive_dfn H I) Iff.rfl
  constructor
  · intro h
    apply zfc_ext H
    intro x
    have hx := h x
    rw [eval_iff, evalOp_mem] at hx
    exact (hx.trans (hbody x)).trans (mem_ωSet H x).symm
  · rintro rfl x
    rw [eval_iff, evalOp_mem]
    exact (mem_ωSet H x).trans (hbody x).symm

lemma emptySet_mem_ω (H : ModelsZFC M mem) : mem (emptySet H) (ωSet H) :=
  (mem_ωSet H _).mpr fun _ hI => hI.1

lemma succSet_mem_ω (H : ModelsZFC M mem) {x : M} (hx : mem x (ωSet H)) :
    mem (succSet H x) (ωSet H) :=
  (mem_ωSet H _).mpr fun I hI => hI.2 x ((mem_ωSet H x).mp hx I hI)

lemma ω_ind (H : ModelsZFC M mem) (φ : SetTheorySemiproposition 1) (e : ℕ → M)
    (h0 : evalForm Eq mem ![emptySet H] e φ)
    (hs : ∀ t, mem t (ωSet H) → evalForm Eq mem ![t] e φ →
      evalForm Eq mem ![succSet H t] e φ) :
    ∀ t, mem t (ωSet H) → evalForm Eq mem ![t] e φ := by
  obtain ⟨I, hI⟩ := zfc_sep H φ e (ωSet H)
  have hind : IsInductiveModel H I := by
    refine ⟨(hI _).mpr ⟨emptySet_mem_ω H, h0⟩, fun y hy => ?_⟩
    obtain ⟨hyω, hyφ⟩ := (hI y).mp hy
    exact (hI _).mpr ⟨succSet_mem_ω H hyω, hs y hyω hyφ⟩
  intro t ht
  exact ((hI t).mp ((mem_ωSet H t).mp ht I hind)).2

lemma not_mem_two_cycle (H : ModelsZFC M mem) {x y : M}
    (hxy : mem x y) (hyx : mem y x) : False := by
  obtain ⟨z, hz, hmin⟩ := zfc_foundation H ((mem_doubletonSet H x y x).mpr (Or.inl rfl))
  rcases (mem_doubletonSet H x y z).mp hz with hzx | hzy
  · subst hzx
    exact hmin y ((mem_doubletonSet H z y y).mpr (Or.inr rfl)) hyx
  · subst hzy
    exact hmin x ((mem_doubletonSet H x z x).mpr (Or.inl rfl)) hxy

lemma succSet_ne_emptySet (H : ModelsZFC M mem) (x : M) :
    succSet H x ≠ emptySet H := fun h =>
  not_mem_emptySet H x (h ▸ (mem_succSet H x x).mpr (Or.inl rfl))

lemma succSet_inj (H : ModelsZFC M mem) {x y : M}
    (h : succSet H x = succSet H y) : x = y := by
  have hx : x = y ∨ mem x y := (mem_succSet H y x).mp (h ▸ (mem_succSet H x x).mpr (Or.inl rfl))
  have hy : y = x ∨ mem y x := (mem_succSet H x y).mp (h.symm ▸ (mem_succSet H y y).mpr (Or.inl rfl))
  rcases hx with rfl | hxy
  · rfl
  · rcases hy with rfl | hyx
    · rfl
    · exact (not_mem_two_cycle H hxy hyx).elim

lemma ω_zero_or_succ (H : ModelsZFC M mem) {t : M} (ht : mem t (ωSet H)) :
    t = emptySet H ∨ ∃ u, mem u (ωSet H) ∧ t = succSet H u := by
  let φ : SetTheorySemiproposition 1 :=
    “t. t = &0 ∨ ∃ u ∈ &1, !(Rewriting.emb succ.dfn) t u”
  let e : ℕ → M := fun k => if k = 0 then emptySet H else ωSet H
  have hφ : ∀ x, evalForm Eq mem ![x] e φ ↔
      x = emptySet H ∨ ∃ u, mem u (ωSet H) ∧ x = succSet H u := fun x => by
    dsimp only [φ]
    change evalForm Eq mem ![x] e _ ∨ evalForm Eq mem ![x] e (Semiformula.bexsMem _ _) ↔ _
    rw [evalOp_eq, eval_bexsMem]
    apply or_congr Iff.rfl
    apply exists_congr; intro u
    apply and_congr_right; intro _
    rw [eval_subst, eval_emb]
    have hb : (fun i : Fin 2 => evalTerm (u :> ![x]) e ((#1 :> #0 :> ![]) i)) = ![x, u] := by
      funext i; fin_cases i <;> rfl
    rw [hb]
    exact eval_succ_dfn H x u
  refine (hφ t).mp (ω_ind H φ e ?_ ?_ t ht)
  · exact (hφ _).mpr (Or.inl rfl)
  · intro s hs _
    exact (hφ _).mpr (Or.inr ⟨s, hs, rfl⟩)

-- Range, functionSet, and valueSet
lemma exists_rangeSet (H : ModelsZFC M mem) (R : M) :
    ∃ r : M, ∀ y, mem y r ↔ ∃ x, mem (kpairSet H x y) R := by
  let φ : SetTheorySemiproposition 1 :=
    “y. ∃ x, ∃ p, !(Rewriting.emb kpair.dfn) p x y ∧ p ∈ &0”
  obtain ⟨r, hr⟩ := zfc_sep H φ (fun _ => R) (sUnionSet H (sUnionSet H R))
  refine ⟨r, fun y => (hr y).trans ?_⟩
  have hφ : evalForm Eq mem ![y] (fun _ => R) φ ↔ ∃ x, mem (kpairSet H x y) R := by
    dsimp only [φ]
    change (∃ x p, evalForm Eq mem (p :> x :> ![y]) (fun _ => R) _ ∧
      evalForm Eq mem (p :> x :> ![y]) (fun _ => R) _) ↔ _
    constructor
    · rintro ⟨x, p, hp, hpR⟩
      rw [eval_subst, eval_emb] at hp
      rw [evalOp_mem] at hpR
      have hb : (fun i : Fin 3 => evalTerm (p :> x :> ![y]) (fun _ : ℕ => R)
          (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
          ![p, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb] at hp
      exact ⟨x, (eval_kpair_dfn H p x y).mp hp ▸ hpR⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, kpairSet H x y, ?_, ?_⟩
      · rw [eval_subst, eval_emb]
        have hb : (fun i : Fin 3 => evalTerm (kpairSet H x y :> x :> ![y]) (fun _ : ℕ => R)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #2 :> ![]) i)) =
            ![kpairSet H x y, x, y] := by funext i; fin_cases i <;> rfl
        rw [hb]; exact (eval_kpair_dfn H _ x y).mpr rfl
      · rw [evalOp_mem]; exact hx
  rw [hφ]
  constructor
  · exact And.right
  · rintro ⟨x, hx⟩
    refine ⟨?_, x, hx⟩
    rw [mem_sUnionSet H]
    refine ⟨doubletonSet H x y, ?_, (mem_doubletonSet H x y y).mpr (Or.inr rfl)⟩
    rw [mem_sUnionSet H]
    exact ⟨kpairSet H x y, hx, (mem_doubletonSet H _ _ _).mpr (Or.inr rfl)⟩

noncomputable def rangeSet (H : ModelsZFC M mem) (R : M) : M :=
  (exists_rangeSet H R).choose

lemma mem_rangeSet (H : ModelsZFC M mem) (R y : M) :
    mem y (rangeSet H R) ↔ ∃ x, mem (kpairSet H x y) R :=
  (exists_rangeSet H R).choose_spec y

lemma eval_range_dfn (H : ModelsZFC M mem) (r R : M) :
    evalForm Eq mem ![r, R] Empty.elim range.dfn ↔ r = rangeSet H R := by
  unfold range.dfn
  have hiff : ∀ y, (evalForm Eq mem (y :> ![r, R]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       (∃¹ (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #1”, “#0 = #2”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”)))))) ↔
      (mem y r ↔ ∃ x, mem (kpairSet H x y) R) := by
    intro y
    rw [eval_iff]
    refine iff_congr ?_ ?_
    · exact evalF_mem mem (y :> ![r, R]) Empty.elim _ _ y r
        (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
    · apply exists_congr; intro x
      exact evalF_mem mem (x :> y :> ![r, R]) Empty.elim _ _ (kpairSet H x y) R
        (fun k => by
          rw [evalNestedFn mem k (x :> y :> ![r, R]) Empty.elim kpair.dfn _ ![x, y]]
          · exact eval_kpair_dfn H k x y
          · intro i a; fin_cases i <;> exact evalOp_eq mem _ _ _ _)
        (fun _ => evalOp_eq mem _ _ _ _)
  change (∀ y, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext H
    intro y
    exact (h y).trans (mem_rangeSet H R y).symm
  · rintro rfl y
    exact mem_rangeSet H R y

def IsFuncModel (H : ModelsZFC M mem) (f X Y : M) : Prop :=
  (∀ p, mem p f → mem p (prodSet H X Y)) ∧
  (∀ x, mem x X → ∃! y, mem (kpairSet H x y) f)

lemma exists_functionSet (H : ModelsZFC M mem) (Y X : M) :
    ∃ F : M, ∀ f, mem f F ↔ IsFuncModel H f X Y := by
  let φ : SetTheorySemiproposition 1 :=
    “f. ∀ x ∈ &0, ∃! y, ∃ p, !(Rewriting.emb kpair.dfn) p x y ∧ p ∈ f”
  obtain ⟨F, hF⟩ := zfc_sep H φ (fun _ => X) (powerSet H (prodSet H X Y))
  refine ⟨F, fun f => (hF f).trans ?_⟩
  rw [mem_powerSet H]
  apply and_congr_right; intro _
  dsimp only [φ]
  rw [eval_ballMem]
  apply forall_congr'; intro x
  apply imp_congr Iff.rfl
  rw [eval_existsUnique]
  apply existsUnique_congr
  intro y
  change (∃ p, evalForm Eq mem (p :> y :> x :> ![f]) (fun _ => X) _ ∧
    evalForm Eq mem (p :> y :> x :> ![f]) (fun _ => X) _) ↔ _
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [eval_subst, eval_emb] at hp
    rw [evalOp_mem] at hpf
    have hb : (fun i : Fin 3 => evalTerm (p :> y :> x :> ![f]) (fun _ : ℕ => X)
        (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> #2 :> #1 :> ![]) i)) =
        ![p, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb] at hp
    exact (eval_kpair_dfn H p x y).mp hp ▸ hpf
  · intro hxy
    refine ⟨kpairSet H x y, ?_, ?_⟩
    · rw [eval_subst, eval_emb]
      have hb : (fun i : Fin 3 => evalTerm (kpairSet H x y :> y :> x :> ![f]) (fun _ : ℕ => X)
          (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> #2 :> #1 :> ![]) i)) =
          ![kpairSet H x y, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb]; exact (eval_kpair_dfn H _ x y).mpr rfl
    · rw [evalOp_mem]; exact hxy

noncomputable def functionSet (H : ModelsZFC M mem) (Y X : M) : M :=
  (exists_functionSet H Y X).choose

lemma mem_functionSet (H : ModelsZFC M mem) (Y X f : M) :
    mem f (functionSet H Y X) ↔ IsFuncModel H f X Y :=
  (exists_functionSet H Y X).choose_spec f

lemma eval_function_dfn (H : ModelsZFC M mem) (F Y X : M) :
    evalForm Eq mem ![F, Y, X] Empty.elim function.dfn ↔ F = functionSet H Y X := by
  unfold function.dfn
  have hiff : ∀ f, evalForm Eq mem (f :> ![F, Y, X]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       (isSubsetOf.nestFormulae ![“#0 = #1”, prod.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #3”]] ⋏
        (∀¹ (“#0 = #4” 🡒 Semiformula.ballMem #0 (∃¹!
          (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #2”, “#0 = #1”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”)))))))) ↔
      (mem f F ↔ IsFuncModel H f X Y) := by
    intro f
    rw [eval_iff]
    refine iff_congr ?_ (and_congr ?_ ?_)
    · exact evalF_mem mem (f :> ![F, Y, X]) Empty.elim _ _ f F
        (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
    · rw [evalNested mem (f :> ![F, Y, X]) Empty.elim isSubsetOf _ ![f, prodSet H X Y]]
      · unfold isSubsetOf
        rw [eval_ballMem]
        apply forall_congr'; intro p
        exact imp_congr Iff.rfl (evalOp_mem mem _ _ _ _)
      · intro i a; fin_cases i
        · exact evalOp_eq mem _ _ _ _
        · change evalForm Eq mem (a :> f :> ![F, Y, X]) Empty.elim
            (prod.dfn.nestFormulaeFunc ![“#0 = #4”, “#0 = #3”]) ↔ a = prodSet H X Y
          rw [evalNestedFn mem a (f :> ![F, Y, X]) Empty.elim prod.dfn _ ![X, Y]]
          · exact eval_prod_dfn H a X Y
          · intro j b; fin_cases j <;> exact evalOp_eq mem _ _ _ _
    · rw [evalF_ball mem (f :> ![F, Y, X]) Empty.elim _ _ X (fun _ => evalOp_eq mem _ _ _ _)]
      apply forall_congr'; intro x
      apply imp_congr Iff.rfl
      rw [eval_existsUnique]
      apply existsUnique_congr; intro y
      exact evalF_mem mem (y :> x :> X :> f :> ![F, Y, X]) Empty.elim _ _ (kpairSet H x y) f
        (fun k => by
          rw [evalNestedFn mem k (y :> x :> X :> f :> ![F, Y, X]) Empty.elim kpair.dfn _ ![x, y]]
          · exact eval_kpair_dfn H k x y
          · intro j b; fin_cases j <;> exact evalOp_eq mem _ _ _ _)
        (fun _ => evalOp_eq mem _ _ _ _)
  change (∀ f, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext H
    intro f
    exact (h f).trans (mem_functionSet H Y X f).symm
  · rintro rfl f
    exact mem_functionSet H Y X f

lemma eval_IsFunction_dfn (H : ModelsZFC M mem) (f : M) :
    evalForm Eq mem ![f] Empty.elim IsFunction.dfn ↔ ∃ X Y, IsFuncModel H f X Y := by
  unfold IsFunction.dfn
  apply exists_congr; intro X
  apply exists_congr; intro Y
  refine (evalF_mem mem (Y :> X :> ![f]) Empty.elim _ _ f (functionSet H Y X)
    (fun _ => evalOp_eq mem _ _ _ _) (fun F => by
      rw [evalNestedFn mem F (f :> Y :> X :> ![f]) Empty.elim function.dfn _ ![Y, X]]
      · exact eval_function_dfn H F Y X
      · intro j b; fin_cases j <;> exact evalOp_eq mem _ _ _ _)).trans ?_
  exact mem_functionSet H Y X f

lemma exists_valueSet (H : ModelsZFC M mem) (f x : M) :
    ∃ v : M, ∀ z, mem z v ↔
      mem z (sUnionSet H (rangeSet H f)) ∧ ∃ y, mem z y ∧ mem (kpairSet H x y) f := by
  let φ : SetTheorySemiproposition 1 :=
    “z. ∃ y, z ∈ y ∧ ∃ p, !(Rewriting.emb kpair.dfn) p &0 y ∧ p ∈ &1”
  obtain ⟨v, hv⟩ := zfc_sep H φ (fun k => if k = 0 then x else f)
    (sUnionSet H (rangeSet H f))
  refine ⟨v, fun z => (hv z).trans (and_congr_right fun _ => ?_)⟩
  dsimp only [φ]
  apply exists_congr; intro y
  refine and_congr (evalOp_mem mem _ _ _ _) ?_
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [eval_subst, eval_emb] at hp
    rw [evalOp_mem] at hpf
    have hb : (fun i : Fin 3 => evalTerm (p :> y :> ![z]) (fun k => if k = 0 then x else f) ((#0 :> &0 :> #1 :> ![]) i)) =
        ![p, x, y] := by funext i; fin_cases i <;> rfl
    rw [hb] at hp
    exact (eval_kpair_dfn H p x y).mp hp ▸ hpf
  · intro hxy
    refine ⟨kpairSet H x y, ?_, ?_⟩
    · rw [eval_subst, eval_emb]
      have hb : (fun i : Fin 3 => evalTerm (kpairSet H x y :> y :> ![z]) (fun k => if k = 0 then x else f) ((#0 :> &0 :> #1 :> ![]) i)) =
          ![kpairSet H x y, x, y] := by funext i; fin_cases i <;> rfl
      rw [hb]; exact (eval_kpair_dfn H _ x y).mpr rfl
    · rw [evalOp_mem]; exact hxy

noncomputable def valueSet (H : ModelsZFC M mem) (f x : M) : M :=
  (exists_valueSet H f x).choose

lemma mem_valueSet (H : ModelsZFC M mem) (f x z : M) :
    mem z (valueSet H f x) ↔
      mem z (sUnionSet H (rangeSet H f)) ∧ ∃ y, mem z y ∧ mem (kpairSet H x y) f :=
  (exists_valueSet H f x).choose_spec z

lemma valueSet_eq_of_unique (H : ModelsZFC M mem) {f x y : M}
    (hxy : mem (kpairSet H x y) f) (huniq : ∀ y', mem (kpairSet H x y') f → y' = y) :
    valueSet H f x = y := by
  apply zfc_ext H
  intro z
  rw [mem_valueSet H]
  constructor
  · rintro ⟨_, y', hzy', hxy'⟩
    rwa [huniq y' hxy'] at hzy'
  · intro hzy
    refine ⟨?_, y, hzy, hxy⟩
    rw [mem_sUnionSet H]
    exact ⟨y, (mem_rangeSet H f y).mpr ⟨x, hxy⟩, hzy⟩

lemma valueSet_mem_codomain (H : ModelsZFC M mem) {f X Y x : M}
    (hf : IsFuncModel H f X Y) (hx : mem x X) :
    mem (valueSet H f x) Y ∧ mem (kpairSet H x (valueSet H f x)) f := by
  obtain ⟨y, hy, huniq⟩ := hf.2 x hx
  have hv : valueSet H f x = y := valueSet_eq_of_unique H hy huniq
  rw [hv]
  obtain ⟨x', _, y', hy'Y, hEq⟩ := (mem_prodSet H X Y _).mp (hf.1 _ hy)
  have ⟨_, hyEq⟩ := kpairSet_inj H hEq
  exact ⟨hyEq ▸ hy'Y, hy⟩

lemma eval_value_dfn (H : ModelsZFC M mem) (v f x : M) :
    evalForm Eq mem ![v, f, x] Empty.elim value.dfn ↔ v = valueSet H f x := by
  unfold value.dfn
  have hiff : ∀ z, evalForm Eq mem (z :> ![v, f, x]) Empty.elim
      ((∀¹ (“#0 = #1” 🡒 ∀¹ (“#0 = #3” 🡒 “#1 ∈ #0”))) 🡘
       ((∀¹ (“#0 = #1” 🡒 ∀¹ ((sUnion.dfn.nestFormulaeFunc ![range.dfn.nestFormulaeFunc ![“#0 = #4”]]) 🡒 “#1 ∈ #0”))) ⋏
        (∃¹ ((∀¹ (“#0 = #2” 🡒 ∀¹ (“#0 = #2” 🡒 “#1 ∈ #0”))) ⋏
             (∀¹ ((kpair.dfn.nestFormulaeFunc ![“#0 = #5”, “#0 = #1”]) 🡒 ∀¹ (“#0 = #5” 🡒 “#1 ∈ #0”))))))) ↔
      (mem z v ↔ mem z (sUnionSet H (rangeSet H f)) ∧ ∃ y, mem z y ∧ mem (kpairSet H x y) f) := by
    intro z
    rw [eval_iff]
    refine iff_congr ?_ (and_congr ?_ ?_)
    · exact evalF_mem mem (z :> ![v, f, x]) Empty.elim _ _ z v
        (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
    · exact evalF_mem mem (z :> ![v, f, x]) Empty.elim _ _ z (sUnionSet H (rangeSet H f))
        (fun _ => evalOp_eq mem _ _ _ _) (fun u => by
          rw [evalNestedFn mem u (z :> z :> ![v, f, x]) Empty.elim sUnion.dfn _ ![rangeSet H f]]
          · exact eval_sUnion_dfn H u (rangeSet H f)
          · intro i r; fin_cases i
            change evalForm Eq mem (r :> z :> z :> ![v, f, x]) Empty.elim
              (range.dfn.nestFormulaeFunc ![“#0 = #4”]) ↔ r = rangeSet H f
            rw [evalNestedFn mem r (z :> z :> ![v, f, x]) Empty.elim range.dfn _ ![f]]
            · exact eval_range_dfn H r f
            · intro j b; fin_cases j; exact evalOp_eq mem _ _ _ _)
    · apply exists_congr; intro y
      refine and_congr ?_ ?_
      · exact evalF_mem mem (y :> z :> ![v, f, x]) Empty.elim _ _ z y
          (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
      · exact evalF_mem mem (y :> z :> ![v, f, x]) Empty.elim _ _ (kpairSet H x y) f
          (fun k => by
            rw [evalNestedFn mem k (y :> z :> ![v, f, x]) Empty.elim kpair.dfn _ ![x, y]]
            · exact eval_kpair_dfn H k x y
            · intro j b; fin_cases j <;> exact evalOp_eq mem _ _ _ _)
          (fun _ => evalOp_eq mem _ _ _ _)
  change (∀ z, _) ↔ _
  simp only [hiff]
  constructor
  · intro h
    apply zfc_ext H
    intro z
    exact (h z).trans (mem_valueSet H f x z).symm
  · rintro rfl z
    exact mem_valueSet H f x z

-- Numerals in `(M, mem)`
noncomputable def numeralSet (H : ModelsZFC M mem) : ℕ → M
  | 0 => emptySet H
  | k + 1 => succSet H (numeralSet H k)

lemma eval_numeral (H : ModelsZFC M mem) :
    ∀ (k : ℕ) (x : M), evalForm Eq mem ![x] Empty.elim (numeral k) ↔ x = numeralSet H k
  | 0, x => eq_emptySet_iff H x
  | k + 1, x => by
    unfold numeral
    rw [evalNestedFn mem x ![] Empty.elim succ.dfn _ ![numeralSet H k]]
    · exact eval_succ_dfn H x (numeralSet H k)
    · intro i a; fin_cases i
      exact eval_numeral H k a

lemma numeralSet_mem_ω (H : ModelsZFC M mem) :
    ∀ k : ℕ, mem (numeralSet H k) (ωSet H)
  | 0 => emptySet_mem_ω H
  | k + 1 => succSet_mem_ω H (numeralSet_mem_ω H k)

lemma mem_numeralSet_iff (H : ModelsZFC M mem) :
    ∀ (k : ℕ) (x : M), mem x (numeralSet H k) ↔ ∃ j < k, x = numeralSet H j
  | 0, x => by
    simp only [numeralSet, not_mem_emptySet, Nat.not_lt_zero, false_and, exists_false]
  | k + 1, x => by
    simp only [numeralSet, mem_succSet, mem_numeralSet_iff H k]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl rfl

lemma numeralSet_inj (H : ModelsZFC M mem) :
    ∀ {j k : ℕ}, numeralSet H j = numeralSet H k → j = k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (succSet_ne_emptySet H _ h.symm).elim
  | _ + 1, 0, h => (succSet_ne_emptySet H _ h).elim
  | _ + 1, _ + 1, h => congrArg Nat.succ (numeralSet_inj H (succSet_inj H h))

-- ## Layer 4: Interpreting `Constant14` definitions inside `(M, mem) ⊧ 𝗭𝗙𝗖`

noncomputable def integersSet (H : ModelsZFC M mem) : M :=
  prodSet H (numeralSet H 2) (ωSet H)

lemma eval_integers (H : ModelsZFC M mem) (Z : M) :
    evalForm Eq mem ![Z] Empty.elim integers ↔ Z = integersSet H := by
  unfold integers
  exact evalF_eq mem ![Z] Empty.elim _ _ Z (integersSet H)
    (fun _ => evalOp_eq mem _ _ _ _)
    (fun p => by
      rw [evalNestedFn mem p (Z :> ![Z]) Empty.elim prod.dfn _
        ![numeralSet H 2, ωSet H]]
      · exact eval_prod_dfn H p (numeralSet H 2) (ωSet H)
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            ((numeral 2).nestFormulaeFunc ![]) ↔ a = numeralSet H 2
          rw [evalNestedFn mem a (Z :> ![Z]) Empty.elim (numeral 2) _ ![]]
          · exact eval_numeral H 2 a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            (isω.nestFormulaeFunc ![]) ↔ a = ωSet H
          rw [evalNestedFn mem a (Z :> ![Z]) Empty.elim isω _ ![]]
          · exact eval_isω H a
          · intro j; exact j.elim0)

lemma mem_integersSet_iff (H : ModelsZFC M mem) (z : M) :
    mem z (integersSet H) ↔
      ∃ k, mem k (ωSet H) ∧
        (z = kpairSet H (numeralSet H 0) k ∨ z = kpairSet H (numeralSet H 1) k) := by
  unfold integersSet
  rw [mem_prodSet H]
  constructor
  · rintro ⟨s, hs, k, hk, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (mem_numeralSet_iff H 2 s).mp hs
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact ⟨numeralSet H 0, (mem_numeralSet_iff H 2 _).mpr ⟨0, by omega, rfl⟩, k, hk, rfl⟩
    · exact ⟨numeralSet H 1, (mem_numeralSet_iff H 2 _).mpr ⟨1, by omega, rfl⟩, k, hk, rfl⟩

noncomputable def integerZeroSet (H : ModelsZFC M mem) : M :=
  kpairSet H (numeralSet H 0) (numeralSet H 0)

lemma integerZeroSet_mem (H : ModelsZFC M mem) :
    mem (integerZeroSet H) (integersSet H) :=
  (mem_integersSet_iff H _).mpr ⟨numeralSet H 0, numeralSet_mem_ω H 0, Or.inl rfl⟩

lemma eval_integerZero (H : ModelsZFC M mem) (z : M) :
    evalForm Eq mem ![z] Empty.elim integerZero ↔ z = integerZeroSet H := by
  unfold integerZero
  exact evalF_eq mem ![z] Empty.elim _ _ z (integerZeroSet H)
    (fun _ => evalOp_eq mem _ _ _ _)
    (fun k => by
      rw [evalNestedFn mem k (z :> ![z]) Empty.elim kpair.dfn _
        ![numeralSet H 0, numeralSet H 0]]
      · exact eval_kpair_dfn H k (numeralSet H 0) (numeralSet H 0)
      · intro i a; fin_cases i <;>
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            ((numeral 0).nestFormulaeFunc ![]) ↔ a = numeralSet H 0
          rw [evalNestedFn mem a (z :> ![z]) Empty.elim (numeral 0) _ ![]]
          · exact eval_numeral H 0 a
          · intro j; exact j.elim0)

noncomputable def configSetVal (H : ModelsZFC M mem) (n : ℕ) : M :=
  prodSet H (numeralSet H n)
    (prodSet H (integersSet H) (functionSet H (numeralSet H 2) (integersSet H)))

lemma eval_configSet (H : ModelsZFC M mem) (n : ℕ) (Z : M) :
    evalForm Eq mem ![Z] Empty.elim (configSet n) ↔ Z = configSetVal H n := by
  unfold configSet
  exact evalF_eq mem ![Z] Empty.elim _ _ Z (configSetVal H n)
    (fun _ => evalOp_eq mem _ _ _ _)
    (fun p => by
      rw [evalNestedFn mem p (Z :> ![Z]) Empty.elim prod.dfn _
        ![numeralSet H n,
          prodSet H (integersSet H) (functionSet H (numeralSet H 2) (integersSet H))]]
      · exact eval_prod_dfn H p _ _
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            ((numeral n).nestFormulaeFunc ![]) ↔ a = numeralSet H n
          rw [evalNestedFn mem a (Z :> ![Z]) Empty.elim (numeral n) _ ![]]
          · exact eval_numeral H n a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> Z :> ![Z]) Empty.elim
            (prod.dfn.nestFormulaeFunc ![integers.nestFormulaeFunc ![],
              function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]]) ↔ _
          rw [evalNestedFn mem a (Z :> ![Z]) Empty.elim prod.dfn _
            ![integersSet H, functionSet H (numeralSet H 2) (integersSet H)]]
          · exact eval_prod_dfn H a _ _
          · intro j b; fin_cases j
            · change evalForm Eq mem (b :> Z :> ![Z]) Empty.elim
                (integers.nestFormulaeFunc ![]) ↔ b = integersSet H
              rw [evalNestedFn mem b (Z :> ![Z]) Empty.elim integers _ ![]]
              · exact eval_integers H b
              · intro l; exact l.elim0
            · change evalForm Eq mem (b :> Z :> ![Z]) Empty.elim
                (function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]) ↔ _
              rw [evalNestedFn mem b (Z :> ![Z]) Empty.elim function.dfn _
                ![numeralSet H 2, integersSet H]]
              · exact eval_function_dfn H b _ _
              · intro l c; fin_cases l
                · change evalForm Eq mem (c :> Z :> ![Z]) Empty.elim
                    ((numeral 2).nestFormulaeFunc ![]) ↔ c = numeralSet H 2
                  rw [evalNestedFn mem c (Z :> ![Z]) Empty.elim (numeral 2) _ ![]]
                  · exact eval_numeral H 2 c
                  · intro r; exact r.elim0
                · change evalForm Eq mem (c :> Z :> ![Z]) Empty.elim
                    (integers.nestFormulaeFunc ![]) ↔ c = integersSet H
                  rw [evalNestedFn mem c (Z :> ![Z]) Empty.elim integers _ ![]]
                  · exact eval_integers H c
                  · intro r; exact r.elim0)

-- Integer successor and predecessor
noncomputable def integerSuccSet (H : ModelsZFC M mem) (z : M) : M := by
  classical
  exact if hz : mem z (integersSet H) then
    if pi1Set H z = numeralSet H 0 then
      kpairSet H (numeralSet H 0) (succSet H (pi2Set H z))
    else if h0 : pi2Set H z = numeralSet H 0 then
      integerZeroSet H
    else
      if hu : ∃ u, mem u (ωSet H) ∧ pi2Set H z = succSet H u then
        kpairSet H (numeralSet H 1) hu.choose
      else integerZeroSet H
  else integerZeroSet H

lemma integerSuccSet_zero (H : ModelsZFC M mem) {k : M} (hk : mem k (ωSet H)) :
    integerSuccSet H (kpairSet H (numeralSet H 0) k) =
      kpairSet H (numeralSet H 0) (succSet H k) := by
  classical
  have hz : mem (kpairSet H (numeralSet H 0) k) (integersSet H) :=
    (mem_integersSet_iff H _).mpr ⟨k, hk, Or.inl rfl⟩
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]

lemma integerSuccSet_one_zero (H : ModelsZFC M mem) :
    integerSuccSet H (kpairSet H (numeralSet H 1) (numeralSet H 0)) =
      integerZeroSet H := by
  classical
  have hz : mem (kpairSet H (numeralSet H 1) (numeralSet H 0)) (integersSet H) :=
    (mem_integersSet_iff H _).mpr ⟨numeralSet H 0, numeralSet_mem_ω H 0, Or.inr rfl⟩
  have h10 : numeralSet H 1 ≠ numeralSet H 0 := fun h => by
    have := numeralSet_inj H h; omega
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_neg h10, pi2Set_kpair, dif_pos rfl]

lemma integerSuccSet_one_succ (H : ModelsZFC M mem) {u : M} (hu : mem u (ωSet H)) :
    integerSuccSet H (kpairSet H (numeralSet H 1) (succSet H u)) =
      kpairSet H (numeralSet H 1) u := by
  classical
  have hz : mem (kpairSet H (numeralSet H 1) (succSet H u)) (integersSet H) :=
    (mem_integersSet_iff H _).mpr ⟨succSet H u, succSet_mem_ω H hu, Or.inr rfl⟩
  have h10 : numeralSet H 1 ≠ numeralSet H 0 := fun h => by
    have := numeralSet_inj H h; omega
  have hs0 : succSet H u ≠ numeralSet H 0 := succSet_ne_emptySet H u
  have hex : ∃ w, mem w (ωSet H) ∧ pi2Set H (kpairSet H (numeralSet H 1) (succSet H u)) =
      succSet H w := ⟨u, hu, pi2Set_kpair H _ _⟩
  unfold integerSuccSet
  rw [dif_pos hz, pi1Set_kpair, if_neg h10, dif_neg (by rw [pi2Set_kpair]; exact hs0), dif_pos hex]
  have hspec : succSet H u = succSet H hex.choose :=
    (pi2Set_kpair H _ _).symm.trans hex.choose_spec.2
  rw [succSet_inj H hspec.symm]

lemma integerSuccSet_mem (H : ModelsZFC M mem) (z : M) :
    mem (integerSuccSet H z) (integersSet H) := by
  by_cases hz : mem z (integersSet H)
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff H z).mp hz
    · rw [integerSuccSet_zero H hk]
      exact (mem_integersSet_iff H _).mpr ⟨succSet H k, succSet_mem_ω H hk, Or.inl rfl⟩
    · rcases ω_zero_or_succ H hk with rfl | ⟨u, hu, rfl⟩
      · rw [show emptySet H = numeralSet H 0 from rfl, integerSuccSet_one_zero H]
        exact integerZeroSet_mem H
      · rw [integerSuccSet_one_succ H hu]
        exact (mem_integersSet_iff H _).mpr ⟨u, hu, Or.inr rfl⟩
  · classical
    unfold integerSuccSet
    rw [dif_neg hz]
    exact integerZeroSet_mem H

lemma eval_integerSucc_dfn (H : ModelsZFC M mem) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim integerSucc.dfn ↔ z' = integerSuccSet H z := by
  unfold integerSucc.dfn
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integers _ ![]]
    · exact eval_integers H x
    · intro j; exact j.elim0
  have hnum : ∀ (m : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral m).nestFormulaeFunc ![]) ↔
      x = numeralSet H m := fun m {_} b x => by
    rw [evalNestedFn mem x b Empty.elim (numeral m) _ ![]]
    · exact eval_numeral H m x
    · intro j; exact j.elim0
  have hiz : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integerZero.nestFormulaeFunc ![]) ↔
      x = integerZeroSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integerZero _ ![]]
    · exact eval_integerZero H x
    · intro j; exact j.elim0
  have hω : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (isω.nestFormulaeFunc ![]) ↔
      x = ωSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim isω _ ![]]
    · exact eval_isω H x
    · intro j; exact j.elim0
  have hpi1 : ∀ {k} (b : Fin k → M) (j : Fin k) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₁.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi1Set H (b j) := fun b j x => by
    rw [evalNestedFn mem x b Empty.elim kpair.π₁.dfn _ ![b j]]
    · exact eval_pi1_dfn H x (b j)
    · intro l a; fin_cases l; exact evalOp_eq mem _ _ _ _
  have hpi2 : ∀ {k} (b : Fin k → M) (j : Fin k) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi2Set H (b j) := fun b j x => by
    rw [evalNestedFn mem x b Empty.elim kpair.π₂.dfn _ ![b j]]
    · exact eval_pi2_dfn H x (b j)
    · intro l a; fin_cases l; exact evalOp_eq mem _ _ _ _
  trans ((mem z (integersSet H) ∧
      ((pi1Set H z = numeralSet H 0 ∧
        z' = kpairSet H (numeralSet H 0) (succSet H (pi2Set H z))) ∨
       (pi1Set H z = numeralSet H 1 ∧
        ((pi2Set H z = numeralSet H 0 ∧ z' = integerZeroSet H) ∨
         ∃ n, mem n (ωSet H) ∧ pi2Set H z = succSet H n ∧
           z' = kpairSet H (numeralSet H 1) n)))) ∨
      (¬ mem z (integersSet H) ∧ z' = integerZeroSet H))
  · refine or_congr ?_ ?_
    · refine and_congr ?_ (or_congr (and_congr ?_ ?_) (and_congr ?_ (or_congr (and_congr ?_ ?_) ?_)))
      · exact evalF_mem mem ![z', z] Empty.elim _ _ z (integersSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ (pi1Set H z) (numeralSet H 0)
          (fun x => hpi1 ![z', z] 1 x) (fun x => hnum 0 _ x)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ z'
          (kpairSet H (numeralSet H 0) (succSet H (pi2Set H z)))
          (fun _ => evalOp_eq mem _ _ _ _)
          (fun k => by
            rw [evalNestedFn mem k (z' :> ![z', z]) Empty.elim kpair.dfn _
              ![numeralSet H 0, succSet H (pi2Set H z)]]
            · exact eval_kpair_dfn H k _ _
            · intro i a; fin_cases i
              · exact hnum 0 (z' :> ![z', z]) a
              · change evalForm Eq mem (a :> z' :> ![z', z]) Empty.elim
                  (succ.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #3”]]) ↔ _
                rw [evalNestedFn mem a (z' :> ![z', z]) Empty.elim succ.dfn _ ![pi2Set H z]]
                · exact eval_succ_dfn H a _
                · intro l c; fin_cases l; exact hpi2 (z' :> ![z', z]) 2 c)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ (pi1Set H z) (numeralSet H 1)
          (fun x => hpi1 ![z', z] 1 x) (fun x => hnum 1 _ x)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ (pi2Set H z) (numeralSet H 0)
          (fun x => hpi2 ![z', z] 1 x) (fun x => hnum 0 _ x)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hiz _ x)
      · rw [evalF_bexs mem ![z', z] Empty.elim _ _ (ωSet H) (fun x => hω _ x)]
        apply exists_congr; intro n
        apply and_congr_right; intro _
        refine and_congr ?_ ?_
        · exact evalF_eq mem (n :> ωSet H :> ![z', z]) Empty.elim _ _ (pi2Set H z) (succSet H n)
            (fun x => hpi2 (n :> ωSet H :> ![z', z]) 3 x)
            (fun x => by
              rw [evalNestedFn mem x (pi2Set H z :> n :> ωSet H :> ![z', z])
                Empty.elim succ.dfn _ ![n]]
              · exact eval_succ_dfn H x n
              · intro l c; fin_cases l; exact evalOp_eq mem _ _ _ _)
        · exact evalF_eq mem (n :> ωSet H :> ![z', z]) Empty.elim _ _ z'
            (kpairSet H (numeralSet H 1) n)
            (fun _ => evalOp_eq mem _ _ _ _)
            (fun k => by
              rw [evalNestedFn mem k (z' :> n :> ωSet H :> ![z', z]) Empty.elim kpair.dfn _
                ![numeralSet H 1, n]]
              · exact eval_kpair_dfn H k _ _
              · intro i a; fin_cases i
                · exact hnum 1 (z' :> n :> ωSet H :> ![z', z]) a
                · exact evalOp_eq mem _ _ _ _)
    · refine and_congr ?_ ?_
      · exact evalF_not_mem mem ![z', z] Empty.elim _ _ z (integersSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hiz _ x)
  · by_cases hz : mem z (integersSet H)
    · simp only [hz, true_and, not_true_eq_false, false_and, or_false]
      obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff H z).mp hz
      · rw [pi1Set_kpair, pi2Set_kpair, integerSuccSet_zero H hk]
        have h01 : numeralSet H 0 ≠ numeralSet H 1 := fun h => by
          have := numeralSet_inj H h; omega
        simp [h01]
      · rw [pi1Set_kpair, pi2Set_kpair]
        have h10 : numeralSet H 1 ≠ numeralSet H 0 := fun h => by
          have := numeralSet_inj H h; omega
        simp only [h10, false_and, false_or, true_and]
        rcases ω_zero_or_succ H hk with rfl | ⟨u, hu, rfl⟩
        · rw [show emptySet H = numeralSet H 0 from rfl, integerSuccSet_one_zero H]
          constructor
          · rintro (⟨_, h⟩ | ⟨n, _, h0, _⟩)
            · exact h
            · exact (succSet_ne_emptySet H n h0.symm).elim
          · intro h; exact Or.inl ⟨rfl, h⟩
        · rw [integerSuccSet_one_succ H hu]
          have hs0 : succSet H u ≠ numeralSet H 0 := succSet_ne_emptySet H u
          simp only [hs0, false_and, false_or]
          constructor
          · rintro ⟨n, _, hn, h⟩
            rw [← succSet_inj H hn] at h
            exact h
          · intro h; exact ⟨u, hu, rfl, h⟩
    · classical
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
      unfold integerSuccSet
      rw [dif_neg hz]

noncomputable def integerPredSet (H : ModelsZFC M mem) (z : M) : M := by
  classical
  exact if hz : mem z (integersSet H) then
    if pi1Set H z = numeralSet H 1 then
      kpairSet H (numeralSet H 1) (succSet H (pi2Set H z))
    else if pi2Set H z = numeralSet H 0 then
      kpairSet H (numeralSet H 1) (numeralSet H 0)
    else if hu : ∃ u, mem u (ωSet H) ∧ pi2Set H z = succSet H u then
      kpairSet H (numeralSet H 0) hu.choose
    else integerZeroSet H
  else integerZeroSet H

lemma integerPredSet_mem (H : ModelsZFC M mem) (z : M) :
    mem (integerPredSet H z) (integersSet H) := by
  classical
  by_cases hz : mem z (integersSet H)
  · obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff H z).mp hz
    · have h01 : numeralSet H 0 ≠ numeralSet H 1 := fun h => by
        have := numeralSet_inj H h; omega
      unfold integerPredSet
      rw [dif_pos hz, pi1Set_kpair, if_neg h01, pi2Set_kpair]
      rcases ω_zero_or_succ H hk with rfl | ⟨u, hu, rfl⟩
      · have h0 : emptySet H = numeralSet H 0 := rfl
        rw [if_pos h0]
        exact (mem_integersSet_iff H _).mpr ⟨numeralSet H 0, numeralSet_mem_ω H 0, Or.inr rfl⟩
      · have hex : ∃ w, mem w (ωSet H) ∧ succSet H u = succSet H w := ⟨u, hu, rfl⟩
        have hs0 : succSet H u ≠ numeralSet H 0 := succSet_ne_emptySet H u
        rw [if_neg hs0, dif_pos hex]
        exact (mem_integersSet_iff H _).mpr ⟨hex.choose, hex.choose_spec.1, Or.inl rfl⟩
    · unfold integerPredSet
      rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]
      exact (mem_integersSet_iff H _).mpr ⟨succSet H k, succSet_mem_ω H hk, Or.inr rfl⟩
  · unfold integerPredSet
    rw [dif_neg hz]
    exact integerZeroSet_mem H

lemma integerSuccSet_integerPredSet (H : ModelsZFC M mem) {z : M}
    (hz : mem z (integersSet H)) :
    integerSuccSet H (integerPredSet H z) = z := by
  classical
  obtain ⟨k, hk, rfl | rfl⟩ := (mem_integersSet_iff H z).mp hz
  · have h01 : numeralSet H 0 ≠ numeralSet H 1 := fun h => by
      have := numeralSet_inj H h; omega
    unfold integerPredSet
    rw [dif_pos hz, pi1Set_kpair, if_neg h01, pi2Set_kpair]
    rcases ω_zero_or_succ H hk with rfl | ⟨u, hu, rfl⟩
    · have h0 : emptySet H = numeralSet H 0 := rfl
      rw [if_pos h0]
      exact integerSuccSet_one_zero H
    · have hex : ∃ w, mem w (ωSet H) ∧ succSet H u = succSet H w := ⟨u, hu, rfl⟩
      have hs0 : succSet H u ≠ numeralSet H 0 := succSet_ne_emptySet H u
      rw [if_neg hs0, dif_pos hex]
      rw [integerSuccSet_zero H hex.choose_spec.1, ← hex.choose_spec.2]
  · unfold integerPredSet
    rw [dif_pos hz, pi1Set_kpair, if_pos rfl, pi2Set_kpair]
    exact integerSuccSet_one_succ H hk

lemma integerSuccSet_inj (H : ModelsZFC M mem) {a b : M}
    (ha : mem a (integersSet H)) (hb : mem b (integersSet H))
    (hab : integerSuccSet H a = integerSuccSet H b) : a = b := by
  have h10 : numeralSet H 1 ≠ numeralSet H 0 := fun h => by
    have := numeralSet_inj H h; omega
  obtain ⟨ka, hka, rfl | rfl⟩ := (mem_integersSet_iff H a).mp ha <;>
  obtain ⟨kb, hkb, rfl | rfl⟩ := (mem_integersSet_iff H b).mp hb
  · rw [integerSuccSet_zero H hka, integerSuccSet_zero H hkb] at hab
    rw [succSet_inj H (kpairSet_inj H hab).2]
  · rw [integerSuccSet_zero H hka] at hab
    rcases ω_zero_or_succ H hkb with rfl | ⟨u, hu, rfl⟩
    · rw [show emptySet H = numeralSet H 0 from rfl, integerSuccSet_one_zero H] at hab
      exact (succSet_ne_emptySet H ka (kpairSet_inj H hab).2).elim
    · rw [integerSuccSet_one_succ H hu] at hab
      exact (h10 (kpairSet_inj H hab).1.symm).elim
  · rw [integerSuccSet_zero H hkb] at hab
    rcases ω_zero_or_succ H hka with rfl | ⟨u, hu, rfl⟩
    · rw [show emptySet H = numeralSet H 0 from rfl, integerSuccSet_one_zero H] at hab
      exact (succSet_ne_emptySet H kb (kpairSet_inj H hab).2.symm).elim
    · rw [integerSuccSet_one_succ H hu] at hab
      exact (h10 (kpairSet_inj H hab).1).elim
  · rcases ω_zero_or_succ H hka with rfl | ⟨ua, hua, rfl⟩ <;>
    rcases ω_zero_or_succ H hkb with rfl | ⟨ub, hub, rfl⟩
    · rfl
    · rw [show emptySet H = numeralSet H 0 from rfl, integerSuccSet_one_zero H,
        integerSuccSet_one_succ H hub] at hab
      exact (h10 (kpairSet_inj H hab).1.symm).elim
    · rw [show emptySet H = numeralSet H 0 from rfl, integerSuccSet_one_zero H,
        integerSuccSet_one_succ H hua] at hab
      exact (h10 (kpairSet_inj H hab).1).elim
    · rw [integerSuccSet_one_succ H hua, integerSuccSet_one_succ H hub] at hab
      rw [(kpairSet_inj H hab).2]

lemma eval_integerPred_dfn (H : ModelsZFC M mem) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim integerPred.dfn ↔ z' = integerPredSet H z := by
  unfold integerPred.dfn
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integers _ ![]]
    · exact eval_integers H x
    · intro j; exact j.elim0
  have hiz : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integerZero.nestFormulaeFunc ![]) ↔
      x = integerZeroSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integerZero _ ![]]
    · exact eval_integerZero H x
    · intro j; exact j.elim0
  trans ((mem z (integersSet H) ∧ mem z' (integersSet H) ∧ z = integerSuccSet H z') ∨
      (¬ mem z (integersSet H) ∧ z' = integerZeroSet H))
  · refine or_congr ?_ ?_
    · refine and_congr ?_ (and_congr ?_ ?_)
      · exact evalF_mem mem ![z', z] Empty.elim _ _ z (integersSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalF_mem mem ![z', z] Empty.elim _ _ z' (integersSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hZ _ x)
      · rw [evalNested mem ![z', z] Empty.elim integerSucc.dfn _ ![z, z']]
        · exact eval_integerSucc_dfn H z z'
        · intro i a; fin_cases i <;> exact evalOp_eq mem _ _ _ _
    · refine and_congr ?_ ?_
      · exact evalF_not_mem mem ![z', z] Empty.elim _ _ z (integersSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hZ _ x)
      · exact evalF_eq mem ![z', z] Empty.elim _ _ z' (integerZeroSet H)
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hiz _ x)
  · by_cases hz : mem z (integersSet H)
    · simp only [hz, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨hz', heq⟩
        exact integerSuccSet_inj H hz' (integerPredSet_mem H z)
          (heq.symm.trans (integerSuccSet_integerPredSet H hz).symm)
      · rintro rfl
        exact ⟨integerPredSet_mem H z, (integerSuccSet_integerPredSet H hz).symm⟩
    · classical
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
      unfold integerPredSet
      rw [dif_neg hz]

-- Finite sets and `instructionTable`
lemma eval_setPair (H : ModelsZFC M mem)
    {φ ψ : SetTheorySemisentence 1} {a b : M}
    (hφ : ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a)
    (hψ : ∀ x, evalForm Eq mem ![x] Empty.elim ψ ↔ x = b)
    (x : M) :
    evalForm Eq mem ![x] Empty.elim (setPair φ ψ) ↔ x = kpairSet H a b := by
  unfold setPair
  rw [evalNestedFn mem x ![] Empty.elim kpair.dfn _ ![a, b]]
  · exact eval_kpair_dfn H x a b
  · intro i y; fin_cases i
    · exact hφ y
    · exact hψ y

lemma eval_setTriple (H : ModelsZFC M mem)
    {φ ψ χ : SetTheorySemisentence 1} {a b c : M}
    (hφ : ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a)
    (hψ : ∀ x, evalForm Eq mem ![x] Empty.elim ψ ↔ x = b)
    (hχ : ∀ x, evalForm Eq mem ![x] Empty.elim χ ↔ x = c)
    (x : M) :
    evalForm Eq mem ![x] Empty.elim (setTriple φ ψ χ) ↔
      x = kpairSet H a (kpairSet H b c) :=
  eval_setPair H hφ (eval_setPair H hψ hχ) x

noncomputable def finiteSetVal (H : ModelsZFC M mem) : List M → M
  | [] => emptySet H
  | a :: l => insertSet H a (finiteSetVal H l)

lemma mem_finiteSetVal (H : ModelsZFC M mem) :
    ∀ (l : List M) (z : M), mem z (finiteSetVal H l) ↔ z ∈ l
  | [], z => by simp [finiteSetVal, not_mem_emptySet H]
  | a :: l, z => by
    simp only [finiteSetVal, mem_insertSet H, List.mem_cons, mem_finiteSetVal H l]

lemma eval_finiteSet (H : ModelsZFC M mem) :
    ∀ (L : List (SetTheorySemisentence 1)) (vals : List M),
      List.Forall₂ (fun φ a => ∀ x, evalForm Eq mem ![x] Empty.elim φ ↔ x = a) L vals →
      ∀ x, evalForm Eq mem ![x] Empty.elim (finiteSet L) ↔ x = finiteSetVal H vals
  | [], [], _, x => eq_emptySet_iff H x
  | φ :: L, a :: vals, h, x => by
    cases h with
    | cons ha hL =>
      unfold finiteSet
      rw [evalNestedFn mem x ![] Empty.elim insert.dfn _
        ![a, finiteSetVal H vals]]
      · exact eval_insert_dfn H x a (finiteSetVal H vals)
      · intro i y; fin_cases i
        · exact ha y
        · exact eval_finiteSet H L vals hL y

noncomputable def transitionEntryVal (H : ModelsZFC M mem)
    (q sym q' w d : ℕ) : M :=
  kpairSet H (kpairSet H (numeralSet H q) (numeralSet H sym))
    (kpairSet H (numeralSet H q')
      (kpairSet H (numeralSet H w) (numeralSet H d)))

lemma eval_transitionEntry (H : ModelsZFC M mem) (q sym q' w d : ℕ) (x : M) :
    evalForm Eq mem ![x] Empty.elim (transitionEntry q sym q' w d) ↔
      x = transitionEntryVal H q sym q' w d :=
  eval_setPair H
    (eval_setPair H (eval_numeral H q) (eval_numeral H sym))
    (eval_setTriple H (eval_numeral H q') (eval_numeral H w) (eval_numeral H d)) x

noncomputable def transitionEntryVals (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : List M :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let out := transitionCode M_tm q sym
      transitionEntryVal H q.val sym.val out.1 out.2.1 out.2.2).flatten ++
  List.ofFn fun sym : Fin 2 =>
    transitionEntryVal H n sym.val n sym.val (directionCode none)

noncomputable def instructionTableSet (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : M :=
  finiteSetVal H (transitionEntryVals H M_tm)

lemma eval_instructionTable (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (x : M) :
    evalForm Eq mem ![x] Empty.elim (instructionTable M_tm) ↔
      x = instructionTableSet H M_tm := by
  unfold instructionTable instructionTableSet
  apply eval_finiteSet H
  unfold transitionEntries transitionEntryVals
  have hApp : ∀ {α β} {R : α → β → Prop} {l₁ l₂ r₁ r₂},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) :=
    fun h1 h2 => by induction h1 with | nil => exact h2 | cons ha _ ih => exact .cons ha ih
  have hFlat : ∀ {α β} {R : α → β → Prop} {ll₁ ll₂},
      List.Forall₂ (List.Forall₂ R) ll₁ ll₂ → List.Forall₂ R ll₁.flatten ll₂.flatten :=
    fun h => by induction h with | nil => exact .nil | cons ha _ ih => exact hApp ha ih
  apply hApp
  · apply hFlat
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact eval_transitionEntry H _ _ _ _ _
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j hj₁ hj₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact eval_transitionEntry H _ _ _ _ _

lemma transitionCode_bounds {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    (q : Fin n) (s : Fin 2) :
    (transitionCode M_tm q s).1 < n + 1 ∧
    (transitionCode M_tm q s).2.1 < 2 ∧
    (transitionCode M_tm q s).2.2 < 3 := by
  unfold transitionCode
  cases M_tm q s with
  | none => exact ⟨Nat.lt_succ_self n, s.isLt, by simp [directionCode]⟩
  | some p =>
    rcases p with ⟨q', ⟨sym, dir⟩⟩
    refine ⟨?_, sym.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some r => exact Nat.lt_succ_of_lt r.isLt
    · cases dir <;> simp [directionCode]

lemma valueSet_instructionTable (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    {q s : ℕ} (hq : q < n + 1) (hs : s < 2) :
    ∃ q' < n + 1, ∃ w < 2, ∃ d < 3,
      valueSet H (instructionTableSet H M_tm)
        (kpairSet H (numeralSet H q) (numeralSet H s)) =
      kpairSet H (numeralSet H q')
        (kpairSet H (numeralSet H w) (numeralSet H d)) := by
  have hmem_iff : ∀ k, mem k (instructionTableSet H M_tm) ↔
      (∃ (q₁ : Fin n) (s₁ : Fin 2),
        let out := transitionCode M_tm q₁ s₁
        k = transitionEntryVal H q₁.val s₁.val out.1 out.2.1 out.2.2) ∨
      (∃ s₁ : Fin 2, k = transitionEntryVal H n s₁.val n s₁.val (directionCode none)) := by
    intro k
    unfold instructionTableSet transitionEntryVals
    rw [mem_finiteSetVal H, List.mem_append, List.mem_flatten]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨l, hl, hkl⟩
        obtain ⟨q₁, rfl⟩ := List.mem_ofFn.mp hl
        obtain ⟨s₁, rfl⟩ := List.mem_ofFn.mp hkl
        exact ⟨q₁, s₁, rfl⟩
      · rintro ⟨q₁, s₁, rfl⟩
        exact ⟨_, List.mem_ofFn.mpr ⟨q₁, rfl⟩, List.mem_ofFn.mpr ⟨s₁, rfl⟩⟩
    · simp only [List.mem_ofFn, eq_comm]
  by_cases hqn : q < n
  · let qf : Fin n := ⟨q, hqn⟩
    let sf : Fin 2 := ⟨s, hs⟩
    let out := transitionCode M_tm qf sf
    obtain ⟨hq', hw, hd⟩ := transitionCode_bounds M_tm qf sf
    refine ⟨out.1, hq', out.2.1, hw, out.2.2, hd, ?_⟩
    apply valueSet_eq_of_unique H
    · exact (hmem_iff _).mpr (Or.inl ⟨qf, sf, rfl⟩)
    · intro y' hy'
      rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
      · have ⟨hl, hr⟩ := kpairSet_inj H heq
        have ⟨hq1, hs1⟩ := kpairSet_inj H hl
        have hqeq : q₁ = qf := Fin.ext (numeralSet_inj H hq1).symm
        have hseq : s₁ = sf := Fin.ext (numeralSet_inj H hs1).symm
        subst hqeq; subst hseq
        exact hr
      · have ⟨hl, _⟩ := kpairSet_inj H heq
        have ⟨hq1, _⟩ := kpairSet_inj H hl
        have := numeralSet_inj H hq1
        omega
  · have hqeq : q = n := by omega
    subst q
    let sf : Fin 2 := ⟨s, hs⟩
    refine ⟨n, Nat.lt_succ_self n, s, hs, directionCode none, by decide, ?_⟩
    apply valueSet_eq_of_unique H
    · exact (hmem_iff _).mpr (Or.inr ⟨sf, rfl⟩)
    · intro y' hy'
      rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
      · have ⟨hl, _⟩ := kpairSet_inj H heq
        have ⟨hq1, _⟩ := kpairSet_inj H hl
        have := numeralSet_inj H hq1
        omega
      · have ⟨hl, hr⟩ := kpairSet_inj H heq
        have ⟨_, hs1⟩ := kpairSet_inj H hl
        have hseq : s₁ = sf := Fin.ext (numeralSet_inj H hs1).symm
        subst hseq
        exact hr

-- Empty tape, initial configuration, and tape update
lemma exists_emptyTapeSet (H : ModelsZFC M mem) :
    ∃ f : M, IsFuncModel H f (integersSet H) (numeralSet H 2) ∧
      ∀ i, mem i (integersSet H) → valueSet H f i = numeralSet H 0 := by
  let φ : SetTheorySemiproposition 1 :=
    “p. ∃ i ∈ &0, !(Rewriting.emb kpair.dfn) p i &1”
  let e : ℕ → M := fun k => if k = 0 then integersSet H else numeralSet H 0
  obtain ⟨f, hf⟩ := zfc_sep H φ e (prodSet H (integersSet H) (numeralSet H 2))
  have hmem : ∀ p, mem p f ↔ ∃ i, mem i (integersSet H) ∧ p = kpairSet H i (numeralSet H 0) := by
    intro p
    refine (hf p).trans ?_
    have hφ : evalForm Eq mem ![p] e φ ↔
        ∃ i, mem i (integersSet H) ∧ p = kpairSet H i (numeralSet H 0) := by
      dsimp only [φ]
      rw [eval_bexsMem]
      apply exists_congr; intro i
      apply and_congr_right; intro _
      rw [eval_subst, eval_emb]
      have hb : (fun j : Fin 3 => evalTerm (i :> ![p]) e
          (((#1 : Semiterm ℒₛₑₜ ℕ 2) :> #0 :> &1 :> ![]) j)) = ![p, i, numeralSet H 0] := by
        funext j; fin_cases j <;> rfl
      rw [hb]
      exact eval_kpair_dfn H p i (numeralSet H 0)
    rw [hφ]
    constructor
    · exact And.right
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem_prodSet H _ _ _).mpr ⟨i, hi, numeralSet H 0,
        (mem_numeralSet_iff H 2 _).mpr ⟨0, by omega, rfl⟩, rfl⟩, i, hi, rfl⟩
  have hfunc : IsFuncModel H f (integersSet H) (numeralSet H 2) := by
    refine ⟨fun p hp => ((hf p).mp hp).1, fun i hi => ?_⟩
    refine ⟨numeralSet H 0, (hmem _).mpr ⟨i, hi, rfl⟩, fun y hy => ?_⟩
    obtain ⟨j, _, heq⟩ := (hmem _).mp hy
    exact (kpairSet_inj H heq).2
  refine ⟨f, hfunc, fun i hi => valueSet_eq_of_unique H ((hmem _).mpr ⟨i, hi, rfl⟩) fun y hy => ?_⟩
  obtain ⟨j, _, heq⟩ := (hmem _).mp hy
  exact (kpairSet_inj H heq).2

noncomputable def emptyTapeSet (H : ModelsZFC M mem) : M :=
  (exists_emptyTapeSet H).choose

lemma emptyTapeSet_spec (H : ModelsZFC M mem) :
    IsFuncModel H (emptyTapeSet H) (integersSet H) (numeralSet H 2) ∧
      ∀ i, mem i (integersSet H) → valueSet H (emptyTapeSet H) i = numeralSet H 0 :=
  (exists_emptyTapeSet H).choose_spec

lemma func_ext (H : ModelsZFC M mem) {X Y f g : M}
    (hf : IsFuncModel H f X Y) (hg : IsFuncModel H g X Y)
    (heq : ∀ x, mem x X → valueSet H f x = valueSet H g x) : f = g := by
  apply zfc_ext H
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodSet H X Y p).mp (hf.1 p hp)
    obtain ⟨y₀, hy₀, huniq⟩ := hf.2 x hx
    have hyv : valueSet H f x = y := by
      rw [valueSet_eq_of_unique H hy₀ huniq, huniq y hp]
    rw [heq x hx] at hyv
    rw [← hyv]
    exact (valueSet_mem_codomain H hg hx).2
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodSet H X Y p).mp (hg.1 p hp)
    obtain ⟨y₀, hy₀, huniq⟩ := hg.2 x hx
    have hyv : valueSet H g x = y := by
      rw [valueSet_eq_of_unique H hy₀ huniq, huniq y hp]
    rw [← heq x hx] at hyv
    rw [← hyv]
    exact (valueSet_mem_codomain H hf hx).2

lemma eval_emptyTape (H : ModelsZFC M mem) (f : M) :
    evalForm Eq mem ![f] Empty.elim emptyTape ↔ f = emptyTapeSet H := by
  unfold emptyTape
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integers _ ![]]
    · exact eval_integers H x
    · intro j; exact j.elim0
  have hnum : ∀ (m : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral m).nestFormulaeFunc ![]) ↔
      x = numeralSet H m := fun m {_} b x => by
    rw [evalNestedFn mem x b Empty.elim (numeral m) _ ![]]
    · exact eval_numeral H m x
    · intro j; exact j.elim0
  trans (IsFuncModel H f (integersSet H) (numeralSet H 2) ∧
      ∀ i, mem i (integersSet H) → valueSet H f i = numeralSet H 0)
  · refine and_congr ?_ ?_
    · refine (evalF_mem mem ![f] Empty.elim _ _ f
        (functionSet H (numeralSet H 2) (integersSet H))
        (fun _ => evalOp_eq mem _ _ _ _) (fun F => by
          rw [evalNestedFn mem F (f :> ![f]) Empty.elim function.dfn _
            ![numeralSet H 2, integersSet H]]
          · exact eval_function_dfn H F _ _
          · intro j b; fin_cases j
            · exact hnum 2 (f :> ![f]) b
            · exact hZ (f :> ![f]) b)).trans (mem_functionSet H _ _ f)
    · rw [evalF_ball mem ![f] Empty.elim _ _ (integersSet H) (fun x => hZ _ x)]
      apply forall_congr'; intro i
      apply imp_congr Iff.rfl
      exact evalF_eq mem (i :> integersSet H :> ![f]) Empty.elim _ _
        (valueSet H f i) (numeralSet H 0)
        (fun v => by
          rw [evalNestedFn mem v (i :> integersSet H :> ![f]) Empty.elim value.dfn _ ![f, i]]
          · exact eval_value_dfn H v f i
          · intro j b; fin_cases j <;> exact evalOp_eq mem _ _ _ _)
        (fun x => hnum 0 _ x)
  · constructor
    · rintro ⟨hf, hval⟩
      exact func_ext H hf (emptyTapeSet_spec H).1 fun i hi => by
        rw [hval i hi, (emptyTapeSet_spec H).2 i hi]
    · rintro rfl
      exact emptyTapeSet_spec H

noncomputable def initialConfigSet (H : ModelsZFC M mem) : M :=
  kpairSet H (numeralSet H 0) (kpairSet H (integerZeroSet H) (emptyTapeSet H))

lemma initialConfigSet_mem (H : ModelsZFC M mem) (n : ℕ) [NeZero n] :
    mem (initialConfigSet H) (configSetVal H (n + 1)) := by
  unfold initialConfigSet configSetVal
  rw [mem_prodSet H]
  refine ⟨numeralSet H 0, (mem_numeralSet_iff H (n + 1) _).mpr ⟨0, Nat.succ_pos n, rfl⟩,
    kpairSet H (integerZeroSet H) (emptyTapeSet H), ?_, rfl⟩
  rw [mem_prodSet H]
  exact ⟨integerZeroSet H, integerZeroSet_mem H, emptyTapeSet H,
    (mem_functionSet H _ _ _).mpr (emptyTapeSet_spec H).1, rfl⟩

lemma eval_initialConfig (H : ModelsZFC M mem) (z : M) :
    evalForm Eq mem ![z] Empty.elim initialConfig ↔ z = initialConfigSet H := by
  unfold initialConfig
  exact evalF_eq mem ![z] Empty.elim _ _ z (initialConfigSet H)
    (fun _ => evalOp_eq mem _ _ _ _)
    (fun k => by
      rw [evalNestedFn mem k (z :> ![z]) Empty.elim kpair.dfn _
        ![numeralSet H 0, kpairSet H (integerZeroSet H) (emptyTapeSet H)]]
      · exact eval_kpair_dfn H k _ _
      · intro i a; fin_cases i
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            ((numeral 0).nestFormulaeFunc ![]) ↔ a = numeralSet H 0
          rw [evalNestedFn mem a (z :> ![z]) Empty.elim (numeral 0) _ ![]]
          · exact eval_numeral H 0 a
          · intro j; exact j.elim0
        · change evalForm Eq mem (a :> z :> ![z]) Empty.elim
            (kpair.dfn.nestFormulaeFunc ![integerZero.nestFormulaeFunc ![], emptyTape.nestFormulaeFunc ![]]) ↔ _
          rw [evalNestedFn mem a (z :> ![z]) Empty.elim kpair.dfn _
            ![integerZeroSet H, emptyTapeSet H]]
          · exact eval_kpair_dfn H a _ _
          · intro j b; fin_cases j
            · change evalForm Eq mem (b :> z :> ![z]) Empty.elim
                (integerZero.nestFormulaeFunc ![]) ↔ b = integerZeroSet H
              rw [evalNestedFn mem b (z :> ![z]) Empty.elim integerZero _ ![]]
              · exact eval_integerZero H b
              · intro l; exact l.elim0
            · change evalForm Eq mem (b :> z :> ![z]) Empty.elim
                (emptyTape.nestFormulaeFunc ![]) ↔ b = emptyTapeSet H
              rw [evalNestedFn mem b (z :> ![z]) Empty.elim emptyTape _ ![]]
              · exact eval_emptyTape H b
              · intro l; exact l.elim0)

lemma exists_tapeUpdate (H : ModelsZFC M mem) {tape pos w : M}
    (htape : IsFuncModel H tape (integersSet H) (numeralSet H 2))
    (hpos : mem pos (integersSet H)) (hw : mem w (numeralSet H 2)) :
    ∃ tape' : M, IsFuncModel H tape' (integersSet H) (numeralSet H 2) ∧
      valueSet H tape' pos = w ∧
      ∀ k, mem k (integersSet H) → k ≠ pos → valueSet H tape' k = valueSet H tape k := by
  let φ : SetTheorySemiproposition 1 :=
    “p. (p ∈ &0 ∧ ¬ ∃ y, !(Rewriting.emb kpair.dfn) p &1 y) ∨ !(Rewriting.emb kpair.dfn) p &1 &2”
  let e : ℕ → M := fun k => if k = 0 then tape else if k = 1 then pos else w
  obtain ⟨tape', ht'⟩ := zfc_sep H φ e (prodSet H (integersSet H) (numeralSet H 2))
  have hmem : ∀ p, mem p tape' ↔
      (mem p tape ∧ ¬ ∃ y, p = kpairSet H pos y) ∨ p = kpairSet H pos w := by
    intro p
    refine (ht' p).trans ?_
    have hφ : evalForm Eq mem ![p] e φ ↔
        (mem p tape ∧ ¬ ∃ y, p = kpairSet H pos y) ∨ p = kpairSet H pos w := by
      dsimp only [φ]
      refine or_congr (and_congr (evalOp_mem mem _ _ _ _) ?_) ?_
      · rw [eval_neg]
        apply not_congr
        apply exists_congr; intro y
        rw [eval_subst, eval_emb]
        have hb : (fun j : Fin 3 => evalTerm (y :> ![p]) e
            (((#1 : Semiterm ℒₛₑₜ ℕ 2) :> &1 :> #0 :> ![]) j)) = ![p, pos, y] := by
          funext j; fin_cases j <;> rfl
        rw [hb]; exact eval_kpair_dfn H p pos y
      · rw [eval_subst, eval_emb]
        have hb : (fun j : Fin 3 => evalTerm ![p] e
            (((#0 : Semiterm ℒₛₑₜ ℕ 1) :> &1 :> &2 :> ![]) j)) = ![p, pos, w] := by
          funext j; fin_cases j <;> rfl
        rw [hb]; exact eval_kpair_dfn H p pos w
    rw [hφ]
    constructor
    · exact And.right
    · rintro (⟨hpt, hno⟩ | rfl)
      · exact ⟨htape.1 p hpt, Or.inl ⟨hpt, hno⟩⟩
      · exact ⟨(mem_prodSet H _ _ _).mpr ⟨pos, hpos, w, hw, rfl⟩, Or.inr rfl⟩
  have hfunc : IsFuncModel H tape' (integersSet H) (numeralSet H 2) := by
    refine ⟨fun p hp => ((ht' p).mp hp).1, fun k hk => ?_⟩
    by_cases hkp : k = pos
    · subst hkp
      refine ⟨w, (hmem _).mpr (Or.inr rfl), fun y hy => ?_⟩
      rcases (hmem _).mp hy with ⟨_, hno⟩ | heq
      · exact (hno ⟨y, rfl⟩).elim
      · exact (kpairSet_inj H heq).2
    · obtain ⟨y, hy, huniq⟩ := htape.2 k hk
      refine ⟨y, (hmem _).mpr (Or.inl ⟨hy, fun ⟨y', heq⟩ => hkp (kpairSet_inj H heq).1⟩), fun z hz => ?_⟩
      rcases (hmem _).mp hz with ⟨hzt, _⟩ | heq
      · exact huniq z hzt
      · exact (hkp (kpairSet_inj H heq).1).elim
  refine ⟨tape', hfunc, ?_, ?_⟩
  · apply valueSet_eq_of_unique H ((hmem _).mpr (Or.inr rfl))
    intro y hy
    rcases (hmem _).mp hy with ⟨_, hno⟩ | heq
    · exact (hno ⟨y, rfl⟩).elim
    · exact (kpairSet_inj H heq).2
  · intro k hk hkp
    obtain ⟨y, hy, huniq⟩ := htape.2 k hk
    have hv1 : valueSet H tape k = y := valueSet_eq_of_unique H hy huniq
    rw [hv1]
    apply valueSet_eq_of_unique H
      ((hmem _).mpr (Or.inl ⟨hy, fun ⟨y', heq⟩ => hkp (kpairSet_inj H heq).1⟩))
    intro z hz
    rcases (hmem _).mp hz with ⟨hzt, _⟩ | heq
    · exact huniq z hzt
    · exact (hkp (kpairSet_inj H heq).1).elim

lemma eval_nextConfig (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (z' z : M) :
    evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) ↔
      mem z (configSetVal H (n + 1)) ∧ mem z' (configSetVal H (n + 1)) ∧
      let t := valueSet H (instructionTableSet H M_tm)
        (kpairSet H (pi1Set H z) (valueSet H (pi2Set H (pi2Set H z)) (pi1Set H (pi2Set H z))))
      pi1Set H z' = pi1Set H t ∧
      ((pi2Set H (pi2Set H t) = numeralSet H 0 ∧
          pi1Set H (pi2Set H z') = integerPredSet H (pi1Set H (pi2Set H z))) ∨
       (pi2Set H (pi2Set H t) = numeralSet H 1 ∧
          pi1Set H (pi2Set H z') = pi1Set H (pi2Set H z)) ∨
       (pi2Set H (pi2Set H t) = numeralSet H 2 ∧
          pi1Set H (pi2Set H z') = integerSuccSet H (pi1Set H (pi2Set H z)))) ∧
      valueSet H (pi2Set H (pi2Set H z')) (pi1Set H (pi2Set H z)) = pi1Set H (pi2Set H t) ∧
      ∀ k, mem k (integersSet H) → k ≠ pi1Set H (pi2Set H z) →
        valueSet H (pi2Set H (pi2Set H z')) k = valueSet H (pi2Set H (pi2Set H z)) k := by
  have hC : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = configSetVal H (n + 1) := fun b x => by
    rw [evalNestedFn mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet H (n + 1) x
    · intro j; exact j.elim0
  have hI : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((instructionTable M_tm).nestFormulaeFunc ![]) ↔
      x = instructionTableSet H M_tm := fun b x => by
    rw [evalNestedFn mem x b Empty.elim (instructionTable M_tm) _ ![]]
    · exact eval_instructionTable H M_tm x
    · intro j; exact j.elim0
  have hZ : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integers _ ![]]
    · exact eval_integers H x
    · intro j; exact j.elim0
  have hnum : ∀ (r : ℕ) {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral r).nestFormulaeFunc ![]) ↔
      x = numeralSet H r := fun r {_} b x => by
    rw [evalNestedFn mem x b Empty.elim (numeral r) _ ![]]
    · exact eval_numeral H r x
    · intro j; exact j.elim0
  have hpi1v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₁.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi1Set H (b j) := fun b j x => by
    rw [evalNestedFn mem x b Empty.elim kpair.π₁.dfn _ ![b j]]
    · exact eval_pi1_dfn H x (b j)
    · intro l a; fin_cases l; exact evalOp_eq mem _ _ _ _
  have hpi2v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim (kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]) ↔
        x = pi2Set H (b j) := fun b j x => by
    rw [evalNestedFn mem x b Empty.elim kpair.π₂.dfn _ ![b j]]
    · exact eval_pi2_dfn H x (b j)
    · intro l a; fin_cases l; exact evalOp_eq mem _ _ _ _
  have hpi12v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim
        (kpair.π₁.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]]) ↔
        x = pi1Set H (pi2Set H (b j)) := fun b j x => by
    rw [evalNestedFn mem x b Empty.elim kpair.π₁.dfn _ ![pi2Set H (b j)]]
    · exact eval_pi1_dfn H x _
    · intro l a; fin_cases l; exact hpi2v b j a
  have hpi22v : ∀ {m} (b : Fin m → M) (j : Fin m) x,
      evalForm Eq mem (x :> b) Empty.elim
        (kpair.π₂.dfn.nestFormulaeFunc ![kpair.π₂.dfn.nestFormulaeFunc ![“#0 = #(j.succ)”]]) ↔
        x = pi2Set H (pi2Set H (b j)) := fun b j x => by
    rw [evalNestedFn mem x b Empty.elim kpair.π₂.dfn _ ![pi2Set H (b j)]]
    · exact eval_pi2_dfn H x _
    · intro l a; fin_cases l; exact hpi2v b j a
  unfold nextConfig
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact evalF_mem mem ![z', z] Empty.elim _ _ z (configSetVal H (n + 1))
      (fun _ => evalOp_eq mem _ _ _ _) (fun x => hC _ x)
  · exact evalF_mem mem ![z', z] Empty.elim _ _ z' (configSetVal H (n + 1))
      (fun _ => evalOp_eq mem _ _ _ _) (fun x => hC _ x)
  · -- Existential over `t`
    dsimp only
    let t0 := valueSet H (instructionTableSet H M_tm)
      (kpairSet H (pi1Set H z) (valueSet H (pi2Set H (pi2Set H z)) (pi1Set H (pi2Set H z))))
    trans (∃ t, t = t0 ∧ pi1Set H z' = pi1Set H t ∧
        ((pi2Set H (pi2Set H t) = numeralSet H 0 ∧
            pi1Set H (pi2Set H z') = integerPredSet H (pi1Set H (pi2Set H z))) ∨
         (pi2Set H (pi2Set H t) = numeralSet H 1 ∧
            pi1Set H (pi2Set H z') = pi1Set H (pi2Set H z)) ∨
         (pi2Set H (pi2Set H t) = numeralSet H 2 ∧
            pi1Set H (pi2Set H z') = integerSuccSet H (pi1Set H (pi2Set H z)))) ∧
        valueSet H (pi2Set H (pi2Set H z')) (pi1Set H (pi2Set H z)) = pi1Set H (pi2Set H t) ∧
        ∀ k, mem k (integersSet H) → k ≠ pi1Set H (pi2Set H z) →
          valueSet H (pi2Set H (pi2Set H z')) k = valueSet H (pi2Set H (pi2Set H z)) k)
    swap
    · simp only [exists_eq_left]; rfl
    apply exists_congr; intro t
    let b := t :> ![z', z]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · -- `t = t0`
      exact evalF_eq mem b Empty.elim _ _ t t0
        (fun _ => evalOp_eq mem _ _ _ _)
        (fun v => by
          rw [evalNestedFn mem v (t :> b) Empty.elim value.dfn _
            ![instructionTableSet H M_tm,
              kpairSet H (pi1Set H z)
                (valueSet H (pi2Set H (pi2Set H z)) (pi1Set H (pi2Set H z)))]]
          · exact eval_value_dfn H v _ _
          · intro i a; fin_cases i
            · exact hI (t :> b) a
            · change evalForm Eq mem (a :> t :> b) Empty.elim
                (kpair.dfn.nestFormulaeFunc ![_, _]) ↔ _
              rw [evalNestedFn mem a (t :> b) Empty.elim kpair.dfn _
                ![pi1Set H z, valueSet H (pi2Set H (pi2Set H z)) (pi1Set H (pi2Set H z))]]
              · exact eval_kpair_dfn H a _ _
              · intro j c; fin_cases j
                · exact hpi1v (t :> b) 3 c
                · change evalForm Eq mem (c :> t :> b) Empty.elim
                    (value.dfn.nestFormulaeFunc ![_, _]) ↔ _
                  rw [evalNestedFn mem c (t :> b) Empty.elim value.dfn _
                    ![pi2Set H (pi2Set H z), pi1Set H (pi2Set H z)]]
                  · exact eval_value_dfn H c _ _
                  · intro l d; fin_cases l
                    · exact hpi22v (t :> b) 3 d
                    · exact hpi12v (t :> b) 3 d)
    · -- `π₁ z' = π₁ t`
      exact evalF_eq mem b Empty.elim _ _ (pi1Set H z') (pi1Set H t)
        (fun x => hpi1v b 1 x) (fun x => hpi1v (pi1Set H z' :> b) 1 x)
    · -- direction disjunction
      refine or_congr (and_congr ?_ ?_) (or_congr (and_congr ?_ ?_) (and_congr ?_ ?_))
      · exact evalF_eq mem b Empty.elim _ _ (pi2Set H (pi2Set H t)) (numeralSet H 0)
          (fun x => hpi22v b 0 x) (fun x => hnum 0 _ x)
      · rw [evalNested mem b Empty.elim integerPred.dfn _
          ![pi1Set H (pi2Set H z'), pi1Set H (pi2Set H z)]]
        · exact eval_integerPred_dfn H _ _
        · intro i a; fin_cases i
          · exact hpi12v b 1 a
          · exact hpi12v b 2 a
      · exact evalF_eq mem b Empty.elim _ _ (pi2Set H (pi2Set H t)) (numeralSet H 1)
          (fun x => hpi22v b 0 x) (fun x => hnum 1 _ x)
      · exact evalF_eq mem b Empty.elim _ _ (pi1Set H (pi2Set H z')) (pi1Set H (pi2Set H z))
          (fun x => hpi12v b 1 x) (fun x => hpi12v (pi1Set H (pi2Set H z') :> b) 3 x)
      · exact evalF_eq mem b Empty.elim _ _ (pi2Set H (pi2Set H t)) (numeralSet H 2)
          (fun x => hpi22v b 0 x) (fun x => hnum 2 _ x)
      · rw [evalNested mem b Empty.elim integerSucc.dfn _
          ![pi1Set H (pi2Set H z'), pi1Set H (pi2Set H z)]]
        · exact eval_integerSucc_dfn H _ _
        · intro i a; fin_cases i
          · exact hpi12v b 1 a
          · exact hpi12v b 2 a
    · -- tape at cursor
      exact evalF_eq mem b Empty.elim _ _
        (valueSet H (pi2Set H (pi2Set H z')) (pi1Set H (pi2Set H z)))
        (pi1Set H (pi2Set H t))
        (fun v => by
          rw [evalNestedFn mem v b Empty.elim value.dfn _
            ![pi2Set H (pi2Set H z'), pi1Set H (pi2Set H z)]]
          · exact eval_value_dfn H v _ _
          · intro i a; fin_cases i
            · exact hpi22v b 1 a
            · exact hpi12v b 2 a)
        (fun x => hpi12v (_ :> b) 1 x)
    · -- tape elsewhere
      rw [evalF_ball mem b Empty.elim _ _ (integersSet H) (fun x => hZ b x)]
      apply forall_congr'; intro k
      apply imp_congr Iff.rfl
      rw [eval_imply]
      let b2 := k :> integersSet H :> b
      refine imp_congr ?_ ?_
      · exact evalF_ne mem b2 Empty.elim _ _ k (pi1Set H (pi2Set H z))
          (fun _ => evalOp_eq mem _ _ _ _) (fun x => hpi12v (k :> b2) 5 x)
      · exact evalF_eq mem b2 Empty.elim _ _
          (valueSet H (pi2Set H (pi2Set H z')) k)
          (valueSet H (pi2Set H (pi2Set H z)) k)
          (fun v => by
            rw [evalNestedFn mem v b2 Empty.elim value.dfn _
              ![pi2Set H (pi2Set H z'), k]]
            · exact eval_value_dfn H v _ _
            · intro i a; fin_cases i
              · exact hpi22v b2 3 a
              · exact evalOp_eq mem _ _ _ _)
          (fun v => by
            rw [evalNestedFn mem v (_ :> b2) Empty.elim value.dfn _
              ![pi2Set H (pi2Set H z), k]]
            · exact eval_value_dfn H v _ _
            · intro i a; fin_cases i
              · exact hpi22v (_ :> b2) 5 a
              · exact evalOp_eq mem _ _ _ _)

lemma nextConfig_existsUnique (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) {z : M}
    (hz : mem z (configSetVal H (n + 1))) :
    ∃! z', mem z' (configSetVal H (n + 1)) ∧
      evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
  obtain ⟨q, hq, rest, hrest, rfl⟩ := (mem_prodSet H _ _ z).mp hz
  obtain ⟨pos, hpos, tape, htapeMem, rfl⟩ := (mem_prodSet H _ _ rest).mp hrest
  have htape : IsFuncModel H tape (integersSet H) (numeralSet H 2) :=
    (mem_functionSet H _ _ tape).mp htapeMem
  obtain ⟨qn, hqn, rfl⟩ := (mem_numeralSet_iff H (n + 1) q).mp hq
  have hsymMem : mem (valueSet H tape pos) (numeralSet H 2) :=
    (valueSet_mem_codomain H htape hpos).1
  obtain ⟨sn, hsn, hsymEq⟩ := (mem_numeralSet_iff H 2 _).mp hsymMem
  obtain ⟨q', hq', w, hw, d, hd, htVal⟩ := valueSet_instructionTable H M_tm hqn hsn
  let pos' : M := if d = 0 then integerPredSet H pos else if d = 1 then pos else integerSuccSet H pos
  have hpos' : mem pos' (integersSet H) := by
    dsimp only [pos']
    split_ifs
    · exact integerPredSet_mem H pos
    · exact hpos
    · exact integerSuccSet_mem H pos
  have hwMem : mem (numeralSet H w) (numeralSet H 2) :=
    (mem_numeralSet_iff H 2 _).mpr ⟨w, hw, rfl⟩
  obtain ⟨tape', htape', ht'pos, ht'other⟩ := exists_tapeUpdate H htape hpos hwMem
  let z0 := kpairSet H (numeralSet H q') (kpairSet H pos' tape')
  have hz0Mem : mem z0 (configSetVal H (n + 1)) := by
    refine (mem_prodSet H _ _ _).mpr ⟨numeralSet H q',
      (mem_numeralSet_iff H (n + 1) _).mpr ⟨q', hq', rfl⟩, kpairSet H pos' tape',
      (mem_prodSet H _ _ _).mpr ⟨pos', hpos', tape',
        (mem_functionSet H _ _ _).mpr htape', rfl⟩, rfl⟩
  have htEq : valueSet H (instructionTableSet H M_tm)
      (kpairSet H (pi1Set H (kpairSet H (numeralSet H qn) (kpairSet H pos tape)))
        (valueSet H (pi2Set H (pi2Set H (kpairSet H (numeralSet H qn) (kpairSet H pos tape))))
          (pi1Set H (pi2Set H (kpairSet H (numeralSet H qn) (kpairSet H pos tape)))))) =
      kpairSet H (numeralSet H q') (kpairSet H (numeralSet H w) (numeralSet H d)) := by
    rw [pi1Set_kpair, pi2Set_kpair, pi1Set_kpair, pi2Set_kpair, hsymEq, htVal]
  refine ⟨z0, ⟨hz0Mem, (eval_nextConfig H M_tm _ _).mpr ?_⟩, ?_⟩
  · refine ⟨hz, hz0Mem, ?_⟩
    dsimp only
    rw [htEq]
    simp only [z0, pi1Set_kpair, pi2Set_kpair]
    refine ⟨trivial, ?_, ht'pos, ht'other⟩
    have hd3 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd3 with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro z' ⟨hz'Mem, hnc⟩
    have ⟨_, _, hq1, hdir, ht1, ht2⟩ := (eval_nextConfig H M_tm _ _).mp hnc
    rw [htEq] at hq1 hdir ht1
    simp only [pi1Set_kpair, pi2Set_kpair] at hq1 hdir ht1 ht2
    obtain ⟨qz', _, rest', hrest', rfl⟩ := (mem_prodSet H _ _ z').mp hz'Mem
    obtain ⟨posz', _, tapez', htapez'Mem, rfl⟩ := (mem_prodSet H _ _ rest').mp hrest'
    simp only [pi1Set_kpair, pi2Set_kpair] at hq1 hdir ht1 ht2
    have htapez' : IsFuncModel H tapez' (integersSet H) (numeralSet H 2) :=
      (mem_functionSet H _ _ _).mp htapez'Mem
    have hposEq : posz' = pos' := by
      rcases hdir with ⟨hd0, hp⟩ | ⟨hd1, hp⟩ | ⟨hd2, hp⟩
      · have : d = 0 := numeralSet_inj H hd0
        subst this; exact hp
      · have : d = 1 := numeralSet_inj H hd1
        subst this; exact hp
      · have : d = 2 := numeralSet_inj H hd2
        subst this; exact hp
    have htapeEq : tapez' = tape' := by
      apply func_ext H htapez' htape'
      intro k hk
      by_cases hkp : k = pos
      · subst hkp; rw [ht1, ht'pos]
      · rw [ht2 k hk hkp, ht'other k hk hkp]
    rw [hq1, hposEq, htapeEq]

lemma exists_nextStepSet (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    ∃ p : M, IsFuncModel H p (configSetVal H (n + 1)) (configSetVal H (n + 1)) ∧
      ∀ e, mem e p ↔ ∃ z, mem z (configSetVal H (n + 1)) ∧
        ∃ z', mem z' (configSetVal H (n + 1)) ∧
          e = kpairSet H z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
  let C := configSetVal H (n + 1)
  let φ : SetTheorySemiproposition 1 :=
    “e. ∃ z ∈ &0, ∃ z' ∈ &0, !(Rewriting.emb kpair.dfn) e z z' ∧
      !(Rewriting.emb (nextConfig (n + 1) (instructionTable M_tm))) z' z”
  obtain ⟨p, hp⟩ := zfc_sep H φ (fun _ => C) (prodSet H C C)
  have hmem : ∀ e, mem e p ↔ ∃ z, mem z C ∧ ∃ z', mem z' C ∧
      e = kpairSet H z z' ∧
      evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
    intro e
    refine (hp e).trans ?_
    have hφ : evalForm Eq mem ![e] (fun _ => C) φ ↔
        ∃ z, mem z C ∧ ∃ z', mem z' C ∧ e = kpairSet H z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) := by
      dsimp only [φ]
      rw [eval_bexsMem]
      apply exists_congr; intro z; apply and_congr_right; intro _
      rw [eval_bexsMem]
      apply exists_congr; intro z'; apply and_congr_right; intro _
      refine and_congr ?_ ?_
      · rw [eval_subst, eval_emb]
        have hb : (fun i : Fin 3 => evalTerm (z' :> z :> ![e]) (fun _ : ℕ => C)
            (((#2 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> #0 :> ![]) i)) = ![e, z, z'] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact eval_kpair_dfn H e z z'
      · rw [eval_subst, eval_emb]
        have hb : (fun i : Fin 2 => evalTerm (z' :> z :> ![e]) (fun _ : ℕ => C)
            (((#0 : Semiterm ℒₛₑₜ ℕ 3) :> #1 :> ![]) i)) = ![z', z] := by
          funext i; fin_cases i <;> rfl
        rw [hb]
    rw [hφ]
    constructor
    · exact And.right
    · rintro ⟨z, hz, z', hz', rfl, hnc⟩
      exact ⟨(mem_prodSet H C C _).mpr ⟨z, hz, z', hz', rfl⟩, z, hz, z', hz', rfl, hnc⟩
  refine ⟨p, ⟨fun e he => ((hp e).mp he).1, fun z hz => ?_⟩, hmem⟩
  obtain ⟨z', ⟨hz'C, hnc⟩, huniq⟩ := nextConfig_existsUnique H M_tm hz
  refine ⟨z', (hmem _).mpr ⟨z, hz, z', hz'C, rfl, hnc⟩, fun y hy => ?_⟩
  obtain ⟨z₁, _, z'₁, hz'₁C, heq, hnc₁⟩ := (hmem _).mp hy
  have ⟨h1, h2⟩ := kpairSet_inj H heq
  subst h1; subst h2
  exact huniq y ⟨hz'₁C, hnc₁⟩

noncomputable def nextStepSet (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) : M :=
  (exists_nextStepSet H M_tm).choose

lemma nextStepSet_isFunc (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) :
    IsFuncModel H (nextStepSet H M_tm) (configSetVal H (n + 1)) (configSetVal H (n + 1)) :=
  (exists_nextStepSet H M_tm).choose_spec.1

lemma eval_nextStep (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (p : M) :
    evalForm Eq mem ![p] Empty.elim (nextStep (n + 1) (instructionTable M_tm)) ↔
      p = nextStepSet H M_tm := by
  unfold nextStep
  have hC : ∀ {m} (b : Fin m → M) x, evalForm Eq mem (x :> b) Empty.elim ((configSet (n + 1)).nestFormulaeFunc ![]) ↔
      x = configSetVal H (n + 1) := fun b x => by
    rw [evalNestedFn mem x b Empty.elim (configSet (n + 1)) _ ![]]
    · exact eval_configSet H (n + 1) x
    · intro j; exact j.elim0
  trans (∀ e, mem e p ↔ ∃ z, mem z (configSetVal H (n + 1)) ∧
        ∃ z', mem z' (configSetVal H (n + 1)) ∧
          e = kpairSet H z z' ∧
          evalForm Eq mem ![z', z] Empty.elim (nextConfig (n + 1) (instructionTable M_tm)))
  · apply forall_congr'; intro e
    rw [eval_iff]
    refine iff_congr ?_ ?_
    · exact evalF_mem mem (e :> ![p]) Empty.elim _ _ e p
        (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
    · rw [evalF_bexs mem (e :> ![p]) Empty.elim _ _ (configSetVal H (n + 1)) (fun x => hC _ x)]
      apply exists_congr; intro z; apply and_congr_right; intro _
      rw [evalF_bexs mem (z :> configSetVal H (n + 1) :> e :> ![p]) Empty.elim _ _
        (configSetVal H (n + 1)) (fun x => hC _ x)]
      apply exists_congr; intro z'; apply and_congr_right; intro _
      let b := z' :> configSetVal H (n + 1) :> z :> configSetVal H (n + 1) :> e :> ![p]
      refine and_congr ?_ ?_
      · exact evalF_eq mem b Empty.elim _ _ e (kpairSet H z z')
          (fun _ => evalOp_eq mem _ _ _ _)
          (fun k => by
            rw [evalNestedFn mem k (e :> b) Empty.elim kpair.dfn _ ![z, z']]
            · exact eval_kpair_dfn H k z z'
            · intro i a; fin_cases i <;> exact evalOp_eq mem _ _ _ _)
      · rw [evalNested mem b Empty.elim (nextConfig (n + 1) (instructionTable M_tm)) _ ![z', z]]
        intro i a; fin_cases i <;> exact evalOp_eq mem _ _ _ _
  · constructor
    · intro h
      apply zfc_ext H
      intro e
      exact (h e).trans ((exists_nextStepSet H M_tm).choose_spec.2 e).symm
    · rintro rfl e
      exact (exists_nextStepSet H M_tm).choose_spec.2 e

lemma exists_orbit (H : ModelsZFC M mem) {C x₀ F : M}
    (hx₀ : mem x₀ C) (hF : IsFuncModel H F C C) :
    ∃ O : M,
      (∀ z, mem z O ↔
        ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet H F y) A) → mem z A) := by
  let φO : SetTheorySemiproposition 1 :=
    “z. ∀ A, (&0 ∈ A ∧ ∀ y ∈ A, ∀ v, !(Rewriting.emb value.dfn) v &1 y → v ∈ A) → z ∈ A”
  let eO : ℕ → M := fun k => if k = 0 then x₀ else F
  obtain ⟨O, hO⟩ := zfc_sep H φO eO C
  have hOspec : ∀ z, mem z O ↔
      ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet H F y) A) → mem z A := by
    intro z
    have hφO : evalForm Eq mem ![z] eO φO ↔
        ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet H F y) A) → mem z A := by
      dsimp only [φO]
      apply forall_congr'; intro A
      rw [eval_imply, evalOp_mem]
      refine imp_congr (and_congr (evalOp_mem mem _ _ _ _) ?_) Iff.rfl
      rw [eval_ballMem]
      apply forall_congr'; intro y; apply imp_congr Iff.rfl
      change (∀ v, evalForm Eq mem (v :> y :> A :> ![z]) eO _) ↔ _
      have hv : ∀ v, evalForm Eq mem (v :> y :> A :> ![z]) eO
          ((Rewriting.emb value.dfn ⇜ ![#0, &1, #1]) 🡒 “#0 ∈ #2”) ↔
          (v = valueSet H F y → mem v A) := fun v => by
        rw [eval_imply, eval_subst, eval_emb, evalOp_mem]
        have hb : (fun i : Fin 3 => evalTerm (v :> y :> A :> ![z]) eO
            (((#0 : Semiterm ℒₛₑₜ ℕ 4) :> &1 :> #1 :> ![]) i)) = ![v, F, y] := by
          funext i; fin_cases i <;> rfl
        rw [hb]; exact imp_congr (eval_value_dfn H v F y) Iff.rfl
      simp only [hv, forall_eq]
    refine (hO z).trans ?_
    rw [hφO]
    exact ⟨And.right, fun h => ⟨h C ⟨hx₀, fun y hy => (valueSet_mem_codomain H hF hy).1⟩, h⟩⟩
  exact ⟨O, hOspec⟩
lemma eval_orbit (H : ModelsZFC M mem) {C x₀ F O : M}
    (hF : IsFuncModel H F C C)
    (hO : ∀ z, mem z O ↔
      ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet H F y) A) → mem z A)
    (X : M) :
    evalForm Eq mem ![X, F, x₀] Empty.elim orbit ↔ X = O := by
  unfold orbit
  trans (True ∧ ∀ z, mem z X ↔ ∀ A, (mem x₀ A ∧ ∀ y, mem y A → mem (valueSet H F y) A) → mem z A)
  · refine and_congr ?_ ?_
    · rw [evalNested mem ![X, F, x₀] Empty.elim IsFunction.dfn _ ![F]]
      · exact iff_true_intro ((eval_IsFunction_dfn H F).mpr ⟨C, C, hF⟩)
      · intro i a; fin_cases i; exact evalOp_eq mem _ _ _ _
    · apply forall_congr'; intro z
      rw [eval_iff]
      refine iff_congr ?_ ?_
      · exact evalF_mem mem (z :> ![X, F, x₀]) Empty.elim _ _ z X
          (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
      · apply forall_congr'; intro A
        rw [eval_imply]
        let bA := A :> z :> ![X, F, x₀]
        refine imp_congr (and_congr ?_ ?_) ?_
        · exact evalF_mem mem bA Empty.elim _ _ x₀ A
            (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
        · rw [evalF_ball mem bA Empty.elim _ _ A (fun _ => evalOp_eq mem _ _ _ _)]
          apply forall_congr'; intro y; apply imp_congr Iff.rfl
          exact evalF_mem mem (y :> A :> bA) Empty.elim _ _ (valueSet H F y) A
            (fun v => by
              rw [evalNestedFn mem v (y :> A :> bA) Empty.elim value.dfn _ ![F, y]]
              · exact eval_value_dfn H v F y
              · intro i a; fin_cases i <;> exact evalOp_eq mem _ _ _ _)
            (fun _ => evalOp_eq mem _ _ _ _)
        · exact evalF_mem mem bA Empty.elim _ _ z A
            (fun _ => evalOp_eq mem _ _ _ _) (fun _ => evalOp_eq mem _ _ _ _)
  · simp only [true_and]
    constructor
    · intro h
      apply zfc_ext H
      intro z
      exact (h z).trans (hO z).symm
    · rintro rfl z
      exact hO z

end ZFCModel
end Orbit
-- Credit: @GusEllerm for the model semantics, orbit evaluation and table lookup in refs/30.
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
namespace Orbit
variable {M : Type} {mem : M → M → Prop}
structure Safe (H : ModelsZFC M mem) {n : ℕ} [NeZero n]
    (T : Machine (Fin 2) (Fin n)) (O : M) : Prop where
  start : mem (initialConfigSet H) O
  valid : ∀ z, mem z O → mem z (configSetVal H (n+1))
  closed : ∀ z, mem z O → mem (valueSet H (nextStepSet H T) z) O
  avoids : ∀ p, mem p (integersSet H) → ∀ g,
    mem g (functionSet H (numeralSet H 2) (integersSet H)) →
    ¬ mem (kpairSet H (numeralSet H n) (kpairSet H p g)) O

theorem safe_of_not_halts (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n))
    (hn : ¬ ModelsSentence M mem (halts M_tm)) : ∃ O, Safe H M_tm O := by
  let C := configSetVal H (n + 1)
  let x₀ := initialConfigSet H
  let F := nextStepSet H M_tm
  have hx₀ : mem x₀ C := initialConfigSet_mem H n
  have hF : IsFuncModel H F C C := nextStepSet_isFunc H M_tm
  obtain ⟨O, hOspec⟩ := exists_orbit H hx₀ hF
  have hZ : ∀ {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim (integers.nestFormulaeFunc ![]) ↔
      x = integersSet H := fun b x => by
    rw [evalNestedFn mem x b Empty.elim integers _ ![]]
    · exact eval_integers H x
    · intro j; exact j.elim0
  have hnum : ∀ (r : ℕ) {k} (b : Fin k → M) x, evalForm Eq mem (x :> b) Empty.elim ((numeral r).nestFormulaeFunc ![]) ↔
      x = numeralSet H r := fun r {_} b x => by
    rw [evalNestedFn mem x b Empty.elim (numeral r) _ ![]]
    · exact eval_numeral H r x
    · intro j; exact j.elim0
  have hFdfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim ((nextStep (n + 1) (instructionTable M_tm)).nestFormulaeFunc ![]) ↔
        x = F := fun b x => by
    rw [evalNestedFn mem x b Empty.elim (nextStep (n + 1) (instructionTable M_tm)) _ ![]]
    · exact eval_nextStep H M_tm x
    · intro j; exact j.elim0
  have hx₀dfn : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim (initialConfig.nestFormulaeFunc ![]) ↔ x = x₀ := fun b x => by
    rw [evalNestedFn mem x b Empty.elim initialConfig _ ![]]
    · exact eval_initialConfig H x
    · intro j; exact j.elim0
  have hTapeSet : ∀ {k} (b : Fin k → M) x,
      evalForm Eq mem (x :> b) Empty.elim
        (function.dfn.nestFormulaeFunc ![(numeral 2).nestFormulaeFunc ![], integers.nestFormulaeFunc ![]]) ↔
        x = functionSet H (numeralSet H 2) (integersSet H) := fun b x => by
    rw [evalNestedFn mem x b Empty.elim function.dfn _
      ![numeralSet H 2, integersSet H]]
    · exact eval_function_dfn H x _ _
    · intro i a; fin_cases i
      · exact hnum 2 b a
      · exact hZ b a
  have hHalts : ModelsSentence M mem (halts M_tm) ↔
      ∃ m, mem m (integersSet H) ∧
        ∃ g, mem g (functionSet H (numeralSet H 2) (integersSet H)) ∧
          mem (kpairSet H (numeralSet H n) (kpairSet H m g)) O := by
    unfold ModelsSentence halts
    rw [evalF_bexs mem Fin.elim0 Empty.elim _ _ (integersSet H) (fun x => hZ _ x)]
    apply exists_congr; intro m; apply and_congr_right; intro _
    rw [evalF_bexs mem (m :> integersSet H :> Fin.elim0) Empty.elim _ _
      (functionSet H (numeralSet H 2) (integersSet H)) (fun x => hTapeSet _ x)]
    apply exists_congr; intro g; apply and_congr_right; intro _
    let b := g :> functionSet H (numeralSet H 2) (integersSet H) :> m :> integersSet H :> Fin.elim0
    exact evalF_mem mem b Empty.elim _ _
      (kpairSet H (numeralSet H n) (kpairSet H m g)) O
      (fun k => by
        rw [evalNestedFn mem k b Empty.elim kpair.dfn _
          ![numeralSet H n, kpairSet H m g]]
        · exact eval_kpair_dfn H k _ _
        · intro i a; fin_cases i
          · exact hnum n b a
          · change evalForm Eq mem (a :> b) Empty.elim (kpair.dfn.nestFormulaeFunc ![“#0 = #3”, “#0 = #1”]) ↔ _
            rw [evalNestedFn mem a b Empty.elim kpair.dfn _ ![m, g]]
            · exact eval_kpair_dfn H a m g
            · intro j c; fin_cases j <;> exact evalOp_eq mem _ _ _ _)
      (fun X => by
        rw [evalNestedFn mem X (_ :> b) Empty.elim orbit _ ![F, x₀]]
        · exact eval_orbit H hF hOspec X
        · intro i a; fin_cases i
          · exact hFdfn (_ :> b) a
          · exact hx₀dfn (_ :> b) a)
  refine ⟨O, ?_, ?_, ?_, ?_⟩
  · exact (hOspec _).mpr fun _ h => h.1
  · exact fun z hz => (hOspec z).mp hz C ⟨hx₀, fun _ hy => (valueSet_mem_codomain H hF hy).1⟩
  · exact fun z hz => (hOspec _).mpr fun A h => h.2 z ((hOspec z).mp hz A h)
  · exact fun p hp g hg hm => hn (hHalts.mpr ⟨p,hp,g,hg,hm⟩)

lemma exact_row (H : ModelsZFC M mem)
    {n : ℕ} [NeZero n] (M_tm : Machine (Fin 2) (Fin n)) (qf : Fin n) (sf : Fin 2) :
    let out := transitionCode M_tm qf sf
    valueSet H (instructionTableSet H M_tm)
      (kpairSet H (numeralSet H qf.val) (numeralSet H sf.val)) =
    kpairSet H (numeralSet H out.1)
      (kpairSet H (numeralSet H out.2.1) (numeralSet H out.2.2)) := by
  intro out
  have hmem_iff : ∀ k, mem k (instructionTableSet H M_tm) ↔
      (∃ (q₁ : Fin n) (s₁ : Fin 2),
        let out := transitionCode M_tm q₁ s₁
        k = transitionEntryVal H q₁.val s₁.val out.1 out.2.1 out.2.2) ∨
      (∃ s₁ : Fin 2, k = transitionEntryVal H n s₁.val n s₁.val (directionCode none)) := by
    intro k
    unfold instructionTableSet transitionEntryVals
    rw [mem_finiteSetVal H, List.mem_append, List.mem_flatten]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨l, hl, hkl⟩
        obtain ⟨q₁, rfl⟩ := List.mem_ofFn.mp hl
        obtain ⟨s₁, rfl⟩ := List.mem_ofFn.mp hkl
        exact ⟨q₁, s₁, rfl⟩
      · rintro ⟨q₁, s₁, rfl⟩
        exact ⟨_, List.mem_ofFn.mpr ⟨q₁, rfl⟩, List.mem_ofFn.mpr ⟨s₁, rfl⟩⟩
    · simp only [List.mem_ofFn, eq_comm]
  apply valueSet_eq_of_unique H
  · exact (hmem_iff _).mpr (Or.inl ⟨qf, sf, rfl⟩)
  · intro y' hy'
    rcases (hmem_iff _).mp hy' with ⟨q₁, s₁, heq⟩ | ⟨s₁, heq⟩
    · have ⟨hl, hr⟩ := kpairSet_inj H heq
      have ⟨hq1, hs1⟩ := kpairSet_inj H hl
      have hqeq : q₁ = qf := Fin.ext (numeralSet_inj H hq1).symm
      have hseq : s₁ = sf := Fin.ext (numeralSet_inj H hs1).symm
      subst hqeq; subst hseq
      exact hr
    · have ⟨hl, _⟩ := kpairSet_inj H heq
      have ⟨hq1, _⟩ := kpairSet_inj H hl
      have := numeralSet_inj H hq1
      omega
end Orbit
/- Native transition interface. Adapted from @GusEllerm's nextConfig_existsUnique. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14
namespace Orbit
variable {M : Type} {mem : M → M → Prop}
noncomputable def pack (H : ModelsZFC M mem) (q : ℕ) (p g : M) :=
  kpairSet H (numeralSet H q) (kpairSet H p g)
noncomputable def move (H : ModelsZFC M mem) (p : M) (d : ℕ) :=
  if d = 0 then integerPredSet H p else if d = 1 then p else integerSuccSet H p
variable {H : ModelsZFC M mem} {n : ℕ} [NeZero n] {T : Machine (Fin 2) (Fin n)} {O : M}

theorem Safe.step (h : Safe H T O) (q : Fin n) (a : Fin 2) {p g g' : M}
    (hz : mem (pack H q.val p g) O)
    (hr : valueSet H g p = numeralSet H a.val)
    (hp : mem p (integersSet H))
    (hg' : IsFuncModel H g' (integersSet H) (numeralSet H 2))
    (hw : valueSet H g' p = numeralSet H (transitionCode T q a).2.1)
    (ho : ∀ k, mem k (integersSet H) → k ≠ p → valueSet H g' k = valueSet H g k) :
    let t := transitionCode T q a
    t.1 < n ∧ mem (pack H t.1 (move H p t.2.2) g') O := by
  intro t
  obtain ⟨hq,_,hd⟩ := transitionCode_bounds T q a
  let z := pack H q.val p g
  let p' := move H p t.2.2
  let z' := pack H t.1 p' g'
  have hp' : mem p' (integersSet H) := by
    unfold p' move
    split_ifs
    · exact integerPredSet_mem H p
    · exact hp
    · exact integerSuccSet_mem H p
  have hg := (mem_functionSet H _ _ _).mpr hg'
  have hv := h.valid z hz
  have hv' : mem z' (configSetVal H (n+1)) :=
    (mem_prodSet H _ _ _).mpr ⟨_,(mem_numeralSet_iff H _ _).mpr ⟨_,hq,rfl⟩,_,
      (mem_prodSet H _ _ _).mpr ⟨_,hp',_,hg,rfl⟩,rfl⟩
  have he : evalForm Eq mem ![z',z] Empty.elim (nextConfig (n+1) (instructionTable T)) := by
    refine (eval_nextConfig H T _ _).mpr ⟨hv,hv',?_⟩
    simp only [z,z',pack,pi1Set_kpair,pi2Set_kpair,hr,exact_row]
    refine ⟨rfl,?_,hw,ho⟩
    change t.2.2 < 3 at hd
    have casesD : t.2.2 = 0 ∨ t.2.2 = 1 ∨ t.2.2 = 2 := by omega
    unfold p' move
    rcases casesD with e|e|e
    · exact Or.inl ⟨congrArg (numeralSet H) e, by rw [e]; rfl⟩
    · exact Or.inr (Or.inl ⟨congrArg (numeralSet H) e, by rw [e]; rfl⟩)
    · exact Or.inr (Or.inr ⟨congrArg (numeralSet H) e, by rw [e]; rfl⟩)
  have edge : mem (kpairSet H z z') (nextStepSet H T) :=
    ((exists_nextStepSet H T).choose_spec.2 _).mpr ⟨z,hv,z',hv',rfl,he⟩
  have hf := nextStepSet_isFunc H T
  have eq := (hf.2 z hv).unique (valueSet_mem_codomain H hf hv).2 edge
  have hz' : mem z' O := eq ▸ h.closed z hz
  suffices t.1 ≠ n from ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) this,hz'⟩
  intro e
  change mem (pack H t.1 p' g') O at hz'
  rw [e] at hz'
  exact h.avoids p' hp' g' hg hz'
end Orbit
end

section
-- ShiftBase
/- Comparison of the Orbit and C14Cert semantics. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Orbit RegArithmetic C14Cert
namespace Shift
variable {V ξ : Type} {m : V → V → Prop}
lemma term {n} (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose e ε t = evalTerm e ε t := by
  cases t with
  | bvar i => exact tv_bvar e ε i
  | fvar x => exact tv_fvar e ε x
  | func f _ => exact f.elim

lemma ev (m : V → V → Prop) {n} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose m e ε φ ↔ evalForm Eq m e ε φ := by
  induction φ with
  | verum => exact ev_verum m e ε
  | falsum => exact ev_falsum m e ε
  | rel r v => cases r <;> simp only [ev_rel_eq,ev_rel_mem,term,evalForm]
  | nrel r v => cases r <;> simp only [ev_nrel_eq,ev_nrel_mem,term,evalForm]
  | and _ _ i j => exact (ev_and m e ε _ _).trans (and_congr (i e) (j e))
  | or _ _ i j => exact (ev_or m e ε _ _).trans (or_congr (i e) (j e))
  | all _ i => exact (ev_all m e ε _).trans (forall_congr' fun x => i (x :> e))
  | exs _ i => exact (ev_exs m e ε _).trans (exists_congr fun x => i (x :> e))

variable (H : ModelsZFC V m) (h : Z V m)
include H in
lemma zf : Z V m := fun φ hφ => (ev m _ _ φ).mpr (H φ (Or.inl hφ))

lemma omega_iff (x : V) : m x (ωSet H) ↔ Nn m x := by
  rw [mem_ωSet H x]
  constructor
  · intro hx I he hs
    exact hx I ⟨he _ (not_mem_emptySet H), fun y hy => hs y _ hy fun z =>
      (mem_succSet H y z).trans or_comm⟩
  · intro hx I hI
    apply hx I
    · intro a ha
      have ea : a = emptySet H := zfc_ext H fun z => iff_of_false (ha z) (not_mem_emptySet H z)
      exact ea.symm ▸ hI.1
    · intro a b ha hb
      have eb : b = succSet H a := zfc_ext H fun z => (hb z).trans (or_comm.trans (mem_succSet H a z).symm)
      exact eb.symm ▸ hI.2 a ha

lemma wmem (x : Wn m) : m x.val (ωSet H) := (omega_iff H _).mpr x.property
lemma zero : (zo h).val = numeralSet H 0 :=
  zfc_ext H fun z => iff_of_false ((zo_iff h _).mp rfl z) (not_mem_emptySet H z)
lemma succ (x : Wn m) : (zs h x).val = succSet H x.val :=
  zfc_ext H fun z => ((zs_iff h _ x).mp rfl z).trans (or_comm.trans (mem_succSet H _ z).symm)
lemma casesW (x : Wn m) : x = zo h ∨ ∃ y, x = zs h y := by
  let := sr h
  rcases (arW h).cs x with e|⟨y,e⟩
  · exact Or.inl e
  · exact Or.inr ⟨y,e.trans (zs_eq h y).symm⟩
end Shift
end

section
-- ShiftPos
/- Signed coordinates, with no external recursion on internal naturals. -/
open Orbit RegArithmetic
namespace Shift
noncomputable section
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
def tag (i : ℕ) (x : Wn m) := kpairSet H (numeralSet H i) x.val
def Pos (a b : Wn m) (p : V) : Prop :=
  (∃ x, a = zadd h b x ∧ p = tag H 0 x) ∨
  (∃ x, b = zs h (zadd h a x) ∧ p = tag H 1 x)
lemma total (a b : Wn m) : ∃ p, Pos H h a b p := by
  let := sr h
  rcases (arW h).tt b a with ⟨x,e⟩|⟨x,e⟩
  · exact ⟨_,Or.inl ⟨x,e,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨x,e.trans (zs_eq h _).symm,rfl⟩⟩
lemma unique {a b p q} (u : Pos H h a b p) (v : Pos H h a b q) : p = q := by
  let := sr h
  have bad : ∀ x y, a = zadd h b x → b = zs h (zadd h a y) → False := by
    intro x y ex ey
    have eq : b + 0 = b + (x+y+1) := by
      calc
        b + 0 = b := add_zero _
        _ = (b+x)+y+1 := by rw [← show a = b+x from ex]; exact ey.trans (zs_eq h _)
        _ = _ := by ac_rfl
    exact (arW h).ne _ ((arW h).ca' eq).symm
  rcases u with ⟨x,ex,rfl⟩|⟨x,ex,rfl⟩ <;> rcases v with ⟨y,ey,rfl⟩|⟨y,ey,rfl⟩
  · exact congrArg (tag H 0) ((arW h).ca' (c := b) (ex.symm.trans ey))
  · exact (bad x y ex ey).elim
  · exact (bad y x ey ex).elim
  · exact congrArg (tag H 1) ((arW h).ca' (c := a) (zs_inj h (ex.symm.trans ey)))
def pos (a b : Wn m) := (total H h a b).choose
lemma spec (a b : Wn m) : Pos H h a b (pos H h a b) := (total H h a b).choose_spec
lemma valid (a b : Wn m) : m (pos H h a b) (integersSet H) := by
  apply (mem_integersSet_iff H _).mpr
  rcases spec H h a b with ⟨x,_,e⟩|⟨x,_,e⟩
  · exact ⟨_,wmem H x,Or.inl e⟩
  · exact ⟨_,wmem H x,Or.inr e⟩
lemma diag (a b : Wn m) : pos H h (zs h a) (zs h b) = pos H h a b := by
  apply unique H h (spec H h _ _)
  rcases spec H h a b with ⟨x,e,f⟩|⟨x,e,f⟩
  · exact Or.inl ⟨x,by rw [zs_add,e],f⟩
  · exact Or.inr ⟨x,by rw [zs_add,e],f⟩
lemma right (a b : Wn m) : pos H h (zs h a) b = integerSuccSet H (pos H h a b) := by
  apply unique H h (spec H h _ _)
  rcases spec H h a b with ⟨x,e,f⟩|⟨x,e,f⟩
  · refine Or.inl ⟨zs h x,by rw [zadd_s,e],?_⟩
    rw [f]; unfold tag; rw [integerSuccSet_zero H (wmem H x),succ H h]
  · rcases casesW h x with rfl|⟨y,rfl⟩
    · refine Or.inl ⟨zo h,by rw [zadd_o] at e; rw [zadd_o,e],?_⟩
      rw [f]; unfold tag; rw [zero H h,integerSuccSet_one_zero]; rfl
    · refine Or.inr ⟨y,by rw [zadd_s] at e; rw [zs_add,e],?_⟩
      rw [f]; unfold tag; rw [succ H h,integerSuccSet_one_succ H (wmem H y)]
lemma left (a b : Wn m) : pos H h a (zs h b) = integerPredSet H (pos H h a b) := by
  apply integerSuccSet_inj H (valid H h _ _) (integerPredSet_mem H _)
  rw [← right H h,diag,integerSuccSet_integerPredSet H (valid H h _ _)]
lemma balance {a b c d : Wn m} (e : pos H h a b = pos H h c d) :
    zadd h a d = zadd h c b := by
  let := sr h
  have u := spec H h a b
  rw [e] at u
  rcases u with ⟨x,ex,fx⟩|⟨x,ex,fx⟩ <;> rcases spec H h c d with ⟨y,ey,fy⟩|⟨y,ey,fy⟩ <;>
    obtain ⟨hs,hk⟩ := kpairSet_inj H (fx.symm.trans fy)
  · have : x = y := Subtype.ext hk
    subst y; rw [ex,ey]; change b+x+d = d+x+b; ac_rfl
  · exact (Nat.zero_ne_one (numeralSet_inj H hs)).elim
  · exact (Nat.zero_ne_one (numeralSet_inj H hs).symm).elim
  · have : x = y := Subtype.ext hk
    subst y; rw [ex,ey,zs_eq h,zs_eq h]; change a+(c+x+1) = c+(a+x+1); ac_rfl
lemma awayR (a b i : Wn m) : pos H h (zs h (zadd h a i)) b ≠ pos H h a b := by
  let := sr h
  intro e
  have he := (arW h).ca _ _ b (balance H h e)
  exact (arW h).ne i ((arW h).ca' (c:=a) (by rw [add_zero,← add_assoc]; exact (zs_eq h _).symm.trans he))
lemma awayL (a b i : Wn m) : pos H h a (zs h (zadd h b i)) ≠ pos H h a b := by
  let := sr h
  intro e
  have he := (arW h).ca' (c:=a) (balance H h e).symm
  exact (arW h).ne i ((arW h).ca' (c:=b) (by rw [add_zero,← add_assoc]; exact (zs_eq h _).symm.trans he))
end
end Shift
end

section
-- ShiftStack
/- Push and the two internal tape halves. -/
open Orbit RegArithmetic Turing BusyBeaver Constant14
namespace Shift
noncomputable section
open scoped Classical
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
abbrev Stack (m : V → V → Prop) := Wn m → Bool
def push (b : Bool) (r : Stack m) (x : Wn m) :=
  if e : ∃ y, x = zs h y then r e.choose else b
@[simp] lemma push_o (b : Bool) (r : Stack m) : push h b r (zo h) = b := by
  let := sr h
  have no : ¬ ∃ y, zo h = zs h y := by
    rintro ⟨y,e⟩
    exact (arW h).ne y ((zs_eq h y).symm.trans e.symm)
  exact dif_neg no
@[simp] lemma push_s (b : Bool) (r : Stack m) (i : Wn m) : push h b r (zs h i) = r i := by
  have e : ∃ y, zs h i = zs h y := ⟨i,rfl⟩
  unfold push
  rw [dif_pos e,← zs_inj h e.choose_spec]
def bit (b : Bool) : Fin 2 := if b then 1 else 0
def sym (b : Bool) := numeralSet H (bit b).val
def Reads (g : V) (a b : Wn m) (l r : Stack m) : Prop :=
  (∀ i, valueSet H g (pos H h a (zs h (zadd h b i))) = sym H (l i)) ∧
  (∀ i, valueSet H g (pos H h (zadd h a i) b) = sym H (r i))
def Live (O : V) (q : ℕ) (l r : Stack m) : Prop :=
  ∃ a b g, m (pack H q (pos H h a b) g) O ∧
    IsFuncModel H g (integersSet H) (numeralSet H 2) ∧ Reads H h g a b l r
variable {n : ℕ} [NeZero n] {T : Machine (Fin 2) (Fin n)} {O : V}
lemma initial (s : Safe H T O) : Live H h O 0 (fun _ => false) (fun _ => false) := by
  have e : pos H h (zo h) (zo h) = integerZeroSet H := by
    apply unique H h (spec H h _ _)
    refine Or.inl ⟨zo h,(zadd_o h _).symm,?_⟩
    unfold tag; rw [zero H h]; rfl
  refine ⟨zo h,zo h,emptyTapeSet H,by rw [e]; exact s.start,(emptyTapeSet_spec H).1,?_,?_⟩ <;>
    intro i <;> exact (emptyTapeSet_spec H).2 _ (valid H h _ _)
lemma no_halt (s : Safe H T O) {l r} : ¬ Live H h O n l r := by
  rintro ⟨a,b,g,hz,hg,_⟩
  exact s.avoids _ (valid H h a b) g ((mem_functionSet H _ _ _).mpr hg) hz
lemma advance (s : Safe H T O) (q : Fin n) (x : Bool) {a b : Wn m} {g : V} {l r : Stack m}
    (hz : m (pack H q.val (pos H h a b) g) O)
    (hg : IsFuncModel H g (integersSet H) (numeralSet H 2))
    (hr : Reads H h g a b l (push h x r)) :
    let t := transitionCode T q (bit x)
    t.1 < n ∧ ∃ g', m (pack H t.1 (move H (pos H h a b) t.2.2) g') O ∧
      IsFuncModel H g' (integersSet H) (numeralSet H 2) ∧
      valueSet H g' (pos H h a b) = numeralSet H t.2.1 ∧
      (∀ i, valueSet H g' (pos H h a (zs h (zadd h b i))) = sym H (l i)) ∧
      ∀ i, valueSet H g' (pos H h (zs h (zadd h a i)) b) = sym H (r i) := by
  intro t
  have hp := valid H h a b
  have hx := hr.2 (zo h)
  rw [zadd_o,push_o] at hx
  have hw := (transitionCode_bounds T q (bit x)).2.1
  obtain ⟨g',hg',ew,eo⟩ := exists_tapeUpdate H hg hp ((mem_numeralSet_iff H 2 _).mpr ⟨_,hw,rfl⟩)
  obtain ⟨hlt,hm⟩ := s.step q (bit x) hz hx hp hg' ew eo
  refine ⟨hlt,g',hm,hg',ew,fun i => (eo _ (valid H h _ _) (awayL H h a b i)).trans (hr.1 i),?_⟩
  intro i
  rw [eo _ (valid H h _ _) (awayR H h a b i)]
  have hi := hr.2 (zs h i)
  rw [zadd_s,push_s] at hi
  exact hi
lemma step_R (s : Safe H T O) (q : Fin n) (x w : Bool) {l r : Stack m}
    (hw : (transitionCode T q (bit x)).2.1 = (bit w).val)
    (hd : (transitionCode T q (bit x)).2.2 = 2)
    (hl : Live H h O q.val l (push h x r)) :
    (transitionCode T q (bit x)).1 < n ∧
    Live H h O (transitionCode T q (bit x)).1 (push h w l) r := by
  obtain ⟨a,b,g,hz,hg,hr⟩ := hl
  obtain ⟨hlt,g',hm,hg',ew,el,er⟩ := advance H h s q x hz hg hr
  rw [hw] at ew
  rw [hd] at hm
  refine ⟨hlt,zs h a,b,g',by rw [right]; exact hm,hg',?_,?_⟩
  · intro i
    rw [diag]
    rcases casesW h i with rfl|⟨j,rfl⟩
    · rw [zadd_o,push_o]; exact ew
    · rw [zadd_s,push_s]; exact el j
  · intro i; rw [zs_add]; exact er i
lemma step_L (s : Safe H T O) (q : Fin n) (x w y : Bool) {l r : Stack m}
    (hw : (transitionCode T q (bit x)).2.1 = (bit w).val)
    (hd : (transitionCode T q (bit x)).2.2 = 0)
    (hl : Live H h O q.val (push h y l) (push h x r)) :
    (transitionCode T q (bit x)).1 < n ∧
    Live H h O (transitionCode T q (bit x)).1 l (push h y (push h w r)) := by
  obtain ⟨a,b,g,hz,hg,hr⟩ := hl
  obtain ⟨hlt,g',hm,hg',ew,el,er⟩ := advance H h s q x hz hg hr
  rw [hw] at ew
  rw [hd] at hm
  refine ⟨hlt,a,zs h b,g',by rw [left]; exact hm,hg',?_,?_⟩
  · intro i
    have e := el (zs h i)
    rw [push_s,zadd_s] at e
    rw [zs_add]; exact e
  · intro i
    rcases casesW h i with rfl|⟨j,rfl⟩
    · have e := el (zo h)
      rw [push_o,zadd_o] at e
      rw [push_o,zadd_o]; exact e
    · rw [push_s,zadd_s,diag]
      rcases casesW h j with rfl|⟨k,rfl⟩
      · rw [push_o,zadd_o]; exact ew
      · rw [push_s,zadd_s]; exact er k
end
end Shift
end

section
-- Shift
/- Interface to the hypotheses of Inter.H2. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Orbit RegArithmetic C14Cert Turing BusyBeaver Constant14
namespace Shift
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
variable {n : ℕ} [NeZero n] {T : Machine (Fin 2) (Fin n)} {O : V}
lemma split (r : Stack m) : r = push h (r (zo h)) (fun i => r (zs h i)) := by
  funext i
  rcases casesW h i with rfl|⟨j,rfl⟩
  · exact (push_o h _ _).symm
  · exact (push_s h (r (zo h)) (fun i => r (zs h i)) j).symm
lemma continues (s : Safe H T O) (q : Fin n) {l r : Stack m} (hl : Live H h O q.val l r) :
    (transitionCode T q (bit (r (zo h)))).1 < n := by
  rw [split h r] at hl
  obtain ⟨a,b,g,hz,hg,hr⟩ := hl
  exact (advance H h s q _ hz hg hr).1
lemma running (s : Safe H T O) (q : Fin n) {l r : Stack m} (hl : Live H h O q.val l r) :
    ∃ q' stmt, T q (bit (r (zo h))) = some (some q',stmt) := by
  have e := continues H h s q hl
  unfold transitionCode at e
  cases he : T q (bit (r (zo h))) with
  | none => rw [he] at e; exact (Nat.lt_irrefl n e).elim
  | some t =>
    obtain ⟨_|q',stmt⟩ := t
    · rw [he] at e; exact (Nat.lt_irrefl n e).elim
    · exact ⟨q',stmt,rfl⟩
theorem fromInter (T : Machine (Fin 2) (Fin n))
    (hz : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ)
    (hn : exEv.choose m ![] Empty.elim (∼halts T)) :
    ∃ (H : ModelsZFC V m) (O : V), Safe H T O ∧
      Live H (zf H) O 0 (fun _ => false) (fun _ => false) := by
  have H : ModelsZFC V m := fun φ hφ => (ev m ![] Empty.elim φ).mp (hz φ hφ)
  have no : ¬ ModelsSentence V m (halts T) :=
    fun e => (ev_neg m _ _ _).mp hn ((ev m ![] Empty.elim _).mpr e)
  obtain ⟨O,s⟩ := safe_of_not_halts H T no
  exact ⟨H,O,s,initial H (zf H) s⟩
end Shift
end

section
-- ShiftGraph
/- Parameter definability of the head and graph read. -/
open Orbit RegArithmetic
namespace Shift
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
def RP (a b p : V) : Prop :=
  (∃ x, Nn m x ∧ aG m b x a ∧ isP m p (numeralSet H 0) x) ∨
  (∃ x, Nn m x ∧ (∃ c, aG m a x c ∧ sc m b c) ∧ isP m p (numeralSet H 1) x)
lemma pair (p a b : V) : isP m p a b ↔ p = kpairSet H a b :=
  (Z.kp (zf H)).symm.trans ((ev m _ _ _).trans (eval_kpair_dfn H p a b))
lemma add (a b : Wn m) (c : V) : aG m a.val b.val c ↔ c = (zadd h a b).val :=
  ⟨(h.adx a b).choose_spec.2.2 c,fun e => e.symm ▸ (h.adx a b).choose_spec.2.1⟩
lemma next (a : Wn m) (c : V) : sc m c a.val ↔ c = (zs h a).val :=
  ⟨fun hc => sc_uniq h (h.scx a.val).choose_spec hc,fun e => e.symm ▸ (h.scx a.val).choose_spec⟩
lemma rp (a b : Wn m) (p : V) : RP H a.val b.val p ↔ p = pos H h a b := by
  have iffP : RP H a.val b.val p ↔ Pos H h a b p := by
    constructor
    · rintro (⟨x,hx,ha,hp⟩|⟨x,hx,⟨c,hc,hb⟩,hp⟩)
      · exact Or.inl ⟨⟨x,hx⟩,(zadd_iff h _ _ _).mpr ha,(pair H _ _ _).mp hp⟩
      · rw [(add h a ⟨x,hx⟩ c).mp hc] at hb
        exact Or.inr ⟨⟨x,hx⟩,(zs_iff h _ _).mpr hb,(pair H _ _ _).mp hp⟩
    · rintro (⟨x,ha,hp⟩|⟨x,hb,hp⟩)
      · exact Or.inl ⟨x.val,x.property,(zadd_iff h _ _ _).mp ha,(pair H _ _ _).mpr hp⟩
      · exact Or.inr ⟨x.val,x.property,⟨_,(add h a x _).mpr rfl,(zs_iff h _ _).mp hb⟩,(pair H _ _ _).mpr hp⟩
  exact iffP.trans ⟨fun hp => unique H h hp (spec H h a b),fun e => e.symm ▸ spec H h a b⟩
def AtBit (a b g v : V) : Prop :=
  ∃ p u, RP H a b p ∧ isP m u p v ∧ m u g
lemma atBit (a b : Wn m) {g : V} (hg : IsFuncModel H g (integersSet H) (numeralSet H 2)) (v : V) :
    AtBit H a.val b.val g v ↔ valueSet H g (pos H h a b) = v := by
  have hv := (valueSet_mem_codomain H hg (valid H h a b)).2
  constructor
  · rintro ⟨p,u,hp,hu,hu'⟩
    rw [(pair H _ _ _).mp hu,(rp H h a b _).mp hp] at hu'
    exact (hg.2 _ (valid H h a b)).unique hv hu'
  · rintro rfl
    exact ⟨_,_,(rp H h a b _).mpr rfl,(pair H _ _ _).mpr rfl,hv⟩
variable [Nonempty V] {k : ℕ} {a b c d : (Fin k → V) → V}
lemma dfAdd (ha : Tm a) (hb : Tm b) (hc : Tm c) : Df m (fun e => aG m (a e) (b e) (c e)) :=
  un_aG.df3 (p := fun _ m => aG m) ha hb hc
lemma dfRP (ha : Tm a) (hb : Tm b) (hc : Tm c) : Df m (fun e => RP H (a e) (b e) (c e)) := by
  have key : Df m (fun e : Fin 3 → V => RP H (e 0) (e 1) (e 2)) := by
    unfold RP sc
    repeat (first | assumption | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine dfAdd ?_ ?_ ?_ | with_reducible refine Df.nn ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_)
  exact key.sub ![a,b,c] (by intro i; fin_cases i; exact ha; exact hb; exact hc)
lemma dfBit (ha : Tm a) (hb : Tm b) (hc : Tm c) (hd : Tm d) :
    Df m (fun e => AtBit H (a e) (b e) (c e) (d e)) := by
  have key : Df m (fun e : Fin 4 → V => AtBit H (e 0) (e 1) (e 2) (e 3)) := by
    unfold AtBit
    repeat (first | with_reducible exact Tm.v _ | with_reducible refine dfRP H ?_ ?_ ?_ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.ex ?_)
  exact key.sub ![a,b,c,d] (by intro i; fin_cases i; exact ha; exact hb; exact hc; exact hd)
end Shift
end

section
-- ShiftDf
/- Definability of Live for definable stack families. -/
open Orbit RegArithmetic
namespace Shift
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m) {k : ℕ}
def Graph (r : Stack m) (i v : V) := ∃ x : Wn m, x.val = i ∧ sym H (r x) = v
def DS (r : (Fin k → V) → Stack m) :=
  Df m (fun e : Fin (k+2) → V => Graph H (r (fun j => e j.succ.succ)) (e 0) (e 1))
lemma ds_sub {r : (Fin k → V) → Stack m} (d : DS H r) {j}
    (t : (Fin j → V) → Fin k → V) {i v : (Fin j → V) → V}
    (ht : ∀ a, Tm (fun e => t e a)) (hi : Tm i) (hv : Tm v) :
    Df m (fun e => Graph H (r (t e)) (i e) (v e)) := by
  have := (zf H).ne
  unfold DS at d
  exact d.sub (i :> v :> fun a e => t e a) (by
    intro a; cases a using Fin.cases with
    | zero => exact hi
    | succ a => cases a using Fin.cases with
      | zero => exact hv
      | succ b => exact ht b)
def Raw (O : V) (q : ℕ) (l r : Stack m) :=
  ∃ a b g, Nn m a ∧ Nn m b ∧
    (∃ p u z, RP H a b p ∧ isP m u p g ∧ isP m z (numeralSet H q) u ∧ m z O) ∧
    m g (functionSet H (numeralSet H 2) (integersSet H)) ∧
    (∀ i v, Graph H l i v → ∃ c d, aG m b i c ∧ sc m d c ∧ AtBit H a d g v) ∧
    (∀ i v, Graph H r i v → ∃ c, aG m a i c ∧ AtBit H c b g v)
lemma raw (O : V) (q : ℕ) (l r : Stack m) : Raw H O q l r ↔ Live H h O q l r := by
  constructor
  · rintro ⟨a,b,g,ha,hb,⟨p,u,z,hp,hu,hz,hm⟩,hg,hl,hr⟩
    let A : Wn m := ⟨a,ha⟩
    let B : Wn m := ⟨b,hb⟩
    have hf := (mem_functionSet H _ _ _).mp hg
    rw [(pair H _ _ _).mp hz,(pair H _ _ _).mp hu,(rp H h A B p).mp hp] at hm
    refine ⟨A,B,g,hm,hf,?_,?_⟩
    · intro i
      obtain ⟨c,d,hc,hd,e⟩ := hl _ _ ⟨i,rfl,rfl⟩
      rw [(add h B i c).mp hc] at hd
      rw [(next h _ d).mp hd] at e
      exact (atBit H h A _ hf _).mp e
    · intro i
      obtain ⟨c,hc,e⟩ := hr _ _ ⟨i,rfl,rfl⟩
      rw [(add h A i c).mp hc] at e
      exact (atBit H h _ B hf _).mp e
  · rintro ⟨a,b,g,hm,hf,hl,hr⟩
    refine ⟨a.val,b.val,g,a.property,b.property,
      ⟨_,_,_,(rp H h a b _).mpr rfl,(pair H _ _ _).mpr rfl,(pair H _ _ _).mpr rfl,hm⟩,
      (mem_functionSet H _ _ _).mpr hf,?_,?_⟩
    · rintro _ _ ⟨i,rfl,rfl⟩
      exact ⟨_,_,(add h b i _).mpr rfl,(next h _ _).mpr rfl,(atBit H h _ _ hf _).mpr (hl i)⟩
    · rintro _ _ ⟨i,rfl,rfl⟩
      exact ⟨_,(add h a i _).mpr rfl,(atBit H h _ _ hf _).mpr (hr i)⟩
theorem df_live (O : V) (q : ℕ) {l r : (Fin k → V) → Stack m} (dl : DS H l) (dr : DS H r) :
    Df m (fun e => Live H h O q (l e) (r e)) := by
  have := (zf H).ne
  refine Df.of (R := fun e => Raw H O q (l e) (r e)) ?_ (fun e => raw H h O q _ _)
  unfold Raw sc
  repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ |
    with_reducible refine ds_sub H dl _ ?_ ?_ ?_ | with_reducible refine ds_sub H dr _ ?_ ?_ ?_ |
    with_reducible refine dfRP H ?_ ?_ ?_ | with_reducible refine dfBit H ?_ ?_ ?_ ?_ |
    with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine dfAdd ?_ ?_ ?_ |
    with_reducible refine Df.nn ?_ | with_reducible refine Df.mem ?_ ?_ |
    with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ |
    with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.iff ?_ ?_ |
    with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ |
    with_reducible refine Df.ex ?_ | intro)
end Shift
end

section
-- ShiftBlock
/- Constant runs with arbitrary internal lengths. -/
open Orbit RegArithmetic
namespace Shift
noncomputable section
open scoped Classical
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m) {k : ℕ}
def block (n : Wn m) (b : Bool) (r : Stack m) (i : Wn m) :=
  if e : ∃ d, i = zadd h n d then r e.choose else b
lemma block_add (n : Wn m) (b : Bool) (r : Stack m) (d : Wn m) :
    block h n b r (zadd h n d) = r d := by
  let := sr h
  have e : ∃ x, zadd h n d = zadd h n x := ⟨d,rfl⟩
  unfold block
  rw [dif_pos e,← (arW h).ca' (c:=n) e.choose_spec]
lemma block_o (b : Bool) (r : Stack m) : block h (zo h) b r = r := by
  funext i
  simpa only [zo_add] using block_add h (zo h) b r i
lemma block_s (n : Wn m) (b : Bool) (r : Stack m) :
    block h (zs h n) b r = push h b (block h n b r) := by
  let := sr h
  funext i
  rcases casesW h i with rfl|⟨j,rfl⟩
  · rw [push_o]
    apply dif_neg
    rintro ⟨d,e⟩
    rw [zs_add] at e
    exact (arW h).ne _ ((zs_eq h _).symm.trans e.symm)
  · rw [push_s]
    by_cases e : ∃ d, j = zadd h n d
    · obtain ⟨d,rfl⟩ := e
      rw [← zs_add,block_add,block_add]
    · have ne : ¬ ∃ d, zs h j = zadd h (zs h n) d := by
        rintro ⟨d,ed⟩
        rw [zs_add] at ed
        exact e ⟨d,zs_inj h ed⟩
      unfold block; rw [dif_neg ne,dif_neg e]
def DN (n : (Fin k → V) → Wn m) :=
  Df m (fun e : Fin (k+1) → V => (n (fun j => e j.succ)).val = e 0)
lemma ds_const (b : Bool) : DS H (fun _ : Fin k → V => fun _ => b) := by
  have := (zf H).ne
  refine Df.of (Df.and (Df.nn (Tm.v 0)) (Df.eq (Tm.c (sym H b)) (Tm.v 1))) ?_
  intro e
  exact ⟨fun u => ⟨⟨_,u.1⟩,rfl,u.2⟩,fun ⟨x,hx,hv⟩ => ⟨hx ▸ x.property,hv⟩⟩
omit h in
lemma dn_const (n : Wn m) : DN (fun _ : Fin k → V => n) := by
  have : Nonempty V := ⟨n.val⟩
  exact Df.eq (Tm.c n.val) (Tm.v 0)
def arg (j : Fin k) (e : Fin k → V) : Wn m :=
  if hx : Nn m (e j) then ⟨_,hx⟩ else zo h
lemma dn_arg (j : Fin k) : DN (arg h j) := by
  have := h.ne
  refine Df.of (R := fun e : Fin (k+1) → V => (Nn m (e j.succ) ∧ e j.succ = e 0) ∨
    (¬ Nn m (e j.succ) ∧ (zo h).val = e 0)) ?_ ?_
  · exact ((Df.nn (Tm.v _)).and (Df.eq (Tm.v _) (Tm.v _))).or
      ((Df.nn (Tm.v _)).not.and (Df.eq (Tm.c _) (Tm.v _)))
  · intro e
    unfold arg
    by_cases he : Nn m (e j.succ) <;> simp [he]
lemma dn_sub [Nonempty V] {n : (Fin k → V) → Wn m} (d : DN n) {j}
    (t : (Fin j → V) → Fin k → V) {i : (Fin j → V) → V}
    (ht : ∀ a, Tm (fun e => t e a)) (hi : Tm i) :
    Df m (fun e => (n (t e)).val = i e) := by
  unfold DN at d
  exact d.sub (i :> fun a e => t e a) (by
    intro a; cases a using Fin.cases with
    | zero => exact hi
    | succ b => exact ht b)
def runGraph (n : V) (b : Bool) (r : Stack m) (i v : V) :=
  Nn m i ∧ ((∃ d, aG m n d i ∧ Graph H r d v) ∨
    (¬ (∃ d, Nn m d ∧ aG m n d i)) ∧ sym H b = v)
lemma runGraph_iff (n : Wn m) (b : Bool) (r : Stack m) (i v : V) :
    runGraph H n.val b r i v ↔ Graph H (block h n b r) i v := by
  constructor
  · rintro ⟨hi,⟨_,hd,d,rfl,hv⟩|⟨ne,hv⟩⟩
    · exact ⟨_,(add h n d _).mp hd |>.symm,by rw [block_add]; exact hv⟩
    · have e : ¬ ∃ d, (⟨i,hi⟩ : Wn m) = zadd h n d := by
        rintro ⟨d,ed⟩
        exact ne ⟨_,d.property,(zadd_iff h _ _ _).mp ed⟩
      exact ⟨⟨i,hi⟩,rfl,by unfold block; rw [dif_neg e]; exact hv⟩
  · rintro ⟨x,rfl,rfl⟩
    refine ⟨x.property,?_⟩
    by_cases e : ∃ d, x = zadd h n d
    · obtain ⟨d,rfl⟩ := e
      rw [block_add]
      exact Or.inl ⟨_,(add h n d _).mpr rfl,d,rfl,rfl⟩
    · refine Or.inr ⟨?_,by unfold block; rw [dif_neg e]⟩
      rintro ⟨d,hd,ed⟩
      exact e ⟨⟨d,hd⟩,(zadd_iff h _ _ _).mpr ed⟩
theorem ds_block {n : (Fin k → V) → Wn m} {r : (Fin k → V) → Stack m}
    (dn : DN n) (b : Bool) (dr : DS H r) :
    DS H (fun e => block h (n e) b (r e)) := by
  have := h.ne
  refine Df.of (R := fun e : Fin (k+2) → V =>
    ∃ x, (n (fun j => e j.succ.succ)).val = x ∧
    runGraph H x b (r (fun j => e j.succ.succ)) (e 0) (e 1)) ?_ ?_
  · unfold runGraph
    repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ |
      with_reducible refine dn_sub dn _ ?_ ?_ | with_reducible refine ds_sub H dr _ ?_ ?_ ?_ |
      with_reducible refine dfAdd ?_ ?_ ?_ | with_reducible refine Df.nn ?_ |
      with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ |
      with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ |
      with_reducible refine Df.ex ?_ | intro)
  · intro e
    have he := runGraph_iff H h (n (fun j => e j.succ.succ)) b (r (fun j => e j.succ.succ)) (e 0) (e 1)
    constructor
    · rintro ⟨_,rfl,hg⟩; exact he.mp hg
    · exact fun hg => ⟨_,rfl,he.mpr hg⟩
end
end Shift
end

section
-- ShiftInd
/- Model induction on definable internal stack families. -/
open Orbit RegArithmetic
namespace Shift
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
theorem ind {P : Wn m → Prop}
    (d : Df m (fun e : Fin 1 → V => P (arg h 0 e)))
    (base : P (zo h)) (step : ∀ i, P i → P (zs h i)) (i : Wn m) : P i := by
  let f := fun x : V => arg h (0 : Fin 1) ![x]
  have eq : ∀ x : Wn m, f x.val = x := by
    classical
    intro x
    change (if hx : Nn m x.val then (⟨x.val,hx⟩ : Wn m) else zo h) = x
    rw [dif_pos x.property]
  have goal : P (f i.val) := by
    refine h.ind (R := fun x => P (f x)) d ?_ ?_ i.property
    · intro x hx
      have e := ((zo_iff h (⟨x,Nn.zero hx⟩ : Wn m)).mpr hx)
      rw [show x = (zo h).val from congrArg Subtype.val e,eq]
      exact base
    · intro x y hx px hy
      have e := (next h ⟨x,hx⟩ y).mp hy
      rw [e,eq]
      apply step
      exact (eq ⟨x,hx⟩) ▸ px
  rwa [eq] at goal

theorem block_ind (O : V) (q : ℕ) (b : Bool) {l r : Stack m}
    (dl : DS H (fun _ : Fin 1 → V => l)) (dr : DS H (fun _ : Fin 1 → V => r))
    (base : Live H h O q l r)
    (step : ∀ i, Live H h O q (block h i b l) r →
      Live H h O q (push h b (block h i b l)) r) (n : Wn m) :
    Live H h O q (block h n b l) r := by
  refine ind h (P := fun i => Live H h O q (block h i b l) r) ?_ ?_ ?_ n
  · exact df_live H h O q (ds_block H h (dn_arg h 0) b dl) dr
  · rw [block_o]; exact base
  · intro i hi; rw [block_s]; exact step i hi
end Shift
end

section
-- PadBase
namespace Physical
open C14External.K230 (TR TL)

-- The six transitions at the end of the tape, beginning at an all-zero tail.
theorem pad_base {T : Type} {C Z : ℕ → T → T → Prop}
    {put : Bool → T → T} {blank : T}
    (nil : put false blank = blank)
    (zcons : ∀ q b l r, Z q (put b l) r ↔ C q l (put b r))
    (right : ∀ {q b w q'}, TR q b w q' → ∀ l r, C q l (put b r) → C q' (put w l) r)
    (left : ∀ {q b w q'}, TL q b w q' → ∀ l r, C q l (put b r) → Z q' l (put w r))
    (l : T) (h : C 0 l blank) :
    Z 40 (put true l) (put false (put true (put true blank))) := by
  have h1 := right (q := 0) (b := false) (w := true) (q' := 94) (by decide +kernel)
    l blank (by rwa [nil])
  have h2 := right (q := 94) (b := false) (w := false) (q' := 66) (by decide +kernel)
    (put true l) blank (by rwa [nil])
  have h3 := right (q := 66) (b := false) (w := true) (q' := 198) (by decide +kernel)
    (put false (put true l)) blank (by rwa [nil])
  have h4 := left (q := 198) (b := false) (w := true) (q' := 198) (by decide +kernel)
    (put true (put false (put true l))) blank (by rwa [nil])
  have h5 := left (q := 198) (b := true) (w := true) (q' := 113) (by decide +kernel)
    _ _ ((zcons ..).mp h4)
  exact left (q := 113) (b := false) (w := false) (q' := 40) (by decide +kernel)
    _ _ ((zcons ..).mp h5)
end Physical
end

section
-- ShiftTapeBase
open Shift Orbit RegArithmetic
namespace ShiftTape
noncomputable section
open scoped Classical
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m) {k : ℕ}
abbrev S := {r : Stack m // DS H (fun _ : Fin 0 → V => r)}
def chr (X : V) : Stack m := fun i => decide (m i.val X)
lemma castDS {r : (Fin k → V) → Stack m} (d : DS H r) (u : Fin k → V) :
    DS H (fun _ : Fin 0 → V => r u) :=
  ds_sub H d (fun _ => u) (fun _ => Tm.c _) (Tm.v 0) (Tm.v 1)
lemma fixed (r : S H) : DS H (fun _ : Fin k → V => r.val) :=
  ds_sub H r.property (fun _ => Fin.elim0) (fun i => i.elim0) (Tm.v 0) (Tm.v 1)
lemma liftDS {r : (Fin k → V) → Stack m} (d : DS H r) {j}
    (t : (Fin j → V) → Fin k → V) (ht : ∀ a, Tm (fun e => t e a)) :
    DS H (fun e => r (t e)) := by
  refine ds_sub H d (fun e => t (fun a => e a.succ.succ)) ?_ (Tm.v 0) (Tm.v 1)
  intro a
  rcases ht a with ⟨i,hi⟩|⟨x,hx⟩
  · exact Or.inl ⟨i.succ.succ,funext fun e => congrFun hi (fun j => e j.succ.succ)⟩
  · exact Or.inr ⟨x,funext fun e => congrFun hx (fun j => e j.succ.succ)⟩
lemma ds_dec {P : (Fin k → V) → V → Prop}
    (d : Df m (fun e : Fin (k+1) → V => P (fun a => e a.succ) (e 0))) :
    DS H (fun e i => decide (P e i.val)) := by
  have := (zf H).ne
  have dp := d.sub (k:=k+2) ((fun e => e 0) :> fun a e => e a.succ.succ)
    (by intro i; cases i using Fin.cases <;> exact Tm.v _)
  refine Df.of ((Df.nn (Tm.v 0)).and ((dp.and (Df.eq (Tm.c (sym H true)) (Tm.v 1))).or
    (dp.not.and (Df.eq (Tm.c (sym H false)) (Tm.v 1))))) ?_
  intro e
  let p := P (fun a => e a.succ.succ) (e 0)
  change Nn m (e 0) ∧ ((p ∧ _) ∨ (¬p ∧ _)) ↔ _
  constructor
  · rintro ⟨hi,hv⟩
    refine ⟨⟨_,hi⟩,rfl,?_⟩
    change sym H (decide p) = _
    rcases hv with ⟨hp,he⟩|⟨hp,he⟩ <;> simp [hp,he]
  · rintro ⟨i,hi,hv⟩
    refine ⟨hi ▸ i.property,?_⟩
    dsimp only at hv; rw [hi] at hv
    change sym H (decide p) = _ at hv
    by_cases hp : p
    · exact Or.inl ⟨hp,by simpa [hp] using hv⟩
    · exact Or.inr ⟨hp,by simpa [hp] using hv⟩
lemma ds_chr (j : Fin k) : DS H (fun e : Fin k → V => chr (m:=m) (e j)) := by
  have := (zf H).ne
  exact ds_dec H (P := fun e x => m x (e j)) (Df.mem (Tm.v 0) (Tm.v j.succ))
def setStack (X : V) : S H := ⟨chr X,castDS H (ds_chr H (0 : Fin 1)) ![X]⟩
lemma onto (r : S H) : ∃ X, setStack H X = r := by
  have d := ds_sub H r.property (j:=1) (fun _ => Fin.elim0) (fun i => i.elim0)
    (Tm.v 0) (Tm.c (sym H true))
  obtain ⟨X,hX⟩ := (zf H).sep (p:=fun i => Graph H r.val i (sym H true)) d (ωSet H)
  refine ⟨X,Subtype.ext (funext fun i => ?_)⟩
  change decide (m i.val X) = r.val i
  have he : m i.val X ↔ r.val i = true := by
    rw [hX,and_iff_right (wmem H i)]
    constructor
    · rintro ⟨j,hj,hv⟩
      have eq : j = i := Subtype.ext hj
      subst j
      have := numeralSet_inj H hv
      cases e : r.val i <;> simp [e,bit] at this ⊢
    · intro e; exact ⟨i,rfl,by rw [e]⟩
  simp [he]
lemma ds_push (b : Bool) {r : (Fin k → V) → Stack m} (d : DS H r) :
    DS H (fun e => push h b (r e)) := by
  have f := ds_block H h (dn_const (zs h (zo h))) b d
  simpa only [block_s, block_o] using f
lemma ds_tail {r : (Fin k → V) → Stack m} (d : DS H r) :
    DS H (fun e i => r e (zs h i)) := by
  have := h.ne
  refine Df.of (R:=fun e : Fin (k+2) → V => Nn m (e 0) ∧ ∃ y, sc m y (e 0) ∧
    Graph H (r (fun a => e a.succ.succ)) y (e 1)) ?_ ?_
  · unfold sc
    repeat (first | with_reducible exact Tm.v _ | with_reducible refine ds_sub H d _ ?_ ?_ ?_ |
      with_reducible refine Df.nn ?_ | with_reducible refine Df.mem ?_ ?_ |
      with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ |
      with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.iff ?_ ?_ |
      with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | intro)
  · intro e
    constructor
    · rintro ⟨hi,_,hy,y,rfl,hv⟩
      have eq := (zs_iff h y ⟨_,hi⟩).mpr hy
      exact ⟨⟨_,hi⟩,rfl,by dsimp only; rw [←eq]; exact hv⟩
    · rintro ⟨i,hi,hv⟩
      refine ⟨hi ▸ i.property,_,?_,zs h i,rfl,hv⟩
      rw [← hi]; exact (zs_iff h _ _).mp rfl
end
end ShiftTape
end

section
-- ShiftTapePad
open Shift Orbit RegArithmetic
namespace ShiftTape
noncomputable section
open scoped Classical
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m) {k : ℕ}
def blank : S H := ⟨fun _ => false,ds_const H false⟩
def put (b : Bool) (l : S H) : S H := ⟨push h b l.val,ds_push H h b l.property⟩
def rep (n : Wn m) (b : Bool) (l : S H) : S H := ⟨block h n b l.val,ds_block H h (dn_const n) b l.property⟩
lemma nil : put H h false (blank H) = blank H := Subtype.ext (split h (fun _ => false)).symm
lemma rep0 (b l) : rep H h (zo h) b l = l := Subtype.ext (block_o h b _)
lemma repS (n b l) : rep H h (zs h n) b l = put H h b (rep H h n b l) :=
  Subtype.ext (block_s h n b _)
lemma repA (n k : Wn m) (b l) : rep H h (zadd h n k) b l = rep H h n b (rep H h k b l) := by
  apply Subtype.ext
  change block h (zadd h n k) b l.val = block h n b (block h k b l.val)
  funext i
  by_cases e : ∃ d, i = zadd h n d
  · obtain ⟨d,rfl⟩ := e
    rw [block_add]
    by_cases f : ∃ t, d = zadd h k t
    · obtain ⟨t,rfl⟩ := f
      rw [← zadd_assoc,block_add,block_add]
    · have no : ¬ ∃ t, zadd h n d = zadd h (zadd h n k) t := by
        rintro ⟨t,et⟩
        rw [zadd_assoc] at et
        let := sr h
        exact f ⟨t,(arW h).ca' (c:=n) et⟩
      unfold block; rw [dif_neg no,dif_neg f]
  · have no : ¬ ∃ t, i = zadd h (zadd h n k) t := by
      rintro ⟨t,et⟩; rw [zadd_assoc] at et; exact e ⟨_,et⟩
    unfold block; rw [dif_neg no,dif_neg e]

def triple (x : Wn m) := zadd h (zadd h x x) x
def mark (n i : Wn m) : Prop :=
  ∃ x y, n = zs h (zadd h x y) ∧
    (i = zs h (triple h x) ∨ i = zs h (zs h (triple h x)))
def rawMark (n i : V) : Prop :=
  ∃ x y u v w t, Nn m x ∧ Nn m y ∧ aG m x y u ∧ sc m n u ∧ aG m x x v ∧
    aG m v x w ∧ sc m t w ∧ (i = t ∨ sc m i t)
lemma rawMark_iff (n i : Wn m) : rawMark (m:=m) n.val i.val ↔ mark h n i := by
  constructor
  · rintro ⟨x,y,u,v,w,t,hx,hy,hu,hn,hv,hw,ht,hi⟩
    let X : Wn m := ⟨x,hx⟩
    let Y : Wn m := ⟨y,hy⟩
    rw [(Shift.add h X Y _).mp hu] at hn
    rw [(Shift.add h X X _).mp hv] at hw
    rw [(Shift.add h _ X _).mp hw] at ht
    rw [(Shift.next h _ _).mp ht] at hi
    exact ⟨X,Y,(zs_iff h _ _).mpr hn,hi.imp (fun e => Subtype.ext e) (zs_iff h _ _).mpr⟩
  · rintro ⟨x,y,hn,hi⟩
    exact ⟨_,_,_,_,_,_,x.property,y.property,(Shift.add h x y _).mpr rfl,(zs_iff h _ _).mp hn,
      (Shift.add h x x _).mpr rfl,(Shift.add h _ x _).mpr rfl,(Shift.next h _ _).mpr rfl,
      hi.imp (congrArg Subtype.val) (zs_iff h _ _).mp⟩
def pads (n : Wn m) : Stack m := fun i => decide (rawMark (m:=m) n.val i.val)
lemma ds_pad {n : (Fin k → V) → Wn m} (dn : DN n) : DS H (fun e => pads (n e)) := by
  have := (zf H).ne
  apply ds_dec H (P:=fun e i => rawMark (m:=m) (n e).val i)
  refine Df.of (R:=fun e : Fin (k+1) → V => ∃ x, (n (fun j => e j.succ)).val = x ∧ rawMark (m:=m) x (e 0))
    ?_ (fun e => ⟨by rintro ⟨_,rfl,he⟩; exact he,fun he => ⟨_,rfl,he⟩⟩)
  unfold rawMark sc
  repeat (first | with_reducible exact Tm.v _ | with_reducible refine dn_sub dn _ ?_ ?_ |
    with_reducible refine dfAdd ?_ ?_ ?_ | with_reducible refine Df.nn ?_ |
    with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ |
    with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ |
    with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.all ?_ |
    with_reducible refine Df.ex ?_ | intro)
def pad (n : Wn m) : S H := ⟨pads n,ds_pad H (dn_const n)⟩
lemma nz (x : Wn m) : zo h ≠ zs h x := by
  let := sr h
  exact fun e => (arW h).ne x ((zs_eq h x).symm.trans e.symm)
lemma pad0 : pad H (zo h) = blank H := by
  apply Subtype.ext; funext i
  change decide (rawMark (m:=m) (zo h).val i.val) = false
  apply decide_eq_false
  rw [rawMark_iff h]
  rintro ⟨x,y,e,_⟩; exact nz h _ e
lemma tripleS (x : Wn m) : triple h (zs h x) = zs h (zs h (zs h (triple h x))) := by
  simp only [triple,zs_add,zadd_s]
lemma jump (n i : Wn m) : mark h (zs h n) (zs h (zs h (zs h i))) ↔ mark h n i := by
  have si : ∀ a b, zs h a = zs h b ↔ a = b := fun a b => ⟨zs_inj h,congrArg _⟩
  constructor
  · rintro ⟨x,y,e,f⟩
    rcases casesW h x with rfl|⟨x,rfl⟩
    · simp only [triple,zo_add,si] at f
      exact (f.elim (fun u => nz h _ u.symm) (fun u => nz h _ u.symm)).elim
    · rw [zs_add,si] at e
      simp only [tripleS,si] at f
      exact ⟨x,y,e,f⟩
  · rintro ⟨x,y,e,f⟩
    refine ⟨zs h x,y,by rw [zs_add,si]; exact e,?_⟩
    rw [tripleS]
    exact f.imp (congrArg (fun a => zs h (zs h (zs h a)))) (congrArg (fun a => zs h (zs h (zs h a))))
lemma padS (n : Wn m) : pad H (zs h n) = put H h false (put H h true (put H h true (pad H n))) := by
  apply Subtype.ext; funext i
  change pads (zs h n) i = push h false (push h true (push h true (pads n))) i
  rcases casesW h i with rfl|⟨i,rfl⟩
  · rw [push_o]; apply decide_eq_false; rw [rawMark_iff h]
    rintro ⟨x,y,_,e|e⟩ <;> exact nz h _ e
  rw [push_s]
  rcases casesW h i with rfl|⟨i,rfl⟩
  · rw [push_o]; apply decide_eq_true; rw [rawMark_iff h]
    exact ⟨zo h,n,by rw [zo_add],Or.inl (by simp only [triple,zo_add])⟩
  rw [push_s]
  rcases casesW h i with rfl|⟨i,rfl⟩
  · rw [push_o]; apply decide_eq_true; rw [rawMark_iff h]
    exact ⟨zo h,n,by rw [zo_add],Or.inr (by simp only [triple,zo_add])⟩
  rw [push_s]
  unfold pads
  exact decide_eq_decide.mpr ((rawMark_iff h _ _).trans ((jump h n i).trans (rawMark_iff h _ _).symm))
end
end ShiftTape
end

section
-- ShiftTapeStep
open Shift Orbit RegArithmetic Constant14
open C14External.K230 (TR TL nx wr mv)
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1 (exTab)
namespace ShiftTape
set_option maxRecDepth 4000 in
lemma rows : ∀ (q : Fin 230) (b : Bool), transitionCode exTab.choose q (bit b) =
    (nx q.val b,(bit (wr q.val b)).val,if mv q.val b then 2 else 0) := by
  rw [exTab.choose_spec]
  decide +kernel
noncomputable section
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m) {k : ℕ} (O : V)
def C (q : ℕ) (l r : S H) := Live H h O q l.val r.val
def ZZ (q : ℕ) (l r : S H) := Live H h O q (fun i => l.val (zs h i)) (push h (l.val (zo h)) r.val)
lemma zcons (q b l r) : ZZ H h O q (put H h b l) r ↔ C H h O q l (put H h b r) := by
  simp only [ZZ,C,put,push_o,push_s]
lemma dfC (q : ℕ) {l r : (Fin k → V) → S H}
    (dl : DS H (fun e => (l e).val)) (dr : DS H (fun e => (r e).val)) :
    Df m (fun e => C H h O q (l e) (r e)) := df_live H h O q dl dr
lemma dfZ (q : ℕ) {l r : (Fin k → V) → S H}
    (dl : DS H (fun e => (l e).val)) (dr : DS H (fun e => (r e).val)) :
    Df m (fun e => ZZ H h O q (l e) (r e)) := by
  have de : ∀ b, Df m (fun e => (l e).val (zo h) = b) := by
    intro b
    refine Df.of (ds_sub H dl (fun e => e) (fun i => Tm.v i) (Tm.c (zo h).val) (Tm.c (sym H b))) ?_
    intro e
    constructor
    · rintro ⟨i,hi,hv⟩
      have eq : i = zo h := Subtype.ext hi
      subst i
      have hh := numeralSet_inj H hv
      cases u : (l e).val (zo h) <;> cases b <;> simp [u,bit] at hh ⊢
    · intro eq; exact ⟨_,rfl,by rw [eq]⟩
  have d := fun b => (de b).and (df_live H h O q (ds_tail H h dl) (ds_push H h b dr))
  refine Df.of ((d true).or (d false)) ?_
  intro e
  unfold ZZ
  cases u : (l e).val (zo h) <;> simp
variable {O} (s : Safe H exTab.choose O)
include s
lemma right {q b w q'} (t : TR q b w q') (l r) (u : C H h O q l (put H h b r)) :
    C H h O q' (put H h w l) r := by
  obtain ⟨hq,hd,rfl,rfl⟩ := t
  have e := rows ⟨q,hq⟩ b
  have v := (step_R H h s ⟨q,hq⟩ b (wr q b) (l:=l.val) (r:=r.val)
    (by rw [e]) (by rw [e]; exact if_pos hd) u).2
  rw [e] at v
  exact v
lemma left {q b w q'} (t : TL q b w q') (l r) (u : C H h O q l (put H h b r)) :
    ZZ H h O q' l (put H h w r) := by
  obtain ⟨hq,hd,rfl,rfl⟩ := t
  have e := rows ⟨q,hq⟩ b
  change Live H h O q l.val (push h b r.val) at u
  rw [Shift.split h l.val] at u
  have v := (step_L H h s ⟨q,hq⟩ b (wr q b) (l.val (zo h)) (l:=fun i => l.val (zs h i)) (r:=r.val)
    (by rw [e]) (by rw [e]; exact if_neg (by change mv q b ≠ true; simp [hd])) u).2
  rw [e] at v
  exact v
end
end ShiftTape
end

section
-- ShiftTapeScan
/- Internal induction with an arbitrary stack parameter. -/
open Shift Orbit RegArithmetic
open C14External.K230 (TR TL)
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1 (exTab)
namespace ShiftTape
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
lemma inductionS (P : Wn m → S H → Prop)
    (d : Df m (fun e : Fin 2 → V => P (arg h 1 e) (setStack H (e 0))))
    (base : ∀ l, P (zo h) l) (step : ∀ i, (∀ l, P i l) → ∀ l, P (zs h i) l) :
    ∀ n l, P n l := by
  refine Shift.ind h (P:=fun n => ∀ l, P n l) ?_ base step
  refine Df.of (R:=fun e : Fin 1 → V => ∀ X, P (arg h 0 e) (setStack H X)) (Df.all d) ?_
  intro e
  constructor
  · intro f l; obtain ⟨X,rfl⟩ := onto H l; exact f X
  · exact fun f X => f _
lemma rep_last (n b l) : rep H h (zs h n) b l = rep H h n b (put H h b l) := by
  have eq : zs h n = zadd h n (zs h (zo h)) := by rw [zadd_s,zadd_o]
  rw [eq,repA,repS,rep0]
variable {O : V} (s : Safe H exTab.choose O)
include s
lemma scanR {q b w} (t : TR q b w q) (n l r) :
    C H h O q l (rep H h n b r) → C H h O q (rep H h n w l) r := by
  refine inductionS H h (fun i x => C H h O q x (rep H h i b r) →
    C H h O q (rep H h i w x) r) ?_ ?_ ?_ n l
  · apply Df.imp
    · apply dfC
      · exact ds_chr H 0
      · exact ds_block H h (dn_arg h 1) b (fixed H r)
    · apply dfC
      · exact ds_block H h (dn_arg h 1) w (ds_chr H 0)
      · exact fixed H r
  · intro x; rw [rep0,rep0]; exact id
  · intro i ih x u
    rw [repS] at u
    rw [rep_last]
    exact ih _ (right H h s t _ _ u)
lemma scanL {q b w} (t : TL q b w q) (n l r) :
    ZZ H h O q (rep H h n b l) r → ZZ H h O q l (rep H h n w r) := by
  refine inductionS H h (fun i x => ZZ H h O q (rep H h i b l) x →
    ZZ H h O q l (rep H h i w x)) ?_ ?_ ?_ n r
  · apply Df.imp
    · apply dfZ
      · exact ds_block H h (dn_arg h 1) b (fixed H l)
      · exact ds_chr H 0
    · apply dfZ
      · exact fixed H l
      · exact ds_block H h (dn_arg h 1) w (ds_chr H 0)
  · intro x; rw [rep0,rep0]; exact id
  · intro i ih x u
    rw [repS,zcons] at u
    rw [rep_last]
    exact ih _ (left H h s t _ _ u)
end ShiftTape
end

section
-- ShiftTape
/- Concrete internal K230 tape. The carry and return paths follow @bigdegenenergy,
KExternal.carry1/back40 at v = 1. Physical.pad_base supplies the blank window. -/
open Shift Orbit RegArithmetic FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1 (exTab)
namespace ShiftTape
noncomputable section
variable {V : Type} {m : V → V → Prop} (H : ModelsZFC V m) (h : Z V m)
variable {O : V} (s : Safe H exTab.choose O)
include s in
lemma pad_run : ∀ t l, C H h O 0 l (pad H t) →
    ZZ H h O 40 (put H h true l) (pad H (zs h t)) := by
  refine inductionS H h (fun i x => C H h O 0 x (pad H i) →
    ZZ H h O 40 (put H h true x) (pad H (zs h i))) ?_ ?_ ?_
  · apply Df.imp
    · apply dfC
      · exact ds_chr H 0
      · exact ds_pad H (dn_arg h 1)
    · simp only [padS H h]
      apply dfZ
      · exact ds_push H h true (ds_chr H 0)
      · exact ds_push H h false (ds_push H h true (ds_push H h true (ds_pad H (dn_arg h 1))))
  · intro l
    rw [padS H h,pad0 H h]
    exact Physical.pad_base (nil H h) (zcons H h O) (right H h s) (left H h s) l
  · intro i ih l u
    rw [padS H h] at u
    have u1 := right H h s (q:=0) (b:=false) (w:=true) (q':=94) (by decide +kernel) _ _ u
    have u2 := right H h s (q:=94) (b:=true) (w:=false) (q':=0) (by decide +kernel) _ _ u1
    have u3 := right H h s (q:=0) (b:=true) (w:=true) (q':=0) (by decide +kernel) _ _ u2
    have v := ih _ u3
    rw [zcons] at v
    have v1 := left H h s (q:=40) (b:=true) (w:=true) (q':=54) (by decide +kernel) _ _ v
    rw [zcons] at v1
    have v2 := left H h s (q:=54) (b:=true) (w:=true) (q':=54) (by decide +kernel) _ _ v1
    rw [zcons] at v2
    rw [padS H h (zs h i)]
    exact left H h s (q:=54) (b:=false) (w:=false) (q':=40) (by decide +kernel) _ _ v2

def tape (s : Safe H exTab.choose O) : @Physical.Tape (Wn m) (sr h) := by
  letI := sr h
  exact {
    T := S H
    blank := blank H
    put := put H h
    rep := rep H h
    pad := pad H
    C := C H h O
    Z := ZZ H h O
    nil := nil H h
    rep0 := rep0 H h
    repS := fun n b l => by rw [← zs_eq h]; exact repS H h n b l
    repA := repA H h
    pad0 := pad0 H h
    padS := fun n => by rw [← zs_eq h]; exact padS H h n
    zcons := zcons H h O
    right := right H h s
    left := left H h s
    scanR := scanR H h s
    scanL := scanL H h s
    pad_run := fun t l => by rw [← zs_eq h]; exact pad_run H h s t l
    nohalt := fun _ _ u => no_halt H h s u
  }

structure API [CommSemiring (Wn m)] (A : Physical.Tape (Wn m)) where
  Fam : {k : ℕ} → ((Fin k → V) → A.T) → Prop
  start : A.C 0 A.blank A.blank
  fixed : ∀ {k} (x : A.T), Fam (fun _ : Fin k → V => x)
  put : ∀ {k} (b : Bool) {l : (Fin k → V) → A.T}, Fam l → Fam (fun e => A.put b (l e))
  rep : ∀ {k} {n : (Fin k → V) → Wn m} (b : Bool) {l : (Fin k → V) → A.T},
    DN n → Fam l → Fam (fun e => A.rep (n e) b (l e))
  pad : ∀ {k} {n : (Fin k → V) → Wn m}, DN n → Fam (fun e => A.pad (n e))
  live : ∀ {k} (q : ℕ) {l r : (Fin k → V) → A.T}, Fam l → Fam r →
    Df m (fun e => A.C q (l e) (r e))
  back : ∀ {k} (q : ℕ) {l r : (Fin k → V) → A.T}, Fam l → Fam r →
    Df m (fun e => A.Z q (l e) (r e))
  sub : ∀ {k j} {l : (Fin k → V) → A.T}, Fam l → ∀ t : (Fin j → V) → Fin k → V,
    (∀ a, Tm (fun e => t e a)) → Fam (fun e => l (t e))

def api (s : Safe H exTab.choose O) : @API V m (sr h) (tape H h s) := by
  letI := sr h
  exact { 
  Fam := fun l => DS H (fun e => (l e).val)
  start := initial H h s
  fixed := fixed H
  put := fun {k} b {_} d => ds_push H h b d
  rep := fun {k n} b {_} dn d => ds_block H h dn b d
  pad := fun dn => ds_pad H dn
  live := fun {k} q {l r} dl dr => dfC H h O q (l:=l) (r:=r) dl dr
  back := fun {k} q {l r} dl dr => dfZ H h O q (l:=l) (r:=r) dl dr
  sub := fun d t ht => liftDS H d t ht }

theorem fromInter (hz : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ)
    (hn : exEv.choose m ![] Empty.elim (∼Constant14.halts exTab.choose)) :
    ∃ h : Z V m, ∃ A : @Physical.Tape (Wn m) (sr h), Nonempty (@API V m (sr h) A) := by
  obtain ⟨H,O,s,_⟩ := Shift.fromInter exTab.choose hz hn
  exact ⟨zf H,tape H (zf H) s,⟨api H (zf H) s⟩⟩
end
end ShiftTape
end

section
-- ShiftTapeDef
/- Parameter definability of physical register states.
Register layout from @bigdegenenergy via Physical.vr in Representation. -/
open RegArithmetic Shift Physical
namespace ShiftTape
variable {V : Type} {m : V → V → Prop} (h : Z V m)
noncomputable section

/-- Slots 0 and 1 are the padding length and gap. Slots 2 through 10
are in Counter.S.vec order, before the permutation in Physical.vr. -/
def unpack (e : Fin 11 → V) : Counter.S (Wn m) :=
  ⟨arg h 2 e,arg h 3 e,arg h 4 e,arg h 5 e,arg h 6 e,arg h 7 e,arg h 8 e,arg h 9 e,arg h 10 e⟩

section
variable [CommSemiring (Wn m)] (M : Tape (Wn m))

/-- A single observation schema suffices, with no quantifiers over stacks. -/
def Observed : Prop := ∀ p : List Bool, Df m (fun e : Fin 11 → V =>
  A M p (M.rep (arg h 1 e) false (M.put true (sR M (vr (unpack h e)) (arg h 0 e)))))

/-- A compositional sufficient condition for Observed. Only one arity,
one padding family, and one test on the left stack are used. -/
structure Slice where
  F : ((Fin 11 → V) → M.T) → Prop
  pad : F (fun e => M.pad (arg h 0 e))
  one : ∀ b {l}, F l → F (fun e => M.rep 1 b (l e))
  run : ∀ (j : Fin 11) {l}, F l → F (fun e => M.rep (arg h j e) true (l e))
  gap : ∀ {l}, F l → F (fun e => M.rep (arg h 1 e) false (l e))
  test : ∀ {r}, F r → Df m (fun e => M.C 84 (M.put true M.blank) (r e))

def sliceOfAPI (B : API M) : Slice h M where
  F := B.Fam
  pad := B.pad (dn_arg h 0)
  one := fun b {_} d => B.rep b (dn_const 1) d
  run := fun j {_} d => B.rep true (dn_arg h j) d
  gap := fun d => B.rep false (dn_arg h 1) d
  test := fun d => B.live 84 (B.fixed _) d

theorem observed_of_slice (B : Slice h M) : Observed h M := by
  have put : ∀ b {l}, B.F l → B.F (fun e => M.put b (l e)) := by
    intro b l dl
    have eq : ∀ x, M.rep 1 b x = M.put b x := by
      intro x
      simpa only [zero_add,M.rep0] using M.repS 0 b x
    simpa only [eq] using B.one b dl
  have prefFam : ∀ p {l}, B.F l → B.F (fun e => pref M p (l e)) := by
    intro p l dl
    induction p with
    | nil => exact dl
    | cons b p ih => exact put b ih
  intro p
  apply B.test
  apply prefFam
  apply B.gap
  apply put
  unfold vr unpack
  simp only [sR]
  repeat (first | exact B.pad | refine put _ ?_ | refine B.run _ ?_ | refine B.one _ ?_)
end

lemma df_gap (a b : Wn m) :
    Df m (fun e : Fin 11 → V => ∃ d : Wn m, zadd h (arg h 1 e) a = zadd h b d) := by
  have := h.ne
  refine Df.of (R := fun e : Fin 11 → V => ∃ z d u, (arg h 1 e).val = z ∧ Nn m d ∧
    aG m z a.val u ∧ aG m b.val d u) ?_ ?_
  · apply Df.ex; apply Df.ex; apply Df.ex
    refine Df.and (dn_sub (dn_arg h (1 : Fin 11)) (fun e i => e i.succ.succ.succ)
      (fun i => Tm.v _) (Tm.v 2)) ?_
    exact (Df.nn (Tm.v 1)).and ((dfAdd (Tm.v 2) (Tm.c _) (Tm.v 0)).and
      (dfAdd (Tm.c _) (Tm.v 1) (Tm.v 0)))
  · intro e
    constructor
    · rintro ⟨_,d,u,rfl,hd,hu,hv⟩
      exact ⟨⟨d,hd⟩,Subtype.ext (((Shift.add h _ a u).mp hu).symm.trans
        ((Shift.add h b ⟨d,hd⟩ u).mp hv))⟩
    · rintro ⟨d,eq⟩
      exact ⟨_,_,_,rfl,d.property,(Shift.add h _ a _).mpr rfl,
        (Shift.add h b d _).mpr (congrArg Subtype.val eq)⟩

lemma arg_val {k : ℕ} (i : Fin k) (e : Fin k → V) (x : Wn m) (hx : e i = x.val) :
    arg h i e = x := by
  apply Subtype.ext
  unfold arg
  rw [dif_pos (show Nn m (e i) from hx.symm ▸ x.property)]
  exact hx

theorem defined_of_observed (M : @Tape (Wn m) (sr h)) :
    letI := sr h
    Observed h M → Counter.Defined (St M) := by
  let := sr h
  intro obs p
  let R : (Fin 11 → V) → Prop := fun e =>
    (∃ d : Wn m, zadd h (arg h 1 e) (p.length : Wn m) = zadd h 64 d) ∧
    A M p (M.rep (arg h 1 e) false (M.put true (sR M (vr (unpack h e)) (arg h 0 e))))
  have dr : Df m R := (df_gap h _ _).and (obs p)
  refine ⟨fun e => ∃ z t, R (t :> z :> e),?_,?_⟩
  · apply Df.ex; apply Df.ex
    refine dr.of ?_
    intro e
    rw [cons_eta (fun i : Fin 10 => e i.succ),cons_eta e]
  · intro s
    let u := fun i => (s.vec i).val
    have recov (t z : V) : unpack h (t :> z :> u) = s := by
      unfold unpack
      rw [arg_val h 2 _ (s.vec 0) rfl,
        arg_val h 3 _ (s.vec 1) rfl,
        arg_val h 4 _ (s.vec 2) rfl,
        arg_val h 5 _ (s.vec 3) rfl,
        arg_val h 6 _ (s.vec 4) rfl,
        arg_val h 7 _ (s.vec 5) rfl,
        arg_val h 8 _ (s.vec 6) rfl,
        arg_val h 9 _ (s.vec 7) rfl,
        arg_val h 10 _ (s.vec 8) rfl]
      rfl
    constructor
    · rintro ⟨z,t,d,eq,ha⟩
      refine ⟨z.val,t.val,?_⟩
      change R (t.val :> z.val :> u)
      unfold R
      rw [recov,arg_val h 1 _ z rfl,arg_val h 0 _ t rfl]
      exact ⟨⟨d,eq⟩,ha⟩
    · rintro ⟨z,t,hr⟩
      change R (t :> z :> u) at hr
      unfold R at hr
      rw [recov] at hr
      obtain ⟨⟨d,eq⟩,ha⟩ := hr
      exact ⟨arg h 1 (t :> z :> u),arg h 0 (t :> z :> u),d,eq,ha⟩

theorem defined (M : @Tape (Wn m) (sr h)) (B : @API V m (sr h) M) :
    letI := sr h
    Counter.Defined (St M) := by
  let := sr h
  exact defined_of_observed h M (observed_of_slice h M (sliceOfAPI h M B))
end
end ShiftTape
end

section
-- MachineProof
/- Simulation and internal consistency of Glazer's K calculus in every model
    satisfying the negation of halting. -/
namespace Physical
open RegArithmetic
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1

theorem rules {N : Type} [CommSemiring N] {lt : N → N → Prop}
    (M : Tape N) (h : Ar N lt) (start : M.C 0 M.blank M.blank) :
    Counter.Rules (St M) :=
  ⟨St_car M h,St_zero M,sem_I M h,sem_D M h,sem_D0 M h,sem_B M h,sem_K M h,
    halt M,seed M start⟩

theorem machine : Counter.Physical := by
  intro V m H hn h
  let := sr h
  obtain ⟨h',M,⟨api⟩⟩ := ShiftTape.fromInter H hn
  exact ⟨St M,rules M (arW h) api.start,ShiftTape.defined h M api⟩

theorem solved : H2 := Counter.bridge machine
end Physical
end

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H2 := by
  exact Physical.solved
