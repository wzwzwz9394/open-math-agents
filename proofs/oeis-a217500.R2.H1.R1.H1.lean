import OMAReductions.R_oeis_a217500_R2_H1_R1
import Mathlib.Tactic.Eval

-- Step oeis-a217500.R2.H1.R1.H1
-- Credit: @teamwong111

/-!
We can omit the hypothesis on 2p+1. A short sieve leaves twenty exponents.
Sixteen have small divisors of their Mersenne numbers (including data from
FactorDB and GIMPS, all verified below). For the other four,
if M = 2^p - 1 were prime then Fermat would give 3^(2^p) = 9 modulo M.
We compute the left side by p modular squarings.

To limit memory each block has its own lemma. The eval% terms just supply
numerals for the checkpoints. Each transition, including the final inequality,
is checked by kernel reduction.
-/

namespace A217500
open OMA.S_oeis_a217500

def witness (p : ℕ) : ℕ :=
  if p % 5 = 0 then 5 else
  if p % 7 = 0 then 7 else
  if p % 11 = 0 then 11 else
  if p % 13 = 0 then 13 else
  if p % 19 = 0 then 19 else
  if p % 29 = 0 then 29 else
  if p % 31 = 0 then 31 else
  if p % 37 = 0 then 37 else
  if p % 43 = 0 then 43 else
  if p % 59 = 0 then 59 else
  if p % 179 = 0 then 179 else
  1

def Candidate (p : ℕ) : Prop :=
  p = 9011 ∨ p = 15731 ∨ p = 21611 ∨ p = 29363 ∨
  p = 30851 ∨ p = 35531 ∨ p = 44651 ∨ p = 52163 ∨
  p = 60251 ∨ p = 65963 ∨ p = 68171 ∨ p = 71171 ∨
  p = 75011 ∨ p = 101051 ∨ p = 109331 ∨ p = 112163 ∨
  p = 119891 ∨ p = 144611 ∨ p = 254963 ∨ p = 272411

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma candidates : ∀ n : Fin 352, 51 ≤ n.val → f n.val % 8 = 3 →
    f n.val % 3 = 2 →
    (1 < witness (f n.val) ∧ witness (f n.val) < f n.val ∧ witness (f n.val) ∣ f n.val) ∨
    Candidate (f n.val) := by
  unfold Candidate
  decide +kernel

lemma fermat (p : ℕ) (hp : (2^p - 1).Prime) : 3^(2^p) ≡ 9 [MOD 2^p-1] := by
  have : Fact (2^p - 1).Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
  have he : 2^p = (2^p - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  conv_lhs => arg 2; rw [he]
  rw [pow_succ, ZMod.pow_card]
  norm_num

-- Split a square at bit p, using 2^p = 1 modulo M.
def sqr (p m x : ℕ) : ℕ :=
  let y := Nat.mul x x
  Nat.mod (Nat.add (Nat.shiftRight y p) (Nat.land y m)) m

lemma sqr_spec (p x : ℕ) : sqr p (2^p-1) x ≡ x^2 [MOD 2^p-1] := by
  change (((x*x) >>> p) + ((x*x) &&& (2^p-1))) % (2^p-1) ≡ x^2 [MOD 2^p-1]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pow_two]
  exact (Nat.mod_modEq _ _).trans (modEq_mersenne p (x*x)).symm

def block (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => block p m k (sqr p m x)

def Good (p i x : ℕ) : Prop := x ≡ 3^(2^i) [MOD 2^p-1]

lemma start (p : ℕ) : Good p 0 3 := by simp [Good, Nat.ModEq]

lemma advance {p i x y : ℕ} (k : ℕ) (h : Good p i x)
    (e : block p (2^p-1) k x = y) : Good p (i+k) y := by
  subst y
  induction k generalizing i x with
  | zero => exact h
  | succ k ih =>
    rw [block, show i + (k+1) = (i+1) + k by omega]
    apply ih
    unfold Good at *
    rw [pow_succ, pow_mul]
    exact (sqr_spec p x).trans (h.pow 2)

lemma finish {p x : ℕ} (h : Good p p x) (hn : ¬ x ≡ 9 [MOD 2^p-1]) :
    ¬ (2^p-1).Prime := by
  intro hp
  exact hn (Nat.ModEq.trans h (fermat p hp))


lemma factor {p q : ℕ} (h1 : 1 < q) (h2 : q < 2^p-1) (hd : q ∣ 2^p-1) :
    ¬ (2^p-1).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

-- Fermat witness for p = 9011.
def r9011_4500 : ℕ := eval% block 9011 (2^9011-1) 4500 3
set_option maxHeartbeats 1000000 in
lemma h9011_4500 : Good 9011 4500 r9011_4500 :=
  advance 4500 (start 9011) (by decide +kernel)

def r9011_9000 : ℕ := eval% block 9011 (2^9011-1) 4500 r9011_4500
set_option maxHeartbeats 1000000 in
lemma h9011_9000 : Good 9011 9000 r9011_9000 :=
  advance 4500 h9011_4500 (by decide +kernel)

def r9011_9011 : ℕ := eval% block 9011 (2^9011-1) 11 r9011_9000
set_option maxHeartbeats 1000000 in
lemma h9011_9011 : Good 9011 9011 r9011_9011 :=
  advance 11 h9011_9000 (by decide +kernel)

lemma c9011 : ¬ (2^9011-1).Prime := finish h9011_9011 (by decide +kernel)

lemma c15731 : ¬ (2^15731-1).Prime :=
  factor (q := 409007)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c21611 : ¬ (2^21611-1).Prime :=
  factor (q := 43223)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c29363 : ¬ (2^29363-1).Prime :=
  factor (q := 58727)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c30851 : ¬ (2^30851-1).Prime :=
  factor (q := 61703)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c35531 : ¬ (2^35531-1).Prime :=
  factor (q := 631829652191)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c44651 : ¬ (2^44651-1).Prime :=
  factor (q := 89303)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c52163 : ¬ (2^52163-1).Prime :=
  factor (q := 104327)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c60251 : ¬ (2^60251-1).Prime :=
  factor (q := 120503)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c65963 : ¬ (2^65963-1).Prime :=
  factor (q := 131927)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c68171 : ¬ (2^68171-1).Prime :=
  factor (q := 136343)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c71171 : ¬ (2^71171-1).Prime :=
  factor (q := 569369)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c75011 : ¬ (2^75011-1).Prime :=
  factor (q := 309604001929)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c101051 : ¬ (2^101051-1).Prime :=
  factor (q := 94944488071)
    (by decide) (by decide +kernel) (by decide +kernel)

-- Fermat witness for p = 109331.
def r109331_3800 : ℕ := eval% block 109331 (2^109331-1) 3800 3
set_option maxHeartbeats 1000000 in
lemma h109331_3800 : Good 109331 3800 r109331_3800 :=
  advance 3800 (start 109331) (by decide +kernel)

def r109331_7600 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_3800
set_option maxHeartbeats 1000000 in
lemma h109331_7600 : Good 109331 7600 r109331_7600 :=
  advance 3800 h109331_3800 (by decide +kernel)

def r109331_11400 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_7600
set_option maxHeartbeats 1000000 in
lemma h109331_11400 : Good 109331 11400 r109331_11400 :=
  advance 3800 h109331_7600 (by decide +kernel)

def r109331_15200 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_11400
set_option maxHeartbeats 1000000 in
lemma h109331_15200 : Good 109331 15200 r109331_15200 :=
  advance 3800 h109331_11400 (by decide +kernel)

def r109331_19000 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_15200
set_option maxHeartbeats 1000000 in
lemma h109331_19000 : Good 109331 19000 r109331_19000 :=
  advance 3800 h109331_15200 (by decide +kernel)

def r109331_22800 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_19000
set_option maxHeartbeats 1000000 in
lemma h109331_22800 : Good 109331 22800 r109331_22800 :=
  advance 3800 h109331_19000 (by decide +kernel)

def r109331_26600 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_22800
set_option maxHeartbeats 1000000 in
lemma h109331_26600 : Good 109331 26600 r109331_26600 :=
  advance 3800 h109331_22800 (by decide +kernel)

def r109331_30400 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_26600
set_option maxHeartbeats 1000000 in
lemma h109331_30400 : Good 109331 30400 r109331_30400 :=
  advance 3800 h109331_26600 (by decide +kernel)

def r109331_34200 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_30400
set_option maxHeartbeats 1000000 in
lemma h109331_34200 : Good 109331 34200 r109331_34200 :=
  advance 3800 h109331_30400 (by decide +kernel)

def r109331_38000 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_34200
set_option maxHeartbeats 1000000 in
lemma h109331_38000 : Good 109331 38000 r109331_38000 :=
  advance 3800 h109331_34200 (by decide +kernel)

def r109331_41800 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_38000
set_option maxHeartbeats 1000000 in
lemma h109331_41800 : Good 109331 41800 r109331_41800 :=
  advance 3800 h109331_38000 (by decide +kernel)

def r109331_45600 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_41800
set_option maxHeartbeats 1000000 in
lemma h109331_45600 : Good 109331 45600 r109331_45600 :=
  advance 3800 h109331_41800 (by decide +kernel)

def r109331_49400 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_45600
set_option maxHeartbeats 1000000 in
lemma h109331_49400 : Good 109331 49400 r109331_49400 :=
  advance 3800 h109331_45600 (by decide +kernel)

def r109331_53200 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_49400
set_option maxHeartbeats 1000000 in
lemma h109331_53200 : Good 109331 53200 r109331_53200 :=
  advance 3800 h109331_49400 (by decide +kernel)

def r109331_57000 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_53200
set_option maxHeartbeats 1000000 in
lemma h109331_57000 : Good 109331 57000 r109331_57000 :=
  advance 3800 h109331_53200 (by decide +kernel)

def r109331_60800 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_57000
set_option maxHeartbeats 1000000 in
lemma h109331_60800 : Good 109331 60800 r109331_60800 :=
  advance 3800 h109331_57000 (by decide +kernel)

def r109331_64600 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_60800
set_option maxHeartbeats 1000000 in
lemma h109331_64600 : Good 109331 64600 r109331_64600 :=
  advance 3800 h109331_60800 (by decide +kernel)

def r109331_68400 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_64600
set_option maxHeartbeats 1000000 in
lemma h109331_68400 : Good 109331 68400 r109331_68400 :=
  advance 3800 h109331_64600 (by decide +kernel)

def r109331_72200 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_68400
set_option maxHeartbeats 1000000 in
lemma h109331_72200 : Good 109331 72200 r109331_72200 :=
  advance 3800 h109331_68400 (by decide +kernel)

def r109331_76000 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_72200
set_option maxHeartbeats 1000000 in
lemma h109331_76000 : Good 109331 76000 r109331_76000 :=
  advance 3800 h109331_72200 (by decide +kernel)

def r109331_79800 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_76000
set_option maxHeartbeats 1000000 in
lemma h109331_79800 : Good 109331 79800 r109331_79800 :=
  advance 3800 h109331_76000 (by decide +kernel)

def r109331_83600 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_79800
set_option maxHeartbeats 1000000 in
lemma h109331_83600 : Good 109331 83600 r109331_83600 :=
  advance 3800 h109331_79800 (by decide +kernel)

def r109331_87400 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_83600
set_option maxHeartbeats 1000000 in
lemma h109331_87400 : Good 109331 87400 r109331_87400 :=
  advance 3800 h109331_83600 (by decide +kernel)

def r109331_91200 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_87400
set_option maxHeartbeats 1000000 in
lemma h109331_91200 : Good 109331 91200 r109331_91200 :=
  advance 3800 h109331_87400 (by decide +kernel)

def r109331_95000 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_91200
set_option maxHeartbeats 1000000 in
lemma h109331_95000 : Good 109331 95000 r109331_95000 :=
  advance 3800 h109331_91200 (by decide +kernel)

def r109331_98800 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_95000
set_option maxHeartbeats 1000000 in
lemma h109331_98800 : Good 109331 98800 r109331_98800 :=
  advance 3800 h109331_95000 (by decide +kernel)

def r109331_102600 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_98800
set_option maxHeartbeats 1000000 in
lemma h109331_102600 : Good 109331 102600 r109331_102600 :=
  advance 3800 h109331_98800 (by decide +kernel)

def r109331_106400 : ℕ := eval% block 109331 (2^109331-1) 3800 r109331_102600
set_option maxHeartbeats 1000000 in
lemma h109331_106400 : Good 109331 106400 r109331_106400 :=
  advance 3800 h109331_102600 (by decide +kernel)

def r109331_109331 : ℕ := eval% block 109331 (2^109331-1) 2931 r109331_106400
set_option maxHeartbeats 1000000 in
lemma h109331_109331 : Good 109331 109331 r109331_109331 :=
  advance 2931 h109331_106400 (by decide +kernel)

lemma c109331 : ¬ (2^109331-1).Prime := finish h109331_109331 (by decide +kernel)

lemma c112163 : ¬ (2^112163-1).Prime :=
  factor (q := 224327)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma c119891 : ¬ (2^119891-1).Prime :=
  factor (q := 239783)
    (by decide) (by decide +kernel) (by decide +kernel)

-- Fermat witness for p = 144611.
def r144611_2900 : ℕ := eval% block 144611 (2^144611-1) 2900 3
set_option maxHeartbeats 1000000 in
lemma h144611_2900 : Good 144611 2900 r144611_2900 :=
  advance 2900 (start 144611) (by decide +kernel)

def r144611_5800 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_2900
set_option maxHeartbeats 1000000 in
lemma h144611_5800 : Good 144611 5800 r144611_5800 :=
  advance 2900 h144611_2900 (by decide +kernel)

def r144611_8700 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_5800
set_option maxHeartbeats 1000000 in
lemma h144611_8700 : Good 144611 8700 r144611_8700 :=
  advance 2900 h144611_5800 (by decide +kernel)

def r144611_11600 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_8700
set_option maxHeartbeats 1000000 in
lemma h144611_11600 : Good 144611 11600 r144611_11600 :=
  advance 2900 h144611_8700 (by decide +kernel)

def r144611_14500 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_11600
set_option maxHeartbeats 1000000 in
lemma h144611_14500 : Good 144611 14500 r144611_14500 :=
  advance 2900 h144611_11600 (by decide +kernel)

def r144611_17400 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_14500
set_option maxHeartbeats 1000000 in
lemma h144611_17400 : Good 144611 17400 r144611_17400 :=
  advance 2900 h144611_14500 (by decide +kernel)

def r144611_20300 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_17400
set_option maxHeartbeats 1000000 in
lemma h144611_20300 : Good 144611 20300 r144611_20300 :=
  advance 2900 h144611_17400 (by decide +kernel)

def r144611_23200 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_20300
set_option maxHeartbeats 1000000 in
lemma h144611_23200 : Good 144611 23200 r144611_23200 :=
  advance 2900 h144611_20300 (by decide +kernel)

def r144611_26100 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_23200
set_option maxHeartbeats 1000000 in
lemma h144611_26100 : Good 144611 26100 r144611_26100 :=
  advance 2900 h144611_23200 (by decide +kernel)

def r144611_29000 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_26100
set_option maxHeartbeats 1000000 in
lemma h144611_29000 : Good 144611 29000 r144611_29000 :=
  advance 2900 h144611_26100 (by decide +kernel)

def r144611_31900 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_29000
set_option maxHeartbeats 1000000 in
lemma h144611_31900 : Good 144611 31900 r144611_31900 :=
  advance 2900 h144611_29000 (by decide +kernel)

def r144611_34800 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_31900
set_option maxHeartbeats 1000000 in
lemma h144611_34800 : Good 144611 34800 r144611_34800 :=
  advance 2900 h144611_31900 (by decide +kernel)

def r144611_37700 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_34800
set_option maxHeartbeats 1000000 in
lemma h144611_37700 : Good 144611 37700 r144611_37700 :=
  advance 2900 h144611_34800 (by decide +kernel)

def r144611_40600 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_37700
set_option maxHeartbeats 1000000 in
lemma h144611_40600 : Good 144611 40600 r144611_40600 :=
  advance 2900 h144611_37700 (by decide +kernel)

def r144611_43500 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_40600
set_option maxHeartbeats 1000000 in
lemma h144611_43500 : Good 144611 43500 r144611_43500 :=
  advance 2900 h144611_40600 (by decide +kernel)

def r144611_46400 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_43500
set_option maxHeartbeats 1000000 in
lemma h144611_46400 : Good 144611 46400 r144611_46400 :=
  advance 2900 h144611_43500 (by decide +kernel)

def r144611_49300 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_46400
set_option maxHeartbeats 1000000 in
lemma h144611_49300 : Good 144611 49300 r144611_49300 :=
  advance 2900 h144611_46400 (by decide +kernel)

def r144611_52200 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_49300
set_option maxHeartbeats 1000000 in
lemma h144611_52200 : Good 144611 52200 r144611_52200 :=
  advance 2900 h144611_49300 (by decide +kernel)

def r144611_55100 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_52200
set_option maxHeartbeats 1000000 in
lemma h144611_55100 : Good 144611 55100 r144611_55100 :=
  advance 2900 h144611_52200 (by decide +kernel)

def r144611_58000 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_55100
set_option maxHeartbeats 1000000 in
lemma h144611_58000 : Good 144611 58000 r144611_58000 :=
  advance 2900 h144611_55100 (by decide +kernel)

def r144611_60900 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_58000
set_option maxHeartbeats 1000000 in
lemma h144611_60900 : Good 144611 60900 r144611_60900 :=
  advance 2900 h144611_58000 (by decide +kernel)

def r144611_63800 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_60900
set_option maxHeartbeats 1000000 in
lemma h144611_63800 : Good 144611 63800 r144611_63800 :=
  advance 2900 h144611_60900 (by decide +kernel)

def r144611_66700 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_63800
set_option maxHeartbeats 1000000 in
lemma h144611_66700 : Good 144611 66700 r144611_66700 :=
  advance 2900 h144611_63800 (by decide +kernel)

def r144611_69600 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_66700
set_option maxHeartbeats 1000000 in
lemma h144611_69600 : Good 144611 69600 r144611_69600 :=
  advance 2900 h144611_66700 (by decide +kernel)

def r144611_72500 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_69600
set_option maxHeartbeats 1000000 in
lemma h144611_72500 : Good 144611 72500 r144611_72500 :=
  advance 2900 h144611_69600 (by decide +kernel)

def r144611_75400 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_72500
set_option maxHeartbeats 1000000 in
lemma h144611_75400 : Good 144611 75400 r144611_75400 :=
  advance 2900 h144611_72500 (by decide +kernel)

def r144611_78300 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_75400
set_option maxHeartbeats 1000000 in
lemma h144611_78300 : Good 144611 78300 r144611_78300 :=
  advance 2900 h144611_75400 (by decide +kernel)

def r144611_81200 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_78300
set_option maxHeartbeats 1000000 in
lemma h144611_81200 : Good 144611 81200 r144611_81200 :=
  advance 2900 h144611_78300 (by decide +kernel)

def r144611_84100 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_81200
set_option maxHeartbeats 1000000 in
lemma h144611_84100 : Good 144611 84100 r144611_84100 :=
  advance 2900 h144611_81200 (by decide +kernel)

def r144611_87000 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_84100
set_option maxHeartbeats 1000000 in
lemma h144611_87000 : Good 144611 87000 r144611_87000 :=
  advance 2900 h144611_84100 (by decide +kernel)

def r144611_89900 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_87000
set_option maxHeartbeats 1000000 in
lemma h144611_89900 : Good 144611 89900 r144611_89900 :=
  advance 2900 h144611_87000 (by decide +kernel)

def r144611_92800 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_89900
set_option maxHeartbeats 1000000 in
lemma h144611_92800 : Good 144611 92800 r144611_92800 :=
  advance 2900 h144611_89900 (by decide +kernel)

def r144611_95700 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_92800
set_option maxHeartbeats 1000000 in
lemma h144611_95700 : Good 144611 95700 r144611_95700 :=
  advance 2900 h144611_92800 (by decide +kernel)

def r144611_98600 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_95700
set_option maxHeartbeats 1000000 in
lemma h144611_98600 : Good 144611 98600 r144611_98600 :=
  advance 2900 h144611_95700 (by decide +kernel)

def r144611_101500 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_98600
set_option maxHeartbeats 1000000 in
lemma h144611_101500 : Good 144611 101500 r144611_101500 :=
  advance 2900 h144611_98600 (by decide +kernel)

def r144611_104400 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_101500
set_option maxHeartbeats 1000000 in
lemma h144611_104400 : Good 144611 104400 r144611_104400 :=
  advance 2900 h144611_101500 (by decide +kernel)

def r144611_107300 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_104400
set_option maxHeartbeats 1000000 in
lemma h144611_107300 : Good 144611 107300 r144611_107300 :=
  advance 2900 h144611_104400 (by decide +kernel)

def r144611_110200 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_107300
set_option maxHeartbeats 1000000 in
lemma h144611_110200 : Good 144611 110200 r144611_110200 :=
  advance 2900 h144611_107300 (by decide +kernel)

def r144611_113100 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_110200
set_option maxHeartbeats 1000000 in
lemma h144611_113100 : Good 144611 113100 r144611_113100 :=
  advance 2900 h144611_110200 (by decide +kernel)

def r144611_116000 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_113100
set_option maxHeartbeats 1000000 in
lemma h144611_116000 : Good 144611 116000 r144611_116000 :=
  advance 2900 h144611_113100 (by decide +kernel)

def r144611_118900 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_116000
set_option maxHeartbeats 1000000 in
lemma h144611_118900 : Good 144611 118900 r144611_118900 :=
  advance 2900 h144611_116000 (by decide +kernel)

def r144611_121800 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_118900
set_option maxHeartbeats 1000000 in
lemma h144611_121800 : Good 144611 121800 r144611_121800 :=
  advance 2900 h144611_118900 (by decide +kernel)

def r144611_124700 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_121800
set_option maxHeartbeats 1000000 in
lemma h144611_124700 : Good 144611 124700 r144611_124700 :=
  advance 2900 h144611_121800 (by decide +kernel)

def r144611_127600 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_124700
set_option maxHeartbeats 1000000 in
lemma h144611_127600 : Good 144611 127600 r144611_127600 :=
  advance 2900 h144611_124700 (by decide +kernel)

def r144611_130500 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_127600
set_option maxHeartbeats 1000000 in
lemma h144611_130500 : Good 144611 130500 r144611_130500 :=
  advance 2900 h144611_127600 (by decide +kernel)

def r144611_133400 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_130500
set_option maxHeartbeats 1000000 in
lemma h144611_133400 : Good 144611 133400 r144611_133400 :=
  advance 2900 h144611_130500 (by decide +kernel)

def r144611_136300 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_133400
set_option maxHeartbeats 1000000 in
lemma h144611_136300 : Good 144611 136300 r144611_136300 :=
  advance 2900 h144611_133400 (by decide +kernel)

def r144611_139200 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_136300
set_option maxHeartbeats 1000000 in
lemma h144611_139200 : Good 144611 139200 r144611_139200 :=
  advance 2900 h144611_136300 (by decide +kernel)

def r144611_142100 : ℕ := eval% block 144611 (2^144611-1) 2900 r144611_139200
set_option maxHeartbeats 1000000 in
lemma h144611_142100 : Good 144611 142100 r144611_142100 :=
  advance 2900 h144611_139200 (by decide +kernel)

def r144611_144611 : ℕ := eval% block 144611 (2^144611-1) 2511 r144611_142100
set_option maxHeartbeats 1000000 in
lemma h144611_144611 : Good 144611 144611 r144611_144611 :=
  advance 2511 h144611_142100 (by decide +kernel)

lemma c144611 : ¬ (2^144611-1).Prime := finish h144611_144611 (by decide +kernel)

-- Fermat witness for p = 254963.
def r254963_1600 : ℕ := eval% block 254963 (2^254963-1) 1600 3
set_option maxHeartbeats 1000000 in
lemma h254963_1600 : Good 254963 1600 r254963_1600 :=
  advance 1600 (start 254963) (by decide +kernel)

def r254963_3200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_1600
set_option maxHeartbeats 1000000 in
lemma h254963_3200 : Good 254963 3200 r254963_3200 :=
  advance 1600 h254963_1600 (by decide +kernel)

def r254963_4800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_3200
set_option maxHeartbeats 1000000 in
lemma h254963_4800 : Good 254963 4800 r254963_4800 :=
  advance 1600 h254963_3200 (by decide +kernel)

def r254963_6400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_4800
set_option maxHeartbeats 1000000 in
lemma h254963_6400 : Good 254963 6400 r254963_6400 :=
  advance 1600 h254963_4800 (by decide +kernel)

def r254963_8000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_6400
set_option maxHeartbeats 1000000 in
lemma h254963_8000 : Good 254963 8000 r254963_8000 :=
  advance 1600 h254963_6400 (by decide +kernel)

def r254963_9600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_8000
set_option maxHeartbeats 1000000 in
lemma h254963_9600 : Good 254963 9600 r254963_9600 :=
  advance 1600 h254963_8000 (by decide +kernel)

def r254963_11200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_9600
set_option maxHeartbeats 1000000 in
lemma h254963_11200 : Good 254963 11200 r254963_11200 :=
  advance 1600 h254963_9600 (by decide +kernel)

def r254963_12800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_11200
set_option maxHeartbeats 1000000 in
lemma h254963_12800 : Good 254963 12800 r254963_12800 :=
  advance 1600 h254963_11200 (by decide +kernel)

def r254963_14400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_12800
set_option maxHeartbeats 1000000 in
lemma h254963_14400 : Good 254963 14400 r254963_14400 :=
  advance 1600 h254963_12800 (by decide +kernel)

def r254963_16000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_14400
set_option maxHeartbeats 1000000 in
lemma h254963_16000 : Good 254963 16000 r254963_16000 :=
  advance 1600 h254963_14400 (by decide +kernel)

def r254963_17600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_16000
set_option maxHeartbeats 1000000 in
lemma h254963_17600 : Good 254963 17600 r254963_17600 :=
  advance 1600 h254963_16000 (by decide +kernel)

def r254963_19200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_17600
set_option maxHeartbeats 1000000 in
lemma h254963_19200 : Good 254963 19200 r254963_19200 :=
  advance 1600 h254963_17600 (by decide +kernel)

def r254963_20800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_19200
set_option maxHeartbeats 1000000 in
lemma h254963_20800 : Good 254963 20800 r254963_20800 :=
  advance 1600 h254963_19200 (by decide +kernel)

def r254963_22400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_20800
set_option maxHeartbeats 1000000 in
lemma h254963_22400 : Good 254963 22400 r254963_22400 :=
  advance 1600 h254963_20800 (by decide +kernel)

def r254963_24000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_22400
set_option maxHeartbeats 1000000 in
lemma h254963_24000 : Good 254963 24000 r254963_24000 :=
  advance 1600 h254963_22400 (by decide +kernel)

def r254963_25600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_24000
set_option maxHeartbeats 1000000 in
lemma h254963_25600 : Good 254963 25600 r254963_25600 :=
  advance 1600 h254963_24000 (by decide +kernel)

def r254963_27200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_25600
set_option maxHeartbeats 1000000 in
lemma h254963_27200 : Good 254963 27200 r254963_27200 :=
  advance 1600 h254963_25600 (by decide +kernel)

def r254963_28800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_27200
set_option maxHeartbeats 1000000 in
lemma h254963_28800 : Good 254963 28800 r254963_28800 :=
  advance 1600 h254963_27200 (by decide +kernel)

def r254963_30400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_28800
set_option maxHeartbeats 1000000 in
lemma h254963_30400 : Good 254963 30400 r254963_30400 :=
  advance 1600 h254963_28800 (by decide +kernel)

def r254963_32000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_30400
set_option maxHeartbeats 1000000 in
lemma h254963_32000 : Good 254963 32000 r254963_32000 :=
  advance 1600 h254963_30400 (by decide +kernel)

def r254963_33600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_32000
set_option maxHeartbeats 1000000 in
lemma h254963_33600 : Good 254963 33600 r254963_33600 :=
  advance 1600 h254963_32000 (by decide +kernel)

def r254963_35200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_33600
set_option maxHeartbeats 1000000 in
lemma h254963_35200 : Good 254963 35200 r254963_35200 :=
  advance 1600 h254963_33600 (by decide +kernel)

def r254963_36800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_35200
set_option maxHeartbeats 1000000 in
lemma h254963_36800 : Good 254963 36800 r254963_36800 :=
  advance 1600 h254963_35200 (by decide +kernel)

def r254963_38400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_36800
set_option maxHeartbeats 1000000 in
lemma h254963_38400 : Good 254963 38400 r254963_38400 :=
  advance 1600 h254963_36800 (by decide +kernel)

def r254963_40000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_38400
set_option maxHeartbeats 1000000 in
lemma h254963_40000 : Good 254963 40000 r254963_40000 :=
  advance 1600 h254963_38400 (by decide +kernel)

def r254963_41600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_40000
set_option maxHeartbeats 1000000 in
lemma h254963_41600 : Good 254963 41600 r254963_41600 :=
  advance 1600 h254963_40000 (by decide +kernel)

def r254963_43200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_41600
set_option maxHeartbeats 1000000 in
lemma h254963_43200 : Good 254963 43200 r254963_43200 :=
  advance 1600 h254963_41600 (by decide +kernel)

def r254963_44800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_43200
set_option maxHeartbeats 1000000 in
lemma h254963_44800 : Good 254963 44800 r254963_44800 :=
  advance 1600 h254963_43200 (by decide +kernel)

def r254963_46400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_44800
set_option maxHeartbeats 1000000 in
lemma h254963_46400 : Good 254963 46400 r254963_46400 :=
  advance 1600 h254963_44800 (by decide +kernel)

def r254963_48000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_46400
set_option maxHeartbeats 1000000 in
lemma h254963_48000 : Good 254963 48000 r254963_48000 :=
  advance 1600 h254963_46400 (by decide +kernel)

def r254963_49600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_48000
set_option maxHeartbeats 1000000 in
lemma h254963_49600 : Good 254963 49600 r254963_49600 :=
  advance 1600 h254963_48000 (by decide +kernel)

def r254963_51200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_49600
set_option maxHeartbeats 1000000 in
lemma h254963_51200 : Good 254963 51200 r254963_51200 :=
  advance 1600 h254963_49600 (by decide +kernel)

def r254963_52800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_51200
set_option maxHeartbeats 1000000 in
lemma h254963_52800 : Good 254963 52800 r254963_52800 :=
  advance 1600 h254963_51200 (by decide +kernel)

def r254963_54400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_52800
set_option maxHeartbeats 1000000 in
lemma h254963_54400 : Good 254963 54400 r254963_54400 :=
  advance 1600 h254963_52800 (by decide +kernel)

def r254963_56000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_54400
set_option maxHeartbeats 1000000 in
lemma h254963_56000 : Good 254963 56000 r254963_56000 :=
  advance 1600 h254963_54400 (by decide +kernel)

def r254963_57600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_56000
set_option maxHeartbeats 1000000 in
lemma h254963_57600 : Good 254963 57600 r254963_57600 :=
  advance 1600 h254963_56000 (by decide +kernel)

def r254963_59200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_57600
set_option maxHeartbeats 1000000 in
lemma h254963_59200 : Good 254963 59200 r254963_59200 :=
  advance 1600 h254963_57600 (by decide +kernel)

def r254963_60800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_59200
set_option maxHeartbeats 1000000 in
lemma h254963_60800 : Good 254963 60800 r254963_60800 :=
  advance 1600 h254963_59200 (by decide +kernel)

def r254963_62400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_60800
set_option maxHeartbeats 1000000 in
lemma h254963_62400 : Good 254963 62400 r254963_62400 :=
  advance 1600 h254963_60800 (by decide +kernel)

def r254963_64000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_62400
set_option maxHeartbeats 1000000 in
lemma h254963_64000 : Good 254963 64000 r254963_64000 :=
  advance 1600 h254963_62400 (by decide +kernel)

def r254963_65600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_64000
set_option maxHeartbeats 1000000 in
lemma h254963_65600 : Good 254963 65600 r254963_65600 :=
  advance 1600 h254963_64000 (by decide +kernel)

def r254963_67200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_65600
set_option maxHeartbeats 1000000 in
lemma h254963_67200 : Good 254963 67200 r254963_67200 :=
  advance 1600 h254963_65600 (by decide +kernel)

def r254963_68800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_67200
set_option maxHeartbeats 1000000 in
lemma h254963_68800 : Good 254963 68800 r254963_68800 :=
  advance 1600 h254963_67200 (by decide +kernel)

def r254963_70400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_68800
set_option maxHeartbeats 1000000 in
lemma h254963_70400 : Good 254963 70400 r254963_70400 :=
  advance 1600 h254963_68800 (by decide +kernel)

def r254963_72000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_70400
set_option maxHeartbeats 1000000 in
lemma h254963_72000 : Good 254963 72000 r254963_72000 :=
  advance 1600 h254963_70400 (by decide +kernel)

def r254963_73600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_72000
set_option maxHeartbeats 1000000 in
lemma h254963_73600 : Good 254963 73600 r254963_73600 :=
  advance 1600 h254963_72000 (by decide +kernel)

def r254963_75200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_73600
set_option maxHeartbeats 1000000 in
lemma h254963_75200 : Good 254963 75200 r254963_75200 :=
  advance 1600 h254963_73600 (by decide +kernel)

def r254963_76800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_75200
set_option maxHeartbeats 1000000 in
lemma h254963_76800 : Good 254963 76800 r254963_76800 :=
  advance 1600 h254963_75200 (by decide +kernel)

def r254963_78400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_76800
set_option maxHeartbeats 1000000 in
lemma h254963_78400 : Good 254963 78400 r254963_78400 :=
  advance 1600 h254963_76800 (by decide +kernel)

def r254963_80000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_78400
set_option maxHeartbeats 1000000 in
lemma h254963_80000 : Good 254963 80000 r254963_80000 :=
  advance 1600 h254963_78400 (by decide +kernel)

def r254963_81600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_80000
set_option maxHeartbeats 1000000 in
lemma h254963_81600 : Good 254963 81600 r254963_81600 :=
  advance 1600 h254963_80000 (by decide +kernel)

def r254963_83200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_81600
set_option maxHeartbeats 1000000 in
lemma h254963_83200 : Good 254963 83200 r254963_83200 :=
  advance 1600 h254963_81600 (by decide +kernel)

def r254963_84800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_83200
set_option maxHeartbeats 1000000 in
lemma h254963_84800 : Good 254963 84800 r254963_84800 :=
  advance 1600 h254963_83200 (by decide +kernel)

def r254963_86400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_84800
set_option maxHeartbeats 1000000 in
lemma h254963_86400 : Good 254963 86400 r254963_86400 :=
  advance 1600 h254963_84800 (by decide +kernel)

def r254963_88000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_86400
set_option maxHeartbeats 1000000 in
lemma h254963_88000 : Good 254963 88000 r254963_88000 :=
  advance 1600 h254963_86400 (by decide +kernel)

def r254963_89600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_88000
set_option maxHeartbeats 1000000 in
lemma h254963_89600 : Good 254963 89600 r254963_89600 :=
  advance 1600 h254963_88000 (by decide +kernel)

def r254963_91200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_89600
set_option maxHeartbeats 1000000 in
lemma h254963_91200 : Good 254963 91200 r254963_91200 :=
  advance 1600 h254963_89600 (by decide +kernel)

def r254963_92800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_91200
set_option maxHeartbeats 1000000 in
lemma h254963_92800 : Good 254963 92800 r254963_92800 :=
  advance 1600 h254963_91200 (by decide +kernel)

def r254963_94400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_92800
set_option maxHeartbeats 1000000 in
lemma h254963_94400 : Good 254963 94400 r254963_94400 :=
  advance 1600 h254963_92800 (by decide +kernel)

def r254963_96000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_94400
set_option maxHeartbeats 1000000 in
lemma h254963_96000 : Good 254963 96000 r254963_96000 :=
  advance 1600 h254963_94400 (by decide +kernel)

def r254963_97600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_96000
set_option maxHeartbeats 1000000 in
lemma h254963_97600 : Good 254963 97600 r254963_97600 :=
  advance 1600 h254963_96000 (by decide +kernel)

def r254963_99200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_97600
set_option maxHeartbeats 1000000 in
lemma h254963_99200 : Good 254963 99200 r254963_99200 :=
  advance 1600 h254963_97600 (by decide +kernel)

def r254963_100800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_99200
set_option maxHeartbeats 1000000 in
lemma h254963_100800 : Good 254963 100800 r254963_100800 :=
  advance 1600 h254963_99200 (by decide +kernel)

def r254963_102400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_100800
set_option maxHeartbeats 1000000 in
lemma h254963_102400 : Good 254963 102400 r254963_102400 :=
  advance 1600 h254963_100800 (by decide +kernel)

def r254963_104000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_102400
set_option maxHeartbeats 1000000 in
lemma h254963_104000 : Good 254963 104000 r254963_104000 :=
  advance 1600 h254963_102400 (by decide +kernel)

def r254963_105600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_104000
set_option maxHeartbeats 1000000 in
lemma h254963_105600 : Good 254963 105600 r254963_105600 :=
  advance 1600 h254963_104000 (by decide +kernel)

def r254963_107200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_105600
set_option maxHeartbeats 1000000 in
lemma h254963_107200 : Good 254963 107200 r254963_107200 :=
  advance 1600 h254963_105600 (by decide +kernel)

def r254963_108800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_107200
set_option maxHeartbeats 1000000 in
lemma h254963_108800 : Good 254963 108800 r254963_108800 :=
  advance 1600 h254963_107200 (by decide +kernel)

def r254963_110400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_108800
set_option maxHeartbeats 1000000 in
lemma h254963_110400 : Good 254963 110400 r254963_110400 :=
  advance 1600 h254963_108800 (by decide +kernel)

def r254963_112000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_110400
set_option maxHeartbeats 1000000 in
lemma h254963_112000 : Good 254963 112000 r254963_112000 :=
  advance 1600 h254963_110400 (by decide +kernel)

def r254963_113600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_112000
set_option maxHeartbeats 1000000 in
lemma h254963_113600 : Good 254963 113600 r254963_113600 :=
  advance 1600 h254963_112000 (by decide +kernel)

def r254963_115200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_113600
set_option maxHeartbeats 1000000 in
lemma h254963_115200 : Good 254963 115200 r254963_115200 :=
  advance 1600 h254963_113600 (by decide +kernel)

def r254963_116800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_115200
set_option maxHeartbeats 1000000 in
lemma h254963_116800 : Good 254963 116800 r254963_116800 :=
  advance 1600 h254963_115200 (by decide +kernel)

def r254963_118400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_116800
set_option maxHeartbeats 1000000 in
lemma h254963_118400 : Good 254963 118400 r254963_118400 :=
  advance 1600 h254963_116800 (by decide +kernel)

def r254963_120000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_118400
set_option maxHeartbeats 1000000 in
lemma h254963_120000 : Good 254963 120000 r254963_120000 :=
  advance 1600 h254963_118400 (by decide +kernel)

def r254963_121600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_120000
set_option maxHeartbeats 1000000 in
lemma h254963_121600 : Good 254963 121600 r254963_121600 :=
  advance 1600 h254963_120000 (by decide +kernel)

def r254963_123200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_121600
set_option maxHeartbeats 1000000 in
lemma h254963_123200 : Good 254963 123200 r254963_123200 :=
  advance 1600 h254963_121600 (by decide +kernel)

def r254963_124800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_123200
set_option maxHeartbeats 1000000 in
lemma h254963_124800 : Good 254963 124800 r254963_124800 :=
  advance 1600 h254963_123200 (by decide +kernel)

def r254963_126400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_124800
set_option maxHeartbeats 1000000 in
lemma h254963_126400 : Good 254963 126400 r254963_126400 :=
  advance 1600 h254963_124800 (by decide +kernel)

def r254963_128000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_126400
set_option maxHeartbeats 1000000 in
lemma h254963_128000 : Good 254963 128000 r254963_128000 :=
  advance 1600 h254963_126400 (by decide +kernel)

def r254963_129600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_128000
set_option maxHeartbeats 1000000 in
lemma h254963_129600 : Good 254963 129600 r254963_129600 :=
  advance 1600 h254963_128000 (by decide +kernel)

def r254963_131200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_129600
set_option maxHeartbeats 1000000 in
lemma h254963_131200 : Good 254963 131200 r254963_131200 :=
  advance 1600 h254963_129600 (by decide +kernel)

def r254963_132800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_131200
set_option maxHeartbeats 1000000 in
lemma h254963_132800 : Good 254963 132800 r254963_132800 :=
  advance 1600 h254963_131200 (by decide +kernel)

def r254963_134400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_132800
set_option maxHeartbeats 1000000 in
lemma h254963_134400 : Good 254963 134400 r254963_134400 :=
  advance 1600 h254963_132800 (by decide +kernel)

def r254963_136000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_134400
set_option maxHeartbeats 1000000 in
lemma h254963_136000 : Good 254963 136000 r254963_136000 :=
  advance 1600 h254963_134400 (by decide +kernel)

def r254963_137600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_136000
set_option maxHeartbeats 1000000 in
lemma h254963_137600 : Good 254963 137600 r254963_137600 :=
  advance 1600 h254963_136000 (by decide +kernel)

def r254963_139200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_137600
set_option maxHeartbeats 1000000 in
lemma h254963_139200 : Good 254963 139200 r254963_139200 :=
  advance 1600 h254963_137600 (by decide +kernel)

def r254963_140800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_139200
set_option maxHeartbeats 1000000 in
lemma h254963_140800 : Good 254963 140800 r254963_140800 :=
  advance 1600 h254963_139200 (by decide +kernel)

def r254963_142400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_140800
set_option maxHeartbeats 1000000 in
lemma h254963_142400 : Good 254963 142400 r254963_142400 :=
  advance 1600 h254963_140800 (by decide +kernel)

def r254963_144000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_142400
set_option maxHeartbeats 1000000 in
lemma h254963_144000 : Good 254963 144000 r254963_144000 :=
  advance 1600 h254963_142400 (by decide +kernel)

def r254963_145600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_144000
set_option maxHeartbeats 1000000 in
lemma h254963_145600 : Good 254963 145600 r254963_145600 :=
  advance 1600 h254963_144000 (by decide +kernel)

def r254963_147200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_145600
set_option maxHeartbeats 1000000 in
lemma h254963_147200 : Good 254963 147200 r254963_147200 :=
  advance 1600 h254963_145600 (by decide +kernel)

def r254963_148800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_147200
set_option maxHeartbeats 1000000 in
lemma h254963_148800 : Good 254963 148800 r254963_148800 :=
  advance 1600 h254963_147200 (by decide +kernel)

def r254963_150400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_148800
set_option maxHeartbeats 1000000 in
lemma h254963_150400 : Good 254963 150400 r254963_150400 :=
  advance 1600 h254963_148800 (by decide +kernel)

def r254963_152000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_150400
set_option maxHeartbeats 1000000 in
lemma h254963_152000 : Good 254963 152000 r254963_152000 :=
  advance 1600 h254963_150400 (by decide +kernel)

def r254963_153600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_152000
set_option maxHeartbeats 1000000 in
lemma h254963_153600 : Good 254963 153600 r254963_153600 :=
  advance 1600 h254963_152000 (by decide +kernel)

def r254963_155200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_153600
set_option maxHeartbeats 1000000 in
lemma h254963_155200 : Good 254963 155200 r254963_155200 :=
  advance 1600 h254963_153600 (by decide +kernel)

def r254963_156800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_155200
set_option maxHeartbeats 1000000 in
lemma h254963_156800 : Good 254963 156800 r254963_156800 :=
  advance 1600 h254963_155200 (by decide +kernel)

def r254963_158400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_156800
set_option maxHeartbeats 1000000 in
lemma h254963_158400 : Good 254963 158400 r254963_158400 :=
  advance 1600 h254963_156800 (by decide +kernel)

def r254963_160000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_158400
set_option maxHeartbeats 1000000 in
lemma h254963_160000 : Good 254963 160000 r254963_160000 :=
  advance 1600 h254963_158400 (by decide +kernel)

def r254963_161600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_160000
set_option maxHeartbeats 1000000 in
lemma h254963_161600 : Good 254963 161600 r254963_161600 :=
  advance 1600 h254963_160000 (by decide +kernel)

def r254963_163200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_161600
set_option maxHeartbeats 1000000 in
lemma h254963_163200 : Good 254963 163200 r254963_163200 :=
  advance 1600 h254963_161600 (by decide +kernel)

def r254963_164800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_163200
set_option maxHeartbeats 1000000 in
lemma h254963_164800 : Good 254963 164800 r254963_164800 :=
  advance 1600 h254963_163200 (by decide +kernel)

def r254963_166400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_164800
set_option maxHeartbeats 1000000 in
lemma h254963_166400 : Good 254963 166400 r254963_166400 :=
  advance 1600 h254963_164800 (by decide +kernel)

def r254963_168000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_166400
set_option maxHeartbeats 1000000 in
lemma h254963_168000 : Good 254963 168000 r254963_168000 :=
  advance 1600 h254963_166400 (by decide +kernel)

def r254963_169600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_168000
set_option maxHeartbeats 1000000 in
lemma h254963_169600 : Good 254963 169600 r254963_169600 :=
  advance 1600 h254963_168000 (by decide +kernel)

def r254963_171200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_169600
set_option maxHeartbeats 1000000 in
lemma h254963_171200 : Good 254963 171200 r254963_171200 :=
  advance 1600 h254963_169600 (by decide +kernel)

def r254963_172800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_171200
set_option maxHeartbeats 1000000 in
lemma h254963_172800 : Good 254963 172800 r254963_172800 :=
  advance 1600 h254963_171200 (by decide +kernel)

def r254963_174400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_172800
set_option maxHeartbeats 1000000 in
lemma h254963_174400 : Good 254963 174400 r254963_174400 :=
  advance 1600 h254963_172800 (by decide +kernel)

def r254963_176000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_174400
set_option maxHeartbeats 1000000 in
lemma h254963_176000 : Good 254963 176000 r254963_176000 :=
  advance 1600 h254963_174400 (by decide +kernel)

def r254963_177600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_176000
set_option maxHeartbeats 1000000 in
lemma h254963_177600 : Good 254963 177600 r254963_177600 :=
  advance 1600 h254963_176000 (by decide +kernel)

def r254963_179200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_177600
set_option maxHeartbeats 1000000 in
lemma h254963_179200 : Good 254963 179200 r254963_179200 :=
  advance 1600 h254963_177600 (by decide +kernel)

def r254963_180800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_179200
set_option maxHeartbeats 1000000 in
lemma h254963_180800 : Good 254963 180800 r254963_180800 :=
  advance 1600 h254963_179200 (by decide +kernel)

def r254963_182400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_180800
set_option maxHeartbeats 1000000 in
lemma h254963_182400 : Good 254963 182400 r254963_182400 :=
  advance 1600 h254963_180800 (by decide +kernel)

def r254963_184000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_182400
set_option maxHeartbeats 1000000 in
lemma h254963_184000 : Good 254963 184000 r254963_184000 :=
  advance 1600 h254963_182400 (by decide +kernel)

def r254963_185600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_184000
set_option maxHeartbeats 1000000 in
lemma h254963_185600 : Good 254963 185600 r254963_185600 :=
  advance 1600 h254963_184000 (by decide +kernel)

def r254963_187200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_185600
set_option maxHeartbeats 1000000 in
lemma h254963_187200 : Good 254963 187200 r254963_187200 :=
  advance 1600 h254963_185600 (by decide +kernel)

def r254963_188800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_187200
set_option maxHeartbeats 1000000 in
lemma h254963_188800 : Good 254963 188800 r254963_188800 :=
  advance 1600 h254963_187200 (by decide +kernel)

def r254963_190400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_188800
set_option maxHeartbeats 1000000 in
lemma h254963_190400 : Good 254963 190400 r254963_190400 :=
  advance 1600 h254963_188800 (by decide +kernel)

def r254963_192000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_190400
set_option maxHeartbeats 1000000 in
lemma h254963_192000 : Good 254963 192000 r254963_192000 :=
  advance 1600 h254963_190400 (by decide +kernel)

def r254963_193600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_192000
set_option maxHeartbeats 1000000 in
lemma h254963_193600 : Good 254963 193600 r254963_193600 :=
  advance 1600 h254963_192000 (by decide +kernel)

def r254963_195200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_193600
set_option maxHeartbeats 1000000 in
lemma h254963_195200 : Good 254963 195200 r254963_195200 :=
  advance 1600 h254963_193600 (by decide +kernel)

def r254963_196800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_195200
set_option maxHeartbeats 1000000 in
lemma h254963_196800 : Good 254963 196800 r254963_196800 :=
  advance 1600 h254963_195200 (by decide +kernel)

def r254963_198400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_196800
set_option maxHeartbeats 1000000 in
lemma h254963_198400 : Good 254963 198400 r254963_198400 :=
  advance 1600 h254963_196800 (by decide +kernel)

def r254963_200000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_198400
set_option maxHeartbeats 1000000 in
lemma h254963_200000 : Good 254963 200000 r254963_200000 :=
  advance 1600 h254963_198400 (by decide +kernel)

def r254963_201600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_200000
set_option maxHeartbeats 1000000 in
lemma h254963_201600 : Good 254963 201600 r254963_201600 :=
  advance 1600 h254963_200000 (by decide +kernel)

def r254963_203200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_201600
set_option maxHeartbeats 1000000 in
lemma h254963_203200 : Good 254963 203200 r254963_203200 :=
  advance 1600 h254963_201600 (by decide +kernel)

def r254963_204800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_203200
set_option maxHeartbeats 1000000 in
lemma h254963_204800 : Good 254963 204800 r254963_204800 :=
  advance 1600 h254963_203200 (by decide +kernel)

def r254963_206400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_204800
set_option maxHeartbeats 1000000 in
lemma h254963_206400 : Good 254963 206400 r254963_206400 :=
  advance 1600 h254963_204800 (by decide +kernel)

def r254963_208000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_206400
set_option maxHeartbeats 1000000 in
lemma h254963_208000 : Good 254963 208000 r254963_208000 :=
  advance 1600 h254963_206400 (by decide +kernel)

def r254963_209600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_208000
set_option maxHeartbeats 1000000 in
lemma h254963_209600 : Good 254963 209600 r254963_209600 :=
  advance 1600 h254963_208000 (by decide +kernel)

def r254963_211200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_209600
set_option maxHeartbeats 1000000 in
lemma h254963_211200 : Good 254963 211200 r254963_211200 :=
  advance 1600 h254963_209600 (by decide +kernel)

def r254963_212800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_211200
set_option maxHeartbeats 1000000 in
lemma h254963_212800 : Good 254963 212800 r254963_212800 :=
  advance 1600 h254963_211200 (by decide +kernel)

def r254963_214400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_212800
set_option maxHeartbeats 1000000 in
lemma h254963_214400 : Good 254963 214400 r254963_214400 :=
  advance 1600 h254963_212800 (by decide +kernel)

def r254963_216000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_214400
set_option maxHeartbeats 1000000 in
lemma h254963_216000 : Good 254963 216000 r254963_216000 :=
  advance 1600 h254963_214400 (by decide +kernel)

def r254963_217600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_216000
set_option maxHeartbeats 1000000 in
lemma h254963_217600 : Good 254963 217600 r254963_217600 :=
  advance 1600 h254963_216000 (by decide +kernel)

def r254963_219200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_217600
set_option maxHeartbeats 1000000 in
lemma h254963_219200 : Good 254963 219200 r254963_219200 :=
  advance 1600 h254963_217600 (by decide +kernel)

def r254963_220800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_219200
set_option maxHeartbeats 1000000 in
lemma h254963_220800 : Good 254963 220800 r254963_220800 :=
  advance 1600 h254963_219200 (by decide +kernel)

def r254963_222400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_220800
set_option maxHeartbeats 1000000 in
lemma h254963_222400 : Good 254963 222400 r254963_222400 :=
  advance 1600 h254963_220800 (by decide +kernel)

def r254963_224000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_222400
set_option maxHeartbeats 1000000 in
lemma h254963_224000 : Good 254963 224000 r254963_224000 :=
  advance 1600 h254963_222400 (by decide +kernel)

def r254963_225600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_224000
set_option maxHeartbeats 1000000 in
lemma h254963_225600 : Good 254963 225600 r254963_225600 :=
  advance 1600 h254963_224000 (by decide +kernel)

def r254963_227200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_225600
set_option maxHeartbeats 1000000 in
lemma h254963_227200 : Good 254963 227200 r254963_227200 :=
  advance 1600 h254963_225600 (by decide +kernel)

def r254963_228800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_227200
set_option maxHeartbeats 1000000 in
lemma h254963_228800 : Good 254963 228800 r254963_228800 :=
  advance 1600 h254963_227200 (by decide +kernel)

def r254963_230400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_228800
set_option maxHeartbeats 1000000 in
lemma h254963_230400 : Good 254963 230400 r254963_230400 :=
  advance 1600 h254963_228800 (by decide +kernel)

def r254963_232000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_230400
set_option maxHeartbeats 1000000 in
lemma h254963_232000 : Good 254963 232000 r254963_232000 :=
  advance 1600 h254963_230400 (by decide +kernel)

def r254963_233600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_232000
set_option maxHeartbeats 1000000 in
lemma h254963_233600 : Good 254963 233600 r254963_233600 :=
  advance 1600 h254963_232000 (by decide +kernel)

def r254963_235200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_233600
set_option maxHeartbeats 1000000 in
lemma h254963_235200 : Good 254963 235200 r254963_235200 :=
  advance 1600 h254963_233600 (by decide +kernel)

def r254963_236800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_235200
set_option maxHeartbeats 1000000 in
lemma h254963_236800 : Good 254963 236800 r254963_236800 :=
  advance 1600 h254963_235200 (by decide +kernel)

def r254963_238400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_236800
set_option maxHeartbeats 1000000 in
lemma h254963_238400 : Good 254963 238400 r254963_238400 :=
  advance 1600 h254963_236800 (by decide +kernel)

def r254963_240000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_238400
set_option maxHeartbeats 1000000 in
lemma h254963_240000 : Good 254963 240000 r254963_240000 :=
  advance 1600 h254963_238400 (by decide +kernel)

def r254963_241600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_240000
set_option maxHeartbeats 1000000 in
lemma h254963_241600 : Good 254963 241600 r254963_241600 :=
  advance 1600 h254963_240000 (by decide +kernel)

def r254963_243200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_241600
set_option maxHeartbeats 1000000 in
lemma h254963_243200 : Good 254963 243200 r254963_243200 :=
  advance 1600 h254963_241600 (by decide +kernel)

def r254963_244800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_243200
set_option maxHeartbeats 1000000 in
lemma h254963_244800 : Good 254963 244800 r254963_244800 :=
  advance 1600 h254963_243200 (by decide +kernel)

def r254963_246400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_244800
set_option maxHeartbeats 1000000 in
lemma h254963_246400 : Good 254963 246400 r254963_246400 :=
  advance 1600 h254963_244800 (by decide +kernel)

def r254963_248000 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_246400
set_option maxHeartbeats 1000000 in
lemma h254963_248000 : Good 254963 248000 r254963_248000 :=
  advance 1600 h254963_246400 (by decide +kernel)

def r254963_249600 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_248000
set_option maxHeartbeats 1000000 in
lemma h254963_249600 : Good 254963 249600 r254963_249600 :=
  advance 1600 h254963_248000 (by decide +kernel)

def r254963_251200 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_249600
set_option maxHeartbeats 1000000 in
lemma h254963_251200 : Good 254963 251200 r254963_251200 :=
  advance 1600 h254963_249600 (by decide +kernel)

def r254963_252800 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_251200
set_option maxHeartbeats 1000000 in
lemma h254963_252800 : Good 254963 252800 r254963_252800 :=
  advance 1600 h254963_251200 (by decide +kernel)

def r254963_254400 : ℕ := eval% block 254963 (2^254963-1) 1600 r254963_252800
set_option maxHeartbeats 1000000 in
lemma h254963_254400 : Good 254963 254400 r254963_254400 :=
  advance 1600 h254963_252800 (by decide +kernel)

def r254963_254963 : ℕ := eval% block 254963 (2^254963-1) 563 r254963_254400
set_option maxHeartbeats 1000000 in
lemma h254963_254963 : Good 254963 254963 r254963_254963 :=
  advance 563 h254963_254400 (by decide +kernel)

lemma c254963 : ¬ (2^254963-1).Prime := finish h254963_254963 (by decide +kernel)

lemma c272411 : ¬ (2^272411-1).Prime :=
  factor (q := 4903399)
    (by decide) (by decide +kernel) (by decide +kernel)

end A217500

open A217500

theorem OMA.solution : OMA.R_oeis_a217500_R2_H1_R1.H1 := by
  intro n hlo hhi hp h3 _hq h8
  have hc := candidates ⟨n, by omega⟩ hlo h8 h3
  change _ ∨ Candidate (OMA.S_oeis_a217500.f n) at hc
  rcases hc with ⟨h1, h2, hd⟩ | hc
  · rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact (ne_of_gt h1 h).elim
    · exact (ne_of_lt h2 h).elim
  unfold Candidate at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact c9011
  · exact c15731
  · exact c21611
  · exact c29363
  · exact c30851
  · exact c35531
  · exact c44651
  · exact c52163
  · exact c60251
  · exact c65963
  · exact c68171
  · exact c71171
  · exact c75011
  · exact c101051
  · exact c109331
  · exact c112163
  · exact c119891
  · exact c144611
  · exact c254963
  · exact c272411
