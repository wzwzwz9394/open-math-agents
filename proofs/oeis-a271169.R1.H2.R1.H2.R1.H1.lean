import OMAReductions.R_oeis_a271169_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a271169

namespace FifthSums

/- At bit n, the first mask certifies a witness, the second two distinct
   witnesses. Only the forward implications are needed. -/
private abbrev Masks := ℕ × ℕ

private def Valid {α : Type} (m : Masks) (f : α → ℕ) (p : α → Prop) : Prop :=
  (∀ n, m.1.testBit n → ∃ x, p x ∧ f x = n) ∧
  (∀ n, m.2.testBit n → ∃ x y, p x ∧ p y ∧ f x = n ∧ f y = n ∧ x ≠ y)

private def addChoice (a b : Masks) (w : ℕ) : Masks :=
  (a.1 ||| (b.1 <<< w), a.2 ||| (b.2 <<< w) ||| (a.1 &&& (b.1 <<< w)))

private def choices (b : ℕ → Masks) (w : ℕ → ℕ) : ℕ → Masks
  | 0 => (0, 0)
  | i + 1 => addChoice (choices b w i) (b i) (w i)

/-- Each new choice has a different first coordinate from all earlier ones.
    Thus an overlap in the first masks certifies distinct witnesses. -/
private theorem choices_valid {α : Type} (b : ℕ → Masks) (w : ℕ → ℕ)
    (f : ℕ → α → ℕ) (h : ∀ i, Valid (b i) (f i) (fun _ => True)) (r : ℕ) :
    Valid (choices b w r) (fun x : ℕ × α => f x.1 x.2 + w x.1) (fun _ => True) := by
  let F := fun x : ℕ × α => f x.1 x.2 + w x.1
  suffices ∀ i, Valid (choices b w i) F (fun x => x.1 < i) by
    constructor
    · intro n hn
      obtain ⟨x, _, hx⟩ := (this r).1 n hn
      exact ⟨x, trivial, hx⟩
    · intro n hn
      obtain ⟨x, y, _, _, hx, hy, hxy⟩ := (this r).2 n hn
      exact ⟨x, y, trivial, trivial, hx, hy, hxy⟩
  intro i
  induction i with
  | zero => simp [Valid, choices]
  | succ i ih =>
    have shift (n : ℕ) (hn : n ≥ w i) (x : α) (hx : f i x = n - w i) :
        F (i, x) = n := by
      change f i x + w i = n
      exact hx ▸ Nat.sub_add_cancel hn
    constructor
    · intro n hn
      simp only [choices, addChoice, Nat.testBit_or, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
      rcases hn with ho | ⟨hle, hb⟩
      · obtain ⟨x, hi, hx⟩ := ih.1 n ho
        exact ⟨x, Nat.lt_succ_of_lt hi, hx⟩
      · obtain ⟨x, _, hx⟩ := (h i).1 _ hb
        exact ⟨(i, x), Nat.lt_succ_self i, shift n hle x hx⟩
    · intro n hn
      simp only [choices, addChoice, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
      rcases hn with (ho | ⟨hle, hb⟩) | ⟨ho, hle, hb⟩
      · obtain ⟨x, y, hi, hj, hx, hy, hxy⟩ := ih.2 n ho
        exact ⟨x, y, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hx, hy, hxy⟩
      · obtain ⟨x, y, _, _, hx, hy, hxy⟩ := (h i).2 _ hb
        exact ⟨(i, x), (i, y), Nat.lt_succ_self i, Nat.lt_succ_self i,
          shift n hle x hx, shift n hle y hy, fun e => hxy (congrArg Prod.snd e)⟩
      · obtain ⟨x, hi, hx⟩ := ih.1 n ho
        obtain ⟨y, _, hy⟩ := (h i).1 _ hb
        exact ⟨x, (i, y), Nat.lt_succ_of_lt hi, Nat.lt_succ_self i, hx,
          shift n hle y hy, fun e => (Nat.ne_of_lt hi) (congrArg Prod.fst e)⟩

private def initial : Masks := (1, 0)

private theorem initial_valid : Valid initial (fun _ : Unit => 0) (fun _ => True) := by
  constructor
  · intro n hn
    refine ⟨(), trivial, ?_⟩
    cases n with
    | zero => rfl
    | succ i =>
      have hz : Nat.testBit 1 (i+1) = false :=
        Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) (by omega))
      simp [initial, hz] at hn
  · simp [initial]

/- Use s and the difference d = t - s, so each pair is already sorted.
   Coordinates of the remaining product are prepended one at a time. -/
private def pairs : Masks :=
  choices (fun s => choices (fun _ => initial) (fun d => (s + d)^5) (10 - s))
    (fun s => s^5) 10

private def term (c r : ℕ) (m : Masks) : Masks :=
  choices (fun _ => m) (fun i => c * i^5) r

private def sums : Masks :=
  term 14 6 (term 7 7 (term 5 7 (term 4 7 (term 3 8 (term 2 8 pairs)))))

private abbrev Input := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Unit
private abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def pack : Input → Tuple
  | (z,y,x,w,v,u,s,d,_) => (s,s+d,u,v,w,x,y,z)

private def weight : Input → ℕ
  | (z,y,x,w,v,u,s,d,_) => 0 + (s+d)^5 + s^5 + 2*u^5 + 3*v^5 + 4*w^5 +
      5*x^5 + 7*y^5 + 14*z^5

private theorem sums_valid : Valid sums weight (fun _ => True) := by
  have h := choices_valid _ (fun s => s^5) _
    (fun s => choices_valid _ (fun d => (s+d)^5) _ (fun _ => initial_valid) (10-s)) 10
  have step {α : Type} {m : Masks} {f : α → ℕ} (c r : ℕ)
      (h : Valid m f (fun _ => True)) :
      Valid (term c r m) (fun x : ℕ × α => f x.2 + c * x.1^5) (fun _ => True) :=
    choices_valid _ _ _ (fun _ => h) r
  exact step 14 6 (step 7 7 (step 5 7 (step 4 7 (step 3 8 (step 2 8 h)))))

private theorem inj : Function.Injective pack := by
  rintro ⟨z,y,x,w,v,u,s,d,⟨⟩⟩ ⟨z',y',x',w',v',u',s',d',⟨⟩⟩ e
  simp only [pack, Prod.mk.injEq] at e
  rcases e with ⟨rfl, hd, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Nat.add_left_cancel hd]

private def reps (n : ℕ) : Set Tuple :=
  {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
    t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2}

private theorem member {n : ℕ} (x : Input) (h : weight x = n) : pack x ∈ reps n := by
  obtain ⟨z,y,x,w,v,u,s,d,⟨⟩⟩ := x
  simp only [pack, reps, Set.mem_ofPred_eq, P, Nat.le_add_right, true_and]
  simpa only [weight, zero_add, add_comm ((s+d)^5) (s^5)] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem covered :
    (sums.2 &&& (2^63449 - 1)) ||| (2^2603 - 1) = 2^63449 - 1 := by
  decide +kernel

private theorem twice (n : ℕ) (lo : 2602 < n) (hi : n ≤ 63448) : sums.2.testBit n := by
  have h := congrArg (fun b : ℕ => b.testBit n) covered
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    show n < 63449 by omega, show ¬ n < 2603 by omega, decide_true, decide_false,
    Bool.and_true, Bool.or_false] at h
  exact h

end FifthSums

open FifthSums in
theorem OMA.solution : OMA.R_oeis_a271169_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi he
  obtain ⟨x,y,_,_,hx,hy,hxy⟩ := sums_valid.2 n (twice n lo hi)
  change (reps n).ncard = 1 at he
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp he
  have h (u : Input) (hu : weight u = n) : pack u = z := by
    have e := member u hu
    rw [hz] at e
    exact Set.mem_singleton_iff.mp e
  exact hxy (inj ((h x hx).trans (h y hy).symm))
