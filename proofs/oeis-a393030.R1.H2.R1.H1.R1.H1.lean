import OMAReductions.R_oeis_a393030_R1_H2_R1_H1_R1

-- Step oeis-a393030.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a393030.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 115000000 ≤ n → n ≤ 142500000 → n ≤ 170000000 →     ∃ L, Rep n L ∧ ∀ a ∈ L, 4 ≤ a.2

/-!
# Fourth-power prefix interval for A393030

Alberto Zanoni's conjecture. Statement by @JeremyDevs, first reduction by
@Ciphore and interval split by @walterreade. The parent and its place
lemma are by @sturdy4days adapting @bjquinn, PR #274826.
The coverage of 115000000 through 170000000 was already proved for
A393032 by @sturdy4days. See the fourth theorem in Bound.lean at
https://github.com/sturdy4days/open-math-agents/tree/f49e1979edced844b95d99707f0ed8f32c9f3e7c/research/a393032
and the underlying bit induction at
https://github.com/lefttosolve2/open-math-agents/pull/274826 .

This proof adapts the clipped recurrence with independent power cutoffs.
Instead of carrying every term, we omit the expensive transitions and
verify a short list of explicit representations for all remaining gaps.
Here 114138546 through 142500000 has 37 explicit exceptions to the restricted table.
Both parts of the certificate reduce in the kernel.
-/

/-!
# Cover by fourth powers and a table with separate cutoffs

The prefix recurrence builds on @bjquinn (open-math-agents PR 274826)
and the clipped interval method of @sturdy4days (research/a393032).
Independent cutoffs for fifth and higher powers keep the table small.
Omitted points are certified separately with explicit lists.
-/
namespace FourthStepLow

def mask (w : Nat) : Nat := (1 <<< w)-1

/-- For base i+1 or less, exponents E+1-j to E and either possible start.
P bounds new fifth powers, Q bounds all higher powers. -/
def table (E M P Q : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 3) (fun i prev =>
    Nat.rec (motive := fun _ => Nat) 3 (fun j top =>
      let u := (i+2)^(E-j)
      if u ≤ (if E-j = 5 then P else Q) then
        let old := if u*(i+2) ≤ Q then prev (j+1) ||| top else prev (j+1)
        let res := old ||| (prev j <<< u)
        if 8*u ≥ M then res &&& mask (M+1) else res
      else prev (j+1)))

/-- Only prefixes below the new base are eligible for this shift. -/
def layer (lo hi E M P Q R p : Nat) : Nat :=
  let u := (p+2)^4
  if hi < u then 0 else
    let x := table E M P Q (min p R) (E-4)
    if u ≤ lo then (x >>> (lo-u)) &&& mask (hi+1-lo)
    else (x &&& mask (hi+1-u)) <<< (u-lo)

def window (lo hi E M P Q R : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun p prev =>
    prev ||| layer lo hi E M P Q R p)

def marks (lo : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< (x-lo)) ||| marks lo xs

def covers (lo hi E M P Q R count : Nat) (xs : List Nat) : Prop :=
  (window lo hi E M P Q R count ||| marks lo xs) = mask (hi+1-lo)

instance (lo hi E M P Q R count : Nat) (xs : List Nat) :
    Decidable (covers lo hi E M P Q R count xs) :=
  inferInstanceAs (Decidable ((window lo hi E M P Q R count ||| marks lo xs) = mask (hi+1-lo)))

end FourthStepLow

/-!
# Soundness of the table of higher powers

The two starts and the three-way induction are adapted from @bjquinn,
PR 274826 at ab65d937a0173c29326eda255e8fbeb27226682c, and the
finite-prefix method of @sturdy4days. They are used here with three
independent cutoffs and a fourth-power terminal layer. The hypotheses below
require only soundness, so each clipping operation can simply discard bits.
-/
namespace FourthStepLow
open OMA.S_oeis_a393030
open OMA.R_oeis_a393030_R1_H2_R1 (place)

def Seed (r b e : ℕ) : Prop :=
  r ≤ 1 ∨ ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 < b ∧ e < a.2

lemma Seed.weaken {r b e b' e' : ℕ} (h : Seed r b e) (hb : b ≤ b') (he : e' ≤ e) :
    Seed r b' e' := by
  rcases h with h|⟨L,hL,hb'⟩
  · exact Or.inl h
  · exact Or.inr ⟨L,hL,fun x hx =>
      ⟨lt_of_lt_of_le (hb' x hx).1 hb,lt_of_le_of_lt he (hb' x hx).2⟩⟩

lemma from_three {n b e : ℕ} (h : Nat.testBit 3 n = true) : Seed n b e := by
  have hh := Nat.testBit_two_pow_sub_one 2 n
  change Nat.testBit 3 n = decide (n < 2) at hh
  rw [h, eq_comm, decide_eq_true_eq] at hh
  exact Or.inl (by omega)

lemma prev_or {x y n : ℕ} (h : Nat.testBit (x ||| y) n = true) :
    x.testBit n = true ∨ y.testBit n = true := by
  rwa [Nat.testBit_or, Bool.or_eq_true] at h

lemma prev_and {x y n : ℕ} (h : Nat.testBit (x &&& y) n = true) :
    x.testBit n = true ∧ y.testBit n = true := by
  rwa [Nat.testBit_and, Bool.and_eq_true] at h

lemma prev_shift {x v n : ℕ} (h : Nat.testBit (x <<< v) n = true) :
    v ≤ n ∧ x.testBit (n-v) = true := by
  rwa [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h

lemma branches {E M P Q i j n : ℕ} (h : (table E M P Q (i+1) (j+1)).testBit n = true) :
    (table E M P Q i (j+1)).testBit n = true ∨
    (table E M P Q (i+1) j).testBit n = true ∨
    ((i+2)^(E-j) ≤ n ∧ (table E M P Q i j).testBit (n-(i+2)^(E-j)) = true) := by
  let u := (i+2)^(E-j)
  let x := table E M P Q i (j+1)
  let y := table E M P Q (i+1) j
  let z := table E M P Q i j <<< u
  let a := if u*(i+2) ≤ Q then x ||| y else x
  change Nat.testBit (if u ≤ (if E-j = 5 then P else Q) then (if 8*u ≥ M then (a ||| z) &&& mask (M+1)
    else a ||| z) else x) n = true at h
  by_cases hu : u ≤ (if E-j = 5 then P else Q)
  · rw [if_pos hu] at h
    have h1 : (a ||| z).testBit n = true := by
      split at h
      · exact (prev_and h).1
      · exact h
    rcases prev_or h1 with h2|h2
    · unfold a at h2
      split at h2
      · exact (prev_or h2).imp_right Or.inl
      · exact Or.inl h2
    · exact Or.inr (Or.inr (prev_shift h2))
  · rw [if_neg hu] at h
    exact Or.inl h

theorem prefix_sound (E M P Q i j : ℕ) (hj : j+3 ≤ E) {n : ℕ}
    (h : (table E M P Q i j).testBit n = true) : Seed n (i+2) (E-j) := by
  induction i generalizing j n with
  | zero => exact from_three h
  | succ i ih =>
    induction j generalizing n with
    | zero => exact from_three h
    | succ j jh =>
      rcases branches h with h0|h0|⟨hu,h0⟩
      · exact (ih _ hj h0).weaken (by omega) le_rfl
      · exact (jh (by omega) h0).weaken le_rfl (by omega)
      · have he := ih j (by omega) h0
        obtain ⟨L,hL,hB⟩ := place (b:=i+2) (e:=E-j) (by omega) (by omega) he
        rw [Nat.sub_add_cancel hu] at hL
        exact Or.inr ⟨_,hL,fun a ha => by have := hB a ha; omega⟩

end FourthStepLow

/-! Reconstruct the prefix represented by each shifted bit and each explicit witness. -/
namespace FourthStepLow
open OMA.S_oeis_a393030
open OMA.R_oeis_a393030_R1_H2_R1 (place)

def Good (n : ℕ) : Prop := ∃ L, Rep n L ∧ ∀ a ∈ L, 4 ≤ a.2

lemma layer_bit {lo hi E M P Q R p i : ℕ}
    (h : (layer lo hi E M P Q R p).testBit i = true) :
    ∃ r, lo+i = r+(p+2)^4 ∧ (table E M P Q (min p R) (E-4)).testBit r = true := by
  unfold layer at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · have H := (prev_and h).1
    rw [Nat.testBit_shiftRight] at H
    exact ⟨_,by omega,H⟩
  · obtain ⟨hu,H⟩ := prev_shift h
    exact ⟨_,by omega,(prev_and H).1⟩

theorem recover {lo hi E M P Q R i : ℕ} (hE : 4 ≤ E) (count : ℕ)
    (h : (window lo hi E M P Q R count).testBit i = true) : Good (lo+i) := by
  induction count with
  | zero =>
    change Nat.testBit 0 i = true at h
    simp at h
  | succ p ih =>
    change Nat.testBit (window lo hi E M P Q R p ||| layer lo hi E M P Q R p) i = true at h
    rcases prev_or h with h|h
    · exact ih h
    obtain ⟨r,he,hr⟩ := layer_bit h
    have h0 : Seed r (p+2) 4 :=
      (prefix_sound E M P Q _ _ (by omega) hr).weaken (by omega) (by omega)
    obtain ⟨L,hL,hB⟩ := place (b:=p+2) (e:=4) (by omega) (by omega) h0
    rw [he]
    exact ⟨_,hL,fun a ha => (hB a ha).2⟩

/-- A short list, largest base first. A residual of one encodes the optional 1. -/
def fits (b e n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (n ≤ 1)
  | (x,k) :: xs =>
    decide (2 ≤ x ∧ x < b ∧ e < k ∧ x^k ≤ n) && fits x k (n-x^k) xs

lemma fits_sound {b e n : ℕ} (xs : List (ℕ × ℕ)) (he : 1 ≤ e) (h : fits b e n xs = true) :
    Seed n b e := by
  induction xs generalizing n b e with
  | nil =>
    exact Or.inl (of_decide_eq_true h)
  | cons a xs ih =>
    obtain ⟨x,k⟩ := a
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx,hxb,hk,hn⟩,hh⟩ := h
    have h0 := ih (by omega) hh
    obtain ⟨L,hL,hB⟩ := place (b:=x) (e:=k) hx (by omega) h0
    rw [Nat.sub_add_cancel hn] at hL
    exact Or.inr ⟨_,hL,fun a ha => by have := hB a ha; omega⟩

def certified (lo : ℕ) : List ℕ → List (List (ℕ × ℕ)) → Bool
  | [], [] => true
  | n :: ns, xs :: ls => decide (1 < n ∧ lo ≤ n) && fits (n+1) 3 n xs && certified lo ns ls
  | _, _ => false

lemma exception {lo i : ℕ} {ns : List ℕ} {ls : List (List (ℕ × ℕ))}
    (hc : certified lo ns ls = true) (h : (marks lo ns).testBit i = true) : Good (lo+i) := by
  induction ns generalizing ls with
  | nil => simp [marks] at h
  | cons n ns ih =>
    cases ls with
    | nil => simp [certified] at hc
    | cons xs ls =>
      simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hn,hl⟩,hs⟩,ht⟩ := hc
      rw [marks] at h
      rcases prev_or h with h|h
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        rw [show lo+i=n by omega]
        obtain ⟨L,hL,hB⟩ := (fits_sound xs (by decide) hs).resolve_left (by omega)
        exact ⟨L,hL,fun a ha => (hB a ha).2⟩
      · exact ih ht h

def Span (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n ≤ hi → Good n

theorem span {lo hi E M P Q R count : ℕ} {ns : List ℕ} (ls : List (List (ℕ × ℕ)))
    (hE : 4 ≤ E) (h : covers lo hi E M P Q R count ns) (hc : certified lo ns ls = true) :
    Span lo hi := by
  intro n hn hu
  have he : (window lo hi E M P Q R count ||| marks lo ns).testBit (n-lo) = true := by
    rw [show (window lo hi E M P Q R count ||| marks lo ns) = mask (hi+1-lo) from h, mask,
      Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
  rw [← Nat.add_sub_of_le hn]
  exact (prev_or he).elim (recover hE count) (exception hc)

end FourthStepLow

namespace FourthStepLow

set_option maxHeartbeats 0 in
theorem bits120000000 : covers 114138546 120000000 23 120000000 79235168 70000000 37 108 [114618424, 114809360, 115097955, 115420025, 116252295, 117139680, 117472328, 119347816, 119435191] := by
  decide +kernel

theorem ok120000000 : Span 114138546 120000000 :=
  span
    [[(41,4),(15,5),(13,6),(10,8),(5,9),(3,10),(2,22)],
    [(44,4),(29,5),(21,6),(9,7),(2,10)],
    [(30,4),(24,5),(21,6),(10,7),(5,10),(3,12),(2,18)],
    [(53,4),(40,5),(9,6),(8,7),(5,9),(3,12),(2,14)],
    [(27,4),(17,5),(9,7),(8,8),(6,9),(5,10),(4,11),(3,13),(2,26)],
    [(47,4),(23,5),(21,6),(11,7),(4,9),(3,11),(2,17)],
    [(39,5),(8,6),(6,9),(4,12),(2,17)],
    [(48,4),(33,5),(10,6),(9,7),(5,9),(3,10),(2,26)],
    [(40,4),(21,5),(14,7),(7,8),(4,10),(3,12),(2,15)]]
    (by decide) bits120000000 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem bits126000000 : covers 120000001 126000000 23 126000000 79235168 70000000 37 108 [121561104, 122146199, 122271022, 122566504, 124485199] := by
  decide +kernel

theorem ok126000000 : Span 120000001 126000000 :=
  span
    [[(55,4),(17,5),(13,6),(10,8),(5,9),(4,11),(2,14)],
    [(38,4),(14,5),(11,7),(10,8),(3,9),(2,14)],
    [(30,4),(29,5),(21,6),(9,7),(5,9),(3,10),(2,23)],
    [(53,4),(17,5),(11,7),(5,8),(4,12),(3,16),(2,25)],
    [(47,4),(19,5),(15,6),(14,7),(4,9),(3,10),(2,12)]]
    (by decide) bits126000000 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem bits132000000 : covers 126000001 132000000 23 132000000 79235168 70000000 37 108 [126121224, 127336383, 127413743, 127829583, 127958013, 129017639, 129407844, 130588529, 130769712, 131441637, 131590039] := by
  decide +kernel

theorem ok132000000 : Span 126000001 132000000 :=
  span
    [[(33,4),(26,5),(14,6),(5,7),(4,13),(3,14),(2,25)],
    [(43,4),(40,5),(16,6),(6,8),(5,9),(3,10),(2,20)],
    [(35,4),(15,5),(12,6),(10,7),(9,8),(5,9),(3,10),(2,26)],
    [(35,4),(30,5),(16,6),(7,7),(6,8),(5,9),(4,11),(3,16),(2,25)],
    [(38,4),(19,5),(14,6),(11,7),(8,8),(5,9),(4,10),(3,16),(2,25)],
    [(40,4),(27,5),(21,6),(8,7),(6,8),(4,11),(3,13),(2,24)],
    [(43,4),(14,7),(7,8),(5,10),(3,14),(2,18)],
    [(38,4),(29,5),(10,6),(9,7),(7,8),(6,9),(5,10),(3,16),(2,25)],
    [(34,4),(21,5),(18,6),(12,7),(5,8),(4,12),(3,14),(2,25)],
    [(42,4),(27,5),(22,6),(6,7),(3,10),(2,18)],
    [(56,4),(19,5),(14,6),(9,8),(3,13),(2,26)]]
    (by decide) bits132000000 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem bits137500000 : covers 132000001 137500000 23 137500000 79235168 70000000 37 108 [132352072, 132712391, 132736991, 133704760, 135963375, 136371349, 137144103] := by
  decide +kernel

theorem ok137500000 : Span 132000001 137500000 :=
  span
    [[(43,4),(39,5),(11,7),(7,8),(5,10),(3,13),(2,21)],
    [(31,4),(25,5),(10,7),(8,8),(5,10),(4,12),(3,13),(2,26)],
    [(23,4),(20,5),(17,6),(7,7),(6,8),(5,9),(4,13),(2,25)],
    [(51,4),(41,5),(12,6),(6,7),(5,9),(4,10),(3,14),(2,15)],
    [(33,5),(18,6),(13,7),(3,10),(2,13)],
    [(34,4),(21,6),(9,7),(5,8),(3,16),(2,20)],
    [(25,4),(16,5),(14,6),(11,7),(7,9),(4,10),(3,11),(2,26)]]
    (by decide) bits137500000 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem bits142500000 : covers 137500001 142500000 23 142500000 79235168 70000000 37 108 [139240625, 139683136, 140078054, 141714654, 141986341] := by
  decide +kernel

theorem ok142500000 : Span 137500001 142500000 :=
  span
    [[(29,4),(26,5),(15,6),(8,7),(7,8),(5,9),(4,13),(3,14),(2,25)],
    [(36,4),(30,5),(17,6),(11,7),(9,8),(6,9),(3,11),(2,24)],
    [(35,4),(24,5),(16,6),(14,7),(7,8),(4,10),(3,13),(2,14)],
    [(41,4),(19,5),(14,7),(8,8),(5,10),(4,11),(2,18)],
    [(24,4),(18,5),(15,6),(10,8),(5,10),(4,11),(3,15),(2,16)]]
    (by decide) bits142500000 (by decide +kernel)

end FourthStepLow

namespace FourthStepLow

lemma join {lo m hi : ℕ} (h : Span lo m) (h' : Span (m+1) hi) : Span lo hi := by
  intro n hl hu
  by_cases hc : n ≤ m
  · exact h n hl hc
  · exact h' n (by omega) hu

theorem lower : Span 114138546 142500000 :=
  join (join (join (join ok120000000 ok126000000) ok132000000) ok137500000) ok142500000

end FourthStepLow

theorem OMA.solution : OMA.R_oeis_a393030_R1_H2_R1_H1_R1.H1 := by
  intro n hl hu _
  exact FourthStepLow.lower n (by omega) hu
