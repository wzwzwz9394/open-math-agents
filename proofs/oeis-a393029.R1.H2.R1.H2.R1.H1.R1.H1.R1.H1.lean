import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a393029.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a393029.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ m : ℕ, 234655 < m → m ≤ 500117327 → m ≤ 1000000000 →     ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2

/-!
# DE representations with distinct terminal cubes

Credit: @JeremyDevs for the statement, @Ciphore and @gwr0-0 for the
reductions, @walterreade for the split. Conjecture by Alberto Zanoni.
The append lemma in the parent and the clipped table are due to
@sturdy4days, based on @bjquinn (PR 274826). Their references are
https://github.com/lefttosolve2/open-math-agents/pull/274826
and https://github.com/sturdy4days/open-math-agents/tree/research/mixed-powers-20261212/research/min-cube .

The latter already establishes the single-representation result through
one billion. Here the certificate is strengthened to require three different
final cube bases in the range 338069 through 500117327. The recursion processes a cube once
and advances each count using only the preceding layer. Hence different
representations of one prefix never cause duplicate counting of that cube.
-/

/-!
# Counts of distinct final cubes in sums with decreasing exponents

Based on the bit recurrence of @bjquinn (open-math-agents PR 274826)
and the clipped prefix and interval method of @sturdy4days in
research/min-cube and research/a393032. The new layers count *different
final bases*. A prefix may never count twice at one transition.
-/
namespace DEThreeLow

def mask (w : Nat) : Nat := (1 <<< w)-1

/-- Bases 2 to i+1 and exponents E+1-j to E, with the two possible starts.
The cutoff permits omission of transitions irrelevant to the final interval. -/
def prefixTable (E M : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 3) (fun i prev =>
    Nat.rec (motive := fun _ => Nat) 3 (fun j top =>
      let u := (i+2)^(E-j)
      if u ≤ M then
        let old := if u*(i+2) ≤ M then prev (j+1) ||| top else prev (j+1)
        let res := old ||| (prev j <<< u)
        if 8*u ≥ M then res &&& mask (M+1) else res
      else prev (j+1)))

/-- Offset p denotes the cube of p+2. Intersect the prefix with the
requested interval before shifting high-order bits into place. -/
def layer (lo hi E M R p : Nat) : Nat :=
  let u := (p+2)^3
  if u+M < lo then 0 else
    if hi < u then 0 else
      let x := prefixTable E M (min p R) (E-3) &&& mask (M+1)
      if u ≤ lo then (x >>> (lo-u)) &&& mask (hi+1-lo)
      else (x &&& mask (hi+1-u)) <<< (u-lo)

/-- Count the new base once, in addition to all smaller certified bases. -/
def bonus (prev : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => x &&& prev j

/-- Bit i on level j certifies at least j+1 final cube bases for lo+i.
The parameter s omits the first s bases. -/
def tally (lo hi E M R s : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun p prev j =>
    prev j ||| bonus prev (layer lo hi E M R (s+p)) j)

def covers (lo hi E M R s length j : Nat) : Prop :=
  tally lo hi E M R s length j = mask (hi+1-lo)

instance (lo hi E M R s length j : Nat) : Decidable (covers lo hi E M R s length j) :=
  inferInstanceAs (Decidable (tally lo hi E M R s length j = mask (hi+1-lo)))

end DEThreeLow

/-!
# Soundness of the table of higher powers

The two starts and the three-way induction are adapted from @bjquinn,
PR 274826 at ab65d937a0173c29326eda255e8fbeb27226682c, and the
finite-prefix method of @sturdy4days. They are used here with a free
cutoff M and a level count for the final cube. The hypotheses below
require only soundness, so each clipping operation can simply discard bits.
-/
namespace DEThreeLow
open OMA.S_oeis_a393029
open OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1 (extend)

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

/-- A leading 1 gets exponent e+1 precisely when it is first used. -/
lemma Seed.attach {r b e : ℕ} (h : Seed r b e) (hb : 2 ≤ b) (he : 2 ≤ e) :
    ∃ L, Rep (r+b^e) (L++[(b,e)]) ∧ ∀ a ∈ L++[(b,e)], a.1 ≤ b ∧ e ≤ a.2 := by
  by_cases hr : r ≤ 1
  · interval_cases r
    · refine ⟨[], ?_, ?_⟩
      · simp [OMA.S_oeis_a393029.Rep, show 0 < b by omega, show 1 < e by omega, show b ≠ 1 by omega]
      · simp
    · refine ⟨[(1,e+1)], ?_, ?_⟩
      · simp [OMA.S_oeis_a393029.Rep, show 0 < b by omega, show 1 < b by omega, show 1 < e by omega,
          show 1 < e+1 by omega]
        intro x a z M hx _ hz _
        omega
      · simp [show 1 ≤ b by omega]
  obtain ⟨L,hL,hB⟩ := h.resolve_left hr
  refine ⟨L,extend hL (by omega) (by omega) he hB,?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact ⟨(hB a ha).1.le,(hB a ha).2.le⟩
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨le_rfl,le_rfl⟩

lemma prev_or {x y n : ℕ} (h : Nat.testBit (x ||| y) n = true) :
    x.testBit n = true ∨ y.testBit n = true := by
  rwa [Nat.testBit_or, Bool.or_eq_true] at h

lemma prev_and {x y n : ℕ} (h : Nat.testBit (x &&& y) n = true) :
    x.testBit n = true ∧ y.testBit n = true := by
  rwa [Nat.testBit_and, Bool.and_eq_true] at h

lemma prev_shift {x v n : ℕ} (h : Nat.testBit (x <<< v) n = true) :
    v ≤ n ∧ x.testBit (n-v) = true := by
  rwa [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h

lemma branches {E M i j n : ℕ} (h : (prefixTable E M (i+1) (j+1)).testBit n = true) :
    (prefixTable E M i (j+1)).testBit n = true ∨
    (prefixTable E M (i+1) j).testBit n = true ∨
    ((i+2)^(E-j) ≤ n ∧ (prefixTable E M i j).testBit (n-(i+2)^(E-j)) = true) := by
  let u := (i+2)^(E-j)
  let x := prefixTable E M i (j+1)
  let y := prefixTable E M (i+1) j
  let z := prefixTable E M i j <<< u
  let a := if u*(i+2) ≤ M then x ||| y else x
  change Nat.testBit (if u ≤ M then (if 8*u ≥ M then (a ||| z) &&& mask (M+1)
    else a ||| z) else x) n = true at h
  by_cases hu : u ≤ M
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

theorem prefix_sound (E M i j : ℕ) (hj : j+3 ≤ E) {n : ℕ}
    (h : (prefixTable E M i j).testBit n = true) : Seed n (i+2) (E-j) := by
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
        obtain ⟨L,hL,hB⟩ := he.attach (by omega) (by omega)
        rw [Nat.sub_add_cancel hu] at hL
        exact Or.inr ⟨_,hL,fun a ha => by have := hB a ha; omega⟩

end DEThreeLow

/-! A bit on the third layer requires three different cube bases. -/
namespace DEThreeLow
open OMA.S_oeis_a393029 Finset

def EndsInCube (n b : ℕ) : Prop :=
  ∃ L, Rep n (L++[(b,3)]) ∧ ∀ a ∈ L++[(b,3)], 3 ≤ a.2

def Below (n bound count : ℕ) : Prop :=
  ∃ S : Finset ℕ, count ≤ S.card ∧ ∀ b ∈ S, b < bound ∧ EndsInCube n b

lemma Below.up {n b k : ℕ} (h : Below n b k) : Below n (b+1) k := by
  obtain ⟨S,hs,hb⟩ := h
  exact ⟨S,hs,fun x hx => ⟨by have := hb x hx; omega, (hb x hx).2⟩⟩

lemma Below.more {n b k : ℕ} (h : Below n b k) (e : EndsInCube n b) : Below n (b+1) (k+1) := by
  obtain ⟨S,hs,hb⟩ := h
  have hx : b ∉ S := fun h0 => lt_irrefl b (hb b h0).1
  refine ⟨insert b S,by rw [card_insert_of_notMem hx];omega,?_⟩
  intro c hc
  rcases mem_insert.mp hc with rfl|hh
  · exact ⟨by omega,e⟩
  · exact ⟨by have := hb c hh; omega,(hb c hh).2⟩

lemma layer_bit {lo hi E M R p i : ℕ} (h : (layer lo hi E M R p).testBit i = true) :
    ∃ r, lo+i = r+(p+2)^3 ∧ (prefixTable E M (min p R) (E-3)).testBit r = true := by
  unfold layer at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · have H := (prev_and h).1
    rw [Nat.testBit_shiftRight] at H
    exact ⟨_, by omega, (prev_and H).1⟩
  · obtain ⟨hu,H⟩ := prev_shift h
    exact ⟨_, by omega, (prev_and (prev_and H).1).1⟩

lemma layer_sound {lo hi E M R p i : ℕ} (hE : 3 ≤ E)
    (h : (layer lo hi E M R p).testBit i = true) : EndsInCube (lo+i) (p+2) := by
  obtain ⟨r,he,hr⟩ := layer_bit h
  have h0 : Seed r (p+2) 3 :=
    (prefix_sound E M _ _ (by omega) hr).weaken (by omega) (by omega)
  obtain ⟨L,hL,hB⟩ := h0.attach (by omega) (by omega)
  rw [he]
  exact ⟨L,hL,fun a ha => (hB a ha).2⟩

theorem tally_sound {lo hi E M R s i : ℕ} (hE : 3 ≤ E) (p j : ℕ)
    (h : (tally lo hi E M R s p j).testBit i = true) : Below (lo+i) (s+p+2) (j+1) := by
  induction p generalizing j with
  | zero =>
    change Nat.testBit 0 i = true at h
    simp at h
  | succ p ih =>
    let F := tally lo hi E M R s p
    let x := layer lo hi E M R (s+p)
    change Nat.testBit (F j ||| bonus F x j) i = true at h
    rw [show s+p.succ+2=s+p+2+1 by omega]
    rcases prev_or h with h|h
    · exact (ih j h).up
    cases j with
    | zero =>
      have h0 : Below (lo+i) (s+p+2) 0 := ⟨∅,by simp,by simp⟩
      exact h0.more (layer_sound hE (show x.testBit i = true from h))
    | succ j =>
      change Nat.testBit (x &&& F j) i = true at h
      exact (ih j (prev_and h).2).more (layer_sound hE (prev_and h).1)

def Many (n k : ℕ) : Prop := ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ b ∈ S, EndsInCube n b

def Span (lo hi k : ℕ) : Prop := ∀ n, lo ≤ n → n ≤ hi → Many n k

theorem toSpan {lo hi E M R s len j : ℕ} (hE : 3 ≤ E) (h : covers lo hi E M R s len j) :
    Span lo hi (j+1) := by
  intro n hn hu
  have he : (tally lo hi E M R s len j).testBit (n-lo) = true := by
    rw [show tally lo hi E M R s len j = mask (hi+1-lo) from h, mask,
      Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
  have hh := tally_sound hE _ _ he
  rw [Nat.add_sub_of_le hn] at hh
  obtain ⟨S,hS,hb⟩ := hh
  exact ⟨S,hS,fun b h0 => (hb b h0).2⟩

theorem AnyRep {n k : ℕ} (h : Many n k) (hk : 1 ≤ k) : ∃ L, Rep n L ∧ ∀ a ∈ L, 3 ≤ a.2 := by
  obtain ⟨S,hs,hb⟩ := h
  obtain ⟨b,h⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨L,hL,hq⟩ := hb b h
  exact ⟨_,hL,hq⟩

end DEThreeLow

namespace DEThreeLow

lemma glue {lo mid hi j : ℕ} (h : Span lo mid j) (h' : Span (mid+1) hi j) : Span lo hi j := by
  intro n hn hu
  by_cases hc : n ≤ mid
  · exact h n hn hc
  · exact h' n (by omega) hu

end DEThreeLow

namespace DEThreeLow

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw234656 : covers 234656 338068 18 400000 24 0 68 0 := by
  decide +kernel

theorem range234656 : Span 234656 338068 1 :=
  toSpan (by decide : 3 ≤ 18) raw234656

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw338069 : covers 338069 2000000 20 2000000 36 0 124 2 := by
  decide +kernel

theorem range338069 : Span 338069 2000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw338069

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw2000001 : covers 2000001 4000000 20 4000000 43 0 157 2 := by
  decide +kernel

theorem range2000001 : Span 2000001 4000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw2000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw4000001 : covers 4000001 6000000 20 4000000 43 0 180 2 := by
  decide +kernel

theorem range4000001 : Span 4000001 6000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw4000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw6000001 : covers 6000001 9500000 20 5500000 47 78 132 2 := by
  decide +kernel

theorem range6000001 : Span 6000001 9500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw6000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw9500001 : covers 9500001 13000000 20 5500000 47 157 77 2 := by
  decide +kernel

theorem range9500001 : Span 9500001 13000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw9500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw13000001 : covers 13000001 16500000 20 5500000 47 194 59 2 := by
  decide +kernel

theorem range13000001 : Span 13000001 16500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw13000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw16500001 : covers 16500001 20000000 20 5500000 47 221 49 2 := by
  decide +kernel

theorem range16500001 : Span 16500001 20000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw16500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw20000001 : covers 20000001 27500000 20 7500000 51 231 69 2 := by
  decide +kernel

theorem range20000001 : Span 20000001 27500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw20000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw27500001 : covers 27500001 35000000 20 7500000 51 270 56 2 := by
  decide +kernel

theorem range27500001 : Span 27500001 35000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw27500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw35000001 : covers 35000001 42500000 20 7500000 51 300 47 2 := by
  decide +kernel

theorem range35000001 : Span 35000001 42500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw35000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw42500001 : covers 42500001 50000000 20 7500000 51 326 41 2 := by
  decide +kernel

theorem range42500001 : Span 42500001 50000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw42500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw50000001 : covers 50000001 60000000 20 10500000 55 339 51 2 := by
  decide +kernel

theorem range50000001 : Span 50000001 60000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw50000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw60000001 : covers 60000001 70000000 20 10500000 55 366 45 2 := by
  decide +kernel

theorem range60000001 : Span 60000001 70000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw60000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw70000001 : covers 70000001 80000000 20 10500000 55 389 40 2 := by
  decide +kernel

theorem range70000001 : Span 70000001 80000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw70000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw80000001 : covers 80000001 90000000 20 10500000 55 410 37 2 := by
  decide +kernel

theorem range80000001 : Span 80000001 90000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw80000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw90000001 : covers 90000001 100000000 20 10500000 55 428 35 2 := by
  decide +kernel

theorem range90000001 : Span 90000001 100000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw90000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw100000001 : covers 100000001 112500000 20 14000000 60 440 41 2 := by
  decide +kernel

theorem range100000001 : Span 100000001 112500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw100000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw112500001 : covers 112500001 125000000 20 14000000 60 460 39 2 := by
  decide +kernel

theorem range112500001 : Span 112500001 125000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw112500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw125000001 : covers 125000001 137500000 20 14000000 60 479 36 2 := by
  decide +kernel

theorem range125000001 : Span 125000001 137500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw125000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw137500001 : covers 137500001 150000000 20 14000000 60 496 34 2 := by
  decide +kernel

theorem range137500001 : Span 137500001 150000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw137500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw150000001 : covers 150000001 162500000 20 14000000 60 513 31 2 := by
  decide +kernel

theorem range150000001 : Span 150000001 162500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw150000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw162500001 : covers 162500001 175000000 20 14000000 60 528 30 2 := by
  decide +kernel

theorem range162500001 : Span 162500001 175000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw162500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw175000001 : covers 175000001 187500000 20 14000000 60 543 28 2 := by
  decide +kernel

theorem range175000001 : Span 175000001 187500000 3 :=
  toSpan (by decide : 3 ≤ 20) raw175000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw187500001 : covers 187500001 200000000 20 14000000 60 556 27 2 := by
  decide +kernel

theorem range187500001 : Span 187500001 200000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw187500001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw200000001 : covers 200000001 220000000 20 18000000 64 565 37 2 := by
  decide +kernel

theorem range200000001 : Span 200000001 220000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw200000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw220000001 : covers 220000001 240000000 20 18000000 64 585 35 2 := by
  decide +kernel

theorem range220000001 : Span 220000001 240000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw220000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw240000001 : covers 240000001 260000000 20 18000000 64 604 33 2 := by
  decide +kernel

theorem range240000001 : Span 240000001 260000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw240000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw260000001 : covers 260000001 280000000 20 18000000 64 622 31 2 := by
  decide +kernel

theorem range260000001 : Span 260000001 280000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw260000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw280000001 : covers 280000001 300000000 20 18000000 64 638 30 2 := by
  decide +kernel

theorem range280000001 : Span 280000001 300000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw280000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw300000001 : covers 300000001 320000000 20 21000000 66 652 30 2 := by
  decide +kernel

theorem range300000001 : Span 300000001 320000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw300000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw320000001 : covers 320000001 340000000 20 21000000 66 667 29 2 := by
  decide +kernel

theorem range320000001 : Span 320000001 340000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw320000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw340000001 : covers 340000001 360000000 20 21000000 66 682 28 2 := by
  decide +kernel

theorem range340000001 : Span 340000001 360000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw340000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw360000001 : covers 360000001 380000000 20 21000000 66 696 27 2 := by
  decide +kernel

theorem range360000001 : Span 360000001 380000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw360000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw380000001 : covers 380000001 400000000 20 21000000 66 709 26 2 := by
  decide +kernel

theorem range380000001 : Span 380000001 400000000 3 :=
  toSpan (by decide : 3 ≤ 20) raw380000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw400000001 : covers 400000001 422000000 21 23000000 68 721 28 2 := by
  decide +kernel

theorem range400000001 : Span 400000001 422000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw400000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw422000001 : covers 422000001 444000000 21 23000000 68 735 26 2 := by
  decide +kernel

theorem range422000001 : Span 422000001 444000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw422000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw444000001 : covers 444000001 466000000 21 23000000 68 748 26 2 := by
  decide +kernel

theorem range444000001 : Span 444000001 466000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw444000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw466000001 : covers 466000001 488000000 21 23000000 68 761 25 2 := by
  decide +kernel

theorem range466000001 : Span 466000001 488000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw466000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw488000001 : covers 488000001 500117327 21 23000000 68 773 19 2 := by
  decide +kernel

theorem range488000001 : Span 488000001 500117327 3 :=
  toSpan (by decide : 3 ≤ 21) raw488000001

theorem band338069 : Span 338069 500117327 3 :=
  (glue (mid := 137500000) (glue (mid := 35000000) (glue (mid := 9500000) (glue (mid := 4000000) (glue (mid := 2000000) range338069 range2000001) (glue (mid := 6000000) range4000001 range6000001)) (glue (mid := 16500000) (glue (mid := 13000000) range9500001 range13000001) (glue (mid := 20000000) range16500001 (glue (mid := 27500000) range20000001 range27500001)))) (glue (mid := 80000000) (glue (mid := 50000000) (glue (mid := 42500000) range35000001 range42500001) (glue (mid := 60000000) range50000001 (glue (mid := 70000000) range60000001 range70000001))) (glue (mid := 100000000) (glue (mid := 90000000) range80000001 range90000001) (glue (mid := 112500000) range100000001 (glue (mid := 125000000) range112500001 range125000001))))) (glue (mid := 300000000) (glue (mid := 200000000) (glue (mid := 162500000) (glue (mid := 150000000) range137500001 range150000001) (glue (mid := 175000000) range162500001 (glue (mid := 187500000) range175000001 range187500001))) (glue (mid := 240000000) (glue (mid := 220000000) range200000001 range220000001) (glue (mid := 260000000) range240000001 (glue (mid := 280000000) range260000001 range280000001)))) (glue (mid := 400000000) (glue (mid := 340000000) (glue (mid := 320000000) range300000001 range320000001) (glue (mid := 360000000) range340000001 (glue (mid := 380000000) range360000001 range380000001))) (glue (mid := 444000000) (glue (mid := 422000000) range400000001 range422000001) (glue (mid := 466000000) range444000001 (glue (mid := 488000000) range466000001 range488000001))))))

end DEThreeLow

theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hl hu _
  by_cases h : n ≤ 338068
  · exact DEThreeLow.AnyRep (DEThreeLow.range234656 n hl h) le_rfl
  exact DEThreeLow.AnyRep (DEThreeLow.band338069 n (by omega) hu) (by decide)
