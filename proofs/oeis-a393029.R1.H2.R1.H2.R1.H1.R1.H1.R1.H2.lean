import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a393029.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a393029.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ m : ℕ, 500117327 < m → m ≤ 1000000000 →     ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2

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
final cube bases in the range 500117328 through 1200000000. The recursion processes a cube once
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
namespace DEThreeHigh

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

end DEThreeHigh

/-!
# Soundness of the table of higher powers

The two starts and the three-way induction are adapted from @bjquinn,
PR 274826 at ab65d937a0173c29326eda255e8fbeb27226682c, and the
finite-prefix method of @sturdy4days. They are used here with a free
cutoff M and a level count for the final cube. The hypotheses below
require only soundness, so each clipping operation can simply discard bits.
-/
namespace DEThreeHigh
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

end DEThreeHigh

/-! A bit on the third layer requires three different cube bases. -/
namespace DEThreeHigh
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

end DEThreeHigh

namespace DEThreeHigh

lemma glue {lo mid hi j : ℕ} (h : Span lo mid j) (h' : Span (mid+1) hi j) : Span lo hi j := by
  intro n hn hu
  by_cases hc : n ≤ mid
  · exact h n hn hc
  · exact h' n (by omega) hu

end DEThreeHigh

namespace DEThreeHigh

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw500117328 : covers 500117328 525117327 21 25500000 70 779 26 2 := by
  decide +kernel

theorem range500117328 : Span 500117328 525117327 3 :=
  toSpan (by decide : 3 ≤ 21) raw500117328

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw525117328 : covers 525117328 550117327 21 25500000 70 792 26 2 := by
  decide +kernel

theorem range525117328 : Span 525117328 550117327 3 :=
  toSpan (by decide : 3 ≤ 21) raw525117328

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw550117328 : covers 550117328 575117327 21 25500000 70 805 25 2 := by
  decide +kernel

theorem range550117328 : Span 550117328 575117327 3 :=
  toSpan (by decide : 3 ≤ 21) raw550117328

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw575117328 : covers 575117328 600117327 21 25500000 70 818 24 2 := by
  decide +kernel

theorem range575117328 : Span 575117328 600117327 3 :=
  toSpan (by decide : 3 ≤ 21) raw575117328

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw600117328 : covers 600117328 625117327 21 25500000 70 830 24 2 := by
  decide +kernel

theorem range600117328 : Span 600117328 625117327 3 :=
  toSpan (by decide : 3 ≤ 21) raw600117328

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw625117328 : covers 625117328 650000000 21 25500000 70 842 23 2 := by
  decide +kernel

theorem range625117328 : Span 625117328 650000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw625117328

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw650000001 : covers 650000001 675000000 21 27500000 71 852 24 2 := by
  decide +kernel

theorem range650000001 : Span 650000001 675000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw650000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw675000001 : covers 675000001 700000000 21 27500000 71 864 22 2 := by
  decide +kernel

theorem range675000001 : Span 675000001 700000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw675000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw700000001 : covers 700000001 725000000 21 27500000 71 875 22 2 := by
  decide +kernel

theorem range700000001 : Span 700000001 725000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw700000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw725000001 : covers 725000001 750000000 21 27500000 71 885 22 2 := by
  decide +kernel

theorem range725000001 : Span 725000001 750000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw725000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw750000001 : covers 750000001 775000000 21 27500000 71 896 21 2 := by
  decide +kernel

theorem range750000001 : Span 750000001 775000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw750000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw775000001 : covers 775000001 800000000 21 27500000 71 906 21 2 := by
  decide +kernel

theorem range775000001 : Span 775000001 800000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw775000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw800000001 : covers 800000001 825000000 21 29000000 72 915 21 2 := by
  decide +kernel

theorem range800000001 : Span 800000001 825000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw800000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw825000001 : covers 825000001 850000000 21 29000000 72 925 21 2 := by
  decide +kernel

theorem range825000001 : Span 825000001 850000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw825000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw850000001 : covers 850000001 875000000 21 29000000 72 935 20 2 := by
  decide +kernel

theorem range850000001 : Span 850000001 875000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw850000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw875000001 : covers 875000001 900000000 21 29000000 72 944 20 2 := by
  decide +kernel

theorem range875000001 : Span 875000001 900000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw875000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw900000001 : covers 900000001 925000000 21 29000000 72 954 19 2 := by
  decide +kernel

theorem range900000001 : Span 900000001 925000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw900000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw925000001 : covers 925000001 950000000 21 29000000 72 963 19 2 := by
  decide +kernel

theorem range925000001 : Span 925000001 950000000 3 :=
  toSpan (by decide : 3 ≤ 21) raw925000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw950000001 : covers 950000001 975000000 22 32000000 74 970 20 2 := by
  decide +kernel

theorem range950000001 : Span 950000001 975000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw950000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw975000001 : covers 975000001 1000000000 22 32000000 74 979 20 2 := by
  decide +kernel

theorem range975000001 : Span 975000001 1000000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw975000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1000000001 : covers 1000000001 1025000000 22 32000000 74 988 19 2 := by
  decide +kernel

theorem range1000000001 : Span 1000000001 1025000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1000000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1025000001 : covers 1025000001 1050000000 22 32000000 74 996 19 2 := by
  decide +kernel

theorem range1025000001 : Span 1025000001 1050000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1025000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1050000001 : covers 1050000001 1075000000 22 32000000 74 1004 19 2 := by
  decide +kernel

theorem range1050000001 : Span 1050000001 1075000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1050000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1075000001 : covers 1075000001 1100000000 22 32000000 74 1013 18 2 := by
  decide +kernel

theorem range1075000001 : Span 1075000001 1100000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1075000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1100000001 : covers 1100000001 1125000000 22 32000000 74 1021 18 2 := by
  decide +kernel

theorem range1100000001 : Span 1100000001 1125000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1100000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1125000001 : covers 1125000001 1150000000 22 32000000 74 1029 17 2 := by
  decide +kernel

theorem range1125000001 : Span 1125000001 1150000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1125000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1150000001 : covers 1150000001 1175000000 22 32000000 74 1036 18 2 := by
  decide +kernel

theorem range1150000001 : Span 1150000001 1175000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1150000001

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw1175000001 : covers 1175000001 1200000000 22 32000000 74 1044 17 2 := by
  decide +kernel

theorem range1175000001 : Span 1175000001 1200000000 3 :=
  toSpan (by decide : 3 ≤ 22) raw1175000001

theorem band500117328 : Span 500117328 1200000000 3 :=
  (glue (mid := 850000000) (glue (mid := 675000000) (glue (mid := 575117327) (glue (mid := 525117327) range500117328 (glue (mid := 550117327) range525117328 range550117328)) (glue (mid := 625117327) (glue (mid := 600117327) range575117328 range600117328) (glue (mid := 650000000) range625117328 range650000001))) (glue (mid := 750000000) (glue (mid := 700000000) range675000001 (glue (mid := 725000000) range700000001 range725000001)) (glue (mid := 800000000) (glue (mid := 775000000) range750000001 range775000001) (glue (mid := 825000000) range800000001 range825000001)))) (glue (mid := 1025000000) (glue (mid := 925000000) (glue (mid := 875000000) range850000001 (glue (mid := 900000000) range875000001 range900000001)) (glue (mid := 975000000) (glue (mid := 950000000) range925000001 range950000001) (glue (mid := 1000000000) range975000001 range1000000001))) (glue (mid := 1100000000) (glue (mid := 1050000000) range1025000001 (glue (mid := 1075000000) range1050000001 range1075000001)) (glue (mid := 1150000000) (glue (mid := 1125000000) range1100000001 range1125000001) (glue (mid := 1175000000) range1150000001 range1175000001)))))

end DEThreeHigh

theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hl hu
  exact DEThreeHigh.AnyRep (DEThreeHigh.band500117328 n hl (by omega)) (by decide)
