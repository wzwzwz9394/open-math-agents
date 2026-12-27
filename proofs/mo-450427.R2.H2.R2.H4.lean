import OMAReductions.R_mo_450427_R2_H2_R2
import Mathlib

/-!
# Prescribed endpoints in the prime-sum graph

Credit: @mjkang-estrella

Brendan McKay's question, https://mathoverflow.net/questions/450427 .
Target: https://lefttosolve.com/p/mo-450427.R2.H2.R2.H4
@jagraj28 formalized the question. @bigdegenenergy reduced it to induction
and @samuelsongsam isolated this interval in
https://github.com/lefttosolve2/open-math-agents/pull/337756 .
That reduction already reports independent work on the large structural
band. We use the following specific construction.

Write p = m+n+1 and require p-4, p, p+2 and p+6 to be prime. List the
strip m+1 through n in alternating order m+1, n, m+3, n-2, ... .
A pair of positions at distance 1 or 5 then always has prime sum.
The graph on any even number of positions at least ten, with distances
1 and 5, has spanning paths between arbitrary opposite colors. To
increase the length by ten, one can always cut a path at an edge
among its first five or last five positions. An internal vertex chosen
from the three boundary labels has at most one neighbor outside the five.
The two intervals can be joined at those positions by jumps of five.

A short list of primes with bounded successive gaps provides each
vertex with a neighbor across the cut between the core and strip.
For two odd endpoints inside the strip, start with a path to n-1 and
break it just before the second endpoint. The two available edges
from n-1 let us use the odd core to connect the exposed ends.

We reuse, with the indicated changes, @ddanila's finite certificates
and path manipulation code (Apache-2.0, including the use of @vavo's
block insertion criterion from note 2615866):
https://github.com/lefttosolve2/open-math-agents/blob/1d748efbaae2ed4e3576d93f24cd2185ab957e66/proofs/mo-450427.R1.H2.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/1d748efbaae2ed4e3576d93f24cd2185ab957e66/proofs/mo-450427.R2.H2.R1.H2.R1.H1.lean
Only the finite cases through 120 are retained. These two modules
cannot be imported by a sibling proof. The extension uses the same
notions of paths, with a new proof for the interior odd endpoints.
The large windows use Lucas primality certificates. The certificate
code comes from our RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1.H2.R1.H1
and mse-2931716.R1.H1.R1.H1, adapted there from @bigdegenenergy's
mse-4756846.R1.H2.R1.H2.R1.H3.R1.H1, also crediting mo-239499.R2.H1.R1.H2.R2.H4.R1.H3
and oeis-a113890.R1.H1.R1.H4.R1.H3. We include our preceding finite
band here for an unconditional result through 3191931803815352037338669.
The unbounded conjecture remains open.
-/

open List OMA.S_mo_450427
namespace PrimePaths

def Link (x y : ℕ) : Prop := x % 2 ≠ y % 2 ∧ (x+y).Prime

theorem flip {x y : ℕ} (h : Link x y) : Link y x :=
  ⟨Ne.symm h.1, by rw [add_comm]; exact h.2⟩

def Span (l : List ℕ) (a b : ℕ) : Prop :=
  ∃ p : List ℕ, p.Perm l ∧ p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain Link

def Full (l : List ℕ) : Prop :=
  l.length % 2 = 0 ∧ (∀ a : ℕ, ∃ b ∈ l, a % 2 ≠ b % 2) ∧
  ∀ a ∈ l, ∀ b ∈ l, a % 2 ≠ b % 2 → Span l a b

theorem carry {l r : List ℕ} {a b : ℕ} (h : Span l a b) (hp : l.Perm r) :
    Span r a b := by
  obtain ⟨p,hp',ha,hb,hc⟩ := h
  exact ⟨p,hp'.trans hp,ha,hb,hc⟩

theorem edge_path {a b : ℕ} (h : Link a b) : Full [a,b] := by
  have hn := h.1
  refine ⟨by simp, ?_, ?_⟩
  · intro x
    by_cases e : x%2 = a%2
    · exact ⟨b,by simp, by omega⟩
    · exact ⟨a,by simp,e⟩
  · intro x hx y hy hxy
    simp only [mem_cons, not_mem_nil, or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · contradiction
    · exact ⟨_, Perm.refl _, rfl, rfl, by simpa using h⟩
    · exact ⟨_, Perm.swap _ _ [], rfl, rfl, by simpa using flip h⟩
    · contradiction

/-- Pair consecutive positions of a list of even length. If a strict
majority are marked, one of these pairs has both ends marked. -/
theorem consecutive (mark : ℕ → Bool) (p : List ℕ) (he : p.length % 2 = 0)
    (h : p.length < 2 * p.countP mark) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ),
      p = l ++ x :: y :: r ∧ mark x = true ∧ mark y = true := by
  match p with
  | [] => simp at h
  | [_] => simp at he
  | x :: y :: t =>
    by_cases e : mark x = true ∧ mark y = true
    · exact ⟨[], x, y, t, rfl, e⟩
    simp only [length_cons, countP_cons] at he h
    have hm : t.length < 2 * t.countP mark := by
      split_ifs at h with hy hx <;> first | exact (e ⟨hx,hy⟩).elim | omega
    obtain ⟨l,u,v,r,ht,hu,hv⟩ := consecutive mark t (by omega) hm
    exact ⟨x :: y :: l, u, v, r, by simp [ht], hu, hv⟩

theorem bridge {s t : List ℕ} {a b x y : ℕ} (h : Span s a x)
    (g : Span t y b) (e : Link x y) : Span (s ++ t) a b := by
  obtain ⟨p,hp,ha,hx,hc⟩ := h
  obtain ⟨q,hq,hy,hb,hd⟩ := g
  refine ⟨p ++ q, hp.append hq, by simp [head?_append, ha],
    by simp [getLast?_append, hb], hc.append hd ?_⟩
  simpa [hx,hy] using e

/-- Insert a path between two successive vertices. -/
theorem splice {l r t : List ℕ} {a b x y u v : ℕ}
    (ha : (l ++ x :: y :: r).head? = some a)
    (hb : (l ++ x :: y :: r).getLast? = some b)
    (hc : (l ++ x :: y :: r).IsChain Link)
    (h : Span t u v) (hx : Link x u) (hy : Link y v) :
    Span ((l ++ x :: y :: r) ++ t) a b := by
  have he : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
  rw [he] at ha hb hc ⊢
  obtain ⟨hl,hr,_⟩ := isChain_append.mp hc
  have h₁ : Span (l ++ [x]) a x := by
    refine ⟨_, Perm.refl _, ?_, by simp, hl⟩
    rwa [head?_append_of_ne_nil _ (by simp)] at ha
  have h₂ : Span (y :: r) y b := by
    refine ⟨_, Perm.refl _, rfl, ?_, hr⟩
    rwa [getLast?_append_of_ne_nil _ (by simp)] at hb
  apply carry (bridge (bridge h₁ h hx) h₂ (flip hy))
  simp only [append_assoc]
  exact (perm_append_comm.append_left [x]).append_left l

def Touches (s t : List ℕ) : Prop :=
  ∃ mark : ℕ → Bool, s.length < 2 * s.countP mark ∧
    ∀ x, mark x = true → ∃ y ∈ t, Link x y

theorem marked_path {s t : List ℕ} {a b : ℕ} (hs : Full s)
    (h : Span s a b) (ht : Touches s t) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ) (u v : ℕ),
      (l ++ x :: y :: r).Perm s ∧
      (l ++ x :: y :: r).head? = some a ∧ (l ++ x :: y :: r).getLast? = some b ∧
      (l ++ x :: y :: r).IsChain Link ∧ Link x y ∧
      x ∈ s ∧ y ∈ s ∧ u ∈ t ∧ v ∈ t ∧ Link x u ∧ Link y v := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  obtain ⟨mark,hm,hw⟩ := ht
  rw [← hp.countP_eq mark, ← hp.length_eq] at hm
  obtain ⟨l,x,y,r,rfl,hx,hy⟩ :=
    consecutive mark p (by rw [hp.length_eq]; exact hs.1) hm
  obtain ⟨u,hu,hxu⟩ := hw _ hx
  obtain ⟨v,hv,hyv⟩ := hw _ hy
  exact ⟨l,x,y,r,u,v,hp,ha,hb,hc,(isChain_cons_cons.mp (isChain_append.mp hc).2.1).1,
    hp.mem_iff.mp (by simp),hp.mem_iff.mp (by simp),hu,hv,hxu,hyv⟩

theorem start_left {s t : List ℕ} (hs : Full s) (ht : Full t) (h : Touches s t)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s ++ t) (hab : a%2 ≠ b%2) :
    Span (s ++ t) a b := by
  rcases mem_append.mp hb with hb | hb
  · obtain ⟨l,x,y,r,u,v,hp,h₁,h₂,hc,hxy,_,_,hu,hv,hx,hy⟩ :=
      marked_path hs (hs.2.2 a ha b hb hab) h
    have huvp : u%2 ≠ v%2 := by
      have := hx.1
      have := hy.1
      have := hxy.1
      omega
    exact carry (splice h₁ h₂ hc (ht.2.2 _ hu _ hv huvp) hx hy) (hp.append_right t)
  · obtain ⟨c,hc,hac⟩ := hs.2.1 a
    obtain ⟨_,x,y,_,u,v,_,_,_,_,hxy,hxs,hys,hu,hv,hx,hy⟩ :=
      marked_path hs (hs.2.2 a ha c hc hac) h
    by_cases hax : a%2 ≠ x%2
    · have h₁ := hx.1
      exact bridge (hs.2.2 _ ha _ hxs hax) (ht.2.2 _ hu _ hb (by omega)) hx
    · have h₁ := hy.1
      have h₂ := hxy.1
      exact bridge (hs.2.2 _ ha _ hys (by omega)) (ht.2.2 _ hv _ hb (by omega)) hy

/-- Two balanced blocks with all opposite-parity paths can be joined
when a strict majority on each side has a neighbor across the cut. -/
theorem join_blocks {s t : List ℕ} (hs : Full s) (ht : Full t)
    (h : Touches s t) (g : Touches t s) : Full (s ++ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [length_append, Nat.add_mod, hs.1, ht.1]
  · intro a
    obtain ⟨b,hb,h₁⟩ := hs.2.1 a
    exact ⟨b,mem_append.mpr (.inl hb),h₁⟩
  · intro a ha b hb hab
    rcases mem_append.mp ha with ha | ha
    · exact start_left hs ht h ha hb hab
    · exact carry (start_left ht hs g ha (perm_append_comm.mem_iff.mp hb) hab) perm_append_comm

/-- Bit k records whether k is an odd prime up to 600. Only the
forward implication is used, and it is rechecked in the kernel. -/
def primeBits : ℕ := 2107682911837406821171295991858631478279230449761849832023282764388324855433335619043558646861849001105972016851093068480952003786852796621385412273519167744316987634819610234726568

set_option maxHeartbeats 45000000 in
theorem prime_check : ∀ i : Fin 601, primeBits.testBit i.val = true →
    i.val % 2 = 1 ∧ i.val.Prime := by decide +kernel

def adj (x y : ℕ) := (x + y ≤ 600 : Bool) && primeBits.testBit (x+y)

theorem adj_sound {x y : ℕ} (h : adj x y = true) : Link x y := by
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ho,hp⟩ := prime_check ⟨x+y,by omega⟩ h.2
  change (x+y)%2 = 1 at ho
  exact ⟨by omega, hp⟩

def piece : List ℕ → Bool
  | [x,y] => adj x y
  | [x,y,u,v] => adj x y && adj u v && adj x v && adj u y
  | _ => false

theorem piece_sound (s : List ℕ) (h : piece s = true) : Full s := by
  unfold piece at h
  split at h
  · exact edge_path (adj_sound h)
  · rename_i x y u v
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hxy,huv⟩,hxv⟩,huy⟩ := h
    have e := adj_sound hxv
    have f := adj_sound huy
    refine join_blocks (edge_path (adj_sound hxy)) (edge_path (adj_sound huv)) ?_ ?_
    · refine ⟨fun a => a == x || a == y, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨v,by simp,e⟩
        · exact ⟨u,by simp,flip f⟩
    · refine ⟨fun a => a == u || a == v, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨y,by simp,f⟩
        · exact ⟨x,by simp,flip e⟩
  · contradiction

def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bits xs

theorem bits_mem (l : List ℕ) (x : ℕ) : (bits l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons y ys ih => simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, mem_cons, eq_comm (a := y) (b := x)]

def covers (n : ℕ) (l : List ℕ) := (l.length == n) && (bits l == bits (range' 1 n))

theorem covered (n : ℕ) (l : List ℕ) (h : covers n l = true) : l.Perm (range' 1 n) := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have hs : range' 1 n ⊆ l := by
    intro x hx
    rwa [← bits_mem,h.2,bits_mem]
  exact (((nodup_range' 1).subperm hs).perm_of_length_le (by simp [h.1])).symm

def shadows : List ℕ → ℕ
  | [] => 0
  | y :: ys => (primeBits >>> y) ||| shadows ys

set_option maxRecDepth 8192 in
theorem shadow_mem (s : List ℕ) (x : ℕ) (h : (shadows s).testBit x = true) :
    ∃ y ∈ s, Link x y := by
  have hsize : primeBits < 2 ^ 601 := by decide +kernel
  induction s with
  | nil => simp [shadows] at h
  | cons y ys ih =>
    rw [shadows, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · have hlt : y+x ≤ 600 := by
        by_contra! hgt
        have h₀ : primeBits < 2^(y+x) :=
          lt_of_lt_of_le hsize
            (Nat.pow_le_pow_right (by decide) hgt)
        simp [Nat.testBit_lt_two_pow h₀] at h
      exact ⟨y,by simp,flip (adj_sound (by simp [adj, hlt, h]))⟩
    · obtain ⟨v,hv,he⟩ := ih h
      exact ⟨v, mem_cons_of_mem _ hv, he⟩

def good (s t : List ℕ) := decide (s.length < 2 * s.countP (shadows t).testBit)

theorem good_sound {s t : List ℕ} (h : good s t = true) : Touches s t :=
  ⟨_, of_decide_eq_true h, shadow_mem t⟩

def forest : List (List ℕ) → Bool
  | [] => false
  | [s] => piece s
  | s :: t :: ts => piece s && good s (t :: ts).flatten &&
      good (t :: ts).flatten s && forest (t :: ts)

theorem forest_sound (ts : List (List ℕ)) (h : forest ts = true) : Full ts.flatten := by
  match ts with
  | [] => contradiction
  | [s] => simpa using piece_sound s h
  | s :: t :: ts =>
    rw [forest] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs,h₁⟩,h₂⟩,hr⟩ := h
    exact join_blocks (piece_sound _ hs) (forest_sound _ hr) (good_sound h₁) (good_sound h₂)

theorem verify (n : ℕ) (ts : List (List ℕ))
    (hv : (forest ts && covers n ts.flatten) = true) : Full (range' 1 n) := by
  rw [Bool.and_eq_true] at hv
  have hp := covered n _ hv.2
  obtain ⟨he,hc,h⟩ := forest_sound ts hv.1
  refine ⟨by rwa [← hp.length_eq], ?_, ?_⟩
  · intro a
    obtain ⟨b,hb,hab⟩ := hc a
    exact ⟨b,hp.mem_iff.mp hb,hab⟩
  · intro a ha b hb hab
    exact carry (h a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb) hab) hp

theorem use_full {n a b : ℕ} (h : Full (List.range' 1 n))
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hao : Odd a) (hbe : Even b) : HasPrimeSumPath n a b := by
  rw [Finset.mem_Icc] at ha hb
  rw [Nat.odd_iff] at hao
  rw [Nat.even_iff] at hbe
  obtain ⟨p,hp,h₁,h₂,hc⟩ := h.2.2 a (mem_range'_1.mpr (by omega)) b
    (mem_range'_1.mpr (by omega)) (by omega)
  exact ⟨p,hp,h₁,h₂,hc.imp fun _ _ e => e.2⟩

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row8 : Full (List.range' 1 8) :=
  verify _ [[1,6,7,4],
    [3,2],
    [5,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row10 : Full (List.range' 1 10) :=
  verify _ [[5,2],
    [1,6,7,4],
    [3,8],
    [9,10]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row12 : Full (List.range' 1 12) :=
  verify _ [[9,10,3,2],
    [11,8,5,6],
    [1,4],
    [7,12]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row14 : Full (List.range' 1 14) :=
  verify _ [[9,10],
    [13,6,7,4],
    [5,14,3,8],
    [1,2],
    [11,12]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row16 : Full (List.range' 1 16) :=
  verify _ [[11,2,15,8],
    [1,12,5,6],
    [7,16],
    [13,10],
    [9,4],
    [3,14]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row18 : Full (List.range' 1 18) :=
  verify _ [[17,2],
    [11,6,7,12],
    [13,18,1,16],
    [9,10],
    [3,4],
    [15,14],
    [5,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row20 : Full (List.range' 1 20) :=
  verify _ [[1,2,11,18],
    [17,20,9,14],
    [5,12,7,6],
    [19,10,13,4],
    [15,16],
    [3,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row22 : Full (List.range' 1 22) :=
  verify _ [[7,4],
    [1,22,21,16],
    [9,14,15,2],
    [11,20,3,8],
    [5,12,17,6],
    [13,18],
    [10,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row24 : Full (List.range' 1 24) :=
  verify _ [[23,24,19,18],
    [17,6,1,12],
    [3,16,13,10],
    [15,4,7,22],
    [21,20],
    [5,14],
    [11,8],
    [2,9]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row26 : Full (List.range' 1 26) :=
  verify _ [[21,2],
    [25,22,19,18],
    [11,20,3,26],
    [9,4,15,8],
    [23,24,17,14],
    [5,6],
    [1,12],
    [13,10],
    [7,16]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row28 : Full (List.range' 1 28) :=
  verify _ [[27,26,21,20],
    [25,28,19,22],
    [11,2,15,8],
    [13,18,23,24],
    [5,14,17,12],
    [3,16],
    [1,6],
    [7,10],
    [4,9]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row30 : Full (List.range' 1 30) :=
  verify _ [[29,2],
    [27,26,21,20],
    [25,28,19,22],
    [9,10,3,14],
    [15,16,7,4],
    [23,24,5,8],
    [17,30],
    [13,6],
    [11,12],
    [1,18]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row32 : Full (List.range' 1 32) :=
  verify _ [[31,30,29,12],
    [27,32,21,26],
    [25,28,19,22],
    [23,20,11,6],
    [3,16,7,10],
    [1,4,13,18],
    [9,8],
    [15,14],
    [17,24],
    [2,5]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row34 : Full (List.range' 1 34) :=
  verify _ [[27,4],
    [33,34,25,28],
    [31,30,29,12],
    [23,24,19,18],
    [13,6,7,16],
    [5,26,17,2],
    [1,22,9,10],
    [15,8,3,14],
    [21,20],
    [11,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row36 : Full (List.range' 1 36) :=
  verify _ [[35,36,31,6],
    [33,34,27,26],
    [29,32,21,8],
    [25,28,19,22],
    [17,14,15,2],
    [7,12,5,24],
    [11,20,23,18],
    [13,30],
    [3,16],
    [1,4],
    [9,10]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row38 : Full (List.range' 1 38) :=
  verify _ [[35,2],
    [37,36,31,30],
    [33,38,29,14],
    [27,34,25,4],
    [23,24,19,18],
    [7,16,13,10],
    [3,26,15,8],
    [9,22,1,28],
    [11,20,21,32],
    [5,12],
    [6,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row40 : Full (List.range' 1 40) :=
  verify _ [[39,40,33,34],
    [37,36,35,24],
    [31,30,29,12],
    [27,32,21,26],
    [25,28,19,22],
    [9,14,17,2],
    [7,6,1,16],
    [13,4,3,10],
    [23,18,11,20],
    [15,38],
    [5,8]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row42 : Full (List.range' 1 42) :=
  verify _ [[41,2],
    [39,40,33,34],
    [37,42,31,36],
    [35,38,29,32],
    [27,26,21,20],
    [25,28,19,22],
    [15,16,1,4],
    [7,30,11,12],
    [3,14,9,10],
    [23,8],
    [13,18],
    [17,6],
    [5,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row44 : Full (List.range' 1 44) :=
  verify _ [[43,40,39,4],
    [41,42,37,6],
    [35,44,29,38],
    [33,34,27,26],
    [31,36,25,28],
    [23,30,17,24],
    [7,16,1,22],
    [15,8,3,14],
    [13,10,19,18],
    [9,20],
    [5,12],
    [21,2],
    [11,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row46 : Full (List.range' 1 46) :=
  verify _ [[39,2],
    [45,44,35,38],
    [43,46,37,36],
    [41,42,31,30],
    [33,40,27,34],
    [29,32,21,8],
    [25,28,19,22],
    [15,16,3,14],
    [17,12,5,26],
    [1,4,9,10],
    [13,6,7,24],
    [11,18],
    [20,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row48 : Full (List.range' 1 48) :=
  verify _ [[47,42,41,6],
    [45,44,39,14],
    [43,46,37,36],
    [35,48,31,12],
    [33,40,27,34],
    [29,38,23,30],
    [25,28,19,22],
    [13,16,1,18],
    [15,8,9,32],
    [3,10,7,4],
    [11,20],
    [21,26],
    [5,2],
    [17,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row50 : Full (List.range' 1 50) :=
  verify _ [[11,2],
    [49,48,41,12],
    [47,50,39,20],
    [45,44,35,38],
    [43,46,37,36],
    [33,40,31,28],
    [29,42,25,18],
    [27,34,19,10],
    [13,4,1,16],
    [5,6,7,24],
    [17,30,23,14],
    [9,22],
    [21,32],
    [15,8],
    [3,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row52 : Full (List.range' 1 52) :=
  verify _ [[51,52,49,10],
    [47,50,39,32],
    [45,44,35,38],
    [43,46,37,36],
    [41,48,31,42],
    [33,40,27,34],
    [29,30,23,24],
    [25,28,19,22],
    [13,4,7,6],
    [21,8,11,20],
    [5,18,1,12],
    [3,16],
    [17,26],
    [15,2],
    [9,14]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row54 : Full (List.range' 1 54) :=
  verify _ [[1,10],
    [53,54,49,48],
    [51,52,45,16],
    [47,50,39,20],
    [43,46,37,36],
    [41,42,31,30],
    [35,44,29,38],
    [33,40,27,34],
    [25,28,19,22],
    [3,2,17,14],
    [9,8,15,4],
    [21,26,5,32],
    [23,24,13,18],
    [7,6],
    [11,12]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row56 : Full (List.range' 1 56) :=
  verify _ [[55,54,53,48],
    [51,56,47,50],
    [49,52,45,22],
    [43,46,37,36],
    [41,42,31,12],
    [39,44,35,32],
    [33,40,27,34],
    [29,38,23,30],
    [25,28,19,18],
    [17,26,3,14],
    [13,10,9,4],
    [11,8,21,20],
    [5,24,7,6],
    [15,2],
    [1,16]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row58 : Full (List.range' 1 58) :=
  verify _ [[1,6],
    [57,56,53,50],
    [55,58,51,52],
    [49,54,47,12],
    [45,44,39,2],
    [43,46,37,36],
    [41,48,35,38],
    [33,40,31,28],
    [29,42,25,18],
    [27,34,19,10],
    [3,8,9,20],
    [23,24,5,14],
    [17,26,11,30],
    [15,32,21,22],
    [7,16],
    [4,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row60 : Full (List.range' 1 60) :=
  verify _ [[59,54,55,48],
    [57,56,53,50],
    [51,58,49,52],
    [47,60,43,24],
    [45,44,39,14],
    [41,42,37,30],
    [35,38,33,26],
    [31,40,27,16],
    [29,32,21,2],
    [25,46,15,28],
    [9,34,3,8],
    [17,6,23,20],
    [5,36,11,18],
    [19,22],
    [1,12],
    [13,10],
    [4,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row62 : Full (List.range' 1 62) :=
  verify _ [[9,2],
    [61,52,57,22],
    [59,54,55,42],
    [53,60,49,48],
    [51,62,47,56],
    [45,58,43,16],
    [41,38,35,18],
    [39,50,33,40],
    [37,46,27,34],
    [31,36,25,28],
    [29,44,23,30],
    [3,14,15,8],
    [7,6,13,4],
    [1,12,19,10],
    [11,32,21,20],
    [17,26],
    [5,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row64 : Full (List.range' 1 64) :=
  verify _ [[63,64,7,46],
    [61,52,57,10],
    [59,54,55,48],
    [53,60,49,18],
    [51,62,47,56],
    [45,58,43,16],
    [41,42,37,30],
    [39,50,33,40],
    [35,44,29,38],
    [31,36,25,28],
    [27,34,19,4],
    [13,24,17,6],
    [15,22,9,32],
    [1,12,5,2],
    [11,26],
    [21,8],
    [3,20],
    [14,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row66 : Full (List.range' 1 66) :=
  verify _ [[5,2],
    [65,66,61,18],
    [63,64,49,40],
    [59,54,55,24],
    [57,56,53,50],
    [51,62,47,32],
    [45,58,43,16],
    [41,60,37,42],
    [39,44,35,8],
    [33,46,27,34],
    [31,52,21,10],
    [29,38,23,30],
    [3,26,11,20],
    [17,12,7,36],
    [9,14,15,4],
    [19,22],
    [13,48],
    [1,28],
    [6,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row68 : Full (List.range' 1 68) :=
  verify _ [[67,64,63,46],
    [65,66,61,6],
    [59,68,33,38],
    [57,56,53,14],
    [55,58,51,52],
    [49,60,47,54],
    [45,62,41,2],
    [43,40,39,4],
    [37,42,31,36],
    [35,48,25,12],
    [29,50,23,44],
    [27,34,19,10],
    [21,26,3,8],
    [15,28,9,32],
    [17,20,11,30],
    [7,22,1,16],
    [13,24],
    [5,18]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row70 : Full (List.range' 1 70) :=
  verify _ [[3,10],
    [69,70,67,40],
    [65,66,61,42],
    [63,68,59,8],
    [57,56,53,50],
    [55,58,51,52],
    [49,64,45,34],
    [47,62,41,60],
    [43,54,35,36],
    [39,44,29,32],
    [37,46,33,4],
    [31,48,25,28],
    [27,26,21,20],
    [17,30,11,2],
    [1,12,19,18],
    [15,16,7,22],
    [9,14,23,38],
    [5,24],
    [6,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row72 : Full (List.range' 1 72) :=
  verify _ [[71,68,69,2],
    [67,72,65,42],
    [63,64,39,20],
    [61,70,57,46],
    [59,54,55,48],
    [53,60,49,30],
    [51,62,47,56],
    [45,58,43,16],
    [41,66,37,6],
    [35,44,29,38],
    [33,50,23,8],
    [31,52,27,40],
    [25,36,17,12],
    [19,22,7,34],
    [13,18,5,24],
    [15,4,1,28],
    [9,14,3,10],
    [11,26],
    [21,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row74 : Full (List.range' 1 74) :=
  verify _ [[5,2],
    [73,66,71,36],
    [69,70,67,34],
    [65,74,63,8],
    [61,22,57,52],
    [59,72,55,54],
    [53,60,49,18],
    [51,62,47,56],
    [45,68,41,26],
    [43,64,39,58],
    [37,46,33,10],
    [35,48,31,6],
    [29,50,23,44],
    [27,40,21,32],
    [15,4,3,38],
    [25,16,7,12],
    [9,20,17,14],
    [1,30,11,42],
    [13,28],
    [19,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row76 : Full (List.range' 1 76) :=
  verify _ [[75,76,73,28],
    [71,68,69,2],
    [67,72,65,42],
    [63,74,57,26],
    [61,70,31,66],
    [59,54,55,24],
    [53,60,49,18],
    [51,62,47,56],
    [45,64,43,58],
    [41,48,35,32],
    [39,50,33,40],
    [37,52,27,46],
    [29,44,23,38],
    [25,36,17,12],
    [13,34,7,30],
    [11,8,5,6],
    [21,22,19,10],
    [1,4,15,16],
    [9,14],
    [3,20]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row78 : Full (List.range' 1 78) :=
  verify _ [[5,2],
    [77,74,75,26],
    [73,78,71,66],
    [69,70,67,34],
    [65,72,59,38],
    [63,76,61,46],
    [57,56,53,44],
    [55,58,51,52],
    [49,64,45,22],
    [47,62,41,60],
    [43,54,35,18],
    [39,68,33,40],
    [37,42,31,36],
    [29,50,23,30],
    [27,32,21,16],
    [25,12,19,48],
    [7,10,13,24],
    [1,4,15,28],
    [9,8,3,14],
    [11,6],
    [17,20]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row80 : Full (List.range' 1 80) :=
  verify _ [[79,78,73,28],
    [77,80,71,12],
    [75,76,63,74],
    [69,70,67,4],
    [65,72,59,44],
    [61,66,37,52],
    [57,56,53,26],
    [55,58,51,46],
    [49,64,45,34],
    [47,62,41,60],
    [43,54,35,18],
    [39,68,33,50],
    [31,48,25,42],
    [29,38,23,30],
    [27,40,21,32],
    [5,8,9,2],
    [13,24,19,10],
    [3,16,15,14],
    [1,22,7,36],
    [17,20],
    [6,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row82 : Full (List.range' 1 82) :=
  verify _ [[3,2],
    [81,82,75,76],
    [79,78,73,30],
    [77,80,71,36],
    [69,70,67,34],
    [65,74,63,44],
    [61,66,37,42],
    [59,72,55,48],
    [57,56,53,50],
    [51,62,47,20],
    [49,64,45,58],
    [43,60,41,18],
    [39,68,35,32],
    [33,46,27,40],
    [31,52,21,16],
    [29,54,25,12],
    [7,10,1,6],
    [5,8,11,26],
    [23,24,17,14],
    [9,38],
    [19,22],
    [15,4],
    [13,28]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row84 : Full (List.range' 1 84) :=
  verify _ [[83,84,79,48],
    [81,82,75,76],
    [77,80,71,36],
    [73,78,61,66],
    [69,70,67,40],
    [65,74,63,38],
    [59,72,55,24],
    [57,56,53,14],
    [51,62,47,32],
    [49,64,45,58],
    [43,60,41,18],
    [39,68,35,44],
    [37,52,31,42],
    [33,50,29,8],
    [27,46,25,34],
    [23,30,17,20],
    [13,4,3,16],
    [7,54,5,12],
    [11,2,1,6],
    [21,26,15,22],
    [9,10],
    [19,28]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row86 : Full (List.range' 1 86) :=
  verify _ [[85,82,81,28],
    [83,84,79,24],
    [11,2],
    [77,86,71,80],
    [75,76,73,34],
    [69,70,67,4],
    [65,74,63,8],
    [61,78,59,12],
    [57,50,53,14],
    [55,72,41,18],
    [51,62,47,20],
    [49,64,45,58],
    [43,66,37,60],
    [39,68,35,44],
    [33,56,27,46],
    [31,52,21,40],
    [29,54,25,42],
    [17,36,1,30],
    [15,26,3,16],
    [9,32,5,38],
    [13,6,23,48],
    [7,22],
    [10,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row88 : Full (List.range' 1 88) :=
  verify _ [[87,86,81,16],
    [85,88,79,78],
    [83,84,73,54],
    [77,80,71,60],
    [75,82,69,38],
    [67,72,65,6],
    [63,76,61,40],
    [59,68,41,20],
    [57,74,53,26],
    [55,58,51,52],
    [49,64,45,22],
    [47,66,43,36],
    [39,70,37,34],
    [35,62,27,44],
    [33,56,23,50],
    [31,48,25,42],
    [29,32,21,8],
    [17,2,5,14],
    [13,24,19,18],
    [11,12,1,30],
    [3,28,9,10],
    [7,4],
    [15,46]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row90 : Full (List.range' 1 90) :=
  verify _ [[89,90,83,84],
    [1,2],
    [87,86,81,76],
    [85,88,79,78],
    [77,80,71,12],
    [75,82,69,62],
    [73,66,65,24],
    [67,72,59,30],
    [63,74,57,40],
    [61,70,19,18],
    [55,58,51,16],
    [53,60,49,54],
    [47,56,45,14],
    [43,64,39,28],
    [41,68,35,48],
    [37,52,31,42],
    [33,50,29,38],
    [27,46,25,34],
    [3,20,9,10],
    [13,4,7,6],
    [17,44,23,36],
    [21,22],
    [15,26],
    [5,8],
    [11,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row92 : Full (List.range' 1 92) :=
  verify _ [[91,90,89,48],
    [87,92,81,86],
    [85,88,79,78],
    [83,84,73,54],
    [77,80,71,2],
    [75,82,69,4],
    [67,72,65,6],
    [63,76,61,40],
    [59,68,5,42],
    [57,74,53,56],
    [55,58,51,52],
    [49,64,45,22],
    [47,66,43,60],
    [41,62,39,20],
    [37,70,33,46],
    [35,44,29,38],
    [31,36,25,28],
    [27,34,19,10],
    [11,12,1,18],
    [9,8,15,32],
    [13,16,7,30],
    [17,24,23,14],
    [21,26],
    [3,50]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row94 : Full (List.range' 1 94) :=
  verify _ [[93,88,91,58],
    [89,92,87,14],
    [85,94,79,78],
    [83,90,77,80],
    [1,2],
    [81,86,71,56],
    [75,82,69,62],
    [73,84,67,36],
    [65,74,63,8],
    [61,76,55,18],
    [59,72,17,50],
    [57,70,39,4],
    [53,60,49,54],
    [51,52,45,22],
    [47,66,43,24],
    [41,68,35,48],
    [37,64,33,46],
    [31,42,29,12],
    [27,44,23,20],
    [11,30,7,6],
    [25,16,15,28],
    [21,26,5,32],
    [3,38],
    [19,40],
    [13,34],
    [9,10]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row96 : Full (List.range' 1 96) :=
  verify _ [[95,96,85,18],
    [93,88,91,16],
    [89,92,87,14],
    [83,90,77,80],
    [81,86,71,8],
    [79,94,73,84],
    [75,82,69,38],
    [67,72,65,6],
    [63,76,61,46],
    [59,78,53,30],
    [57,74,39,70],
    [55,58,51,52],
    [49,64,45,34],
    [47,66,43,60],
    [41,68,35,62],
    [37,42,31,10],
    [33,56,27,40],
    [29,54,25,12],
    [23,50,21,20],
    [9,4,13,28],
    [7,36,1,22],
    [5,48,19,24],
    [3,44],
    [11,32],
    [17,2],
    [15,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row98 : Full (List.range' 1 98) :=
  verify _ [[97,96,95,6],
    [93,98,83,20],
    [91,90,89,12],
    [15,2],
    [87,94,85,52],
    [81,92,75,82],
    [79,88,69,28],
    [77,86,71,80],
    [73,84,67,36],
    [65,74,63,38],
    [61,78,59,48],
    [57,70,27,40],
    [55,76,51,16],
    [53,60,49,18],
    [47,66,43,54],
    [45,68,41,62],
    [39,64,37,22],
    [35,72,29,44],
    [33,56,23,50],
    [31,58,25,42],
    [11,30,17,26],
    [3,14,5,8],
    [19,34,7,24],
    [1,4,13,46],
    [21,10],
    [9,32]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row100 : Full (List.range' 1 100) :=
  verify _ [[99,100,97,94],
    [95,98,93,86],
    [91,90,89,12],
    [87,92,81,16],
    [85,96,83,24],
    [79,88,75,22],
    [77,80,71,32],
    [73,84,67,6],
    [69,82,57,70],
    [65,74,63,8],
    [61,78,59,48],
    [55,76,51,28],
    [53,60,49,18],
    [47,66,43,54],
    [45,68,41,62],
    [39,64,37,4],
    [35,72,31,36],
    [33,56,27,46],
    [29,50,23,14],
    [25,58,13,34],
    [15,52,9,44],
    [21,20,17,26],
    [3,38,5,2],
    [11,30,1,42],
    [7,40],
    [10,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row102 : Full (List.range' 1 102) :=
  verify _ [[101,98,99,92],
    [97,102,95,96],
    [93,100,91,88],
    [89,90,83,84],
    [3,4],
    [87,94,85,52],
    [81,86,77,20],
    [79,78,73,34],
    [75,82,69,32],
    [71,80,59,68],
    [67,72,65,6],
    [63,76,61,10],
    [57,74,53,56],
    [55,58,51,28],
    [49,64,45,22],
    [47,66,43,60],
    [41,62,39,2],
    [37,70,33,46],
    [35,54,29,44],
    [31,48,25,42],
    [27,40,21,26],
    [7,36,11,30],
    [23,38,9,50],
    [15,14,5,8],
    [19,12,17,24],
    [1,16],
    [13,18]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row104 : Full (List.range' 1 104) :=
  verify _ [[103,96,101,78],
    [99,100,97,94],
    [95,104,93,98],
    [91,102,89,90],
    [87,92,81,86],
    [85,88,79,72],
    [83,84,73,30],
    [77,80,71,60],
    [75,82,69,4],
    [67,70,61,12],
    [65,74,63,38],
    [59,68,35,8],
    [57,56,53,26],
    [55,76,51,58],
    [49,64,45,52],
    [47,66,43,54],
    [41,62,39,2],
    [37,46,33,10],
    [31,48,25,42],
    [29,50,23,44],
    [27,40,21,32],
    [17,36,11,20],
    [15,28,3,14],
    [9,34,7,22],
    [5,18,19,24],
    [1,6],
    [13,16]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row106 : Full (List.range' 1 106) :=
  verify _ [[105,106,93,4],
    [103,96,101,90],
    [99,100,97,94],
    [5,2],
    [95,104,89,102],
    [91,88,85,82],
    [87,92,81,86],
    [83,98,75,74],
    [79,84,73,78],
    [77,80,71,26],
    [69,70,67,40],
    [65,72,59,42],
    [63,76,61,46],
    [57,14,53,50],
    [55,58,51,52],
    [49,64,45,34],
    [47,66,43,60],
    [41,68,39,62],
    [37,36,35,6],
    [33,56,27,10],
    [31,48,25,12],
    [29,54,19,18],
    [7,24,13,16],
    [1,28,15,22],
    [9,32,11,8],
    [17,30,23,44],
    [21,20],
    [3,38]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row108 : Full (List.range' 1 108) :=
  verify _ [[107,104,5,6],
    [105,106,3,2],
    [103,108,91,60],
    [101,98,99,92],
    [97,102,95,96],
    [93,100,81,86],
    [89,90,83,84],
    [87,94,85,64],
    [79,88,75,22],
    [77,80,71,32],
    [73,78,61,76],
    [69,82,67,70],
    [65,74,63,38],
    [59,72,55,48],
    [57,56,53,50],
    [51,62,47,20],
    [49,58,45,52],
    [43,66,41,30],
    [39,68,35,44],
    [37,46,33,34],
    [31,42,29,12],
    [27,40,21,26],
    [25,18,11,36],
    [1,10,7,16],
    [19,24,17,54],
    [23,14,15,8],
    [9,28],
    [4,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row110 : Full (List.range' 1 110) :=
  verify _ [[109,102,49,64],
    [3,2],
    [107,104,93,74],
    [105,106,25,88],
    [103,108,91,46],
    [101,110,89,92],
    [99,100,97,94],
    [95,98,83,96],
    [87,86,81,16],
    [85,82,75,28],
    [79,84,73,78],
    [77,90,67,72],
    [71,80,69,68],
    [65,66,61,6],
    [63,76,55,34],
    [59,54,53,20],
    [57,70,43,10],
    [51,62,47,56],
    [45,58,39,44],
    [41,60,37,42],
    [35,48,31,36],
    [33,50,29,38],
    [27,52,21,40],
    [5,24,23,8],
    [13,4,19,18],
    [1,12,7,22],
    [9,32,15,14],
    [11,30],
    [17,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row112 : Full (List.range' 1 112) :=
  verify _ [[111,112,79,88],
    [109,102,5,42],
    [107,104,27,32],
    [105,106,51,22],
    [103,108,73,94],
    [101,110,29,98],
    [99,100,97,52],
    [95,96,85,12],
    [93,86,87,80],
    [91,90,89,60],
    [83,84,19,24],
    [81,92,75,82],
    [77,74,65,72],
    [71,78,61,66],
    [69,70,67,40],
    [63,76,55,16],
    [59,68,45,8],
    [57,56,53,50],
    [49,64,43,58],
    [47,62,41,20],
    [39,44,35,2],
    [37,46,33,34],
    [31,48,25,36],
    [21,10,3,38],
    [17,14,15,26],
    [9,4,1,28],
    [23,18],
    [7,54],
    [13,6],
    [11,30]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row114 : Full (List.range' 1 114) :=
  verify _ [[113,114,109,18],
    [3,2],
    [111,112,99,38],
    [107,104,95,56],
    [105,106,93,44],
    [103,108,91,46],
    [101,110,89,78],
    [97,102,79,100],
    [87,94,85,64],
    [83,98,81,68],
    [77,96,71,86],
    [75,92,65,8],
    [73,90,67,84],
    [69,88,63,20],
    [61,76,55,42],
    [59,80,57,50],
    [53,74,33,26],
    [51,62,47,32],
    [49,82,45,58],
    [43,70,39,40],
    [41,72,37,66],
    [35,54,29,12],
    [31,52,27,10],
    [25,48,23,36],
    [19,28,9,34],
    [17,14,5,6],
    [1,30,11,60],
    [7,24,13,4],
    [21,16],
    [15,22]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row116 : Full (List.range' 1 116) :=
  verify _ [[115,114,113,36],
    [111,116,107,56],
    [109,102,97,54],
    [105,106,93,46],
    [103,108,91,88],
    [101,110,89,8],
    [99,112,87,94],
    [95,104,77,96],
    [85,16,81,28],
    [83,98,75,14],
    [79,100,73,84],
    [71,92,65,86],
    [69,82,67,40],
    [63,76,61,10],
    [59,90,49,78],
    [57,80,51,22],
    [55,72,41,6],
    [53,74,39,20],
    [47,66,43,60],
    [45,68,35,62],
    [37,70,33,64],
    [31,58,25,48],
    [29,50,23,44],
    [27,52,21,32],
    [17,2,11,42],
    [7,30,1,12],
    [13,18,5,24],
    [9,4,19,34],
    [15,38],
    [3,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row118 : Full (List.range' 1 118) :=
  verify _ [[117,116,113,110],
    [115,118,111,112],
    [109,114,17,90],
    [1,4],
    [107,104,35,72],
    [105,106,45,44],
    [103,108,73,94],
    [101,98,99,92],
    [97,102,95,96],
    [93,100,91,88],
    [89,84,83,18],
    [87,86,81,76],
    [85,82,75,64],
    [79,78,71,30],
    [77,80,69,62],
    [67,70,61,42],
    [65,74,63,38],
    [59,68,11,2],
    [57,56,53,26],
    [55,58,51,52],
    [49,60,47,54],
    [43,66,37,46],
    [41,48,31,12],
    [39,50,33,40],
    [29,32,27,14],
    [23,6,5,8],
    [3,16,21,20],
    [25,34,7,36],
    [9,22,15,28],
    [19,10],
    [13,24]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row120 : Full (List.range' 1 120) :=
  verify _ [[119,120,113,114],
    [117,116,111,112],
    [115,118,109,42],
    [107,104,9,44],
    [105,106,75,4],
    [103,108,85,96],
    [101,110,39,98],
    [99,100,97,94],
    [95,102,91,6],
    [93,88,79,34],
    [89,92,87,20],
    [83,90,77,80],
    [81,86,71,2],
    [73,84,67,16],
    [69,82,57,70],
    [65,74,63,8],
    [61,78,59,48],
    [55,76,51,58],
    [53,60,49,18],
    [47,66,43,24],
    [45,68,41,62],
    [37,72,35,36],
    [33,64,25,46],
    [31,52,27,40],
    [29,54,19,12],
    [5,38,23,14],
    [1,30,13,28],
    [21,10,7,22],
    [3,50],
    [11,32],
    [15,56],
    [17,26]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem all_orders {n : ℕ} (h : n ≤ 120) (lo : 8 ≤ n) (he : Even n) :
    Full (List.range' 1 n) := by
  obtain ⟨i,rfl⟩ := he
  have h₁ : 4 ≤ i := by omega
  have h₂ : i ≤ 60 := by omega
  clear h lo
  interval_cases i
  · exact row8
  · exact row10
  · exact row12
  · exact row14
  · exact row16
  · exact row18
  · exact row20
  · exact row22
  · exact row24
  · exact row26
  · exact row28
  · exact row30
  · exact row32
  · exact row34
  · exact row36
  · exact row38
  · exact row40
  · exact row42
  · exact row44
  · exact row46
  · exact row48
  · exact row50
  · exact row52
  · exact row54
  · exact row56
  · exact row58
  · exact row60
  · exact row62
  · exact row64
  · exact row66
  · exact row68
  · exact row70
  · exact row72
  · exact row74
  · exact row76
  · exact row78
  · exact row80
  · exact row82
  · exact row84
  · exact row86
  · exact row88
  · exact row90
  · exact row92
  · exact row94
  · exact row96
  · exact row98
  · exact row100
  · exact row102
  · exact row104
  · exact row106
  · exact row108
  · exact row110
  · exact row112
  · exact row114
  · exact row116
  · exact row118
  · exact row120

end PrimePaths


open List OMA.S_mo_450427
namespace OddPrimePaths

def Link (x y : ℕ) : Prop := x % 2 ≠ y % 2 ∧ (x+y).Prime

theorem flip {x y : ℕ} (h : Link x y) : Link y x :=
  ⟨Ne.symm h.1, by rw [add_comm]; exact h.2⟩

def Span (l : List ℕ) (a b : ℕ) : Prop :=
  ∃ p : List ℕ, p.Perm l ∧ p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain Link

def Full (l : List ℕ) : Prop :=
  l.length % 2 = 0 ∧ (∀ a : ℕ, ∃ b ∈ l, a % 2 ≠ b % 2) ∧
  ∀ a ∈ l, ∀ b ∈ l, a % 2 ≠ b % 2 → Span l a b

theorem carry {l r : List ℕ} {a b : ℕ} (h : Span l a b) (hp : l.Perm r) :
    Span r a b := by
  obtain ⟨p,hp',ha,hb,hc⟩ := h
  exact ⟨p,hp'.trans hp,ha,hb,hc⟩

theorem edge_path {a b : ℕ} (h : Link a b) : Full [a,b] := by
  have hn := h.1
  refine ⟨by simp, ?_, ?_⟩
  · intro x
    by_cases e : x%2 = a%2
    · exact ⟨b,by simp, by omega⟩
    · exact ⟨a,by simp,e⟩
  · intro x hx y hy hxy
    simp only [mem_cons, not_mem_nil, or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · contradiction
    · exact ⟨_, Perm.refl _, rfl, rfl, by simpa using h⟩
    · exact ⟨_, Perm.swap _ _ [], rfl, rfl, by simpa using flip h⟩
    · contradiction

/-- Pair consecutive positions from the left. When more than half of all
positions, rounded up, are marked, one pair has both ends marked. -/
theorem consecutive (mark : ℕ → Bool) (p : List ℕ)
    (h : p.length + p.length % 2 < 2 * p.countP mark) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ),
      p = l ++ x :: y :: r ∧ mark x = true ∧ mark y = true := by
  match p with
  | [] => simp at h
  | [x] => simp only [length_cons, length_nil, countP_cons, countP_nil] at h; split at h <;> omega
  | x :: y :: t =>
    by_cases e : mark x = true ∧ mark y = true
    · exact ⟨[], x, y, t, rfl, e⟩
    simp only [length_cons, countP_cons] at h
    have hm : t.length + t.length % 2 < 2 * t.countP mark := by
      split_ifs at h with hy hx <;> first | exact (e ⟨hx,hy⟩).elim | omega
    obtain ⟨l,u,v,r,ht,hu,hv⟩ := consecutive mark t hm
    exact ⟨x :: y :: l, u, v, r, by simp [ht], hu, hv⟩

theorem bridge {s t : List ℕ} {a b x y : ℕ} (h : Span s a x)
    (g : Span t y b) (e : Link x y) : Span (s ++ t) a b := by
  obtain ⟨p,hp,ha,hx,hc⟩ := h
  obtain ⟨q,hq,hy,hb,hd⟩ := g
  refine ⟨p ++ q, hp.append hq, by simp [head?_append, ha],
    by simp [getLast?_append, hb], hc.append hd ?_⟩
  simpa [hx,hy] using e

/-- Insert a path between two successive vertices. -/
theorem splice {l r t : List ℕ} {a b x y u v : ℕ}
    (ha : (l ++ x :: y :: r).head? = some a)
    (hb : (l ++ x :: y :: r).getLast? = some b)
    (hc : (l ++ x :: y :: r).IsChain Link)
    (h : Span t u v) (hx : Link x u) (hy : Link y v) :
    Span ((l ++ x :: y :: r) ++ t) a b := by
  have he : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
  rw [he] at ha hb hc ⊢
  obtain ⟨hl,hr,_⟩ := isChain_append.mp hc
  have h₁ : Span (l ++ [x]) a x := by
    refine ⟨_, Perm.refl _, ?_, by simp, hl⟩
    rwa [head?_append_of_ne_nil _ (by simp)] at ha
  have h₂ : Span (y :: r) y b := by
    refine ⟨_, Perm.refl _, rfl, ?_, hr⟩
    rwa [getLast?_append_of_ne_nil _ (by simp)] at hb
  apply carry (bridge (bridge h₁ h hx) h₂ (flip hy))
  simp only [append_assoc]
  exact (perm_append_comm.append_left [x]).append_left l

def Touches (s t : List ℕ) : Prop :=
  ∃ mark : ℕ → Bool, s.length + s.length % 2 < 2 * s.countP mark ∧
    ∀ x, mark x = true → ∃ y ∈ t, Link x y

theorem marked_path {s t : List ℕ} {a b : ℕ}
    (h : Span s a b) (ht : Touches s t) :
    ∃ (l : List ℕ) (x y : ℕ) (r : List ℕ) (u v : ℕ),
      (l ++ x :: y :: r).Perm s ∧
      (l ++ x :: y :: r).head? = some a ∧ (l ++ x :: y :: r).getLast? = some b ∧
      (l ++ x :: y :: r).IsChain Link ∧ Link x y ∧
      x ∈ s ∧ y ∈ s ∧ u ∈ t ∧ v ∈ t ∧ Link x u ∧ Link y v := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  obtain ⟨mark,hm,hw⟩ := ht
  rw [← hp.countP_eq mark, ← hp.length_eq] at hm
  obtain ⟨l,x,y,r,rfl,hx,hy⟩ :=
    consecutive mark p hm
  obtain ⟨u,hu,hxu⟩ := hw _ hx
  obtain ⟨v,hv,hyv⟩ := hw _ hy
  exact ⟨l,x,y,r,u,v,hp,ha,hb,hc,(isChain_cons_cons.mp (isChain_append.mp hc).2.1).1,
    hp.mem_iff.mp (by simp),hp.mem_iff.mp (by simp),hu,hv,hxu,hyv⟩

theorem start_left {s t : List ℕ} (hs : Full s) (ht : Full t) (h : Touches s t)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s ++ t) (hab : a%2 ≠ b%2) :
    Span (s ++ t) a b := by
  rcases mem_append.mp hb with hb | hb
  · obtain ⟨l,x,y,r,u,v,hp,h₁,h₂,hc,hxy,_,_,hu,hv,hx,hy⟩ :=
      marked_path (hs.2.2 a ha b hb hab) h
    have huvp : u%2 ≠ v%2 := by
      have := hx.1
      have := hy.1
      have := hxy.1
      omega
    exact carry (splice h₁ h₂ hc (ht.2.2 _ hu _ hv huvp) hx hy) (hp.append_right t)
  · obtain ⟨c,hc,hac⟩ := hs.2.1 a
    obtain ⟨_,x,y,_,u,v,_,_,_,_,hxy,hxs,hys,hu,hv,hx,hy⟩ :=
      marked_path (hs.2.2 a ha c hc hac) h
    by_cases hax : a%2 ≠ x%2
    · have h₁ := hx.1
      exact bridge (hs.2.2 _ ha _ hxs hax) (ht.2.2 _ hu _ hb (by omega)) hx
    · have h₁ := hy.1
      have h₂ := hxy.1
      exact bridge (hs.2.2 _ ha _ hys (by omega)) (ht.2.2 _ hv _ hb (by omega)) hy

/-- Two balanced blocks with all opposite-parity paths can be joined
when a strict majority on each side has a neighbor across the cut. -/
theorem join_blocks {s t : List ℕ} (hs : Full s) (ht : Full t)
    (h : Touches s t) (g : Touches t s) : Full (s ++ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [length_append, Nat.add_mod, hs.1, ht.1]
  · intro a
    obtain ⟨b,hb,h₁⟩ := hs.2.1 a
    exact ⟨b,mem_append.mpr (.inl hb),h₁⟩
  · intro a ha b hb hab
    rcases mem_append.mp ha with ha | ha
    · exact start_left hs ht h ha hb hab
    · exact carry (start_left ht hs g ha (perm_append_comm.mem_iff.mp hb) hab) perm_append_comm

/-- Bit k records whether k is an odd prime up to 600. Only the
forward implication is used, and it is rechecked in the kernel. -/
def primeBits : ℕ := 2107682911837406821171295991858631478279230449761849832023282764388324855433335619043558646861849001105972016851093068480952003786852796621385412273519167744316987634819610234726568

set_option maxHeartbeats 45000000 in
theorem prime_check : ∀ i : Fin 601, primeBits.testBit i.val = true →
    i.val % 2 = 1 ∧ i.val.Prime := by decide +kernel

def adj (x y : ℕ) := (x + y ≤ 600 : Bool) && primeBits.testBit (x+y)

theorem adj_sound {x y : ℕ} (h : adj x y = true) : Link x y := by
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ho,hp⟩ := prime_check ⟨x+y,by omega⟩ h.2
  change (x+y)%2 = 1 at ho
  exact ⟨by omega, hp⟩

def piece : List ℕ → Bool
  | [x,y] => adj x y
  | [x,y,u,v] => adj x y && adj u v && adj x v && adj u y
  | _ => false

theorem piece_sound (s : List ℕ) (h : piece s = true) : Full s := by
  unfold piece at h
  split at h
  · exact edge_path (adj_sound h)
  · rename_i x y u v
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hxy,huv⟩,hxv⟩,huy⟩ := h
    have e := adj_sound hxv
    have f := adj_sound huy
    refine join_blocks (edge_path (adj_sound hxy)) (edge_path (adj_sound huv)) ?_ ?_
    · refine ⟨fun a => a == x || a == y, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨v,by simp,e⟩
        · exact ⟨u,by simp,flip f⟩
    · refine ⟨fun a => a == u || a == v, ?_, ?_⟩
      · simp
      · intro a ha
        simp at ha
        rcases ha with rfl|rfl
        · exact ⟨y,by simp,f⟩
        · exact ⟨x,by simp,flip e⟩
  · contradiction

def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bits xs

theorem bits_mem (l : List ℕ) (x : ℕ) : (bits l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons y ys ih => simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, mem_cons, eq_comm (a := y) (b := x)]

def covers (n : ℕ) (l : List ℕ) := (l.length == n) && (bits l == bits (range' 1 n))

theorem covered (n : ℕ) (l : List ℕ) (h : covers n l = true) : l.Perm (range' 1 n) := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  have hs : range' 1 n ⊆ l := by
    intro x hx
    rwa [← bits_mem,h.2,bits_mem]
  exact (((nodup_range' 1).subperm hs).perm_of_length_le (by simp [h.1])).symm

def shadows : List ℕ → ℕ
  | [] => 0
  | y :: ys => (primeBits >>> y) ||| shadows ys

set_option maxRecDepth 8192 in
theorem shadow_mem (s : List ℕ) (x : ℕ) (h : (shadows s).testBit x = true) :
    ∃ y ∈ s, Link x y := by
  have hsize : primeBits < 2 ^ 601 := by decide +kernel
  induction s with
  | nil => simp [shadows] at h
  | cons y ys ih =>
    rw [shadows, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at h
    rcases h with h | h
    · have hlt : y+x ≤ 600 := by
        by_contra! hgt
        have h₀ : primeBits < 2^(y+x) :=
          lt_of_lt_of_le hsize
            (Nat.pow_le_pow_right (by decide) hgt)
        rw [Nat.testBit_lt_two_pow h₀] at h; contradiction
      exact ⟨y,by simp,flip (adj_sound (by simp [adj, hlt, h]))⟩
    · obtain ⟨v,hv,he⟩ := ih h
      exact ⟨v, mem_cons_of_mem _ hv, he⟩

/-- Paths between every two distinct odd vertices. -/
def Rich (s : List ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a%2 = 1 → b%2 = 1 → a ≠ b → Span s a b

theorem turn {s : List ℕ} {a b : ℕ} (h : Span s a b) : Span s b a := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  exact ⟨p.reverse,(reverse_perm p).trans hp,head?_reverse.trans hb,
    getLast?_reverse.trans ha,isChain_reverse.mpr (hc.imp fun _ _ e => flip e)⟩

theorem base_path {a v b : ℕ} (hv : v%2 = 0) (e : Link a v) (f : Link b v) :
    Rich [a,v,b] := by
  have hp : Span [a,v,b] a b :=
    ⟨_,Perm.refl _,rfl,rfl,by simp [e,flip f]⟩
  intro x hx y hy ox oy hne
  simp only [mem_cons, not_mem_nil, or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact hp | exact turn hp | omega

def Ports (s t : List ℕ) : Prop :=
  ∀ a : ℕ, ∃ x ∈ s, ∃ v ∈ t, x%2 = 1 ∧ a ≠ x ∧ Link x v

theorem ports {s t : List ℕ} {x y v w : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
    (hv : v ∈ t) (hw : w ∈ t) (ev : v%2 = 0) (ew : w%2 = 0)
    (e : Link x v) (f : Link y w) : Ports s t := by
  intro a
  have := e.1
  have := f.1
  by_cases h : a = x
  · exact ⟨y,hy,w,hw,by omega,by omega,f⟩
  · exact ⟨x,hx,v,hv,by omega,h,e⟩

theorem across {s t : List ℕ} (hs : Rich s) (ht : Full t) (g : Ports s t)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ t) (oa : a%2 = 1) (ob : b%2 = 1) :
    Span (s ++ t) a b := by
  obtain ⟨x,hx,v,hv,ox,hne,e⟩ := g a
  have := e.1
  exact bridge (hs _ ha _ hx oa ox hne) (ht.2.2 _ hv _ hb (by omega)) e

/-- Endpoints both in the old part, both in the new part, or one in each. -/
theorem join_odd {s t : List ℕ} (hs : Rich s) (ht : Full t) (h : Touches s t)
    (g : Ports s t)
    (inside : ∀ a ∈ t, ∀ b ∈ t, a%2 = 1 → b%2 = 1 → a ≠ b → Span (s ++ t) a b) :
    Rich (t ++ s) := by
  intro a ha b hb oa ob hne
  apply carry (l := s ++ t) _ perm_append_comm
  rcases mem_append.mp ha with ha | ha <;> rcases mem_append.mp hb with hb | hb
  · exact inside _ ha _ hb oa ob hne
  · exact turn (across hs ht g hb ha ob oa)
  · exact across hs ht g ha hb oa ob
  · obtain ⟨l,x,y,r,u,v,hp,h₁,h₂,hc,hxy,_,_,hu,hv,hx,hy⟩ :=
      marked_path (hs _ ha _ hb oa ob hne) h
    have huvp : u%2 ≠ v%2 := by
      have := hx.1
      have := hy.1
      have := hxy.1
      omega
    exact carry (splice h₁ h₂ hc (ht.2.2 _ hu _ hv huvp) hx hy) (hp.append_right t)

theorem through_square {s : List ℕ} {a v b w x y : ℕ} (ha : Link a v) (hb : Link b w)
    (e : Link x v) (f : Link y w) (h : Span s x y) : Span (s ++ [a,v,b,w]) a b := by
  have h₁ : Span [a,v] a v := ⟨_, Perm.refl _, rfl, rfl, by simpa using ha⟩
  have h₂ : Span [w,b] w b := ⟨_, Perm.refl _, rfl, rfl, by simpa using flip hb⟩
  apply carry (bridge (bridge h₁ h (flip e)) h₂ f)
  refine Perm.trans ((perm_append_comm (l₁ := [a,v]) (l₂ := s)).append_right [w,b]) ?_
  rw [append_assoc]
  exact ((Perm.swap b w []).append_left [a,v]).append_left s

def portsOK (s : List ℕ) (v w : ℕ) : Bool :=
  (v%2 == 0) && (w%2 == 0) &&
  s.any fun x => adj x v && s.any fun y => !(x == y) && adj y w

theorem ports_sound {s : List ℕ} {v w : ℕ} (h : portsOK s v w = true) :
    v%2 = 0 ∧ w%2 = 0 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Link x v ∧ Link y w := by
  simp only [portsOK, Bool.and_eq_true, beq_iff_eq, any_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨hv,hw⟩,x,hx,e,y,hy,hne,f⟩ := h
  exact ⟨hv,hw,x,hx,y,hy,hne,adj_sound e,adj_sound f⟩

def addOK (s : List ℕ) : List ℕ → Bool
  | [_,v] => portsOK s v v
  | [_,v,_,w] => portsOK s v w
  | _ => false

theorem add_sound {s t : List ℕ} (hs : Rich s) (ht : piece t = true)
    (h : Touches s t) (ha : addOK s t = true) : Rich (t ++ s) := by
  unfold addOK at ha
  split at ha
  · rename_i a v
    obtain ⟨ev,_,x,hx,y,hy,hne,e,f⟩ := ports_sound ha
    refine join_odd hs (piece_sound _ ht) h
      (ports hx hy hne (by simp) (by simp) ev ev e f) ?_
    intro u hu z hz ou oz hn
    simp only [mem_cons, not_mem_nil, or_false] at hu hz
    omega
  · rename_i a v b w
    obtain ⟨ev,ew,x,hx,y,hy,hne,e,f⟩ := ports_sound ha
    refine join_odd hs (piece_sound _ ht) h
      (ports hx hy hne (by simp) (by simp) ev ew e f) ?_
    have := e.1
    have := f.1
    have hp := hs x hx y hy (by omega) (by omega) hne
    simp only [piece, Bool.and_eq_true] at ht
    have ht' := through_square (adj_sound ht.1.1.1) (adj_sound ht.1.1.2) e f hp
    intro u hu z hz ou oz hn
    simp only [mem_cons, not_mem_nil, or_false] at hu hz
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl <;>
      first | exact ht' | exact turn ht' | omega
  · contradiction

def initial : List ℕ → Bool
  | [a,v,b] => (v%2 == 0) && adj a v && adj b v
  | _ => false

theorem initial_sound (s : List ℕ) (h : initial s = true) : Rich s := by
  unfold initial at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact base_path h.1.1 (adj_sound h.1.2) (adj_sound h.2)
  · contradiction

def good (s t : List ℕ) :=
  decide (s.length + s.length%2 < 2 * s.countP (shadows t).testBit)

theorem good_sound {s t : List ℕ} (h : good s t = true) : Touches s t :=
  ⟨_, of_decide_eq_true h, shadow_mem t⟩

def forest : List (List ℕ) → Bool
  | [] => false
  | [s] => initial s
  | s :: t :: ts => piece s && addOK (t :: ts).flatten s &&
      good (t :: ts).flatten s && forest (t :: ts)

theorem forest_sound (ts : List (List ℕ)) (h : forest ts = true) : Rich ts.flatten := by
  match ts with
  | [] => contradiction
  | [s] => simpa using initial_sound s h
  | s :: t :: ts =>
    rw [forest] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs,h₁⟩,h₂⟩,hr⟩ := h
    exact add_sound (forest_sound _ hr) hs (good_sound h₂) h₁

theorem verifyOdd (n : ℕ) (ts : List (List ℕ))
    (hv : (forest ts && covers n ts.flatten) = true) : Rich (range' 1 n) := by
  rw [Bool.and_eq_true] at hv
  have hp := covered n _ hv.2
  intro a ha b hb ea eb hne
  exact carry (forest_sound _ hv.1 a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb) ea eb hne) hp

theorem use_rich {n a b : ℕ} (h : Rich (List.range' 1 n))
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hao : Odd a) (hbo : Odd b) (hne : a ≠ b) : HasPrimeSumPath n a b := by
  rw [Finset.mem_Icc] at ha hb
  obtain ⟨p,hp,h₁,h₂,hc⟩ := h a (mem_range'_1.mpr (by omega)) b
    (mem_range'_1.mpr (by omega)) (Nat.odd_iff.mp hao) (Nat.odd_iff.mp hbo) hne
  exact ⟨p,hp,h₁,h₂,hc.imp fun _ _ e => e.2⟩

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row13 : Rich (List.range' 1 13) :=
  verifyOdd _ [[5,2],
    [9,10,3,8],
    [11,12,7,6],
    [1,4,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row15 : Rich (List.range' 1 15) :=
  verifyOdd _ [[7,6,13,4],
    [3,14,9,10],
    [5,12,1,2],
    [11,8,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row17 : Rich (List.range' 1 17) :=
  verifyOdd _ [[11,2],
    [13,6,1,16],
    [17,14,5,12],
    [9,10,3,8],
    [7,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row19 : Rich (List.range' 1 19) :=
  verifyOdd _ [[3,16,13,10],
    [1,6,7,4],
    [19,18,5,12],
    [15,8,9,14],
    [11,2,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row21 : Rich (List.range' 1 21) :=
  verifyOdd _ [[11,2],
    [9,20,17,14],
    [19,12,5,18],
    [3,8,15,4],
    [21,10],
    [13,16],
    [1,6,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row23 : Rich (List.range' 1 23) :=
  verifyOdd _ [[9,8,15,22],
    [13,16,1,4],
    [3,2,21,10],
    [17,14,23,20],
    [11,18,19,12],
    [5,6,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row25 : Rich (List.range' 1 25) :=
  verifyOdd _ [[1,22],
    [21,20,23,8],
    [13,24,5,18],
    [11,6,17,2],
    [3,14,15,16],
    [7,10,9,4],
    [19,12,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row27 : Rich (List.range' 1 27) :=
  verifyOdd _ [[27,26,21,20],
    [9,2,15,22],
    [7,16,25,4],
    [1,6,13,10],
    [3,14,23,8],
    [17,24,19,12],
    [5,18,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row29 : Rich (List.range' 1 29) :=
  verifyOdd _ [[27,2],
    [29,24,23,18],
    [21,16,1,22],
    [9,14,5,8],
    [11,26,3,20],
    [15,4,25,28],
    [13,10,7,6],
    [17,12,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row31 : Rich (List.range' 1 31) :=
  verifyOdd _ [[31,30,29,12],
    [27,26,21,20],
    [23,18,1,6],
    [13,16,25,28],
    [17,24,5,14],
    [7,4],
    [9,10,19,22],
    [15,8],
    [3,2,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row33 : Rich (List.range' 1 33) :=
  verifyOdd _ [[11,2],
    [33,28,31,10],
    [29,32,27,14],
    [3,4,7,16],
    [13,18,1,30],
    [15,8,9,22],
    [21,26,17,20],
    [23,24,5,6],
    [19,12,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row35 : Rich (List.range' 1 35) :=
  verifyOdd _ [[35,32,29,24],
    [33,34,27,26],
    [31,30,23,6],
    [9,22,19,10],
    [21,20,3,8],
    [17,14,5,12],
    [13,28],
    [1,2,11,18],
    [25,16],
    [7,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row37 : Rich (List.range' 1 37) :=
  verifyOdd _ [[9,2],
    [37,36,35,24],
    [33,34,27,26],
    [31,30,29,12],
    [13,16,25,4],
    [19,28,15,22],
    [7,10,1,6],
    [3,20,17,14],
    [11,32,21,8],
    [5,18,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row39 : Rich (List.range' 1 39) :=
  verifyOdd _ [[39,34,37,4],
    [35,38,33,26],
    [31,36,25,28],
    [29,32,27,2],
    [21,10,1,16],
    [7,12,11,30],
    [9,14,15,22],
    [23,20,3,8],
    [17,6,5,24],
    [13,18,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row41 : Rich (List.range' 1 41) :=
  verifyOdd _ [[39,2],
    [41,38,35,32],
    [37,36,31,30],
    [33,40,27,34],
    [29,24,23,18],
    [11,26,3,20],
    [17,12,25,6],
    [19,4,7,10],
    [15,14,5,8],
    [21,16,1,22],
    [9,28,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row43 : Rich (List.range' 1 43) :=
  verifyOdd _ [[43,40,39,28],
    [41,42,37,30],
    [35,38,33,26],
    [31,36,25,22],
    [29,32,27,14],
    [3,8,23,20],
    [19,12,11,18],
    [17,24,5,2],
    [13,34,7,6],
    [1,10,21,16],
    [9,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row45 : Rich (List.range' 1 45) :=
  verifyOdd _ [[39,2],
    [45,44,35,38],
    [43,40,33,28],
    [41,42,37,30],
    [31,36,25,22],
    [29,32,27,14],
    [19,18,23,24],
    [5,12,17,26],
    [13,4,1,6],
    [9,34,7,10],
    [15,8,21,16],
    [3,20,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row47 : Rich (List.range' 1 47) :=
  verifyOdd _ [[47,42,41,6],
    [45,44,39,34],
    [43,46,37,36],
    [35,38,33,26],
    [31,40,27,10],
    [29,32,21,2],
    [19,12,1,22],
    [9,20,11,8],
    [17,14,23,30],
    [13,18,5,24],
    [3,28],
    [15,4],
    [7,16,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row49 : Rich (List.range' 1 49) :=
  verifyOdd _ [[5,2],
    [49,48,41,30],
    [47,42,37,36],
    [45,44,39,34],
    [43,46,33,40],
    [35,38,29,24],
    [31,28,25,22],
    [27,10,13,4],
    [9,14,15,32],
    [7,16,1,6],
    [11,12,19,18],
    [17,20,3,26],
    [21,8,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row51 : Rich (List.range' 1 51) :=
  verifyOdd _ [[51,50,47,32],
    [49,48,41,30],
    [45,44,39,34],
    [43,46,37,36],
    [35,38,33,26],
    [31,42,29,12],
    [27,40,21,20],
    [19,10,9,28],
    [25,6,7,22],
    [5,24,17,14],
    [23,18,11,8],
    [15,2],
    [1,4],
    [3,16,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row53 : Rich (List.range' 1 53) :=
  verifyOdd _ [[9,2],
    [53,50,51,20],
    [49,52,45,22],
    [47,42,41,32],
    [43,46,37,36],
    [39,44,35,8],
    [33,40,31,28],
    [29,38,23,30],
    [27,14,17,26],
    [13,18,11,48],
    [7,24,5,6],
    [25,12,19,34],
    [21,10,1,16],
    [3,4,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row55 : Rich (List.range' 1 55) :=
  verifyOdd _ [[55,54,53,48],
    [51,52,49,22],
    [47,50,39,14],
    [45,44,35,38],
    [43,46,37,36],
    [41,42,31,30],
    [33,40,27,34],
    [29,32,21,2],
    [15,4,3,28],
    [19,12,1,10],
    [7,6,25,16],
    [13,18,23,24],
    [5,26,11,8],
    [9,20,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row57 : Rich (List.range' 1 57) :=
  verifyOdd _ [[5,2],
    [57,56,53,50],
    [55,54,49,52],
    [51,46,43,28],
    [47,42,41,20],
    [45,44,39,34],
    [37,36,35,6],
    [33,40,31,10],
    [29,38,23,30],
    [17,26,15,14],
    [27,16,21,32],
    [3,4,9,8],
    [11,18],
    [13,48,19,24],
    [7,12],
    [1,22,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row59 : Rich (List.range' 1 59) :=
  verifyOdd _ [[59,54,55,48],
    [57,56,53,50],
    [51,58,49,52],
    [47,42,41,26],
    [45,44,39,34],
    [43,46,37,36],
    [35,38,33,8],
    [31,40,27,16],
    [29,32,21,2],
    [3,20,23,14],
    [15,28,19,4],
    [13,24,5,18],
    [1,10,9,22],
    [7,30],
    [11,6],
    [17,12,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row61 : Rich (List.range' 1 61) :=
  verifyOdd _ [[1,12],
    [61,52,57,22],
    [59,54,55,48],
    [53,60,49,18],
    [51,58,45,56],
    [47,50,39,14],
    [43,46,37,36],
    [41,42,31,30],
    [35,44,29,38],
    [33,40,27,34],
    [5,2,17,6],
    [19,28,13,24],
    [11,26,15,32],
    [3,8,23,20],
    [9,10,7,4],
    [21,16,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row63 : Rich (List.range' 1 63) :=
  verifyOdd _ [[63,4,57,50],
    [61,52,55,48],
    [59,54,53,44],
    [51,62,47,56],
    [49,60,43,58],
    [45,38,41,2],
    [39,40,33,34],
    [37,46,27,16],
    [35,36,31,12],
    [29,42,25,18],
    [1,28,3,10],
    [23,8,15,14],
    [7,24,19,22],
    [11,30,13,6],
    [17,26,21,20],
    [5,32,9]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row65 : Rich (List.range' 1 65) :=
  verifyOdd _ [[9,2],
    [65,62,11,42],
    [63,64,37,10],
    [61,52,57,40],
    [59,54,55,48],
    [53,60,49,18],
    [51,58,45,56],
    [47,50,39,20],
    [43,46,33,28],
    [41,38,35,32],
    [31,36,25,22],
    [7,34,19,24],
    [27,26,21,16],
    [1,4,13,30],
    [3,8],
    [15,14],
    [23,44,17,6],
    [5,12,29]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row67 : Rich (List.range' 1 67) :=
  verifyOdd _ [[67,64,63,34],
    [65,66,61,18],
    [59,54,55,12],
    [57,56,53,50],
    [51,62,47,32],
    [49,60,43,58],
    [45,52,37,16],
    [41,48,35,38],
    [39,44,29,2],
    [33,46,27,40],
    [31,42,25,36],
    [23,30,1,6],
    [5,24,17,14],
    [15,26,11,8],
    [7,10],
    [21,20,9,22],
    [3,4],
    [13,28,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row69 : Rich (List.range' 1 69) :=
  verifyOdd _ [[5,2],
    [69,68,63,34],
    [67,64,37,60],
    [65,66,61,6],
    [59,54,55,12],
    [57,56,53,50],
    [51,62,47,32],
    [49,58,45,52],
    [43,46,33,40],
    [41,48,35,38],
    [39,44,29,8],
    [31,42,25,36],
    [3,26,11,20],
    [7,22,21,16],
    [15,14,27,4],
    [9,10,13,28],
    [23,30,17,24],
    [1,18,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row71 : Rich (List.range' 1 71) :=
  verifyOdd _ [[71,68,69,2],
    [67,70,61,12],
    [65,66,13,6],
    [63,64,19,4],
    [59,54,55,48],
    [57,56,53,50],
    [51,62,47,20],
    [49,60,43,58],
    [45,52,37,16],
    [41,42,31,30],
    [39,44,35,32],
    [33,46,27,40],
    [25,34,9,28],
    [15,26,21,22],
    [11,18,29,8],
    [7,10,1,36],
    [3,38,23,14],
    [5,24,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row73 : Rich (List.range' 1 73) :=
  verifyOdd _ [[1,4],
    [73,66,71,36],
    [69,70,67,40],
    [65,72,59,2],
    [63,68,35,8],
    [61,12,55,18],
    [57,56,53,50],
    [51,62,47,20],
    [49,64,45,58],
    [43,60,41,30],
    [39,44,29,32],
    [37,52,31,42],
    [33,46,27,34],
    [5,24,13,54],
    [25,48,19,28],
    [7,22,9,10],
    [17,6,11,26],
    [21,16,3,38],
    [15,14,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row75 : Rich (List.range' 1 75) :=
  verifyOdd _ [[75,74,65,14],
    [73,66,71,30],
    [69,70,67,4],
    [63,68,59,50],
    [61,12,55,6],
    [57,56,53,26],
    [51,62,47,32],
    [49,64,45,58],
    [43,60,41,18],
    [39,44,35,2],
    [37,72,31,52],
    [33,46,27,40],
    [29,54,25,42],
    [7,16,13,34],
    [3,28,1,10],
    [9,8,15,22],
    [21,38,23,20],
    [11,36,5,48],
    [17,24,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row77 : Rich (List.range' 1 77) :=
  verifyOdd _ [[3,2],
    [77,74,75,26],
    [73,76,63,64],
    [71,68,69,38],
    [67,72,65,36],
    [61,70,57,52],
    [59,54,55,24],
    [53,60,49,48],
    [51,62,47,56],
    [45,58,43,16],
    [41,66,37,42],
    [39,50,33,40],
    [35,44,29,18],
    [31,30,23,6],
    [7,22,1,4],
    [11,32,5,12],
    [13,10,19,28],
    [27,46,25,34],
    [21,8,9,20],
    [15,14,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row79 : Rich (List.range' 1 79) :=
  verifyOdd _ [[79,78,73,34],
    [77,74,75,62],
    [71,68,69,32],
    [67,72,65,42],
    [63,76,61,10],
    [59,20,53,8],
    [57,70,9,14],
    [55,58,51,46],
    [49,64,45,52],
    [47,66,43,60],
    [41,56,33,38],
    [39,50,29,44],
    [37,36,35,24],
    [31,48,25,28],
    [7,54,5,12],
    [17,26,11,6],
    [1,18,23,30],
    [3,16],
    [21,2,15,22],
    [27,4],
    [13,40,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row81 : Rich (List.range' 1 81) :=
  verifyOdd _ [[3,2],
    [81,76,75,8],
    [79,78,73,58],
    [77,80,71,32],
    [69,70,67,34],
    [65,74,63,38],
    [61,66,17,12],
    [59,72,55,48],
    [57,56,53,44],
    [51,62,47,20],
    [49,64,45,52],
    [43,60,41,18],
    [39,68,33,40],
    [37,46,27,4],
    [35,54,29,24],
    [19,22,1,10],
    [21,26,15,16],
    [31,42,25,28],
    [9,50,23,14],
    [7,30,11,36],
    [5,6,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row83 : Rich (List.range' 1 83) :=
  verifyOdd _ [[83,80,77,74],
    [81,82,75,76],
    [79,78,73,10],
    [71,68,69,32],
    [67,72,65,6],
    [63,64,43,40],
    [61,70,57,22],
    [59,54,55,12],
    [53,60,49,30],
    [51,62,47,56],
    [45,58,39,2],
    [41,66,37,42],
    [35,48,31,36],
    [33,50,29,38],
    [27,52,21,46],
    [7,4,19,24],
    [1,28,25,18],
    [23,44,17,20],
    [13,16,3,34],
    [9,14,15,8],
    [5,26,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row85 : Rich (List.range' 1 85) :=
  verifyOdd _ [[85,82,81,22],
    [83,84,79,18],
    [3,2],
    [77,80,71,36],
    [75,76,73,64],
    [69,70,67,40],
    [65,74,63,44],
    [61,78,59,48],
    [57,50,53,26],
    [55,72,11,12],
    [51,62,47,56],
    [49,60,43,58],
    [45,68,41,38],
    [39,34,37,4],
    [35,66,31,6],
    [33,46,27,20],
    [17,54,29,42],
    [25,16,13,28],
    [21,32,5,8],
    [9,14,15,52],
    [19,10,7,24],
    [1,30,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row87 : Rich (List.range' 1 87) :=
  verifyOdd _ [[87,86,81,76],
    [85,82,75,64],
    [83,84,79,18],
    [77,80,71,2],
    [73,78,61,66],
    [69,70,67,4],
    [65,74,63,44],
    [59,72,55,12],
    [57,56,53,26],
    [51,62,47,20],
    [49,60,43,58],
    [45,68,41,38],
    [39,50,33,28],
    [37,52,31,42],
    [35,54,29,32],
    [27,46,25,34],
    [11,36,23,48],
    [13,24,7,30],
    [19,40,21,22],
    [5,6,17,14],
    [9,10,3,8],
    [1,16,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row89 : Rich (List.range' 1 89) :=
  verifyOdd _ [[89,84,83,74],
    [1,2],
    [87,86,81,76],
    [85,88,79,78],
    [77,80,71,60],
    [75,82,69,34],
    [73,66,65,24],
    [67,72,59,30],
    [63,68,39,64],
    [61,70,57,52],
    [55,58,51,28],
    [53,56,47,54],
    [49,48,41,18],
    [45,62,35,44],
    [43,46,37,36],
    [33,50,29,38],
    [31,42,25,22],
    [21,26,3,16],
    [15,14,23,8],
    [19,40,27,10],
    [7,4,13,6],
    [11,12,5,32],
    [9,20,17]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row91 : Rich (List.range' 1 91) :=
  verifyOdd _ [[91,90,89,12],
    [87,86,81,50],
    [85,88,79,78],
    [83,84,73,30],
    [77,80,71,36],
    [75,82,69,14],
    [67,72,65,6],
    [63,76,61,46],
    [59,68,5,42],
    [57,74,53,26],
    [55,58,51,52],
    [49,64,45,34],
    [47,66,43,60],
    [41,62,39,20],
    [37,70,33,4],
    [35,54,29,44],
    [31,48,25,28],
    [27,16,1,2],
    [17,24,23,56],
    [19,18,13,10],
    [9,8,11,32],
    [15,22,21,38],
    [3,40,7]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row93 : Rich (List.range' 1 93) :=
  verifyOdd _ [[93,88,91,46],
    [89,92,87,14],
    [85,82,81,22],
    [83,90,77,80],
    [3,4],
    [79,84,73,78],
    [75,76,63,74],
    [71,86,65,66],
    [69,70,67,34],
    [61,52,57,40],
    [59,72,55,42],
    [53,60,49,18],
    [51,62,47,56],
    [45,68,41,2],
    [43,64,39,58],
    [37,36,35,24],
    [33,50,29,38],
    [31,48,25,28],
    [23,8,21,20],
    [17,44,15,26],
    [27,10,9,32],
    [7,16],
    [19,12,5,54],
    [13,30],
    [1,6,11]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row95 : Rich (List.range' 1 95) :=
  verifyOdd _ [[95,86,93,8],
    [91,90,89,48],
    [87,94,85,52],
    [83,84,79,30],
    [81,92,75,82],
    [77,80,71,60],
    [73,78,61,76],
    [69,88,63,68],
    [67,72,65,6],
    [59,44,57,2],
    [55,58,51,46],
    [53,74,23,18],
    [49,64,45,22],
    [47,66,43,54],
    [41,62,39,32],
    [37,70,33,34],
    [35,38,29,12],
    [31,42,25,28],
    [19,24,7,40],
    [15,26,5,56],
    [11,36,17,20],
    [1,4],
    [13,10],
    [9,14,3,50],
    [21,16,27]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row97 : Rich (List.range' 1 97) :=
  verifyOdd _ [[97,96,95,12],
    [93,88,91,16],
    [89,92,87,14],
    [85,94,79,52],
    [83,90,77,80],
    [81,86,71,26],
    [1,4],
    [75,82,69,38],
    [73,84,67,40],
    [65,74,63,44],
    [61,78,59,48],
    [57,70,3,56],
    [55,76,51,58],
    [53,60,49,18],
    [47,66,43,54],
    [45,68,41,62],
    [39,64,37,34],
    [35,72,31,36],
    [33,50,29,8],
    [23,30,11,20],
    [27,2,5,32],
    [9,22,21,10],
    [25,6,17,42],
    [7,24,13,46],
    [15,28,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row99 : Rich (List.range' 1 99) :=
  verifyOdd _ [[99,98,95,14],
    [97,96,85,94],
    [93,88,91,10],
    [89,92,87,50],
    [83,90,77,80],
    [81,86,71,68],
    [79,84,73,78],
    [75,82,69,34],
    [67,72,65,42],
    [63,76,61,46],
    [59,2,57,44],
    [55,54,53,48],
    [51,62,47,20],
    [49,64,45,58],
    [43,70,39,4],
    [41,66,37,60],
    [35,74,33,38],
    [31,52,27,40],
    [29,32,21,8],
    [3,26,17,56],
    [11,18,1,30],
    [5,24,19,12],
    [25,6,23,36],
    [9,22,15,28],
    [7,16,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row101 : Rich (List.range' 1 101) :=
  verifyOdd _ [[101,98,99,92],
    [97,100,93,70],
    [95,96,85,18],
    [91,90,89,48],
    [3,2],
    [87,94,79,52],
    [83,84,73,66],
    [81,86,77,32],
    [75,88,69,82],
    [71,80,59,78],
    [67,72,65,42],
    [63,76,61,46],
    [57,74,53,14],
    [55,58,51,16],
    [49,64,45,34],
    [47,62,41,60],
    [43,54,35,24],
    [39,68,33,50],
    [37,36,31,30],
    [29,44,17,12],
    [1,40,19,28],
    [9,20,11,8],
    [7,10,13,6],
    [15,4,25,22],
    [5,26,27,56],
    [21,38,23]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row103 : Rich (List.range' 1 103) :=
  verifyOdd _ [[103,96,101,90],
    [99,100,97,94],
    [95,102,91,18],
    [93,98,83,74],
    [89,92,87,62],
    [85,88,79,78],
    [81,86,77,50],
    [75,82,69,4],
    [73,84,67,64],
    [71,80,59,68],
    [65,72,55,6],
    [63,76,61,40],
    [57,70,3,56],
    [53,60,49,54],
    [51,58,45,52],
    [47,66,43,24],
    [41,48,35,38],
    [39,44,29,32],
    [37,46,33,34],
    [31,42,25,36],
    [7,22,15,16],
    [11,8,23,20],
    [21,26,5,2],
    [9,14,27,10],
    [13,28,1,30],
    [17,12,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row105 : Rich (List.range' 1 105) :=
  verifyOdd _ [[105,94,103,46],
    [101,98,99,92],
    [97,102,95,96],
    [93,104,89,74],
    [91,100,81,82],
    [87,86,77,80],
    [1,4],
    [85,88,79,78],
    [83,90,73,84],
    [75,76,63,64],
    [71,68,69,32],
    [67,72,65,36],
    [61,70,57,40],
    [59,54,55,12],
    [53,60,49,18],
    [51,62,47,56],
    [45,58,43,16],
    [41,66,37,42],
    [39,50,33,34],
    [35,48,31,6],
    [29,44,27,14],
    [5,38,23,24],
    [3,2,17,26],
    [7,30,13,10],
    [11,20,9,8],
    [25,22,15,28],
    [19,52,21]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row107 : Rich (List.range' 1 107) :=
  verifyOdd _ [[107,104,77,72],
    [105,106,93,34],
    [103,96,101,6],
    [99,100,97,94],
    [95,102,91,18],
    [89,92,87,50],
    [85,88,79,22],
    [83,98,81,26],
    [75,82,69,32],
    [73,90,67,84],
    [71,86,65,66],
    [63,76,61,40],
    [59,80,57,2],
    [55,48,53,54],
    [51,62,47,56],
    [49,78,31,30],
    [45,68,41,38],
    [43,70,39,64],
    [37,60,29,42],
    [35,74,33,8],
    [27,52,21,46],
    [1,28,19,12],
    [23,20,11,36],
    [13,4,25,58],
    [17,24,5,14],
    [7,10,3,16],
    [9,44,15]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row109 : Rich (List.range' 1 109) :=
  verifyOdd _ [[109,102,77,72],
    [107,104,95,44],
    [1,4],
    [105,106,93,34],
    [103,108,91,90],
    [101,98,99,92],
    [97,100,81,70],
    [89,84,83,20],
    [87,94,85,22],
    [79,88,75,52],
    [73,78,71,66],
    [69,82,67,40],
    [65,86,63,74],
    [61,96,55,76],
    [59,80,57,50],
    [53,60,49,30],
    [51,62,47,56],
    [45,68,41,38],
    [43,64,39,58],
    [37,46,33,10],
    [35,54,29,32],
    [31,48,25,36],
    [27,14,9,2],
    [19,42,17,24],
    [5,6,7,12],
    [11,8,23,18],
    [13,16,3,28],
    [15,26,21]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row111 : Rich (List.range' 1 111) :=
  verifyOdd _ [[111,100,49,88],
    [109,102,35,54],
    [107,104,59,44],
    [105,106,51,22],
    [103,108,31,96],
    [101,110,83,98],
    [99,94,97,82],
    [95,86,93,14],
    [91,90,89,12],
    [87,92,81,76],
    [85,78,79,72],
    [77,80,71,2],
    [75,74,65,38],
    [73,84,67,64],
    [69,70,61,10],
    [63,68,45,8],
    [57,56,53,26],
    [55,58,43,16],
    [47,66,41,62],
    [39,50,33,34],
    [37,60,29,42],
    [27,52,21,20],
    [5,24,17,36],
    [3,40,19,4],
    [7,30,23,6],
    [9,28,15,32],
    [1,18,25,46],
    [11,48,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row113 : Rich (List.range' 1 113) :=
  verifyOdd _ [[113,110,87,14],
    [1,2],
    [111,112,67,100],
    [109,102,55,4],
    [107,104,59,72],
    [105,106,45,94],
    [103,108,23,90],
    [101,98,99,92],
    [97,96,95,84],
    [93,88,91,16],
    [89,78,85,12],
    [83,80,77,74],
    [81,86,71,68],
    [79,70,69,28],
    [75,82,57,26],
    [73,76,63,64],
    [65,66,61,18],
    [53,60,49,54],
    [51,62,47,56],
    [43,58,39,40],
    [41,48,35,32],
    [37,52,31,42],
    [33,50,29,38],
    [17,30,11,20],
    [27,46,15,44],
    [21,8,3,10],
    [25,36,5,6],
    [19,34,9,22],
    [7,24,13]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row115 : Rich (List.range' 1 115) :=
  verifyOdd _ [[115,114,113,78],
    [111,112,37,46],
    [109,102,29,84],
    [107,104,77,86],
    [105,106,57,32],
    [103,108,85,96],
    [101,110,41,98],
    [99,100,97,94],
    [95,68,89,14],
    [93,88,91,58],
    [87,92,81,76],
    [83,90,73,24],
    [79,72,67,70],
    [75,82,69,62],
    [71,80,59,38],
    [65,74,63,8],
    [61,66,47,42],
    [55,54,53,6],
    [51,56,45,52],
    [49,64,43,60],
    [39,50,33,40],
    [35,48,31,36],
    [27,44,23,20],
    [9,28,25,22],
    [1,16,15,4],
    [5,26,11,18],
    [3,2,21,10],
    [17,30,7,12],
    [13,34,19]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row117 : Rich (List.range' 1 117) :=
  verifyOdd _ [[117,116,113,110],
    [115,114,109,58],
    [1,2],
    [111,112,99,100],
    [107,104,95,32],
    [105,106,93,88],
    [103,108,91,10],
    [101,98,83,96],
    [97,102,89,84],
    [87,94,85,16],
    [81,92,75,82],
    [79,78,73,28],
    [77,90,67,72],
    [71,86,65,66],
    [69,80,59,68],
    [63,76,61,46],
    [57,74,53,56],
    [55,54,49,52],
    [51,62,47,50],
    [45,64,39,44],
    [43,70,37,60],
    [41,48,35,38],
    [33,40,27,26],
    [31,42,29,30],
    [21,8,15,22],
    [19,12,11,18],
    [7,4,9,34],
    [17,20,3,14],
    [23,24,5,36],
    [13,6,25]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem row119 : Rich (List.range' 1 119) :=
  verifyOdd _ [[119,114,115,108],
    [117,116,113,110],
    [111,118,109,28],
    [107,104,23,30],
    [105,106,87,76],
    [103,96,101,48],
    [99,112,67,100],
    [97,102,95,54],
    [93,98,83,14],
    [91,90,89,12],
    [85,94,79,88],
    [81,92,75,82],
    [77,86,71,80],
    [73,84,65,36],
    [69,70,61,10],
    [63,74,57,4],
    [59,78,53,44],
    [55,72,31,52],
    [51,62,47,32],
    [49,64,45,58],
    [43,66,41,60],
    [39,68,35,2],
    [37,46,33,34],
    [29,50,21,38],
    [5,26,27,56],
    [17,20,11,42],
    [13,18,19,24],
    [15,8,9,22],
    [7,6,25,16],
    [1,40,3]] (by decide +kernel)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem all_orders {n : ℕ} (h : n ≤ 120) (lo : 13 ≤ n) (ho : Odd n) :
    Rich (List.range' 1 n) := by
  obtain ⟨i,rfl⟩ := ho
  have h₁ : 6 ≤ i := by omega
  have h₂ : i ≤ 59 := by omega
  clear h lo
  interval_cases i
  · exact row13
  · exact row15
  · exact row17
  · exact row19
  · exact row21
  · exact row23
  · exact row25
  · exact row27
  · exact row29
  · exact row31
  · exact row33
  · exact row35
  · exact row37
  · exact row39
  · exact row41
  · exact row43
  · exact row45
  · exact row47
  · exact row49
  · exact row51
  · exact row53
  · exact row55
  · exact row57
  · exact row59
  · exact row61
  · exact row63
  · exact row65
  · exact row67
  · exact row69
  · exact row71
  · exact row73
  · exact row75
  · exact row77
  · exact row79
  · exact row81
  · exact row83
  · exact row85
  · exact row87
  · exact row89
  · exact row91
  · exact row93
  · exact row95
  · exact row97
  · exact row99
  · exact row101
  · exact row103
  · exact row105
  · exact row107
  · exact row109
  · exact row111
  · exact row113
  · exact row115
  · exact row117
  · exact row119

end OddPrimePaths

namespace Skip
open List
/-- Consecutive positions, with jumps of five allowed. -/
def Link (x y : ℕ) : Prop := x+1=y ∨ y+1=x ∨ x+5=y ∨ y+5=x

instance : DecidableRel Link := fun x y => by unfold Link; infer_instance

theorem flip {x y : ℕ} (h : Link x y) : Link y x := by unfold Link at *; omega

theorem color {x y : ℕ} (h : Link x y) : x%2 ≠ y%2 := by unfold Link at *; omega

/- The path manipulation lemmas here adapt @ddanila's proofs to the
distance-one-or-five graph. The construction of its spanning paths is new. -/
def Span (l : List ℕ) (a b : ℕ) : Prop :=
  ∃ p : List ℕ, p.Perm l ∧ p.head? = some a ∧ p.getLast? = some b ∧ p.IsChain Link

def Full (l : List ℕ) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, a % 2 ≠ b % 2 → Span l a b

theorem carry {l r : List ℕ} {a b : ℕ} (h : Span l a b) (hp : l.Perm r) :
    Span r a b := by
  obtain ⟨p,hp',ha,hb,hc⟩ := h
  exact ⟨p,hp'.trans hp,ha,hb,hc⟩

theorem turn {s : List ℕ} {a b : ℕ} (h : Span s a b) : Span s b a := by
  obtain ⟨p,hp,ha,hb,hc⟩ := h
  exact ⟨p.reverse,(reverse_perm p).trans hp,head?_reverse.trans hb,
    getLast?_reverse.trans ha,isChain_reverse.mpr (hc.imp fun _ _ e => flip e)⟩

theorem bridge {s t : List ℕ} {a b x y : ℕ} (h : Span s a x)
    (g : Span t y b) (e : Link x y) : Span (s ++ t) a b := by
  obtain ⟨p,hp,ha,hx,hc⟩ := h
  obtain ⟨q,hq,hy,hb,hd⟩ := g
  refine ⟨p ++ q, hp.append hq, by simp [head?_append, ha],
    by simp [getLast?_append, hb], hc.append hd ?_⟩
  simpa [hx,hy] using e

/-- Insert a path between two successive vertices. -/
theorem splice {l r t : List ℕ} {a b x y u v : ℕ}
    (ha : (l ++ x :: y :: r).head? = some a)
    (hb : (l ++ x :: y :: r).getLast? = some b)
    (hc : (l ++ x :: y :: r).IsChain Link)
    (h : Span t u v) (hx : Link x u) (hy : Link y v) :
    Span ((l ++ x :: y :: r) ++ t) a b := by
  have he : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
  rw [he] at ha hb hc ⊢
  obtain ⟨hl,hr,_⟩ := isChain_append.mp hc
  have h₁ : Span (l ++ [x]) a x := by
    refine ⟨_, Perm.refl _, ?_, by simp, hl⟩
    rwa [head?_append_of_ne_nil _ (by simp)] at ha
  have h₂ : Span (y :: r) y b := by
    refine ⟨_, Perm.refl _, rfl, ?_, hr⟩
    rwa [getLast?_append_of_ne_nil _ (by simp)] at hb
  apply carry (bridge (bridge h₁ h hx) h₂ (flip hy))
  simp only [append_assoc]
  exact (perm_append_comm.append_left [x]).append_left l


def checked (n : ℕ) (T : List (List ℕ)) : Prop :=
  ∀ i j : Fin n, let l := T[i.val*n+j.val]?.getD []
    l.Perm (range (2*n)) ∧ l.head? = some (2*i.val) ∧
      l.getLast? = some (2*j.val+1) ∧ l.IsChain Link

instance (n : ℕ) (T : List (List ℕ)) : Decidable (checked n T) := by
  unfold checked
  infer_instance

theorem valid {n : ℕ} (T : List (List ℕ)) (h : checked n T) : Full (range (2*n)) := by
  have side (a b : ℕ) (ha : a < 2*n) (hb : b < 2*n) (ea : a%2 = 0)
      (eb : b%2 = 1) : Span (range (2*n)) a b := by
    obtain ⟨hm,hf,hl,hc⟩ := h ⟨a/2, by omega⟩ ⟨b/2, by omega⟩
    exact ⟨_,hm,by simpa [show 2*(a/2) = a by omega] using hf,
      by simpa [show 2*(b/2)+1 = b by omega] using hl,hc⟩
  intro a ha b hb hab
  rw [mem_range] at ha hb
  by_cases e : a%2 = 0
  · exact side a b ha hb e (by omega)
  · exact turn (side b a hb ha (by omega) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem small (d : ℕ) (hd : 10 ≤ d) (hu : d < 20) (he : d % 2 = 0) : Full (range d) := by
  have h : d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact valid (n := 5) [
      [0,5,4,9,8,3,2,7,6,1],
      [0,1,2,7,6,5,4,9,8,3],
      [0,1,2,3,4,9,8,7,6,5],
      [0,1,2,3,8,9,4,5,6,7],
      [0,1,2,3,4,5,6,7,8,9],
      [2,3,4,9,8,7,6,5,0,1],
      [2,1,0,5,6,7,8,9,4,3],
      [2,3,4,9,8,7,6,1,0,5],
      [2,3,8,9,4,5,0,1,6,7],
      [2,1,0,5,6,7,8,3,4,9],
      [4,9,8,3,2,7,6,5,0,1],
      [4,9,8,7,6,5,0,1,2,3],
      [4,9,8,3,2,7,6,1,0,5],
      [4,9,8,3,2,1,0,5,6,7],
      [4,3,2,1,0,5,6,7,8,9],
      [6,7,2,3,8,9,4,5,0,1],
      [6,1,0,5,4,9,8,7,2,3],
      [6,7,8,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,9],
      [8,9,4,3,2,7,6,5,0,1],
      [8,9,4,5,0,1,6,7,2,3],
      [8,9,4,3,2,7,6,1,0,5],
      [8,9,4,3,2,1,0,5,6,7],
      [8,3,2,7,6,1,0,5,4,9]] (by decide +kernel)
  · exact valid (n := 6) [
      [0,5,4,3,2,7,8,9,10,11,6,1],
      [0,1,2,7,6,11,10,5,4,9,8,3],
      [0,1,2,3,4,9,8,7,6,11,10,5],
      [0,1,2,3,4,5,6,11,10,9,8,7],
      [0,1,2,3,4,5,10,11,6,7,8,9],
      [0,1,2,3,4,5,6,7,8,9,10,11],
      [2,3,4,9,8,7,6,11,10,5,0,1],
      [2,1,0,5,4,9,10,11,6,7,8,3],
      [2,7,8,3,4,9,10,11,6,1,0,5],
      [2,1,0,5,4,3,8,9,10,11,6,7],
      [2,1,0,5,4,3,8,7,6,11,10,9],
      [2,1,0,5,6,7,8,3,4,9,10,11],
      [4,3,2,7,8,9,10,11,6,5,0,1],
      [4,5,0,1,2,7,6,11,10,9,8,3],
      [4,3,2,7,8,9,10,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,9,8,7],
      [4,3,2,1,0,5,10,11,6,7,8,9],
      [4,3,2,1,0,5,6,7,8,9,10,11],
      [6,11,10,9,8,7,2,3,4,5,0,1],
      [6,11,10,5,0,1,2,7,8,9,4,3],
      [6,11,10,9,4,3,8,7,2,1,0,5],
      [6,11,10,5,0,1,2,3,4,9,8,7],
      [6,11,10,5,0,1,2,7,8,3,4,9],
      [6,1,0,5,4,3,2,7,8,9,10,11],
      [8,3,2,7,6,11,10,9,4,5,0,1],
      [8,7,2,1,0,5,6,11,10,9,4,3],
      [8,3,4,9,10,11,6,7,2,1,0,5],
      [8,3,2,1,0,5,4,9,10,11,6,7],
      [8,3,4,5,0,1,2,7,6,11,10,9],
      [8,3,2,7,6,1,0,5,4,9,10,11],
      [10,11,6,7,2,3,8,9,4,5,0,1],
      [10,11,6,1,0,5,4,9,8,7,2,3],
      [10,11,6,7,8,9,4,3,2,1,0,5],
      [10,11,6,1,0,5,4,9,8,3,2,7],
      [10,11,6,1,0,5,4,3,2,7,8,9],
      [10,5,0,1,2,3,4,9,8,7,6,11]] (by decide +kernel)
  · exact valid (n := 7) [
      [0,5,4,3,2,7,12,13,8,9,10,11,6,1],
      [0,1,2,7,6,5,4,9,10,11,12,13,8,3],
      [0,1,2,3,4,9,8,13,12,7,6,11,10,5],
      [0,1,2,3,4,5,6,11,10,9,8,13,12,7],
      [0,1,2,3,4,5,6,7,8,13,12,11,10,9],
      [0,1,2,3,4,5,6,7,12,13,8,9,10,11],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13],
      [2,3,4,9,8,13,12,7,6,11,10,5,0,1],
      [2,1,0,5,4,9,10,11,6,7,12,13,8,3],
      [2,3,4,9,10,11,12,13,8,7,6,1,0,5],
      [2,1,0,5,6,11,10,9,4,3,8,13,12,7],
      [2,1,0,5,4,3,8,13,12,7,6,11,10,9],
      [2,1,0,5,6,7,12,13,8,3,4,9,10,11],
      [2,1,0,5,4,3,8,9,10,11,6,7,12,13],
      [4,3,2,7,6,11,12,13,8,9,10,5,0,1],
      [4,5,0,1,6,11,10,9,8,13,12,7,2,3],
      [4,3,2,7,12,13,8,9,10,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,9,8,13,12,7],
      [4,3,2,1,0,5,6,7,8,13,12,11,10,9],
      [4,3,2,1,0,5,6,7,12,13,8,9,10,11],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,13],
      [6,7,2,3,4,9,8,13,12,11,10,5,0,1],
      [6,1,0,5,4,9,10,11,12,13,8,7,2,3],
      [6,7,8,13,12,11,10,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,10,11,12,13,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,13,12,11,10,9],
      [6,1,0,5,4,3,2,7,12,13,8,9,10,11],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,13],
      [8,13,12,7,2,3,4,9,10,11,6,5,0,1],
      [8,13,12,7,2,1,0,5,6,11,10,9,4,3],
      [8,13,12,7,2,3,4,9,10,11,6,1,0,5],
      [8,13,12,11,6,1,0,5,10,9,4,3,2,7],
      [8,13,12,7,2,3,4,5,0,1,6,11,10,9],
      [8,13,12,7,2,3,4,9,10,5,0,1,6,11],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,13],
      [10,9,4,3,2,7,8,13,12,11,6,5,0,1],
      [10,5,0,1,2,7,6,11,12,13,8,9,4,3],
      [10,9,4,3,2,7,8,13,12,11,6,1,0,5],
      [10,5,0,1,2,3,4,9,8,13,12,11,6,7],
      [10,5,0,1,2,7,6,11,12,13,8,3,4,9],
      [10,5,0,1,2,3,4,9,8,13,12,7,6,11],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,13],
      [12,13,8,3,2,7,6,11,10,9,4,5,0,1],
      [12,13,8,7,2,1,0,5,6,11,10,9,4,3],
      [12,13,8,3,4,9,10,11,6,7,2,1,0,5],
      [12,13,8,3,2,1,0,5,4,9,10,11,6,7],
      [12,13,8,3,4,5,0,1,2,7,6,11,10,9],
      [12,13,8,3,2,7,6,1,0,5,4,9,10,11],
      [12,7,2,1,0,5,6,11,10,9,4,3,8,13]] (by decide +kernel)
  · exact valid (n := 8) [
      [0,5,4,3,2,7,8,9,10,15,14,13,12,11,6,1],
      [0,1,2,7,6,5,4,9,14,15,10,11,12,13,8,3],
      [0,1,2,3,4,9,8,7,6,11,12,13,14,15,10,5],
      [0,1,2,3,4,5,6,11,10,15,14,9,8,13,12,7],
      [0,1,2,3,4,5,6,7,8,13,12,11,10,15,14,9],
      [0,1,2,3,4,5,6,7,8,9,10,15,14,13,12,11],
      [0,1,2,3,4,5,6,7,8,9,14,15,10,11,12,13],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
      [2,3,4,9,8,7,6,11,12,13,14,15,10,5,0,1],
      [2,1,0,5,4,9,10,15,14,13,12,11,6,7,8,3],
      [2,3,4,9,8,7,12,13,14,15,10,11,6,1,0,5],
      [2,1,0,5,4,3,8,9,10,15,14,13,12,11,6,7],
      [2,1,0,5,4,3,8,7,6,11,12,13,14,15,10,9],
      [2,1,0,5,4,3,8,9,10,15,14,13,12,7,6,11],
      [2,1,0,5,4,3,8,9,14,15,10,11,6,7,12,13],
      [2,1,0,5,4,3,8,7,6,11,12,13,14,9,10,15],
      [4,3,2,7,6,11,12,13,8,9,14,15,10,5,0,1],
      [4,5,0,1,2,7,6,11,12,13,14,15,10,9,8,3],
      [4,3,2,7,8,9,10,15,14,13,12,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,15,14,9,8,13,12,7],
      [4,3,2,1,0,5,6,7,8,13,12,11,10,15,14,9],
      [4,3,2,1,0,5,6,7,8,9,10,15,14,13,12,11],
      [4,3,2,1,0,5,6,7,8,9,14,15,10,11,12,13],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,13,14,15],
      [6,7,2,3,8,13,12,11,10,15,14,9,4,5,0,1],
      [6,1,0,5,4,9,8,13,14,15,10,11,12,7,2,3],
      [6,7,8,13,12,11,10,15,14,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,14,15,10,11,12,13,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,13,12,11,10,15,14,9],
      [6,1,0,5,4,3,2,7,8,9,10,15,14,13,12,11],
      [6,1,0,5,4,3,2,7,8,9,14,15,10,11,12,13],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,13,14,15],
      [8,3,2,7,6,11,12,13,14,15,10,9,4,5,0,1],
      [8,7,2,1,0,5,6,11,12,13,14,15,10,9,4,3],
      [8,3,4,9,10,15,14,13,12,11,6,7,2,1,0,5],
      [8,3,2,1,0,5,4,9,10,15,14,13,12,11,6,7],
      [8,3,2,7,12,13,14,15,10,11,6,1,0,5,4,9],
      [8,3,2,1,0,5,4,9,10,15,14,13,12,7,6,11],
      [8,3,2,1,0,5,4,9,14,15,10,11,6,7,12,13],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,13,14,15],
      [10,15,14,9,4,3,2,7,8,13,12,11,6,5,0,1],
      [10,15,14,9,4,5,0,1,2,7,6,11,12,13,8,3],
      [10,15,14,9,4,3,2,7,8,13,12,11,6,1,0,5],
      [10,15,14,9,4,3,2,1,0,5,6,11,12,13,8,7],
      [10,15,14,13,8,3,2,7,12,11,6,1,0,5,4,9],
      [10,15,14,9,4,3,2,1,0,5,6,7,8,13,12,11],
      [10,15,14,9,4,3,2,1,0,5,6,11,12,7,8,13],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,13,14,15],
      [12,7,2,3,4,9,8,13,14,15,10,11,6,5,0,1],
      [12,7,2,1,0,5,6,11,10,15,14,13,8,9,4,3],
      [12,7,2,3,4,9,8,13,14,15,10,11,6,1,0,5],
      [12,11,6,1,0,5,4,9,10,15,14,13,8,3,2,7],
      [12,7,2,1,0,5,6,11,10,15,14,13,8,3,4,9],
      [12,7,2,3,4,9,8,13,14,15,10,5,0,1,6,11],
      [12,7,2,1,0,5,6,11,10,15,14,9,4,3,8,13],
      [12,7,2,1,0,5,6,11,10,9,4,3,8,13,14,15],
      [14,15,10,9,4,3,2,7,8,13,12,11,6,5,0,1],
      [14,15,10,5,0,1,2,7,6,11,12,13,8,9,4,3],
      [14,15,10,9,4,3,2,7,8,13,12,11,6,1,0,5],
      [14,15,10,5,0,1,2,3,4,9,8,13,12,11,6,7],
      [14,15,10,5,0,1,2,7,6,11,12,13,8,3,4,9],
      [14,15,10,5,0,1,2,3,4,9,8,13,12,7,6,11],
      [14,15,10,5,0,1,2,3,4,9,8,7,6,11,12,13],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,11,10,15]] (by decide +kernel)
  · exact valid (n := 9) [
      [0,5,4,3,2,7,8,9,10,15,14,13,12,17,16,11,6,1],
      [0,1,2,7,6,5,4,9,10,11,12,17,16,15,14,13,8,3],
      [0,1,2,3,4,9,8,7,6,11,16,17,12,13,14,15,10,5],
      [0,1,2,3,4,5,6,11,10,9,8,13,14,15,16,17,12,7],
      [0,1,2,3,4,5,6,7,8,13,12,17,16,11,10,15,14,9],
      [0,1,2,3,4,5,6,7,8,9,10,15,14,13,12,17,16,11],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,17,16,15,14,13],
      [0,1,2,3,4,5,6,7,8,9,10,11,16,17,12,13,14,15],
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
      [2,3,4,9,8,7,6,11,16,17,12,13,14,15,10,5,0,1],
      [2,1,0,5,4,9,10,11,6,7,12,17,16,15,14,13,8,3],
      [2,3,4,9,8,13,14,15,10,11,16,17,12,7,6,1,0,5],
      [2,1,0,5,4,3,8,9,10,15,14,13,12,17,16,11,6,7],
      [2,1,0,5,4,3,8,7,6,11,10,15,16,17,12,13,14,9],
      [2,1,0,5,4,3,8,13,14,9,10,15,16,17,12,7,6,11],
      [2,1,0,5,4,3,8,7,6,11,10,9,14,15,16,17,12,13],
      [2,1,0,5,4,3,8,7,6,11,10,9,14,13,12,17,16,15],
      [2,1,0,5,4,3,8,7,6,11,12,13,14,9,10,15,16,17],
      [4,3,2,7,6,11,12,17,16,15,14,13,8,9,10,5,0,1],
      [4,5,0,1,2,7,6,11,10,9,14,15,16,17,12,13,8,3],
      [4,3,2,7,8,9,10,15,14,13,12,17,16,11,6,1,0,5],
      [4,3,2,1,0,5,6,11,10,9,8,13,14,15,16,17,12,7],
      [4,3,2,1,0,5,6,7,8,13,12,17,16,11,10,15,14,9],
      [4,3,2,1,0,5,6,7,8,9,10,15,14,13,12,17,16,11],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,17,16,15,14,13],
      [4,3,2,1,0,5,6,7,8,9,10,11,16,17,12,13,14,15],
      [4,3,2,1,0,5,6,7,8,9,10,11,12,13,14,15,16,17],
      [6,7,2,3,4,9,8,13,14,15,16,17,12,11,10,5,0,1],
      [6,1,0,5,4,9,8,13,14,15,10,11,16,17,12,7,2,3],
      [6,7,8,13,12,17,16,11,10,15,14,9,4,3,2,1,0,5],
      [6,1,0,5,4,9,10,11,12,17,16,15,14,13,8,3,2,7],
      [6,1,0,5,4,3,2,7,8,13,12,17,16,11,10,15,14,9],
      [6,1,0,5,4,3,2,7,8,9,10,15,14,13,12,17,16,11],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,17,16,15,14,13],
      [6,1,0,5,4,3,2,7,8,9,10,11,16,17,12,13,14,15],
      [6,1,0,5,4,3,2,7,8,9,10,11,12,13,14,15,16,17],
      [8,3,2,7,6,11,10,15,16,17,12,13,14,9,4,5,0,1],
      [8,7,2,1,0,5,6,11,10,15,16,17,12,13,14,9,4,3],
      [8,3,4,9,10,15,14,13,12,17,16,11,6,7,2,1,0,5],
      [8,3,2,1,0,5,4,9,10,15,14,13,12,17,16,11,6,7],
      [8,3,4,5,0,1,2,7,6,11,10,15,16,17,12,13,14,9],
      [8,3,2,7,6,1,0,5,4,9,10,15,14,13,12,17,16,11],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,17,16,15,14,13],
      [8,3,2,7,6,1,0,5,4,9,10,11,16,17,12,13,14,15],
      [8,3,2,1,0,5,4,9,10,11,6,7,12,13,14,15,16,17],
      [10,9,4,3,2,7,8,13,14,15,16,17,12,11,6,5,0,1],
      [10,5,0,1,2,7,6,11,12,17,16,15,14,13,8,9,4,3],
      [10,9,4,3,2,7,8,13,14,15,16,17,12,11,6,1,0,5],
      [10,5,0,1,2,3,4,9,8,13,14,15,16,17,12,11,6,7],
      [10,5,0,1,2,7,6,11,12,17,16,15,14,13,8,3,4,9],
      [10,5,0,1,2,3,4,9,8,13,14,15,16,17,12,7,6,11],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,17,16,15,14,13],
      [10,5,0,1,2,3,4,9,8,7,6,11,16,17,12,13,14,15],
      [10,5,0,1,2,3,4,9,8,7,6,11,12,13,14,15,16,17],
      [12,17,16,11,6,7,2,3,4,9,8,13,14,15,10,5,0,1],
      [12,17,16,11,6,1,0,5,4,9,10,15,14,13,8,7,2,3],
      [12,17,16,11,6,7,8,13,14,15,10,9,4,3,2,1,0,5],
      [12,17,16,11,6,1,0,5,4,9,10,15,14,13,8,3,2,7],
      [12,17,16,11,6,1,0,5,4,3,2,7,8,13,14,15,10,9],
      [12,17,16,15,10,5,0,1,2,3,4,9,14,13,8,7,6,11],
      [12,17,16,11,6,1,0,5,4,3,2,7,8,9,10,15,14,13],
      [12,17,16,11,6,1,0,5,4,3,2,7,8,13,14,9,10,15],
      [12,7,2,1,0,5,6,11,10,9,4,3,8,13,14,15,16,17],
      [14,9,4,3,2,7,8,13,12,17,16,15,10,11,6,5,0,1],
      [14,9,4,5,0,1,2,7,6,11,10,15,16,17,12,13,8,3],
      [14,9,4,3,2,7,8,13,12,17,16,15,10,11,6,1,0,5],
      [14,9,4,3,2,1,0,5,6,11,10,15,16,17,12,13,8,7],
      [14,13,8,3,2,7,12,17,16,15,10,11,6,1,0,5,4,9],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,17,16,15,10,11],
      [14,9,4,3,2,1,0,5,6,11,10,15,16,17,12,7,8,13],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,17,16,11,10,15],
      [14,9,4,3,2,1,0,5,6,7,8,13,12,11,10,15,16,17],
      [16,17,12,7,2,3,4,9,8,13,14,15,10,11,6,5,0,1],
      [16,17,12,7,2,1,0,5,6,11,10,15,14,13,8,9,4,3],
      [16,17,12,7,2,3,4,9,8,13,14,15,10,11,6,1,0,5],
      [16,17,12,11,6,1,0,5,4,9,10,15,14,13,8,3,2,7],
      [16,17,12,7,2,1,0,5,6,11,10,15,14,13,8,3,4,9],
      [16,17,12,7,2,3,4,9,8,13,14,15,10,5,0,1,6,11],
      [16,17,12,7,2,1,0,5,6,11,10,15,14,9,4,3,8,13],
      [16,17,12,7,2,1,0,5,6,11,10,9,4,3,8,13,14,15],
      [16,11,6,1,0,5,4,3,2,7,8,9,10,15,14,13,12,17]] (by decide +kernel)

end Skip

namespace Skip
open List

theorem shift {l : ℕ} (s : ℕ) (h : Full (range l)) : Full (range' s l) := by
  rw [range'_eq_map_range]
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  obtain ⟨p,hp,h₁,h₂,hc⟩ := h i hi j hj (by omega)
  refine ⟨_,hp.map (fun x => s+x),by simp [h₁], by simp [h₂], ?_⟩
  apply (isChain_map _).mpr
  exact hc.imp fun x y hxy => by unfold Link at hxy ⊢; omega

theorem three (i a b : ℕ) : ∃ z, i ≤ z ∧ z ≤ i+2 ∧ z ≠ a ∧ z ≠ b := by
  by_cases q : i ≠ a ∧ i ≠ b
  · exact ⟨i, by omega⟩
  by_cases z : i+1 ≠ a ∧ i+1 ≠ b
  · exact ⟨i+1, by omega⟩
  exact ⟨i+2, by omega⟩

/-- Insert an entire interval, breaking a path at an internal vertex z.
Both neighbors of z cannot be the same exceptional vertex. -/
theorem tuck {s t : List ℕ} {a b z : ℕ}
    (hs : Span s a b) (hn : s.Nodup) (ht : Full t)
    (hz : z ∈ s) (hza : z ≠ a) (hzb : z ≠ b)
    (uz : ∃ u ∈ t, Link z u)
    (hport : ∀ x ∈ s, ∀ y ∈ s, Link z x → Link z y → x ≠ y →
      (∃ u ∈ t, Link x u) ∨ (∃ u ∈ t, Link y u)) :
    Span (s ++ t) a b := by
  obtain ⟨p,hp,h₁,h₂,hc⟩ := hs
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp (hp.mem_iff.mpr hz)
  have nl : l ≠ [] := by rintro rfl; simp [hza] at h₁
  have nr : r ≠ [] := by rintro rfl; simp [hzb] at h₂
  obtain ⟨x,hx⟩ : ∃ x, l.getLast? = some x := by
    cases e : l.getLast? with
    | none => exact (nl (getLast?_eq_none_iff.mp e)).elim
    | some x => exact ⟨x,rfl⟩
  obtain ⟨l,rfl⟩ := getLast?_eq_some_iff.mp hx
  obtain ⟨y,r,rfl⟩ := exists_cons_of_ne_nil nr
  simp only [append_assoc, singleton_append] at hp h₁ h₂ hc
  have hxy := (isChain_append.mp hc).2.1
  obtain ⟨hxz,hr⟩ := isChain_cons_cons.mp hxy
  have hzy := (isChain_cons_cons.mp hr).1
  have hd := hp.nodup_iff.mpr hn
  have hne : x ≠ y := by
    intro eq; subst y
    exact (nodup_cons.mp (nodup_append.mp hd).2.1).1 (by simp)
  obtain ⟨u,hu,hzu⟩ := uz
  have hzx := color hxz
  have hzy' := color hzy
  have hz' := color hzu
  rcases hport x (hp.mem_iff.mp (by simp)) y (hp.mem_iff.mp (by simp))
    (flip hxz) hzy hne with ⟨v,hv,hxv⟩ | ⟨v,hv,hyv⟩
  · have := color hxv
    exact carry (splice h₁ h₂ hc (ht v hv u hu (by omega)) hxv hzu) (hp.append_right _)
  · have := color hyv
    have he : l ++ x :: z :: y :: r = (l ++ [x]) ++ z :: y :: r := by simp
    rw [he] at hp h₁ h₂ hc
    exact carry (splice h₁ h₂ hc (ht u hu v hv (by omega)) hzu hyv) (hp.append_right _)

set_option maxHeartbeats 2200000 in
theorem glue (s k m : ℕ) (hk : 10 ≤ k) (hm : 10 ≤ m)
    (hl : Full (range' s k)) (hr : Full (range' (s+k) m)) :
    Full (range' s (k+m)) := by
  rw [← range'_append_1]
  have lr (x : ℕ) (h : s+k ≤ x+5) (h' : x < s+k) :
      ∃ v ∈ range' (s+k) m, Link x v :=
    ⟨x+5,mem_range'_1.mpr (by omega),by unfold Link; omega⟩
  have rl (x : ℕ) (h : s+k ≤ x) (h' : x < s+k+5) :
      ∃ v ∈ range' s k, Link x v :=
    ⟨x-5,mem_range'_1.mpr (by omega),by unfold Link; omega⟩
  have across {a b : ℕ} (ha : a ∈ range' s k) (hb : b ∈ range' (s+k) m)
      (hab : a%2 ≠ b%2) : Span (range' s k ++ range' (s+k) m) a b := by
    let x := if a%2 = (s+k-1)%2 then s+k-2 else s+k-1
    have hx : x%2 ≠ a%2 ∧ s ≤ x ∧ x < s+k ∧ s+k ≤ x+5 := by
      unfold x; split <;> omega
    obtain ⟨y,hy,hxy⟩ := lr x hx.2.2.2 hx.2.2.1
    have := color hxy
    exact bridge (hl _ ha x (mem_range'_1.mpr (by omega)) (by omega))
      (hr _ hy _ hb (by omega)) hxy
  intro a ha b hb hab
  rcases mem_append.mp ha with ha|ha <;> rcases mem_append.mp hb with hb|hb
  · obtain ⟨z,hz,hz',hza,hzb⟩ := three (s+k-3) a b
    refine tuck (hl _ ha _ hb hab) (nodup_range' 1) hr (mem_range'_1.mpr (by omega))
      hza hzb (lr z (by omega) (by omega)) ?_
    intro x hx y hy hzx hzy hne
    rw [mem_range'_1] at hx hy
    unfold Link at hzx hzy
    by_cases q : s+k ≤ x+5
    · exact .inl (lr x q hx.2)
    · exact .inr (lr y (by omega) hy.2)
  · exact across ha hb hab
  · exact turn (across hb ha hab.symm)
  · obtain ⟨z,hz,hz',hza,hzb⟩ := three (s+k) a b
    refine carry (tuck (hr _ ha _ hb hab) (nodup_range' 1) hl (mem_range'_1.mpr (by omega))
      hza hzb (rl z (by omega) (by omega)) ?_) perm_append_comm
    intro x hx y hy hzx hzy hne
    rw [mem_range'_1] at hx hy
    unfold Link at hzx hzy
    by_cases q : x < s+k+5
    · exact .inl (rl x hx.1 q)
    · exact .inr (rl y hy.1 (by omega))

theorem all (n : ℕ) (hn : 10 ≤ n) (he : n%2 = 0) : Full (range n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n < 20
    · exact small _ hn low he
    have a := ih (n-10) (by omega) (by omega) (by omega)
    have b := shift (n-10) (small 10 (by decide) (by decide) (by decide))
    rw [range_eq_range'] at a ⊢
    have h := glue 0 (n-10) 10 (by omega) (by decide) a (by simpa using b)
    rwa [Nat.sub_add_cancel hn] at h

end Skip

namespace Ladder
open List

/-- Only the forward implication of this primality test is used. -/
def solid (p : ℕ) : Bool :=
  1 < p && p < 400000000 &&
    Nat.gcd p ((min (if p ≤ 20000 then 144 else 20000) (p-1)).factorial) == 1

theorem isprime {p : ℕ} (h : solid p = true) : Nat.Prime p := by
  simp only [solid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, hu⟩, hg⟩ := h
  by_contra hn
  have hm := Nat.minFac_prime (n := p) (by omega)
  have h₂ := hm.two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ min (if p ≤ 20000 then 144 else 20000) (p-1) := by
    apply le_min
    · split <;> by_contra! ha <;> nlinarith
    · nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  exact hm.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hm.pos hl))

def net (p g : ℕ) (x : ℕ) : List ℕ → Bool
  | [] => decide (p ≤ x)
  | y :: t => decide (y ≤ x+g) && solid y && net p g y t

theorem net_ok (p g x : ℕ) (l : List ℕ) (_hg : 0 < g)
    (hv : net p g x l = true) (k : ℕ) (hlo : x < k) (hhi : k ≤ p) :
    ∃ q : ℕ, k ≤ q ∧ q < k+g ∧ q.Prime := by
  induction l generalizing x with
  | nil => simp [net] at hv; omega
  | cons y t ih =>
    simp only [net, Bool.and_eq_true, decide_eq_true_eq] at hv
    by_cases h : k ≤ y
    · exact ⟨y,h,by omega,isprime hv.1.2⟩
    · exact ih y hv.2 (by omega)

def Pattern (p : ℕ) := (p-4).Prime ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime

/-- The sum between endpoints of the upper interval is p.
There is an odd prime in each relevant length-g window. -/
def Covered (n : ℕ) : Prop :=
  ∃ p g r : ℕ, 13 ≤ g ∧ n + g < p ∧ p + g ≤ 2*n+1 ∧
    Pattern p ∧ r.Prime ∧ p ≤ r+g ∧ r < p-4 ∧
    ∀ k : ℕ, 3 ≤ k → k ≤ p → ∃ q : ℕ, k ≤ q ∧ q < k+g ∧ q.Prime

abbrev Row := ℕ × ℕ × ℕ × List ℕ

def audit : ℕ → List Row → Bool
  | a, [] => decide (301705526 ≤ a)
  | a, (p,g,r,l) :: rs =>
    decide (13 ≤ g ∧ p + g ≤ 2*a+1 ∧ p ≤ r+g ∧ r < p-4) &&
      (solid (p-4) && solid p && solid (p+2) && solid (p+6) && solid r) &&
      net p g 2 l && audit (p-g) rs

theorem result (a : ℕ) (rs : List Row) (h : audit a rs = true)
    {n : ℕ} (lo : a ≤ n) (hi : n < 301705526) : Covered n := by
  induction rs generalizing a with
  | nil => simp [audit] at h; omega
  | cons y rs ih =>
    obtain ⟨p,g,r,l⟩ := y
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hg,ha,hr,hr'⟩,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩⟩,hn⟩,hv⟩ := h
    by_cases ht : n+g < p
    · exact ⟨p,g,r,hg,ht,by omega,⟨isprime h₁,isprime h₂,isprime h₃,isprime h₄⟩,
        isprime h₅,hr,hr',fun k hk hu => net_ok p g 2 l (by omega) hn k (by omega) hu⟩
    · exact ih (p-g) hv (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 98000000 in
theorem main {n : ℕ} (lo : 121 ≤ n) (hi : n < 301705526) : Covered n := by
  exact result 121 [
    (227,16,211,[3,7,23,37,53,67,83,97,113,127,137,151,167,181,197,211,223,227]),
    (311,46,293,[3,37,83,127,167,211,251,293,307,311]),
    (461,17,449,[3,7,23,37,53,67,83,97,113,127,137,151,167,181,197,211,223,239,251,263,277,293,307,317,331,337,353,367,383,397,409,419,433,449,457,461]),
    (857,26,839,[3,29,53,79,101,127,149,167,191,211,227,251,269,293,311,337,359,383,409,431,457,479,499,521,541,563,587,607,631,653,677,701,727,751,773,797,821,839,853,857]),
    (1301,260,1291,[3,263,521,773,1031,1291,1297,1301]),
    (1487,297,1481,[3,23,317,613,907,1187,1481,1483,1487]),
    (1997,384,1987,[3,73,457,839,1223,1607,1987,1993,1997]),
    (2687,537,2677,[3,23,557,1087,1607,2141,2677,2683,2687]),
    (3461,692,3449,[3,17,709,1399,2081,2767,3449,3457,3461]),
    (4517,903,4507,[3,11,911,1811,2707,3607,4507,4513,4517]),
    (5651,1130,5641,[3,23,1151,2267,3389,4513,5641,5647,5651]),
    (6827,1365,6803,[3,1361,2719,4079,5441,6803,6823,6827]),
    (8291,1658,8273,[3,1657,3313,4967,6619,8273,8287,8291]),
    (10457,2091,10433,[3,2087,4177,6263,8353,10433,10453,10457]),
    (13877,2775,13859,[3,17,2789,5557,8317,11087,13859,13873,13877]),
    (17387,3477,17377,[3,17,3491,6959,10427,13901,17377,17383,17387]),
    (23627,4194,23609,[3,2663,6857,11047,15227,19417,23609,23623,23627]),
    (31391,6278,31379,[3,23,6299,12569,18839,25111,31379,31387,31391]),
    (42461,7766,42451,[3,3631,11393,19157,26921,34687,42451,42457,42461]),
    (55817,11163,55807,[3,37,11197,22343,33487,44647,55807,55813,55817]),
    (60917,12183,60901,[3,17,12197,24371,36551,48731,60901,60913,60917]),
    (82007,15462,81973,[3,4691,20143,35603,51061,66523,81973,82003,82007]),
    (113021,20070,113011,[3,12689,32749,52807,72871,92941,113011,113017,113021]),
    (155381,30522,155371,[3,2767,33287,63809,94331,124853,155371,155377,155381]),
    (205421,41084,205399,[3,41081,82163,123239,164321,205399,205417,205421]),
    (276821,51854,276781,[3,17539,69379,121229,173081,224929,276781,276817,276821]),
    (381527,68408,381509,[3,39499,107897,176299,244703,313109,381509,381523,381527]),
    (526067,100172,526051,[3,25229,125399,225569,325709,425879,526051,526063,526067]),
    (713351,138440,713329,[3,21179,159617,298043,436477,574907,713329,713347,713351]),
    (961067,188756,961033,[3,17291,206033,394787,583523,772279,961033,961063,961067]),
    (1307081,237542,1307069,[3,119389,356927,594467,832003,1069543,1307069,1307077,1307081]),
    (1815347,323732,1815337,[3,196727,520451,844183,1167899,1491629,1815337,1815343,1815347]),
    (2535101,448130,2535089,[3,294499,742619,1190743,1638869,2086969,2535089,2535097,2535101]),
    (3535241,638702,3535193,[3,341729,980417,1619113,2257799,2896501,3535193,3535237,3535241]),
    (4922627,870452,4922581,[3,570403,1440847,2311289,3181727,4052173,4922581,4922623,4922627]),
    (6886967,1217384,6886937,[3,800053,2017427,3234809,4452187,5669561,6886937,6886963,6886967]),
    (9627467,1711700,9627461,[3,1069031,2780719,4492399,6204097,7915777,9627461,9627463,9627467]),
    (13455731,2375804,13455719,[3,1576717,3952519,6328319,8704117,11079917,13455719,13455727,13455731]),
    (18820661,3339194,18820651,[3,2124769,5463961,8803097,12142283,15481463,18820651,18820657,18820661]),
    (26313191,4649744,26313167,[3,3064531,7714249,12363991,17013727,21663427,26313167,26313187,26313191]),
    (36825707,6501188,36825647,[3,4319729,10820917,17322101,23823287,30324467,36825647,36825703,36825707]),
    (51549857,9099182,51549787,[3,6053933,15153107,24252287,33351457,42450607,51549787,51549853,51549857]),
    (72163541,12737810,72163529,[3,8474621,21212423,33950227,46688003,59425753,72163529,72163537,72163541]),
    (101015357,17836106,101015351,[3,11834881,29670983,47507063,65343169,83179259,101015351,101015353,101015357]),
    (141390941,24967562,141390929,[3,16553197,41520751,66488299,91455853,116423387,141390929,141390937,141390941]),
    (197917457,34929302,197917439,[3,23271007,58200251,93129539,128058839,162988141,197917439,197917453,197917457]),
    (277077191,48899120,277077181,[3,32581699,81480793,130379867,179278987,228178099,277077181,277077187,277077191]),
    (387897611,68458532,387897589,[3,45604987,114063503,182522033,250980547,319439059,387897589,387897607,387897611])] (by decide +kernel) lo hi

end Ladder

namespace Strips
open List OddPrimePaths

/-- The even positions climb from m+1, the odd positions descend from n. -/
def label (m n i : ℕ) : ℕ := if i%2 = 0 then m+1+i else n+1-i

theorem mapped {m n : ℕ} (hm : m ≤ n) (even : m%2 = n%2) :
    ((range (n-m)).map (label m n)).Perm (range' (m+1) (n-m)) := by
  have hs : range' (m+1) (n-m) ⊆ (range (n-m)).map (label m n) := by
    intro x hx
    rw [mem_range'_1] at hx
    by_cases h : (x-(m+1))%2 = 0
    · exact mem_map.mpr ⟨x-(m+1), mem_range.mpr (by omega), by unfold label; split <;> omega⟩
    · exact mem_map.mpr ⟨n+1-x, mem_range.mpr (by omega), by unfold label; split <;> omega⟩
  exact (((nodup_range' 1).subperm hs).perm_of_length_le (by simp)).symm

theorem link_of_sum {x y : ℕ} (hxy : 2 < x+y) (hp : (x+y).Prime) : Link x y := by
  have := hp.eq_two_or_odd
  exact ⟨by omega,hp⟩

set_option maxHeartbeats 1500000 in
theorem hit {m n p : ℕ} (hm : 10 ≤ m) (he : m%2 = n%2) (hp : p = m+n+1)
    (P : Ladder.Pattern p) {x y : ℕ} (hx : x < n-m) (hy : y < n-m)
    (hl : Skip.Link x y) : Link (label m n x) (label m n y) := by
  obtain ⟨a,b,c,d⟩ := P
  have hs : label m n x + label m n y = p-4 ∨ label m n x + label m n y = p ∨
      label m n x + label m n y = p+2 ∨ label m n x + label m n y = p+6 := by
    unfold Skip.Link at hl
    unfold label
    split_ifs <;> omega
  apply link_of_sum (by omega)
  rcases hs with e|e|e|e <;> rw [e] <;> assumption

theorem strip {m n p : ℕ} (hm : 10 ≤ m) (hn : m+10 ≤ n) (he : m%2 = n%2)
    (hp : p = m+n+1) (P : Ladder.Pattern p) : Full (range' (m+1) (n-m)) := by
  have hperm := mapped (m := m) (n := n) (by omega) he
  have hc (i : ℕ) (h : i ∈ range (n-m)) : (label m n i)%2 = (m+1+i)%2 := by
    rw [mem_range] at h
    unfold label
    split <;> omega
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro a
    by_cases h : a%2 = (m+1)%2
    · exact ⟨m+2,mem_range'_1.mpr (by omega), by omega⟩
    · exact ⟨m+1,mem_range'_1.mpr (by omega), h⟩
  · intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (hperm.mem_iff.mpr ha)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (hperm.mem_iff.mpr hb)
    rw [hc i hi,hc j hj] at hab
    obtain ⟨l,hl,h₁,h₂,hpath⟩ := Skip.all _ (by omega) (by omega) i hi j hj (by omega)
    refine ⟨_,(hl.map (label m n)).trans hperm,by simp [h₁],by simp [h₂],?_⟩
    rw [isChain_map, isChain_iff_getElem]
    intro a h
    exact hit hm he hp P (mem_range.mp (hl.subset (getElem_mem ..)))
      (mem_range.mp (hl.subset (getElem_mem ..))) (isChain_iff_getElem.mp hpath a h)

end Strips

namespace Strips
open List OddPrimePaths

theorem touches {s t : List ℕ} (hs : 2 ≤ s.length)
    (h : ∀ x ∈ s, ∃ y ∈ t, Link x y) : Touches s t := by
  refine ⟨fun x => decide (x ∈ s), ?_, fun x hx => h x (of_decide_eq_true hx)⟩
  rw [countP_eq_length.mpr (fun a ha => decide_eq_true ha)]
  omega

/-- Odd order with both endpoints in the strip. Run a path from a to c.
Break immediately before b, go through the odd core, then traverse the
remaining tail backwards. Only c needs two available neighbors. -/
theorem inside {s t : List ℕ} {c : ℕ} (hs : Rich s) (ht : Full t)
    (hc : c ∈ t) (hce : c%2 = 0)
    (choose : ∀ d : ℕ, ∃ z ∈ s, z ≠ d ∧ Link c z)
    (back : ∀ x ∈ t, ∃ y ∈ s, Link x y)
    (a : ℕ) (ha : a ∈ t) (b : ℕ) (hb : b ∈ t)
    (oa : a%2 = 1) (ob : b%2 = 1) (hne : a ≠ b) : Span (s ++ t) a b := by
  obtain ⟨p,hp,h₁,h₂,hpath⟩ := ht.2.2 _ ha _ hc (by omega)
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp (hp.mem_iff.mpr hb)
  obtain ⟨x,hx⟩ : ∃ x, l.getLast? = some x := by
    cases e : l.getLast? with
    | none =>
      have := getLast?_eq_none_iff.mp e
      simp [this, hne.symm] at h₁
    | some x => exact ⟨x,rfl⟩
  obtain ⟨l,rfl⟩ := getLast?_eq_some_iff.mp hx
  have hx' : x ∈ t := hp.mem_iff.mp (by simp)
  obtain ⟨y,hy,e⟩ := back x hx'
  obtain ⟨z,hz,hzy,e'⟩ := choose y
  obtain ⟨hl,hr,edge⟩ := isChain_append.mp hpath
  have hxb : Link x b := edge _ (by simp) _ (by simp)
  have oxy := e.1
  have ocz := e'.1
  have oxb := hxb.1
  have old := hs _ hy _ hz (by omega) (by omega) hzy.symm
  have left : Span (l ++ [x]) a x := by
    rw [head?_append_of_ne_nil _ (by simp)] at h₁
    exact ⟨_,Perm.refl _,h₁,by simp,hl⟩
  have right : Span (b :: r) b c := by
    rw [getLast?_append_of_ne_nil _ (by simp)] at h₂
    exact ⟨_,Perm.refl _,rfl,h₂,hr⟩
  apply carry (bridge (bridge left old e) (turn right) (flip e'))
  apply Perm.trans (perm_append_comm.append_right (b::r))
  rw [append_assoc]
  exact hp.append_left _

def Ready (n : ℕ) := (Even n → Full (range' 1 n)) ∧ (Odd n → Rich (range' 1 n))

set_option maxHeartbeats 1600000 in
theorem step {n : ℕ} (h : Ladder.Covered n) (ih : ∀ m < n, 13 ≤ m → Ready m) :
    Ready n := by
  obtain ⟨p,g,r,hg,hlo,hhi,P,hr,hr',hlt,window⟩ := h
  let m := p-1-n
  have hp : p = m+n+1 := by unfold m; omega
  have hm : g ≤ m := by omega
  have hn : m+g ≤ n := by omega
  have ho := P.2.1.eq_two_or_odd
  have he : m%2 = n%2 := by omega
  have core := ih m (by omega) (by omega)
  let s := range' 1 m
  let t := range' (m+1) (n-m)
  have stripFull : Full t := strip (by omega) (by omega) he hp P
  have cover : s ++ t = range' 1 n := by
    unfold s t
    rw [add_comm m 1, range'_append_1, Nat.add_sub_of_le (by omega : m ≤ n)]
  have outward (x : ℕ) (hx : x ∈ s) : ∃ y ∈ t, Link x y := by
    rw [mem_range'_1] at hx
    obtain ⟨q,hq,hq',prime⟩ := window (x+m+1) (by omega) (by omega)
    exact ⟨q-x,mem_range'_1.mpr (by omega),link_of_sum (by omega)
      (by rwa [Nat.add_sub_of_le (by omega : x ≤ q)])⟩
  have inward (x : ℕ) (hx : x ∈ t) : ∃ y ∈ s, Link x y := by
    rw [mem_range'_1] at hx
    obtain ⟨q,hq,hq',prime⟩ := window (x+1) (by omega) (by omega)
    exact ⟨q-x,mem_range'_1.mpr (by omega),link_of_sum (by omega)
      (by rwa [Nat.add_sub_of_le (by omega : x ≤ q)])⟩
  have st : Touches s t := touches (by simp [s]; omega) outward
  have ts : Touches t s := touches (by simp [t]; omega) inward
  unfold Ready
  rw [← cover]
  constructor
  · intro ev
    have ev' := Nat.even_iff.mp ev
    exact join_blocks (core.1 (Nat.even_iff.mpr (by omega))) stripFull st ts
  · intro odd
    have odd' := Nat.odd_iff.mp odd
    have hs : Rich s := core.2 (Nat.odd_iff.mpr (by omega))
    have choose (d : ℕ) : ∃ z ∈ s, z ≠ d ∧ Link (n-1) z := by
      by_cases eq : d = m-2
      · refine ⟨r-(n-1),mem_range'_1.mpr (by omega),by omega,link_of_sum (by omega) ?_⟩
        rwa [Nat.add_sub_of_le (by omega : n-1 ≤ r)]
      · refine ⟨m-2,mem_range'_1.mpr (by omega),Ne.symm eq,link_of_sum (by omega) ?_⟩
        rw [show n-1+(m-2) = p-4 by omega]
        exact P.1
    have pt : Ports s t := by
      intro a
      obtain ⟨z,hz,hne,hz'⟩ := choose a
      have zpar := hz'.1
      exact ⟨z,hz,n-1,mem_range'_1.mpr (by omega),by omega,hne.symm,flip hz'⟩
    have both := inside hs stripFull (mem_range'_1.mpr (by omega) : n-1 ∈ t)
      (by omega) choose inward
    intro a ha b hb ea eb hne
    exact carry (join_odd hs stripFull st pt both a (perm_append_comm.mem_iff.mp ha)
      b (perm_append_comm.mem_iff.mp hb) ea eb hne) perm_append_comm

end Strips

namespace Strips
open List OddPrimePaths OMA.S_mo_450427

theorem interval {n : ℕ} (lo : 13 ≤ n) (hi : n < 301705526) : Ready n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 120
    · exact ⟨fun h => PrimePaths.all_orders hs (by omega) h,fun h => all_orders hs lo h⟩
    · exact step (Ladder.main (by omega) hi) (fun m hm h => ih m hm h (by omega))

theorem answer {n a b : ℕ} (h : Ready n)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n) (hab : a < b)
    (had : Admissible n a b) : HasPrimeSumPath n a b := by
  rcases had.1 with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩
  · exact use_rich (h.2 h₁) ha hb h₂ h₃ hab.ne
  · rw [Finset.mem_Icc] at ha hb
    simp only [Nat.odd_iff,Nat.even_iff] at h₂
    obtain ⟨p,hp,hf,hl,hc⟩ := (h.1 h₁).2.2 a (mem_range'_1.mpr (by omega))
      b (mem_range'_1.mpr (by omega)) (by omega)
    exact ⟨p,hp,hf,hl,hc.imp fun _ _ e => e.2⟩

end Strips

namespace BigRungs
open List


private def ladd (a m : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
    (fun _ f e => ((f (e / 16)) ^ 16 * a ^ (e % 16)) % m) k

private theorem ladd_spec (a m k e : ℕ) (he : e < 16^k) :
    ladd a m k e = a ^ e % m := by
  induction k generalizing e with
  | zero =>
    simp only [pow_zero] at he
    have : e = 0 := by omega
    rw [this, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ] at he
    have d : e / 16 < 16^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr he
    change (ladd a m k (e/16) ^ 16 * a ^ (e%16)) % m = _
    rw [ih _ d]
    have hm : a^(e/16)%m ≡ a^(e/16) [MOD m] := Nat.mod_mod _ _
    have ht := (hm.pow 16).mul_right (a^(e%16))
    unfold Nat.ModEq at ht
    rw [ht, ← pow_mul, ← pow_add, mul_comm (e/16), Nat.div_add_mod]

private def mpow (a m e : ℕ) : ℕ := ladd a m (e.log2 / 4 + 1) e
private theorem mpow_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    mpow a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  have he : e < 16^(e.log2 / 4 + 1) := by
    calc
      _ < 2^(e.log2+1) := Nat.lt_log2_self
      _ ≤ 2^(4*(e.log2 / 4+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; rfl
  rw [mpow, ladd_spec _ _ _ _ he, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private def luc (g : ℕ) (ps : List ℕ) : Bool :=
  let n := ps.prod
  0 < n && mpow g (n+1) n == 1 &&
    ps.all (fun p => mpow g (n+1) (n/p) != 1)

private def Good (ps : List ℕ) : Prop := ∀ p ∈ ps, Nat.Prime p

private theorem luc_ok (g : ℕ) (ps : List ℕ) (hp : Good ps) (h : luc g ps = true) :
    Nat.Prime (ps.prod+1) := by
  simp only [luc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hp0, h1⟩, h2⟩ := h
  have hp1 : 1 < ps.prod+1 := by omega
  apply lucas_primality (ps.prod+1) (g : ZMod (ps.prod+1)) ((mpow_eq_one_iff hp1).mp h1)
  intro q hq hd
  rw [Nat.add_sub_cancel] at hd ⊢
  have hqmem := mem_list_primes_of_dvd_prod hq.prime (fun r hr => (hp r hr).prime) hd
  exact fun heq => h2 q hqmem ((mpow_eq_one_iff hp1).mpr heq)

private def smallTest (p : ℕ) : Bool :=
  1 < p && p ≤ 65536 && Nat.gcd p (min 256 (p-1)).factorial == 1

private theorem small_ok {p : ℕ} (h : smallTest p = true) : p.Prime := by
  simp only [smallTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, hu⟩, hg⟩ := h
  by_contra hn
  have hm := Nat.minFac_prime (n := p) (by omega)
  have h2 := hm.two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ min 256 (p-1) := by
    apply le_min
    · by_contra! ha; nlinarith
    · nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  exact hm.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hm.pos hl))

private def push (b : ℕ) (ps : List ℕ) : List ℕ :=
  if b < 60000 then
    if smallTest b then b :: ps else []
  else
    let n := (b-60000) / 128
    let top := ps.take n
    if luc ((b-60000)%128) top then (top.prod+1) :: ps.drop n else []

private theorem good_push (b : ℕ) (ps : List ℕ) (hp : Good ps) : Good (push b ps) := by
  have h0 : Good [] := by simp [Good]
  unfold push
  split
  · split
    · exact List.forall_mem_cons.mpr ⟨small_ok (by assumption), hp⟩
    · exact h0
  · dsimp only
    split
    · exact List.forall_mem_cons.mpr ⟨luc_ok ((b-60000)%128) _ (fun r hr => hp r (List.mem_of_mem_take hr))
        (by assumption), fun p h => hp p (List.mem_of_mem_drop h)⟩
    · exact h0

private def stack (data len : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun i ps => push ((data >>> (16*i)) % 65536) ps) len

private theorem good_stack (data len : ℕ) : Good (stack data len) := by
  induction len with
  | zero => exact fun p h => False.elim (List.not_mem_nil h)
  | succ i ih => exact good_push _ _ ih


private def valid : ℕ → ℕ → ℕ → List ℕ → Bool
  | p, _, x, [] => decide (p ≤ x)
  | p, g, x, y :: t => decide (y ≤ x+g) && valid p g y t

private theorem valid_ok (p g x : ℕ) (l : List ℕ)
    (hp : Good l) (hv : valid p g x l = true) (k : ℕ) (hlo : x < k) (hhi : k ≤ p) :
    ∃ q : ℕ, k ≤ q ∧ q < k+g ∧ q.Prime := by
  induction l generalizing x with
  | nil => simp [valid] at hv; omega
  | cons y t ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    by_cases h : k ≤ y
    · exact ⟨y,h,by omega,hp _ (by simp)⟩
    · exact ih y (fun q hq => hp q (mem_cons_of_mem _ hq)) hv.2 (by omega)

private abbrev Record := ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ

private def check (z : ℕ) : ℕ → List Record → Bool
  | a, [] => decide (z ≤ a)
  | a, (p,g,r,l,len,data) :: rs =>
    decide (13 ≤ g ∧ p+g ≤ 2*a+1 ∧ p ≤ r+g ∧ r < p-4) &&
    (stack data len == ((p-4) :: p :: (p+2) :: (p+6) :: r :: l)) &&
    valid p g 2 l && check z (p-g) rs

private theorem checked (a z : ℕ) (rs : List Record) (h : check z a rs = true)
    {n : ℕ} (lo : a ≤ n) (hi : n < z) : Ladder.Covered n := by
  induction rs generalizing a with
  | nil => simp [check] at h; omega
  | cons y rs ih =>
    obtain ⟨p,g,r,l,len,data⟩ := y
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hg,ha,hr,hr'⟩,hs⟩,hn⟩,hv⟩ := h
    by_cases ht : n+g < p
    · have ok := good_stack data len
      rw [hs] at ok
      simp only [Good, List.forall_mem_cons] at ok
      obtain ⟨h₁,h₂,h₃,h₄,h₅,hl⟩ := ok
      exact ⟨p,g,r,hg,ht,by omega,⟨h₁,h₂,h₃,h₄⟩,h₅,hr,hr',
        fun k hk hu => valid_ok p g 2 l hl hn k (by omega) hu⟩
    · exact ih (p-g) hv (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group0 {n : ℕ} (ha : 301705526 ≤ n) (hz : n < 10055337023) : Ladder.Covered n := by
  exact checked 301705526 10055337023 [
    (515916341,87494712,428421659,[3,84869887,169739797,254609681,339479573,424349447,509219329,515916341],146,0xee6500020002000200020003000d006b1e2fece20002000200050011eeeb000200020002000300030003000500050119ec63000200030003ece2000200030007000beb710002792bebe20002000bed6300020003000300030007eb710002792bec66000200070011ede200020003000300030005003b00710003ebe500020003ec62000200020005ece30002000200020002acabec62000200020003ec6300020003001debe2000200024f63ee6300020002000200020005000d00113841ec62000200020071ed630002000200050011002f002febe50002017fed66000200020003000500070527efe70002000200020002000200020002000200020003ebe2000200171c27ece20002000200050011eeeb000200020002000300030003000500050119),
    (732600287,124242972,608357357,[3,120515719,241031407,361547099,482062781,602578469,723094159,732600287],126,0xec6500020003049debe500020003434fec650002000b003bebe5000200291ae3f0f100020002000200020002000300030003000300030007002b0139ebe200020002efe5000200020002000300030003000300030007002b0139ebe200020002ec62000200030013ed62000200020007001d001f00350003ebe300020003ee63000200020002000200020002009d07cfed63000200030007000b001177e1ec620002000b0067eee5000200020002000200020002000300030115ec62000200020005ebe20002043f2b4fec62000200020d8ba9bbece600020003001f0035ed630002000300030005000500a3ec650002000b003bebe5000200291ae3),
    (1040265431,176449200,863816263,[3,171155729,342311477,513467209,684622933,855778663,1026934387,1040265431],142,0xebe200020003ebe200020005ed620002000200030011002508f9ec670002000505abebe2000200024603ed6500020002000200030003ece2000200050011002508f9ed620002000200070017008b2d65ebe600020003edea000200020002000200020003eee30002000200020002000200050007000d00670003ed6300020002000200020011ef6300020002000200020002000200020002000204cded6200020002000d001d002b149feded000200020002000300030003eb620002ece200020002000500430377ece20002000200030007efe300020002000200020002000200020002000d001f004fece30002000300030003ed65000200020002000300971115ec620002000314717fc3ec670002000505abebe2000200024603),
    (1477115597,250516866,1226598799,[3,243001373,486002801,729004193,972005561,1215006959,1458008333,1477115597],116,0xed6a000200020002000301b7ece200020002000300070685ec6200020002000bece300020002000201672da9ec63000200030007ec62000200130059289feb620002ede30002000200020005000500ef3c5bece60002000300a301390fa70003ebe200020002ec65000200030003ece20002000300030061078dee630002000200020002000500050011ec6700020005000703fdee650002000200020002000200070025ec670002000d001100c7ed63000200020002000512fd1387ec6b0002000b16db24dfed6300020002000b001102cf0a97ec6200020002000bece300020002000201672da9),
    (2097476597,355720866,1741755781,[3,345049247,690098489,1035147769,1380197023,1725246277,2070295519,2097476597],97,0xede5000200020002000200030011ed710002000200030003000b195bec62000200022acdbaf1ece30002000300070e2135efec620002000d02b3ec6200020007001f010ded6700020002000300030005ece2000200020005000d91610003ec6500020049022d1093ec63000200020002ec6b0002000501e74531ed6700020002000200030c253631ece3000200030029006dc911ece2000200020003000dec6b0002000501850b1bec63000200030013ebe5000200e9983bec62000200022acdbaf1),
    (2978392451,505119012,2473273469,[3,489965453,979930921,1469896399,1959861877,2449827343,2939792809,2978392451],123,0xece300020003000302a5ec620002000300051fd3ece2000200050005000bec630002000300179949eeee000200020003000700110017001d0035003bee63000200020002000d000d001f00b3018dece200020002001d067f32150003ebe200020002ece300020003000700e930e5edf600020002000200030005042d1dd7ece30002000300030011ec63000200030007ebe6000200052caded660002000200030007001dede60002000200030005000b00170035ee63000200030003000300030003002fede300020003000500050005000b000ded6b000200020002000309f7bb91ece2000200050005000bec630002000300179949),
    (4229224667,717322212,3511902491,[3,695802551,1391605123,2087407709,2783210273,3479012899,4174815461,4229224667],135,0xedeb00020003000d000d001f00530655ec620002002b003bede20002000200030003000d000d0089ed6200020002000300030013ebe200020002edf10002000200020003000300070bfbee6300020002000200020002003d03130ac1ebe200020005ed6d00020002000200030abd14cb0003eceb0002000500050035ece5000200030003001d01f7ebe300020003ebe20002000becee00020003000700670985ebe200020002ece300020003001d03b30c5fee6300020002000200020002001d03b30c5fece2000200030013001debe200020002ec620002000300a3010dece70002000200050011ed6a0002000200030007007f047fec620002002b003bede20002000200030003000d000d0089),
    (6005349797,1018455114,4986894719,[3,987901489,1975802987,2963704481,3951605941,4939507451,5927408911,6005349797],153,0xef650002000200020002000200030003000d04cf0517ec62000200020053ebe20002001dece6000200020003000321d7ed6600020003000700130013ec630002000300fb0107ebe2000200bfece30002000300050007ece2000200020005001300c5ec670002000d02c5ebe50002001716f90003eef100020002000200020003000300030007ebe5000200132195eb620002ec62000200020445edeb000200020002000300050007010deee3000200020002000200020005000b002b98f9ed6600020002000300050013eee7000200020002000200030005000b000d0065ecea000200050005001febe600020007ec6200020007004700e5ed6600020003000300050013eee7000200020002000200030005000b000d0065ec62000200020053ebe20002001dece6000200020003000321d7),
    (8527575101,1446214266,7081360889,[3,1402827883,2805655747,4208483593,5611311451,7014139309,8416967147,8527575101],125,0xede500020002000200030003002fede300020002000200020002000b1bf7ede20002000200050005000b002bebe50002006d033bec6300020003058fece300020003000b00250199ec620002001d006dee6a000200020002000300070007001f0025ede300020002000200070017009590230003ec62000200030653ec6200020002004f01c9ec62000200030199ebe20002000dabc5edeb000200020002000300030067ede600020003000300030003001f0071eee2000200030003000300030005000500f11675ede20002000200030003000b0bcb16ebece200020007002b04a32e03ede20002000200050005000b002bebe50002006d033b),
    (12109029347,2053692324,10055337067,[3,1992081583,3984163147,5976244709,7968326291,9960407851,11952489443,12109029347],113,0xec6d000200030355edf300020002000200020003000b1181ebe200020013ec620002004f006d4847ed66000200020003000d0011ebe70002002bcf65ede30002000200020007000715491625ece30002000300031b4feb6200029c110003ec67000200030003ec6b0002000b000bebe70002006b0859ede200020003000300030011013d357bece20002000200073091430fece2000200050025011bec6700020003000b0481ece30002000300050005ebeb000200c7ed630002000200020005002b0061ed62000200170017002f009d05fbebe200020013ec620002004f006d4847)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group1 {n : ℕ} (ha : 10055337023 ≤ n) (hz : n < 335175204863) : Ladder.Covered n := by
  exact checked 10055337023 335175204863 [
    (17194592117,2916081930,14278510237,[3,2828599489,5657198969,8485798469,11314397987,14142997481,16971596953,17194592117],136,0xed6b00020002000200020003ece200020002000d0011eb620002ece200020002002500250025ed6200020002000d007101fd1675ece300020003000b1445c41fec620002001f0025ec650002000d00133b45ec62000200020003ee6200020002000300030003000b001f7e350003f07d000200020002000200020002000300030003000b000d2cb7ec63000200020002ed6e000200050007000702690923ece20002000200070013ed67000200020003000b0095032beb620002ee630002000200020002002f005300e90185ee630002000200020005002f005300e90185ed65000200020002000302bdebe200020002ee6b00020002000200020002000300250047ed6200020002000d007101fd1675),
    (24416209271,4140811104,20275398233,[3,4016586793,8033173567,12049760369,16066347173,20082933971,24099520759,24416209271],121,0xebe300020003edec000200030005002b0049004f0223ec6b000200050059ec650002001d014b0595ee6500020002000200030007000d06c51933ece20002000200250b15e327ed6300020002000200250cb952270003ece50002000200020003ec650002001d0035d4abece500020003000b0e2f82f1ed63000200020002000210e7eeeb000200020002000200020003000700070025ebe200020002ece50002000200020003ec650002001d0035d4abece200020005000b01a3ece5000200020003000b0ce5ebe300020003ece50002000200020003ec650002001d0035d4abec6b000200050059ec650002001d014b0595),
    (34670897351,5879898984,28790998409,[3,5703502031,11407004071,17110506089,22814008117,28517510141,34221012169,34670897351],155,0xec6300020003006bee6500020002000200020002000300118143ecfd0002000500050011ece70002000300050011eb6200029c35eee5000200020002000300030007000d003bed67000200020002000300250065ec620002000200b3ef6300020002000200020002000200020005001d0a31ece3000200020002457dece2000200020003001702dd0003eced00020005006100a38ce9ed670002000300050007000bed6700020002000200020003ec62000200020003217dede3000200020002000d00130a610cbbece5000200020003002feef3000200020002000200020002000300077591ece20002000200050007ede2000200020005000500050007e357ed6d00020002000200030007ede2000200020005000500050007e357ecfd0002000500050011ece70002000300050011eb6200029c35),
    (49232583161,8349413574,40883169623,[3,8098931173,16197862357,24296793527,32395724701,40494655871,48593587039,49232583161],155,0xed6200020002000300b30e871813ece30002000200020005ed63000200030007001d00e910f1ede5000200030003000300070017ebe50002000beefd0002000200020003000300050005000b000dec650002000d3383ed650002000200020003001f00c1ebe500020017ece20002000200030011ede600020002000200020007000715b50003ed6500020002000300110053edeb00020002000200020003000507c9ede200020002000300030003000dede2000200030003000300070017052febe5000207cfece300020002000b003b0925edea00020002000300050005035bec6b00020005000d03c7ec6d0002000564f1ec620002000b001101a3ebe300020003ed6500020002000300110053edeb00020002000200020003000507c9ece30002000200020005ed63000200030007001d00e910f1),
    (69910133981,11856205194,58053928837,[3,11500519081,23001038129,34501557173,46002076223,57502595263,69003114311,69910133981],134,0xede5000200020002000300030071ece7000200030005002b1a05ec62000200020005ec62000200250371d171ec6600020003000ded67000200020002000302c5cdc1ec6500020007000bef6a00020002000300030003000300030013002f020bece50002000200030107ece2000200020005001f73e50003ee6b000200020002000300050025013d1febed6300020002000200020017ece2000200020005001fec620002000500110251ece200020002001d06cdebe200020002a6d5ec650002006b1ae379ffec65000200030007ece20002000500130061ec63000200030003101fec7100020005000dede200020003000700070007000b5b97ec62000200020005ec62000200250371d171),
    (99272207261,16835650314,82436556977,[3,16330580837,32661161699,48991742551,65322323383,81652904189,97983484993,99272207261],151,0xed650002000200020003003bec62000200050011ebe200020002ebea00020003431fed6200020002000501010b5719fdebe300020003ec6200020002003bec62000200050011ebe200020002ebea00020003431fece200020013006b02ab8ba3ed630002000200020002002beee5000200020002000200020003001d00c100df0003ec6200020002048bebe20002000dece30002000200020007096bec620002000b002fed620002000200130025002f00efeee30002000300030005000500250029002b0685ec6600020003001febe50002000debf700020005ed63000200030005000500050709ec6200020002ebe20002000517f5ec620002000200072e6feee500020002000200020002000200030003ed63000200020002003b017f03aded6200020002000501010b5719fd),
    (140966511401,23906602494,117059908943,[3,23189404439,46378808863,69568213313,92757617737,115947022159,139136426633,140966511401],153,0xed62000200020003008b06a1c289ee6600020002000200050005000b000dece200020003000d001d0883ebe200020003ec650002008b06a1c289ece50002000700130089ece3000200030007001f0b9bebe500020a81ebe700020013ef6300020002000200020002000200020005000500b30003eced00020011004302813e09ece500020003003d022dee630002000200050005000500050007000dee63000200020002000200020002000dedeb0002000200020003000501a3067fede5000200020002000300070059ece200020002000b011501fdede300020003000300030003000bec62000200020003ebe20002007f5363ed6300020002000200070167ef65000200020002000200020002000200030043010dee6600020002000200050005000b000dece200020003000d001d0883),
    (200172301517,33947516298,166224785261,[3,32929090829,65858181647,98787272473,131716363283,164645454163,197574545009,200172301517],139,0xee650002000200020003001700a700c12bf3ed6200020002000b00830b9b2da9ec63000200030007eb620002ed62000200020007002f01cf0f47ebe200020011ede7000200020002000300030003ef630002000200020002000200020002000200111877ed67000200020005006118f534630003ec62000200020049ebe200020003ebe500020013ed6300020002000200020013065bec65000200171fe7ec65000200030003260bee65000200020002000300030007009dede30002000200020002000200024c33ed620002000700590083019907b5ed6b000200030007003b0269ebe5000200170925ed63000200020002000201f7ee63000200020002000200050013001f0209ed6200020002000b00830b9b2da9),
    (284244247877,48205322562,236038925557,[3,46759162897,93518325809,140277488713,187036651661,233795814547,280554977447,284244247877],197,0xefe5000200020002000200020002000300030003000dec6200020003000bece2000200020007002900a7ec62000200020067ebe300020003ee650002000200020002000200020003ebe2000200251f9dec6300020003002bede20002000300050011001d00a301c9ece200020007000706d3ebe500020007ec620002000200170509ede2000200020003000300030007f0eb00020002000200020002000200020003000300050005002501250003eee700020002000200020003000300030003ede3000200020002000200050005ec630002000300031393ece30002000200020002ed6200020003000300030003ede3000200020002000200050005ec630002000300031393ece50002000200020003ed6200020003000300030003ede3000200020002000200050005ec630002000300031393ede70002000200050011003b0119819dede20002000300070007014b02e30cb3ec650002002512fdebe20002010f059fec62000200020067ebe300020003ee650002000200020002000200020003ebe2000200251f9d),
    (403626527747,68451322884,335175204911,[3,66397783237,132795566471,199193349673,265591132897,331988916109,398386699331,403626527747],174,0xec63000200030011ede200020002000300050007080f11d7ebe20002000dece20002000200050397eb620002ec6200020002004705cfed620002000200030003002bed6200020003000500050017ed710002000200020003002f0043ed65000200020002000705e7ed6700020002000200020003ece300020002000200021843ed75000200050007000d0035ece2000200020007001333070003ece50002000200030053ee7100020002000200030003000501190293ed6e00020005000700110011eeeb000200020002000200020002000300b300bfee6700020002000200030003002f0089ebe200020011315deeea000200020002000200020003002f0089ebe200020011315dece20002000200030167ed670002000500050007000d4229ec62000200050025ed6b0002000200020003017bec620002000200650125ebe20002000dece20002000200050397eb620002ec6200020002004705cf)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group2 {n : ℕ} (ha : 335175204863 ≤ n) (hz : n < 11172620720351) : Ladder.Covered n := by
  exact checked 335175204863 11172620720351 [
    (573149577437,97200832290,475948745203,[3,94284807341,188569614689,282854422013,377139229361,471424036687,565708844011,573149577437],148,0xede50002000200020003003d0d87ed66000200050005000700110013ed6200020002006d01fd0611067fece3000200030003ece3000200030005000501b1ef66000200020002000200020002000200020005017fece20002000d000d0011ed6700020002000200030003ec650002000300172737ede3000200030007000700130233ec6200020003000b08f50003ece20002000200055f3bec6200020002001d0683ef63000200020002000200020007000d0065016f06d3ebe200020002ed650002000300030003026bec650002000700075453ede6000200020002000200055f3bec6200020002001d0683ece300020003090509353865ecea00020003000501f7ec62000200020017ede300020002000200020002000218dfed6200020002006d01fd0611067f),
    (813872321411,138025168884,675847152599,[3,133884413857,267768827681,401653241543,535537655371,669422069213,803306483051,813872321411],166,0xece30002000300038509ebe700020005eceb000200030007001d006debe700020005ece60002000200030005eee200020002000700070007000b001100110137ede20002000200030011001f0071ed6200020002000500050007065bede30002000200020007000b04b1ede200020002000300050005001300c1ebeb0002003debf700020071ec62000200030007ed660002000200030005004700890003efe5000200020002000200020003000300170065012502abee660002000200020002000200052273ebe5000200ef018dece7000200070097013dec630002000300bf020bedea000200030003000500bf02e3a4aded6300020002000d001d0089ebe300020003ed6300020002000200050017024bed660002000500050029103fec63000200030029017febe700020005ece60002000200030005eee200020002000700070007000b001100110137),
    (1155698518697,195995786358,959702732437,[3,190115912821,380231825629,570347738423,760463651219,950579564009,1140695476783,1155698518697],179,0xec62000200020003ed62000200030003000502bded6b0002000200020003000531b1ed63000200020002024b04cfeeeb000200020002000200030005000700070011ece300020003000314b7eb620002ece3000200020017001d08dded6b00020007000d001104ebebe50002000d2c93ede5000200020003000700110137ece300020003002f004f00610003ed6a0002000200030005008bece30002000200020029ee63000200030003000300030003000b000dece2000200020003002bece300020003006d006d2861ece500020007000b0011ebe700020167ed6a0002000200030005000d0185ec6200020011ed6500020002000200030007061feeeb00020002000200020002000300030005003bece300020002000203f5ee6500020002000200030003000b001d13f3ec630002000302b3ee6300020003000300030003001700290709ed63000200020002024b04cfeeeb000200020002000200030005000700070011),
    (1641091668761,278313795918,1362777872873,[3,269964382097,539928764149,809893146239,1079857528279,1349821910323,1619786292367,1641091668761],154,0xed6200020002000300130493ec6500020007000d83eded6300020002000200051b31ece3000200030025008b00bfed65000200030007000d9a9dee6a00020002000200020002000300070071ec650002000bebe2000200057219eb650002ec620002000500710071ede3000200020002000d001701fdeb620002ed630002000200020002000244510003ede30002000200020002001d0059ee62000200020003000500050007000b011bed62000200020003001f0065ece200020002001100e9038bece70002000b016f22852c57ece30002000300532225ec63000200030005204ded6200020003000300030013eeeb0002000200020003000300070007010105abed6300020003000b004f008bed6200020003000300050013051bed6300020002000200051b31ece3000200030025008b00bf),
    (2330350097357,395205648330,1935144449107,[3,383349478891,766698957823,1150048436749,1533397915631,1916747394517,2300096873423,2330350097357],193,0xece50002000200020003ee6200020003000300030003000b05e78cddec62000200020013eee700020002000200020002000300050035ebe300020003ef6b000200020002000200030003000300030005001fec6300020003ed65000200020002000b0011006bede2000200020003000500070035006dece2000200070cc70f9531d5ed6200020003000b00110011ed63000200020002001f0139051b0003ede70002000300050007002900c1ed620002000200070007000b006bed6300020003000702390dc92383ed6200020002000300110013ec620002000300e9ece3000200030003000d038bece70002000500070011ec6200020002003bece30002000200020005ee620002000200030005000500050007000dece50002000200030003eeea000200020003000300030003000506f74801ec65000200294d33ebe200020002ec620002000200037381ec62000200020013eee700020002000200020002000300050035ebe300020003ef6b000200020002000200030003000300030005001f),
    (3309096985967,561191912088,2747905073909,[3,544356154739,1088712309499,1633068464233,2177424618983,2721780773743,3266136928477,3309096985967],174,0xece200020003009d164fece200020002000500051807eb650002ecea00020007000b0035ed6600020005000b0011002b09d9ed6700020002000200020003ede20002000200030005000b0a219d5bebe200020002ec65000200020003ede20002000200030005000b0a219d5bec6200020002ece2000200020005000b015dece30002000200020002eee70002000200020002000200030005000500e90003ec620002000b0bc3ec63000200020002ec6200020005008b02e3eceb00020003000ba7e3eb650002ebe5000200e501a3ed6500020002000200030029ebe500020003ed63000200020002001101a512dfec650002005300fbebe200020b2d23adec6500020003ebe2000200033aebebe500020013ece2000200020007000702a1eef600020002000300030003001300130017ebe20002000bec6300020003002902a1eb650002ecea00020007000b0035ed6600020005000b0011002b09d9),
    (4698917637017,796892510742,3902025126359,[3,772985735441,1545971470931,2318957206373,3091942941793,3864928677241,4637914412693,4698917637017],182,0xeee200020002000300030003000305110a751051ed63000200020002015d0647ed750002000200020003000b0f7fed6200020003000b000b02c5ed62000200030003000700350557ec6500020007ed630002000200020002006d006ded670002000200020003000d161bebf10002052fed62000200020017001f005318430003ede3000200020002000200050013ece500020013001d021d0355ecea0002000500110017ebe200020003ec62000200030035eb620002ebe200020002652fece20002000200170059ece600020003000b0011ebe20002003d0815eee5000200020002000200020003001101b1ed6300020002000200020002ebe2000200028587ee6d00020002000200030005001101b1ed6300020002000200020002ebe2000200028587ece200020002000b00bfed6500020002000200020003ece3000200020002000bed630002000300050005000d0043ed63000200020002015d0647ed750002000200020003000b0f7f),
    (6672462890957,1131587361594,5540875529437,[3,1097639740751,2195279481503,3292919222267,4390558963027,5488198703777,6585838444561,6672462890957],179,0xece50002000200020003eb620002ede6000200020002000501f305a712cdec6200020002ece3000200030003000505b3ede2000200020003000b000b000d02a1ed66000200030003001f0049ed650002000200020003001fed66000200020002000d001d0049ebe20002000befe700020003000300030005000700070007000700292c93eee60002000200030003000d0029002b099b0aab0003ede7000200050005000500070283ebe300020003ede50002000200020002000300030469eb650002ede7000200050005000500070283ebe300020003ede50002000200020002000300030469ece2000200130025096bee170002000200020003000500050653ec62000200030529ed62000200030005000504690cc7ede3000200020002000200020a7fece200020003000b028d05c9eee700020002000200020003000500b52da132b3ec6200020002ece3000200030003000505b3ede2000200020003000b000b000d02a1),
    (9474897091211,1606853967516,7868043123749,[3,1558648348519,3117296697013,4675945045511,6234593394013,7793241742519,9351890091101,9474897091211],164,0xede30002000300110013030506a10e8fec6600020005a309ee6b0002000200020003000d000d001d00c1ee6e000200020003000300070017001febe200020002ed620002000200030003001f2e25ed630002000200020002ece6000200020003003500a3ede60002000200030003000300e300e9ece20002000200e31b55ebe50002003d27a70003ece300020003003501fded630002000200020002000bd5b9ece20002000200030003ede2000200020007000b005901072eebebeb00020005ede6000200030003000500050017ece200020002000300c14c33ed62000200020003166918073983ece30002000300112b6febeb00020005ede600020003000300030005000501fded620002000200050005ece300020003000d00130053ede500020002000200020003002f0151ec6600020005a309ee6b0002000200020003000d000d001d00c1),
    (13454353483871,2281732763520,11172620720383,[3,2213280780631,4426561561297,6639842341921,8853123122573,11066403903187,13279684683817,13454353483871],174,0xede500020003000300c5011b038f397dec6b00020005000dece300020003000306adec6200020029005901cdefe50002000200020002000200030007000700530241e94bece2000200020043110bed6d00020002000200030007ecea000200030003000502f9ece300020003000bece200020002000300110c2fece2000200050005001101390003ece3000200030005003bed630002000300030003002bebe300020003ece3000200020002000d035fee65000200020002000200030007c12bebea000200056811eee7000200020002000200020003000564a3ec6200020002000b2fabece200020002019105dbee6d000200020002000300070007001f0065ed6500020003001301150151ecea0002000200050005289fed6700020002000200030003ece50002000200030029ec63000200020005ec620002000202571e8fec6b00020005000dece300020003000306adec6200020029005901cd)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group3 {n : ℕ} (ha : 11172620720351 ≤ n) (hz : n < 372424701004991) : Ladder.Covered n := by
  exact checked 11172620720351 372424701004991 [
    (19105181332817,3240060107886,15865121224987,[3,3142858304669,6285716609329,9428574913991,12571433218649,15714291523453,18857149828117,19105181332817],196,0xed650002000200030003025fec62000200020005ec6200020002001dece2000200020007002b0139ee6300020002000200020011001d0065ec6200020002002bec6300020003001304c7ede20002000300070013006706d3ece200020003000500050377ec650002000d00c1ec6b0002000b1ddb5873ece200020003000bec620002000300033c89ebe700020007ece300020002000200020f070003ece20002000201af02f9ee6a00020002000200020003000b000d015def6e0002000200020002000300030003000d04b1ed620002000200030003000321b5ecf100020005010738cfede600020003000300030005000b0053ece3000200020002eb620002eeeb00020002000200020002000500070007000ded6500020002000200030007b33fece2000200020003eb620002ece200020002000500050493ebe500020003ece200020002000500052467ece20002000200031421ede600020003000500070047007100b5ee6300020002000200020011001d0065ec6200020002002bec6300020003001304c7),
    (27129357210227,4600885239636,22528471970647,[3,4462858682449,8925717364903,13388576047381,17851434729853,22314293412319,26777152094779,27129357210227],171,0xed63000200030003000324fbec6b000200070007ebeb00020005d387ebe200020011ee6b00020002000200030053008b03710cc7ede20002000200030007000d01bbece500020003000b008b17e1ed63000200020002003516bdec650002000304d505c9ed63000200030003004f0107ebe600020005ee6d000200020002000300030005001d02410003ed6700020002000200020003ed6700020005000500351093204dede300020003000300030003000dec71000200032479ebe20002000249e1efe60002000200030003000300050017002b00c7010701dfed6500020002000300130097efe70002000200020002000200020003000b000b000b07eded6300020003000300350301ede20002000300070017001700250025ed6200020003000300130097efe70002000200020002000200020003000b000b000b07edebe200020011ee6b00020002000200030053008b03710cc7),
    (38523686957471,6533256983712,31990429973819,[3,6337259274289,12674518548521,19011777822953,25349037097159,31686296371363,38023555645571,38523686957471],185,0xece300020003004700b3ece300020003000d000debe2000200172a4fede700020005000b000d0089024bec7100020005008b00f1ede5000200020002000200020003ebe5000208e9ebe5000209494847ec62000200020007eceb00020003000b008bec6200020002018ded6b000200020002000300050313ebe20002ece200020002000300031367ed6300020002000200020002ed620002000200050007002901e70003eeed00020002000200020003001d0191032b36afede30002000200020005003b008bece3000200020002036d1583ed63000200020002007f05cfed6600020002000300030005ebe7000200051b4fede30002000300030025003b00c5edf700020002000200030005001d03adec63000200030003ed670002000200020003001febe200020002ed6600020002000300030065ebe20002000d1871ed6200020005000b014b03d1ede200020002000300050005000701fdede700020005000b000d0089024bec7100020005008b00f1),
    (54703635117071,9277224830448,45426410286671,[3,8998908085537,17997816171131,26996724256669,35995632342247,44994540427817,53993448513371,54703635117071],179,0xee62000200030003000d002b028102873335ec6d0002000519fdebe700020007ebe200020002ed620002000300130025003b003bed6500020002000200020003eb620002ece20002000200070007ed62000200020003000b000dec620002000300172ff5ec6200020002000bece70002000b001f3ad5ebe3000200034ecdeded000200050007004f00610191ebe20002001711ef0003eee500020002000200020002000300130463ede30002000300030007000700110125ece20002000500111349f06500020002000200020002000200020002000200030017025fede2000200020003001d00592077ebeb0002002904ffece30002000300030035ee6300020003000300030003000d0115ebf10002004901bbede30002000200020007002b6e95ec6200020002001f14cbece20002000503ad2911ebe200020002ebe30002000358d5ec6d0002000519fdebe700020007ebe200020002ed620002000300130025003b003b),
    (77679161352887,13173659220360,64505502132563,[3,12778449443759,25556898887521,38335348331281,51113797775071,63892247218873,76670696662633,77679161352887],217,0xec63000200030003ee670002000200020002000301250c0bede70002000200020003000b000d001deb650002ed6500020007000d0035050beee5000200020002000200030003000b000b00b3ecee0002000200020003ede2000200020003000301250c0bede70002000200020003000b000d001ded6200020002000b018d75d9ede300020002000200050005000b0043eb620002ede30002000200020005016101c1eef1000200020002000200030005000b0029002f0003ebf10002eef30002000200020003000300050007000d002feceb00020011001f001f007ff07700020002000200020002000300050007000b000d0025edea00020002000200030007002b00c7f07100020002000200020003000300050007000b000d0025edea00020002000200030007002b00c7ec6b000200030005ef63000200020002000200020007000b000d0025edea00020002000200030007002b00c7ede5000200020002000300e3a9d9ebe300020003af99ede70002000200020003000302c5ee6300020002000200020002001100ad3e57eb650002ed6500020007000d0035050beee5000200020002000200030003000b000b00b3),
    (110304408450827,18706595814228,91597812636653,[3,18145397939813,36290795879623,54436193819479,72581591759377,90726989699179,108872387638997,110304408450827],206,0xebe500020003eee500020002000200020002000200020003ed630002000300030003001deeea0002000200020002000300030007000d091debe20002002bec67000200050007ece600020002000303dfed63000200030003000300032527ede7000200020003005300590c77ece3000200020007001302dded630002000200020002001ded6200020002000b000b0233ed66000200050007000b000b0067ece20002000200072c39ece200020002001f010d21d70003ede200020002000b000d006b0269ece200020002000700830083ec66000200030067ebe7000230a9ec62000200070013229dec63000200030003ec660002000518fdef75000200020002000300050005000b000d0013001dee65000200020002000200030007001dede3000200020002000200020002ec62000200020003ebe5000200c16227edec0002000300030007029503b3ed6200020002000300030003299bec62000200020029ed6200020002001d001d0b6fec620002000200050d2bebe20002002bec67000200050007ece600020002000303dfed63000200030003000300032527),
    (156632259331991,26563365941208,130068893390851,[3,25766464963007,51532929926057,77299394889037,103065859852079,128832324815069,154598789778073,156632259331991],202,0xec6200020003ee65000200020002000200030003000303cbec63000200030ae50e87eceb00020005000d0025ecec0002000300070029ebe2000206f714b7ecea0002000200020003ede300020002000200020007ebe50002011b0515ec62000200020049010fec62000200020007ee65000200020002000200020003ebe50002011b0515ec62000200020049010fee6300020003000300050005002516cfec62000200050151018d0003ebe5000208dbece20002000200030007ec63000200030017ebe5000200113853ece3000200020002efe30002000200020002000200020002000200020002004fedea0002000200030005000700172033ede2000200020003001d00d301dfecea0002000200020003ece5000200020003000d024bec6b0002026beded000200020002000300050029006bec620002000200051ee3ed62000200020007078b0d8debe70002003b16bdee650002000200020003001d00d301dfecea0002000200020003ece5000200020003000d024beceb00020005000d0025ecec0002000300070029ebe2000206f714b7),
    (222417807691691,37719979089876,184697828601851,[3,36588379717231,73176759434413,109765139151631,146353518868819,182941898586071,219530278303277,222417807691691],214,0xece300020003002900adede50002000200030007000d00b36871ecee00020005000d0acfebe200020003eb650002ebeb00020005ec63000200030005ed670002000200030003000d016fec62000200020003ee670002000200020003000500df453198bfed6300020002000200020841ecee00020003001109896737ed6200020005000500110029ece20002000200050007ece3000200020002001dede200020003000300050007000700250003ecec000200030005000bede30002000300030005001d003bed650002000300070007001f004fece20002000200030003ec620002000dede30002000200020002000500070425ede6000200020003000300050011002bece60002000300050277ece300020003000506f1ee67000200020002000200020003000b0067ed6a00020003001d00d3040fec62000200030003ec6200020002000d1003ed6b00020005000d00b50305ec620002004700c1016fec6200020002d50bef630002000200020002000200020002000502bd08c3ecee00020005000d0acfebe200020003eb650002ebeb00020005ec63000200030005ed670002000200030003000d016f),
    (315833286834071,53562370369560,262270916464547,[3,51955499258503,103910998516981,155866497775511,207821997034009,259777496292641,311732995551151,315833286834071],162,0xee62000200030011001300530067029370ffeced0002000516e127b9ece700020007000700070305efea0002000200020003000300070007001700290d016f65ede200020002000b002b017b128febe2000200033c5bec620002000b001dece5000200a702330565062f0003ed6300020003000700071cb7ec6300020003002beb620002b5fdede6000200020003000500477e61ed62000200020005000b00170095ec770002000500c1ede5000200030003000b001300a3ed660002000200030005000501b7ee6d0002000200020003000700071cb7ec6300020003002beb620002b5fdee630002000200020002000200050185ee63000200020002000200050013001dec6500020003002b016fede6000200030005000500130049ebe500020611ece300020003002500290035eced0002000516e127b9ece700020007000700070305),
    (448483266967007,76058565962016,372424701005023,[3,73776808983161,147553617966317,221330426949473,295107235932637,368884044915821,442660853898979,448483266967007],232,0xebe200020003ece300020003000301a3ece20002000200030029ee6f000200030003000300030005000d0779ec6500020011001feeeb00020002000200020002000300032615ece2000200020003004900adefeb0002000200020002000200030007000d002937f3ed660002000200030005001f002fed620002000200130065eb6b0002ebe70002000b12b5ed65000200020002000300030f0bebe300020003ec6200020002000beb620002ece200020002000b0137ece200020003001d003b139d0003ed63000200020002000500b3ee63000200020002000200050005000dece3000200030017005300adece20002000200136c35ec63000200020005ec63000200020002ec6700020007004301d3ee630002000200020002000203a10f59ebe200020005ec620002000200033dafee6200020002000300030011001d0c0bed6d00020002000200020003ed63000200020002000500350035ed620002000200050007ec620002000200033f91ebe200020002ece700020003000d003b02ddede200020003000b000d001f0029ec63000200030005eb6b0002eb620002ece300020002000202230305ec6500020011001feeeb00020002000200020002000300032615ece2000200020003004900ad)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group4 {n : ℕ} (ha : 372424701004991 ≤ n) (hz : n < 12414290968567799) : Ladder.Covered n := by
  exact checked 372424701004991 12414290968567799 [
    (636846238437947,108003163572036,528843074865953,[3,104763068664929,209526137329819,314289205994713,419052274659647,523815343324543,628578411989447,636846238437947],193,0xede300020003000d001100b5065bece2000200030003000546c9ec6200020d79ed62000200020003000b0017013ded7a00020002000200030007023beee2000200020003000300030007000b135dece20002000200030007ebe200020002b39bef63000200020002000200020002004703e509a9de0beee3000200020002000200020007000b000beb650002ece200020005000b00c5ede3000200030003000300030007018d0003ede3000200020002000200027243ede300020002000200020002003be791ece20002000300110047ec63000200020002ef630002000200020002000200050007002500c501bbee650002000200020003000d006b1459ece3000200030003000382bdec65000202839a57ed660002000500050005000b0bb7ece70002000300030035ece200020003002b0469ed62000200020003000500590161ebe500020013ed6300020002000200020035ece20002000d001d06fd387dec6200020d79ed62000200020003000b0017013ded7a00020002000200030007023b),
    (904321657594127,153364492137696,750957165456467,[3,148763557373609,297527114747251,446290672120823,595054229494393,743817786867973,892581344241563,904321657594127],178,0xec65000200030cebed620002000200030005000bed63000200020007001100ef025febe50002749bece2000200020011007fec6500020013006501c9ede7000200020002000200030011ebe200020007ec620002000d0043ec670002000500ad669bec62000200020089ece20002000200119ce3ece2000200020003002b0493ec620002001320abee6700020002000200030003002b003538410003ec63000200020002ee620002000200050005000d00130557ed62000200020007000d00110059eee200020003000300050005000500170dc9ece3000200030003001d0c31ece500020115124716137703ede500020002000200030003006bed6200020002000300470407ecea000200030003000503d1eee5000200020003000300030191020905c956f3ece2000200110013ee6b00020002000200030005000700170107ec650002000300033b03ebe50002749bece2000200020011007fec6500020013006501c9),
    (1284136752831137,217777578081726,1066359174749459,[3,211244250739307,422488501478591,633732752217907,844977002957183,1056221253696461,1267465504435787,1284136752831137],229,0xece200020002000303b9ebe200020002ede60002000200030007000b0043ece200020003000500050bcfede300020002000200020002ebe2000201af0df3ed660002000300030005000750d5ec62000200030003ece30002000200020005ede2000200020003000300050007f1650002000200020002000200020002000200020002000300030003c7fdede5000200070007002514d516752d1febe2000201dfedec000200030005000500050ddbebeb00020003ece30002000200020017017b0003ec6200020125ec650002000300290119ebe300020003ede500020002000200020003001303b9ece700020005002500efece300020002000201d3eee50002000200020002000200030007000b00aded620002000300030003000bede30002000200020002005305cbebe5000201b70269eb650002ece700020005002500efece300020002000201d3eee50002000200020002000200030007000b00aded6200020002000501b75921efe70002000200020002000200020002000200030005055dec620002005300fbece300020002000526d5eeeb000200020002000300030005000500050011ede300020002000200020002ebe2000201af0df3ed660002000300030005000750d5),
    (1823474188775231,309244160723592,1514230028051717,[3,299966835901969,599933671803859,899900507705777,1199867343607687,1499834179509571,1799801015411467,1823474188775231],213,0xed6200020003000d001d00e9ebe700020005ede50002000300070007001300f10101eceb00020005002901e7ece200020002004700a3eb6b0002ebe700020095014bf06500020002000200020002000200030003000704b10edbec630002000200023059ec6200020002ed66000200020002000500431bf7ece300020002000202e30fb3ece200020002033d59ffece2000200070013010d01150003ef670002000200020002000300030003060d16edeb620002952decec000200030007ebe7000200053e2fec6200020003001debe5000201910283ee630002000200020002003b008b01bbece50002000200020003ee6e0002000200020003000300110011001fec6300020003000debe200020002ef6d00020002000200020002000200030007b659ed670002000200020002000304fdede2000200030003000300030005ece20002000200033f59ebe200020002ede50002000200020002000300034087ece20002000300033dafebe200020003f062000200030003000300030003000300030003000500050c91eceb00020005002901e7ece200020002004700a3eb6b0002ebe700020095014b),
    (2589333347643857,439126708459422,2150206639184501,[3,425952907205717,851905814411363,1277858721617003,1703811628822687,2129764536028399,2555717443234069,2589333347643857],180,0xed620002000200030017ebe200020011ec620002000200038105ed6b00020002000300050029011bed630002000200020002000bed6b00020005000b021d2fa54f2ded620002000300030065ba65eeea00020002000200030003000300070013040febe5000200b3eef300020002000200030007000b0029002fec6200020002018d04ffede200020002000500050005000debe200020002ee650002000200020003000b000d0527475d0003ede200020002000b003d04a90bb7ad45ebe20002ec6200020007001105fbed62000200030011003d0059083febe500020007ec62000202c599d7ebe200020003ec630002000300530223ec6a000200030011ece200020002002b7a7dece2000200030007002507c9ed6300020003002f0d3d49dfede700020002000200020003000501ebece6000200020003ece200020002000b00175d79ec620002000501a30833ed630002000200020002000bed6b00020005000b021d2fa54f2d),
    (3676853352872927,623559925495944,3053293427377069,[3,604853127731107,1209706255462183,1814559383193259,2419412510924329,3024265638655397,3629118766386499,3676853352872927],205,0xede200020003001100110257275febe300020003e4a9ebe50002ec620002000200432aebee6200020003000300030003000300b31c09ede7000200020002000200020003ece200020002000b01ebece200020002000301cdec6d00020005004901b7ede200020002001300ef0119038bec630002000300131b37ece20002000200030025ec620002000200a3ed620002000300030011001dece50002000200020003c1730003ec62000200030003ed6a0002000200020003ed6600020002000300030007058fece5000200030007000d1befece3000200030355d661ebe200020002ed630002000300030003007f009dece200020003000d01b7ece20002000200110059ec66000200020003ec6300020003001f0f53eceb0002000200020003ece50002000730fd3325ab4debe200020002eded0002000200020003246b468beee700020003000300030003000300050007000bed630002000300070007000bed6300020002000200020071ed62000200020007002b00bf0a8bebe50002ec620002000200432aebee6200020003000300030003000300b31c09),
    (5221131760410491,885455094343476,4335676666067059,[3,858891441513187,1717782883026421,2576674324539613,3435565766052809,4294457207566003,5153348649079259,5221131760410491],226,0xece300020003004f06a1ebe50002008bec63000200020002ebe500020007ece200020002000d001300d3ece200020005006b00c1ebe20002004fece2000200050007000dec620002000300032629ed62000200020003001f0089ec620002000d025febe200020005ed620002000200030005001f015def6300020002000200020002000200020007002fed63000200030071008b01750dc7ed6a00020003000d0f25ba7fee62000200020003000500050007000b000d0003ed62000200030003000308bdebe500020035ece20002000300050005eb620002ebe200020002da59edeb00020002000300050007efe200020002000300030003000300030003000300030005eee3000200020002000200020005000700110665efee00020002000300030003000b0017001d001f0047ec620002000201b10355ece3000200020002ebe70002007fe369ebeb00020003ec63000200020002ec670002000700170757ede2000200030003002900f11733ed62000200030003000500c700e3ebe20002ec620002000300071949ebe500020209ebe200020003ec620002001d003b01bbece200020005006b00c1ebe20002004fece2000200050007000dec620002000300032629),
    (7414007098943717,1257346233190314,6156660865753439,[3,1219625846194619,2439251692389229,3658877538583903,4878503384778523,6098129230973173,7317755077167781,7414007098943717],252,0xee6a000200020002000200020003011bece70002000700130515ed6200020003000300030011035bece3000200020011ece20002000700070017058fece20002000300030007ebe50002002b0c41ee63000200030003000300070007000dece3000200020005003deb650002ebe50002000bef7100020002000200020002000300050005000700efebe2000200fbece60002000300050013ebe20002024bede3000200030007000b0017001f0043ec6d0002001d1c55eb650002ebe500020047ee6600020002000300050005000500051ad70003ebe200020a63edeb000200050005000b001d0337443fed62000200020003023b0cebee670002000200020002000200030003ede500020002000200020003000d0257ec63000200030359ece20002000200050017ee65000200020002000300030059011b0355eceb0002000300032185ee67000200020002000200020003000dece20002000200050007ec6200020002002b041bec62000200020003ec71000200050119ec620002002f0167ebe200020002ee630002000300030007000700070007001fed6a00020002000300050007eee700020002000200020002000200030013ed6600020002000200050013ebe200020003ec630002000300058861ece3000200020011ece20002000700070017058fece20002000300030007ebe50002002b0c41),
    (10527890080250507,1785431651256300,8742458428994261,[3,1731868701718633,3463737403437247,5195606105155861,6927474806874491,8659343508593111,10391212210311773,10527890080250507],204,0xece30002000300030283eee50002000200020003000300130017001dec650002000b00710191ebe20002006dec63000200020002eb650002ec6200020e710ed5ed6600020002000300110011001fece20002000200030007ec6500020065191bece2000200020003018550c9ed63000200020002000208cbec6500020003000befea00020002000300030003000300030005000700d30269ecea00020002000503b9ee6b00020002000200030005006d01c1ed620002000200050005000b00470003ed650002000200020003ecea00020003000500171c19ed620002000200030013002b05cbece300020003000d4fcfec65000200070007ec620002002b01cf022def62000200020003000300050011001301cf0eedc551ece600020005000b0017ece2000200020003ec63000200030003e0d5ece300020003000b002f0047ec6b000200050251ec65000203df36cdcd25ed62000200020007003d1ebbee63000200030003000300070053009d009debe20002006dec63000200020002eb650002ec6200020e710ed5ed6600020002000300110011001f),
    (14949603913278107,2535312944710308,12414290968567853,[3,2459253556369073,4918507112738081,7377760669107079,9837014225476091,12296267781845119,14755521338214131,14949603913278107],232,0xece50002000300a3d12deceb00020005001303f105d1ec620002051bede200020002000300030005000702ddec6e00020003002b5dc1ec62000200020003ed6600020002000300130013ece3000200020002000debe20002015bec6700020003023b048bee6300020002000200020002000d0377ed66000200030005000704cdee6300020003000300030003000300110013eee20002000200070007000d001100b33a63ece3000200030003000b021d0003ed63000200020002000203dfece20002000200030007ed6700020002000200030119ebe200020003b23feee300020002000200020002000502bdaf99eeeb0002000200020002000200050007000d0043ede300020003000300030025ee6200020002000300030007000700070011ecea0002000200020003ede50002000300030003000700070115ebe200020005ede70002000200020003001100efebe700020007ede30002000200020002000d05110a6febe600020003ed62000200020003000d001dec6500020011ec630002000300051885ee65000200020002000200020003000b0043ede2000200050017001f004300d3ec620002000216d91871ec620002051bede200020002000300030005000702ddec6e00020003002b5dc1)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group5 {n : ℕ} (ha : 12414290968567799 ≤ n) (hz : n < 413814175855245587) : Ladder.Covered n := by
  exact checked 12414290968567799 413814175855245587 [
    (21228437555775407,3600144381360192,17628293174415247,[3,3492140049919403,6984280099838803,10476420149758217,13968560199677683,17460700249597081,20952840299516651,21228437555775407],192,0xece20002000300adebe50002000d202deee50002000200020002000300030003001132cbece50002000b0013468ded620002000300030007000dece2000200030007000716cfeeed00020002000200020003000700a30ad9ece200020002000700bf65f3ece200020002008b298fedeb000200020002000300030007eb620002ece2000200020005000b3f37ed650002000300030017ece500020002000300670209ec620002000201df86cf0003ece2000200070c89a18debe700020005ed630002000300050005000700b3ece200020003006b9829eee70002000200020002000200020003002f78e5ede3000200020002035b044505c9ec660002000300057aa1ece2000200030011001dece7000200070a8114a15cc9eeff00020002000200030005000700fb040fed670002000300070035003d024bed6700020005000500070065ec63000200030007ebe20002c289ece3000200020002005900c7ece50002000b0013468ded620002000300030007000dece2000200030007000716cf),
    (30144381328156637,5112205020673794,25032176307482873,[3,4958838870053597,9917677740107219,14876516610160811,19835355480214409,24794194350268039,29753033220321647,30144381328156637],200,0xede50002000200020003001f3517ee65000200020002000200020003000bebe50002001fb1ddece2000200020035ec6200020005001303dfee670002000200020003000300030043cbd5ece60002000301510e3bece5000200070043038f12b5eb620002ede300020002000200020005ebe200020002ece500020002000300710359ec66000200030011ed63000200020002000200051367ece3000200020002000bede2000200020003010d01a30a31ec620002000300050a7f0003ed6300020002000b09e30aedece200020003001300490779ebe20002024bed6200020003000300110871ede6000200020003000300050007279bed6600020005000b02094e95ebe50002001fede30002000200020005000b000b002bee63000200020002003d0101016f42f1623bec6300020003002bed6200020005001f0f6b1ae32c93ec6500020013001febe20002ec6200020002001d035fece60002000200030003ece2000200050007007101bbece2000200020035ec6200020005001303dfee670002000200020003000300030043cbd5),
    (42805021485225761,7259331129739926,35545690355485909,[3,7041551195847733,14083102391695483,21124653587543227,28166204783390957,35207755979238727,42249307175086481,42805021485225761],222,0xece20002000200034483ec6300020003033bec63000200030083cbb3eee3000200020002000200020005003b0b57ece50002000200020003ece20002000200b500f10175ed650002000300030007001feeea0002000200020002000300070011002bee7300020002000200030005000d00250305ed650002000d0011008902ddeb620002ede6000200020002000200050007ec620002000200a70509ed62000200020003000d0043f0e7000200020002000200020002000200020003000d004f00a764db0003ede5000200020003001100ad3c29ece2000200030005001d3a2bece500020003001704d5ece20002000200030003ece20002000200050b93970fece5000200030007001feb650002ece200020005000d0011ec6200020002006bebe200020002ed65000200020002000300290883ece2000200020053eced00020002000200030a93ed63000200020002000221852527ede300020003000d006707558ef7ede500020002000200020003000301bbef63000200020002000200050007017f02e70f95ecea00020003000b00130035eee3000200020002000200020005003b0b57ece50002000200020003ece20002000200b500f10175),
    (60783130507874231,10308250203097440,50474880304776857,[3,9999002697004523,19998005394009047,29997008091013661,39996010788018217,49995013485022747,59994016182027283,60783130507874231],227,0xebe300020003ede30002000300050013040f0bf5ebe7000200bf3925ece7000200050bb7150bede20002000300030005000700c70bb9eeea0002000200020003001700170089036dedea000200020002000300030003ec620002000200033c0dee63000200020007000b002500fb14b7ec620002000b000d36bbece30002000200021d41eb620002ed6600020002000200050cebed6300020003000300050029035f0003eb620002ede20002000200050011001f0a67ece30002000200020002ed620002000200030013009d0137eb650002eb620002ede20002000200050011001f0a67ece30002000200020002ed620002000200030013009d0137ed62000200020005002917d5ec650002000702f5ece300020002000200072777ed6a00020002000200030011ec650002002bece3000200020002000b26b3ed65000200020002000200036a67ec63000200030007eee5000200020002000300030003001700b3f0e20002000200030003000300030003000300030003000500650065ece30002000301330709ece30002000200020005ee6a0002000200020002000300070011ec6d000200050005062fece7000200050bb7150bede20002000300030005000700c70bb9),
    (86312045320606661,14637715288946922,71674330031659793,[3,14198583830278517,28397167660557067,42595751490835589,56794335321114133,70992919151392657,85191502981671221,86312045320606661],224,0xf0e50002000200020002000200020003000300030017003d0161ec650002000700ada2a9ec62000200020005ece200020002002f00dfeb650002ebeb00020005ed6600020003000300250029ece2000200030005003d0067ece3000200031319c1e1ed670002000200020005006d351ded620002000b00250ec35c75ece200020002000300df01bbed630002000200020002007fed6b000200030005000b0035ed6300020003000300070139c7c10003ede200020002004300a7010d6e15a379ece200020003000747ddebe200020002ee650002000200020003001d003500e9042dece2000200023ee1ece7000200030007000d02d7ebe50002018d0833ed62000200020003000747ddebe200020002ee650002000200020003001d003500e9042dede700020002000200020003000bece30002000200021dd7ec62000200020013ece50002000200020003ec62000200020003ec6600020003000b05f3ece20002000200050dd3ecea000200030003003bec620002001f0067ee63000200020002000200020002002f003bec62000200020005ece200020002002f00dfeb650002ebeb00020005ed6600020003000300250029ece2000200030005003d0067),
    (122563104354030077,20785555709289402,101777548644740747,[3,20161989038010731,40323978076021477,60485967114032249,80647956152042989,100809945190053709,120971934228064441,122563104354030077],228,0xee67000200020002000300130017002bed630002000300030067116380a5ece200020002000bee67000200020002000200020003002900e9ed62000200020005002f02691475ece3000200030003011bed6200020002000d02dd4fd978a1ebe2000200d3ece2000200050035089fee65000200030007000700070011002f0097ebe200020017ef63000200030003000300050005001301390a13ec6200020017001700650003ebe200020005ed6500020002000200020003ed670002000200030003609dede20002000200050005000700130ddbed6200020002000300e51633ebe200020002ece200020003001d0025ec6500020003001103d7ece300020002000202a1ece500020011002504c1ec6200020005001f5c77ede2000200020003001f05770a67eb650002eb620002ed62000200020005000b005902e7ede6000200020003000700b5eb650002ebe5000200b50137ece60002000200030005ec6500020003009d0209edf100020002000200030005004fece60002000300030003ee650002000200020002000200020003ede60002000200030005001f026b042dece200020002000bee67000200020002000200020003002900e9ed62000200020005002f02691475),
    (174039608182221497,29515489107259854,144524119074961727,[3,28630024434042077,57260048868084149,85890073302126221,114520097736168281,143150122170210461,171780146604252533,174039608182221497],245,0xece5000200020003001ded6200020003000b0017eb620002ece3000200020005003500b5ede500020002000200020003001f0241ede5000200020002000b000dece300020002000200027807ed63000200020002001301cf112dece20002000398c9ed6b0002000200030003000701b7ed6a000200030003000700530281ece5000200070013ed66000200020003000500291b73eb650002ebe20002000dec6200020002011b0283ebe50002ede3000200020002000700070007cde5ee66000200030003000300070025008b01010003ec62000200020047ece30002000200020002ede500020002000200030043049dec62000200030003f1ed000200020002000200020002000200020002000200020002000300030005ece2000200020dd563c5ed620002000200110011010d01fded62000200020005017b9d9febe200020035ede500020002000200030007000d04bded660002000200020005000dece70002000300030007ece20002000300590329ebe300020003ed6b0002000200020002000520eded620002000200050b575aa1ed62000200020005001d002b10a5ece2000200020029016feb620002ebe200020002ede50002000300030003067906ad091dede5000200020002000b000dece300020002000200027807ed63000200020002001301cf112d),
    (247136243618028641,41911994531894646,205224249086134121,[3,40654634695937813,81309269391875627,121963904087813507,162618538783751387,203273173479689221,243927808175627039,247136243618028641],224,0xee6d0002000200030003002b0a851f01ed65000200020002000b000d1981ee6300020002000200020002000517d5ebe200020cc7ebe200020007eb650002ec6200020007010d016fecf60002000304bd1f1bece20002000200030003ece5000200020003013d79a3ece500020007003bebe600020003ece200020002000300035471ede7000200020002000200030049476fece30002000200020005edea0002000200020003000bece30002000200020002153deee7000200020002000300050005001d0025015b0003ec6200020002000bed6700020013002f00bfb3f9e5a5eb620002ec6200020002000bed6700020013002f00bfb3f9e5a5eb620002eee300020002000200020002000201517859ebe200020005ed6200020002000300170029032bec62000200070007ec620002000218c1ee650002000300070007000b001d00651affede6000200020003000500130029ece2000200020003051bebe200020007ebe2000206f115c5ebe700020bc3ece20002000200030003ed6a00020002000200030017ed62000200020005001f013329d5ee6300020002000200020002000517d5ebe200020cc7ebe200020007eb650002ec6200020007010d016f),
    (350933465936787317,59515032235480674,291418433701306693,[3,57729581268416293,115459162536832703,173188743805249061,230918325073665323,288647906342081603,346377487610497877,350933465936787317],234,0xefe500020002000200020003001100130035006b07c3ec620002001f00b300b5ec6200020002000bece70002000701b10463ebe50002015bec62000200020003ece300020002000200050dbded6b000200030003000dec6600020003006d3821ee630002000200020002000200050005ebe50002000737a9ebe2000200efed6700020003001d00c15747ece3000200020002000b2b6fed62000200020003000bae8fec65000200650139ec6200020003001f10690003ece2000200020003ec660002000500052d89ef63000200020002000200020002000200050107bf8dece500020007000700e3ee6700020002000300030003000d0709ec63000200030003ed660002000300030005000700b5ed62000200020005000741f3ef650002000200020002000300030007001d004f7bf1ebe20002ec6200020003000b13edebe50002ed6700020003000500050005009dede300020002000200020005006d00a7ec62000200590199efeb0002000200020002000300050005006d009700c503fbece200020002000dec6200020003001341bdebe200020003ec630002000304cfebe20002002b038fec6200020002000bece70002000701b10463ebe50002015bec62000200020003ece300020002000200050dbd),
    (498325521628929437,84511345773683850,413814175855245631,[3,81976005400473337,163952010800946691,245928016201420031,327904021601893381,409880027002366729,491856032402840087,498325521628929437],237,0xed65000200020002000300e3ec62000200034f63ee670002000200030003000300050017ece5000200020003000702cfede200020002000d004709fd8e73ed62000200030003001d002f003bece3000200030003ede500020002000200020003006b0641ede3000200030003000d0013001d6601ec6200020007222bece20002000200030003ed6500020002000300c501cdec6300020003003b0125ef63000200030003000300030005019904550d79ebe50002010d025f0003ed670002000200020003ee6300020002000200020007001f001f004fede20002000200030003000501851669ed670002000300050007ed62000200030003000700170089ebe200020373ec670002000500073e23ec6d00020005ece700020003000b001d02e7ee6b0002000200030003000500050a7f1befedea00020002000300050007ed62000200030003000700170089ebe200020373ec670002000500073e23ee6b00020002000200030003001701afee6300020002000200020002001f0119efe7000200020002000200020002000200030005001d0025ec6a000200110185ebf600020005ece3000200030005009dee62000200030005000500050005000b4ac5ede200020002000d004709fd8e73ed62000200030003001d002f003b)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group6 {n : ℕ} (ha : 413814175855245587 ≤ n) (hz : n < 13793955095204128547) : Ladder.Covered n := by
  exact checked 413814175855245587 13793955095204128547 [
    (707622240712374287,120006110998116888,587616129714257537,[3,116405927668173389,232811855336346917,349217783004520301,465623710672693697,582029638340867113,698435566009040603,707622240712374287],249,0xece200020003006b5f35ede5000200020002000200030003ec6300020002000bec620002000200fb1bc5ecea0002000d00173b1bed6500020007000b003b003ded62000200020005000500110053ef7f00020002000200020003000300030007ebe200020002ece2000200020003000b0709ee630002000200020002000200020002ec6b00020005000b4445ece20002000200130047eee30002000200020002000200020925152bede700020002000200020003000502a1efe3000200020002000200020002000202f905651115ebe200020002ebe300020003a2950003ece2000200020007043fece20002000300596713ec66000200020003585bece2000200020007ebe300020003ec620002000200e36065eff7000200020002000200020002000300030003000713f9eee20002000200050005000d00df08db1343edee00020002000200020003000501c1ee630002000200020002000200020049ebe300020003ed6500020002000300b50223ebe300020003ec630002000300531247ede50002000200020003000bece2000200020003000d01a5edeb0002000200020003000342296b87eb620002eee20002000200050005000d00df08db1343edee00020002000200020003000501c1ecea0002000d00173b1bed6500020007000b003b003ded62000200020005000500110053),
    (1004823581811187277,170408677617327522,834414904193859799,[3,165296417288807747,330592834577615531,495889251866423267,661185669155230963,826482086444038669,991778503732846367,1004823581811187277],242,0xed6a000200020002000300c1ece2000200030005000dec6200020003033deb620002ede300020002000200050007000d3c01ebe200020002ec620002000300c1ece2000200030005000dec6200020003033deb620002ede300020002000200050007000d3c01ee630002000300070011001f00dfeb620002ebe200020002ece5000200020003001d01dfede300020002000200020007001d002fece20002002b0115ede30002000200020002000200050427ed630002000300050005026b0a6fec6d0002000304a9eee6000200020002000200050011006140ebcfb30003ebe200029751ee6300020002000200020049008302e349b5ece2000200050025ece500020002000300431d69ed67000200020002000301bb363bec620002003bbf93ede30002000200020002000d009ded65000200020002000300073d03ee6200020003000300030053006b0107ede200020002000500050005033d3167ed6200020002000300073eefece3000200020002eee30002000200020002000200020002002500bfece3000200030005001d0061ec6500020065ece300020003001700290d21ed650002000200020003049d2395ebe200020002ec620002000300c1ece2000200030005000dec6200020003033deb620002ede300020002000200050007000d3c01),
    (1426849486171321361,241980322216398150,1184869163954923319,[3,234720912549906283,469441825099812569,704162737649718833,938883650199625051,1173604562749531301,1408325475299437511,1426849486171321361],262,0xece20002000200030003ec6200020005ebe2000200c53835ebe200020005eef3000200020002000200020003000500075147ede3000200020002000200050011ef620002000200030005000500050011001f2753ec620002000200170599ece2000200030083eee6000200020003000500050007000d001100f1ec62000200020047df3dece500020007000b0029ec67000200070017ece30002000300073f0beef30002000200020002000200030003000502cfec6b000200970f59edea0002000200030005006b03a1ec62000200020013089b0003ebe200020003ec650002000dec6500020007002902a1f06a000200020002000200020002000200020003000b003521fbec63000200020002ebe600020005ed6b0002000200020003010fed62000200020003003d0125ece2000200020003018d0373ed630002000200020002001fece6000200020003000bebe50002ee6200020002000300030003000300050043ec62000200050011ebe200020002ebe2000200032f6fede300020003000500050011ec63000200030003416bed63000200020002000213813bb9ed620002000200050005ec6200020003000d0773ed6300020003000300250329ec620002000200032fabed6b00020005001700350d87ece20002000301990e170eb9ede3000200020002000200050011ef620002000200030005000500050011001f2753ec620002000200170599),
    (2026126270362758147,343612057547088276,1682514212815669931,[3,333303695820675667,666607391641351333,999911087462026967,1333214783282702597,1666518479103378247,1999822174924053889,2026126270362758147],232,0xed7d000200030043010f4f2dec620002000207c9ebe3000200034aefec620002000b048bee630002000200020005000b002908adece300020003000300131693ee620002000200030003000d01af5147ece20002000200a70287045dede3000200020002001706f7ec63000200030003141bece3000200030003027716edec6200020005ede200020003000300050013001d006bec67000200030c2fed630002000200020007004f017f0003ece30002000300030029edea0002000200020003002b17b3ec62000200020003ece60002000200030003ed6200020002000d000d000d0013ed6b00020002000300030029edea0002000200020003002b17b3ec62000200020003ece60002000200030003ed6200020002000d000d000d0013ec650002e7ddec63000200020002ece2000200020005000b4c15ebe7000200055ffbec62000200023925eee2000200020003000500070007000d1855ede200020002000300050005000b001ded6300020003007f1e01ebe200020011e095ec620002000200051c73f16b000200020002000200020002000200030003000300a300d30517ec650002001300670ce3ec620002000b048bee630002000200020005000b002908adece300020003000300131693),
    (2877099303914392637,487929121716947106,2389170182197445567,[3,473291248065438713,946582496130877409,1419873744196316117,1893164992261754899,2366456240327193733,2839747488392632453,2877099303914392637],250,0xee65000200020002000300250043ec620002000300c70161ee67000200020002000300030017004f036debe200020002ed630002000300250043ec620002000300c70161ee67000200020002000300030017004f036dec6600020003ec6200020002003583d5ed6500020002000200020003ece200020003001f0035ed67000200020003000b001d0025ece20002006b0a81ece2000200030003001d00b5ed6b00020002000200020003ed6d0002000200020003000523e3eb650002ed6500020061061707f71025ecea000200030005001103970003ee650002000200020007000d001f0035ed63000200030003000b4459ece500020002000200031297eee300020002000200020002000b00170191ec6200020003396bed62000200020003002b002b0095ece20002000201ebebe5000200530b29ee65000200020002000300110017003d0a67ebe200020003ebe20002ed670002000200020005000d00a3eeed0002000200020003000300030005009dece30002000300030061188fec62000200020003ece200020003000500fbede30002000200020002001738e3ec620002000200474337ee650002000200030025007f05cb32edede600020003000300030003000708f9ebe200020002ed630002000300250043ec620002000300c70161ee67000200020002000300030017004f036d),
    (4085481011557432847,692859352837458216,3392621658719974663,[3,672073572252334619,1344147144504669151,2016220716757003663,2688294289009338161,3360367861261672699,4032441433514007253,4085481011557432847],276,0xede500020003000300170047396bece300020003026b02cf0dd5ec650002003b0305ede3000200020002000200023bd7ebe700020005ece60002000300050005eee500020002000200020003000300030003002feee700020002000200020003002b0287ede500020002000200020003002b006dec650002000303df08efec6200020002ede20002000200030007000b001d1d39edeb000200020002000300030003ede500020002000200030047006d007fece300020003003deb650002ec6500020007000d1b59ece200020005006504bd0b990003ebe20002ec73000200050017010dee62000200030003000b0017006100d3e39fed6300020003000500050011ec62000200020007ef6d0002000200020002000200030007000b0011ed6500020002000200030017ee65000200020002000200020003000b0101ee63000200030003000300030003ede70002000200020003000300030853ed670002000200030005000bee6d0002000200020003000300050007152beee30002000200020002000500130067b3e3ede6000200020002000500070017e22beee20002000300030029002b003500650f31ec6b000200030005ece300020002000200022965ed6500020002000300030125ece3000200020002ece30002000200020161045ded6e0002000200020003014b0773ec650002003b0305ede3000200020002000200023bd7ebe700020005ece60002000300050005eee500020002000200020003000300030003002f),
    (5801383036410986621,983860281028962642,4817522755382024011,[3,954344472598093877,1908688945196187767,2863033417794281561,3817377890392375369,4771722362990469407,5726066835588563213,5801383036410986621],260,0xee6500020002000200030053074fed630002000200020002000b02abece300020002000204190607ede3000200020005003b018debe2000200023dabf063000200020002000200020002000200020002001300130425ece500020003000d0107ec63000200030059ee6200020002000300030003000b01b7ece600020005000500170373ece200020007007110b1ece3000200030005021dede50002000200020003000701c102bdede2000200030005029357d1ece50002000200030007042ded620002000200030003000701df0003ed6200020002000d001d00a7ed6a0002000300030005000beced00020005001d004fece300020002000200051051ed650002001300ad00df7901ebe20002002bebe20002000d496deded000200020002000516af33a3ebe2000200f1ede20002000200050005000500350049ee6d0002000200020003000300b33aebed6300020002000200020971eb620002ece2000200020005000509ebebe50002000dece600020005001d00a7ed6a0002000300030005000beced00020005001d004fece300020002000200051051ed6200020002000700075a11ec6200020005000df0ed000200020002000200020002000200020002000200030007ebe500020003ece2000200020003000504ebede3000200020005003b018debe2000200023dabf063000200020002000200020002000200020002001300130425),
    (8237963911703082917,1397081599060965042,6840882312642117917,[3,1355169151089136127,2710338302178272257,4065507453267408349,5420676604356544451,6775845755445680591,8131014906534816683,8237963911703082917],247,0xef6700020002000200020002000300031073ebe50002000718b9ece3000200020002000bec62000200030003bd0dece20002000205cf115fede300020002000200050013041bece30002000300050029013dece3000200030853c2bdeceb000200050013001dee6300020002000200020002000200430223ec62000200530071ebf300021d3fece2000200020003000ded63000200020005003d0049083fece200020002000b00e9ec62000200020003ede30002000200020005004f631deb650002ebe20002000d34190003ec650002098920ffece30002000200020305ece200020003002b002b01dff165000200020002000200020002000200020002000200030013ebe7000200c131c7ec63000200030007ed66000200050007000d000d0013ed6200020002000300030003ece200020002000501cdee670002000200030003001100130167efeb0002000200020002000200020002000300030003011bede600020005000501d3080fa3d5ec63000200020002ece200020002000500290199ed6d0002000503d10b293db5ebe300020003ede70002000200020002000300e500e9ece200020223ec6500020007000b0337ec630002000200024505ece3000200020002000d0f95ece20002000205cf115fede300020002000200050013041bece30002000300050029013d),
    (11697908754615977687,1983855870668258064,9714052883947719661,[3,1924340194548210371,3848680389096420721,5773020583644631073,7697360778192841409,9621700972741051783,11546041167289262401,11697908754615977687],258,0xed6200020003000300030139ec62000200051021ed620002000200030005234578ddec650002000d0761ede6000200030007000d00117efbeee3000200020002000200020002000200070371ee6e0002000200020003007102c5ede2000200030005000500050005003bebeb00020005ece60002000300050097025fec6200020002ec63000200020002ece200020002000700fb0287ece7000200070119038b5803ed660002000200030005ebe200020002ec63000200030003ec6f0002000300050e75ede30002000200020007000b026bcf790003ebe600020005ede5000200020003001301fd0269ede300020003000b000b000b000b7781ef81000200020002000200030005001301fd0269ede300020003000b000b000b000b7781ede3000200020002000200020007ec6500020959ec620002001f001f00e9eee30002000200020002000200020005003502c5ee630002000200020002000200020cebef670002000200020002000200020003000500d3ece200020002006501370595ed6300020003000700070d81edeb000200020002000200030065eceb00020005001701f741eff171000200020002000200020002000300050005000d002b006700b3ece20002000200030005ed620002000200050005000715b5ec650002000d0761ede6000200030007000d00117efbeee3000200020002000200020002000200070371),
    (16611030431549783897,2817075336345655350,13793955095204128589,[3,2732563076255285699,5465126152510571489,8197689228765857269,10930252305021142969,13662815381276428687,16395378457531714429,16611030431549783897],279,0xed620002000200030003000deee300020002000200020002004f0115521fede200020003000300050007002b0059ede300020002000200110013ec6300020003000b0827ed6300020003001f002905d51003ec6200020003004fefef0002000200020002000200020003000d0115521fede200020003000300050007002b0059eb650002ed67000200050005000b0071ed6200020002000b001f00fbecef0002000200020003ece30002000200020002eee50002000200020002000300030003000d00b5ec62000200020ae5ebe500020ed5ece5000200030003002fed630002000200020025002544a50003ece200020043017fed6200020002000300130013003beeee00020002000200020003000300030005eb620002bc5deee300020002000200020002001f0e8fec62000200020003157febe200020005ece6000200020003000591bbed660002000200030007036ded6200020002000500050011ec6600020005000ded6200020002000300050007ebe200020003ece600020005000d001d0035ef6b000200020002000300030007001d003b0049ed6700020007001101af04490607ece300020003000bece20002000200030007ec6600020003000b1327ece20002000300030053ebe200020003ec620002001f004700c1ece20002000200030061efe20002000200030003000300030003001100130067ed650002000300130017010f0265ede300020002000200110013ec6300020003000b0827ed6300020003001f002905d51003)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group7 {n : ℕ} (ha : 13793955095204128547 ≤ n) (hz : n < 459803477673755906531) : Ladder.Covered n := by
  exact checked 13793955095204128547 459803477673755906531 [
    (23587663212798927707,4000246977609329388,19587416235189598391,[3,3880239568281049511,7760479136562099053,11640718704843148579,15520958273124198133,19401197841405247757,23281437409686297293,23587663212798927707],246,0xec65000200030b29ef7100020002000200020003000300030005035bece200020002000b00a7ede30002000300030003000300070059ec62000226f5ebe300020003ebe5000200136dc1ec620002000704b12ae3ece20002000200030017ebe200022ea3ec6d00020003006bebe200020003ebe20002079dee6b000200020002000200020003000d00bfeee300020002000200020002002500bfed6e000200020002000300170955ede50002000200020003000b001d285bed670002000500070007ede30002000200020002000b000b0061ec650002001d001debe5000215672d1d0003ebed00020005ef6f000200030003000500050011002900498bbbef73000200020002000200020003000300050007002fed62000200020007ebe2000200026f85ece200020002000500070aa9ed67000200020003000d002b03b3ed63000200030007ebe2000200026f85ece200020002000500070aa9ed67000200020003000d002b03b3ee620002000200030007002500530463eeea000200020003000500130013001300d30269ede30002000200070223022dec620002000201370167ebe600020003ece700020002000200038a23ee6200020002000b000b0049396b9d97ec6300020003002911a5ec62000226f5ebe300020003ebe5000200136dc1ec620002000704b12ae3),
    (33494481762173982287,5680350708205214352,27814131053968767997,[3,5509940186959057931,11019880373918115853,16529820560877173911,22039760747836231853,27549700934795289941,33059641121754347879,33494481762173982287],269,0xec6200020003ebe500020003ee73000200020002000300050005002f1e2feee300020002000200020002000500110161115fed650002000b001700f1016fece200020002001376c3ec6200020003002505b3efee000200020002000200030003000300030003ebe5000200b500bfee6500020002000200020003004f0101ed6b0002000200020003000702f9ebe200020002eee20002000200030003000300030003ebe5000200b500bfee6500020002000200020003004f0101ed6b0002000200020003000702f9ed65000200020003001fece200020002000b006b3ec5ec6700020005004fede500020002000300030013001f003b0003ec62000200050305ece20002000200050025ece6000200050005b7f5edf600020002000200030005000701e7ed6700020002000300033383ed630002000200020005001deceb00020005000501b1eb620002ec6200020002001f0e8fed630002000300050025002bece500020013006101b7ece20002000200110067775dece2000200020013050bed6200020003000700a3049dece70002000500070049153dece20002000200055ed9ece50002000200020003ec62000200020003ec66000200030c73ebef00020003ebe200020002ebe500020003ed63000200020002000200110107eb670002ec62000200170017ee6600020002000200050029371b61e16947ed650002000b001700f1016fece200020002001376c3ec6200020003002505b3),
    (47562164102286188417,8066098005651347454,39496066096634841013,[3,7824115065481807061,15648230130963614111,23472345196445421163,31296460261927228231,39120575327409035399,46944690392890842467,47562164102286188417],263,0xec62000200020003ee62000200020005000501a559b17ba1ed65000200020002000200030a8beee30002000200020002000200020002ed650002000200020003000701f3eced0002002b002f46c7ed63000200020002000500110059ed62000200030007042d38d5ed620002000200030003002fedea00020002000300070013003b01c9ed650002001d018d03e516f7ece30002000200021039296fee65000200020003000b000b00130017eee200020003000300030003000d003d44656c190003ed62000200020005001fec630002000200170d55ed6200020003000d001101a3ede700020002000200020003000b0089ede700020005001102b30337ec6200020007000702bded66000200020003000b000d055dec6500020003ece20002000300030025ece200020002000300030cb3ec62000200022ff5ed62000200030005000b001300a3eded00020003000501bb01cf0aabeb620002ec6200020002000dec62000200020003ee6300020002000200020002000200070d03ec670002002b201bece2000200030053468bebe500020011ec620002000300610137ebe500020011ee6b000200020002000200020003ece2000200020017002501a3ebe20002003bece30002000300050005ec620002000200074f7beee30002000200020002000200020002ed650002000200020003000701f3eced0002002b002f46c7ed63000200020002000500110059),
    (67538273025245202281,11453859168024479646,56084413857220722679,[3,11110243392983745317,22220486785967490593,33330730178951235911,44440973571934981247,55551216964918726523,66661460357902471801,67538273025245202281],236,0xed650002000200030029ec6600020003065335efece2000200020003000dece200020005000700131345ede30002000200020005078dece20002000200130025004fede300020002000200050013001debe20002000731c7ed6500020003001700f10557ece5000200130013002fece2000200020003023b18f5ece50002008b01076803eee5000200020002000200070007000703731bf7ee63000200030017004f013d115f51f7ece2000200020003000312df0003ec620002000202a5ece2000200020035ec6a0002000700110fd9ebe600020003ed62000200020003001d001d014bf06300020002000200020002000b000b000d001301f3043fed660002000500050005001f1597ed6b00020005000b00250841eee300020002000200020005000500292a5f551bece5000200294b25ede300020002000200020002000d99d7ec6600020005016701dfebe2000200e9ed62000200020003ece300020002000200025dc7ece3000200030003002b00dfec6200020002002f031def6e0002000200020003000300050005009d06c5ec7700020005000dee7d000200030003000300070025002b06cdede30002000200020005078dece20002000200130025004fede300020002000200050013001debe20002000731c7),
    (95904347695846741697,16264480018594703574,79639867677252038203,[3,15776545618036862471,31553091236073724939,47329636854110587409,63106182472147449931,78882728090184312431,94659273708221174963,95904347695846741697],275,0xee6500020002000300030003003b0287ee63000200020002000200020a8b18c7a5dfee63000200020002000200020002002fed62000200020013007f0c91ed6700020002000200030071ebe300020003ec6300020003000d0329ec620002000300a3eff7000200020002000300030005002b004f007f00efec730002001300130e4bec6500020007db43ebe50002008bede300020002000200020002007fece200020002001100bf207dee62000200030003000301d31b595539ed6200020002000300030161065b0003ece700020005000704cfedf5000200030005000d001135bdede300020002000200020002009501a5ede20002000300030003006b007febe200021b65ece20002000200030cb3ec63000200030007074fee630002000200020002008b06d9ed620002000200030005000b0517ede300020003000300030003000d1a2fede2000200030003000300030005ef6500020002000200020003001f003d0185152bec62000200030003585dec67000200052fddeee6000200030003000300030003000500bfed6200020003000300050029edee00020002000300050005000700b3eb620002ee630002000200020005000700070007ed6d0002000200020003ebe200020002ed7300020002000200030007094dec67000200050053ece3000200020002005300a3ee63000200020002000200020002002fed62000200020013007f0c91ed6700020002000200030071ebe300020003ec6300020003000d0329),
    (136184173728099595541,23095561626404480706,113088612101695114909,[3,22402694777612346311,44805389555224692623,67208084332837038911,89610779110449385199,112013473888061731541,134416168665674077901,136184173728099595541],287,0xeee500020002000200020003001d002b031ded65000200020002000305b3ed6500020002000200020017ee650002000200020002000200070017002bede3000200020005000d0029003deeed00020002000200020002000200034c57ee630002000200020002000d0035003d0053eeea000200030003000300030017007149abedef0002000300030005000500efece200020002000300610089ec6200020007ec63000200030067db67ec6200020002ef6600020002000200020002000200020007000d0011eb650002ece50002000b000b0011002bed6600020002000300dfece20002000300070017065befed0002000200020002000300030003000500050007ece7000200020003006b01150003ed67000200050011001fec63000200030003ec6200020002004f0529ebe200020083ec660002000301e702e3eb650002ed67000200050011001fec63000200030003ec6200020002004f0529ebe200020083ec660002000301e702e3ecf600020005000b0af1ee670002000200020003000500291db7ebe200020002ec670002000300291723eceb0002007100ad112ded6600020003000302d70b5d357dede2000200020005001d0161d489ec620002000200b3ec6200020002001debe20002000b157fed6200020002000500050025ee63000200030003000700170053ee6300020002000200020002000200020aa9ece500020002000300890107ede3000200020005000d0029003deeed00020002000200020002000200034c57ee630002000200020002000d0035003d0053),
    (193381526693897749241,32795697509492480430,160585829184405268843,[3,31811826584207706037,63623653168415412091,95435479752623118181,127247306336830824217,159059132921038530317,190870959505246236451,193381526693897749241],253,0xee62000200020003001d06792f833ae1eee30002000200020002000200020002001f01cdeee30002000200020005000b004301c91471eb620002ed630002000200050013023918c7ee63000200030003000700130017ebe50002000361e1ee650002000200020002000300030017ec62000200020003ec620002000500350455ee650002000d001100290029038fed6b000200020002000300051169ebe200020002ece3000200030003000309a9ed6300020003000b01cdebeb00020017eee50002000200020003000300030003000d003beb710002ebe200020007ec620002007100bf00bf0003eee20002000200030007000b000d01330bf5ee6b000200020002000300070043006d08f9ed62000200030005003b00efece300020003000396a1ec6200020003036da0dbee6700020002000300030005002904c7ece20002002f00ad2a55ea5fee6500020002000200030025010f0679ed6b000200030003000502f9ede300020002000200070013001d0097ece200020002003d01d3ece200020002001f01ebece20002000200c7017bece20002000200030003083fef630002000300030003000300050005000d0095ece30002000200020685ec65000200070011ee6700020002000200020003000b00110355eee30002000200020005000b004301c91471eb620002ed630002000200050013023918c7),
    (274601767905332863271,46569890463477674352,228031877441855188993,[3,45172793749573344139,90345587499146688311,135518381248720032467,180691174998293376629,225863968747866720751,271036762497440064883,274601767905332863271],288,0xede300020003007101070a99ec620002000200130859eef10002000200020003000500050005000500e9edeb00020005000b001f00b516bdebe200020017ece20002000300050005ede60002000300030007000700130295ee65000200020002000300030013ec65000200020003ec620002000300530095ebe300020003ece300020003000509fdec670002000500071b55ec6200020002ebe200020005ede60002000200030003000300290029eee6000200020002000b000b000d004f0329b7a9f1650002000200020002000200020002000200020002000200020003ed62000200020003000717e1ec6b00020003001dece30002000200020025ee63000200020002000200050007000700b30003ec6200020003ece30002000200020002d34bec67000202dd03dfede300020002000200020002000b4273ece7000200050007eb6b0002ec6700020007004706d3ebe50002078debeb00020005ec62000200030003ece200020002000b003500e5ece20002003d1709ed6d000200020002000300058963ed6200020002000300030007ec6200020002000339a7ebe200020002ed6500020002000306fbb6edec62000200053d03ec650002000300170827eee3000200030003000500050005003b3847eb710002ec620002000d0269ec66000200020003ec620002000300034291ede30002000300030e1d1b7f3899ece20002000300030025ec6600020002000313f9edeb00020005000b001f00b516bdebe200020017ece20002000300050005ede60002000300030007000700130295),
    (389934510425572204067,66129244458138173772,323805265967434030393,[3,64145367124394028611,128290734248788057169,192436101373182085747,256581468497576114329,320726835621970142929,384872202746364171491,389934510425572204067],278,0xede3000200030003001100a3ede500020002000300030003001d0049ed6300020002000200028341ee6700020002000200020003000500050035ebe20002000ded6200020002000500b5157def65000200020002000200020003000300110035ece20002000200030003ece2000200020005001d008bede20002000200030481055d4409ec6500020007010dede50002000200020003000d0011003bede3000200020002001700bfee010002000200020003000300030a99ece200020002001106a3ebe20002004304c7ede50002000200020003001f569bee6600020002000200070017003b00e3ed65000200020003000b002500e90003ece2000200050013ec62000200070029ec65000200030003aa6bece20002000200050083ecef000200030005000d02ddede30002000200020002006d68bdece200020002000d00b5ed6300020003000b001300bf04c1ed6200020003000301a506a3ebe500020011ee6300020003000300030003011502094973edeb000200020002000301a506a3ebe500020011ee6300020003000300030003011502094973ee6d000200020002000200030053ece200020003000b001d0125ee63000200030003000300030003000bebe2000201bb7663ece200020005023302d7ede3000200020002009700c50d8bed630002000200020002001101a3ebe20002000ded6200020002000500b5157def65000200020002000200020003000300110035ece20002000200030003ece2000200020005001d008b),
    (553707004804311983561,93903527130556077030,459803477673755906623,[3,91086421316639394823,182172842633278789571,273259263949918184429,364345685266557579209,455432106583196973941,546518527899836368699,553707004804311983561],276,0xede20002000200030011001d7c31ebe500020011ece300020003002903b3ec6200020002000b20ffeee30002000200020005000d002500711b41eee60002000200030003001d001f0053006b007fed6200020003000300070089eee200020003000300050005000b006d00a7eee7000200020002000300030003000300e5095fed650002001f0ddb8551cf9bee6500020002000200020003000b000b00efec63000200030101ed6300020002000501a30ab5eb650002ec62000200050005ec62000200020029ebe200020002ed620002000200030003001700ef0003eced00020003000bec6200020002000bec6500020007001d00d3ece300020003001105b3ebe2000201330fa7ed6200020005001100dfed6a00020005000500050013014bed6a00020002000200030003ec6500020011026b07e1ece2000200020007ebe200020002ede30002000300030007000b00890623ed6300020002000200020011ebe50002000beeed000200020002000200030005000500110043ee63000200020002000d0011004938ffece2000200070007a0f1bb2dece3000200020005001feb650002ec6200020035ed620002000200030003011b04ffef6700020002000200020002000200020003006d18d1ed6200020003000303e5ebe50002000bec620002000200031ca3ebf300021d3feee50002000200020002000200020003000d01a5eee30002000200020005000d002500711b41eee60002000200030003001d001f0053006b007f)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group8 {n : ℕ} (ha : 459803477673755906531 ≤ n) (hz : n < 15326948407597052655743) : Ladder.Covered n := by
  exact checked 459803477673755906531 15326948407597052655743 [
    (786263946822121899407,133343008525389913656,652920938296731985807,[3,129342718269628216321,258685436539256432611,388028154808884648899,517370873078512865161,646713591348141081419,776056309617769297699,786263946822121899407],291,0xece20002000300030003ec65000200071835ede60002000200030003166d40b1bf89ece50002000b0067ebe300020003ec630002000300b52905eee5000200020002000300030007000b001d7b35ee7300020002000200020003326bece200020002000300030c0bec62000200020007ed6a00020002000200030035ebe200020002ede3000200030003000700070007000ded6200020002016f05654ee9ec670002004f00fbede600020003000300030005000b00a3ede3000200030003002507cdece700020002000200032a97ede300020003000300030005002beceb00020005000b000d00710003f26d000200020002000200020002000200020002000200030005000b001317d5ebe5000200f1ebe200020005f0e500020002000200020002000200020002000200020002000300dfece3000200030005ed62000200030003000b000bcfc5ed62000200020003000303f1ebe700020007ede300020002000200020002000208efece20002000700b316edee67000200020002000200020003000deee500020002000200030003000300070053ece200020003000500050463f1810002000200020003000300030003000300050007003d00a7ab73ece30002000200020067509febe200020043ed650002000d000d00590a57ed6600020002000300030003ed62000200020005000d0083405ded6300020003000700170067efe6000200020003000500050007000d0017017f04936c31ece50002000b0067ebe300020003ec630002000300b52905eee5000200020002000300030007000b001d7b35),
    (1116494804487410936177,189347072106053035326,927147732381357900887,[3,183666659942871444281,367333319885742888569,550999979828614332893,734666639771485777199,918333299714357221493,1101999959657228665807,1116494804487410936177],305,0xede20002000200030003000dec620002000b00b547cbede6000200020003000500050011ece2000200020003001d47bfede3000200020002000200110011ec6600020003ece3000200020002001fbe7feee30002000200020002000200020067028d0305ed630002000300b50115ece50002000200020003ed620002000200030003004f0053ee6200020003000300030003000d000d5d79ed6500020007001d0f0bed670002000200030005000504fdece50002000d000d02bd1ebbec650002000bed670002000200030003000d016fece2000200020003ebe200020002ece6000200020003003500a3ece500020003001700670d8d0003ed670002000200020005ec63000200030005732bed6500020002000200020003ece30002000300030003ede30002000200020007004f006b1087ede3000200020002000b002b01ebed620002000200ad00d36997c3adece2000200020011eeed0002000200020002000200030007000b0cf7ebeb00020005ebe300020003ec63000200020002ece30002000200020053ecf10002000200020003a8a9ece70002001d0035ebe3000200034e2bed62000200020005000710e7ec62000200050005ec62000200020007092bed62000200020007ebed00020007ee63000200020002000200020002009d05a761b5ee650002000200020002000200030003575fec630002000300c1ee6200020002000300070007000b5e8bee6e00020002000200030003000d000dede300020003000300050007000d003dede3000200020002000200110011ec6600020003ece3000200020002001fbe7feee30002000200020002000200020067028d0305),
    (1585422622372121404517,268872842390594397186,1316549779981527007387,[3,260806657118876565377,521613314237753130721,782419971356629696007,1043226628475506261313,1304033285594382826589,1564839942713259391871,1585422622372121404517],297,0xede5000200020002000200020003eee70002000200020002000200030003a793edea0002000200020003000b052fedeb0002000200020002000300036781ece2000200020047ebe60002000574ddede7000200020003000300032113ece3000200020007001f5bd5ebe300020003ece30002000200020002eee70002000200020002000200030003a793edea0002000200020003000b052fedeb0002000200020002000300036781ec6200020007ec63000200020002ec670002003b00ad1655ede20002000300030005001d00efec620002000300170581ec63000200030003ec62000200026ff5ede2000200020011003d0295121fc3ef0003eee300020002000200020002000200020017ee6b0002000200020003001d0043269fee6300020002000200020007000b00171a7deee7000200020002000200020003000501f3ed62000200030005002900bfece30002000200020ed1ed630002000200020002003d0139ede500020007000700430355ec630002000300036727ec6200020005003dee6d000200020002000300050005000b0049ef63000200020002000200020002011b04191337ee670002000200020002000300050199ebe2000200026f0ded630002000200070ae5ec62000200020007ed6e00020002000200030005051bee770002000200020002000200030005eb620002ed6200020002000d0013001300d3ed770002000500890241ec6200020011001166c5ee6b00020002000200020003000501f3043fece2000200020047ebe60002000574ddede7000200020003000300032113ece3000200020007001f5bd5),
    (2251300123768410855311,381799436194643159352,1869500687573767696061,[3,370345453108803864613,740690906217607729231,1111036359326411593903,1481381812435215458477,1851727265544019323071,2222072718652823187667,2251300123768410855311],270,0xece2000200030003ec620002000d00111459ec6500020013ebe3000200032addec6b0002000501191e2fec6d00020005002fed6200020002001101c1ece200020003000300070283ece6000200030025016f5cd7ede700020002000200020003001fee62000200020007004301e706232011ebe2000200053229ee6200020002000b00110017006dece3000200020002000275e5ed660002000200030003002fee6a0002000200030003000300030005038bed62000200020005002fede3000200020002000200020035ecee000200030005001f0175ec62000200022d43ed650002000200020003000303f50003ede2000200020003000301fdebe5000200071511ed6a00020005001300c1032b2329ee6600020003000500070007000bece2000200030003000d0b29eef1000200020002000200030005000b06833cd1ed63000200030017993ded66000200020002000200051a87ec7d0002000506535b25ec6200020002ee63000200020002000200020007000d0959ec620002008905fbece30002000300030003ed63000200020002000d0011052fed7100020005000d01afece20002000200030007ebe200020053016fece20002000200072dc74ce1ed650002000300170c11ece200020002000d00e30557f0ea000200020002000200020002000200020002000200020003cd63ec6d00020005002fed6200020002001101c1ece200020003000300070283ece6000200030025016f5cd7),
    (3196846175751142342451,542155199396393049468,2654690976354749293097,[3,525890543414501258003,1051781086829002516013,1577671630243503774017,2103562173658005032029,2629452717072506290081,3155343260487007548089,3196846175751142342451],273,0xebe300020003ed62000200020005024b1241ee630002000200020002000200020011ee6200020002000700070007000701610a49ede2000200050005000bece3000200030005000d01a3ece2000200030003000b36e3ece30002000300030005ed650002000200020003000307b5ede20002000200030003ed63000200030003000301b70209ec650002001100b30281ed6a000200020002000300290751ed630002000200020007011bebe200020007ed730002000d0013001f0685ec6200020011002bec630002000300053235ede300020002000201332417a8a9ee6a00020002000200030003000301df664d0003ed620002001100170bf516e5ec63000200030005ee6500020002000300030003002900b50617ece200020002000d11abee6300020002000d0043006700fb010dec630002000300130653ee63000200020002000200020002ec620002000200970115eee300020002000200050007004300ef02c5b50def66000200020003000700070013001306a33badece20002000b003d012503cbee710002000200020002000200030005ee63000200030003000300050125ede70002000200020002000300038041ec620002000300596b23ece3000200020002000dec6200021cc9ec6200020002002b021dede20002000200030003000b05e7906dede2000200050005000bece3000200030005000d01a3ece2000200030003000b36e3ece30002000300030005ed650002000200020003000307b5),
    (4539521569566620815727,769860383142877770240,3769661186423743045553,[3,746764571648591437141,1493529143297182874321,2240293714945774311553,2987058286594365748693,3733822858242957185837,4480587429891548623009,4539521569566620815727],286,0xece20002000300030089ed620002000200030013ece2000200020007000d25b1ed66000200020003000505656c5fece5000200130551ec6d00020003000521f5ec6200020003ee72000200020003000300050005000b002bebe2000200053379ee6700020002000200020003000b5fd5ece50002000b00171871ef6b0002000200020002000200020003000d003d02d7ed6200020002002508ef0dbdeee200020003000300050007000b001d06852c69ede30002000200020002000dece20002000200070017062fed6600020007001300a72f6f80bd0003ee620002000200030003000500110011eee30002000200020007000b006500e35d6da603eee300020002000200020005001d0067ece200020002000b001d0265ece50002000d0035040f15cdf06f000200020002000200020002000200030527ebe5000200071511ebe200020002ece3000200030007000b0125ec6d00020005001f015dece2000200020003ebe50002018dc623ed650002000200020003ece70002000500050025002fece70002000200020003eb650002eb6500027883ece200020002000d0011ebe700020125ebe500020003ede30002000200020002002f5e2deb620002ec63000200020002ed6300020002000200170047013deee7000200020002000200020003002902ddece60002000500a30bc3ec63000200020002ec6200020007001dec6300020003000d04e1ece5000200130551ec6d00020003000521f5ec6200020003ee72000200020003000300050005000b002bebe2000200053379),
    (6446120628784598406647,1093201744062887684328,5352918884721710722373,[3,1060405691741001053933,2120811383482002107747,3181217075223003161561,4241622766964004215371,5302028458705005269171,6362434150446006323021,6446120628784598406647],249,0xed620002000300670185ec620002000300470191ed62000200030003000363efed6b000200020005000d00130017ec6500025c6f6409edea00020002000300030003079fece700020005000700134a23edf3000200020002000300031d9fede3000200020002009d01a51fb5ece30002000300050007332bed620002000200070043ed63000200020002001300f10851ebe200020059ed67000200020003000d000dec620002000500050989ed620002000206c51fe7ebe20002000253b9ed63000200030005004f006b10fd0003ece200020002000b0013ebe200020859edea000200020007000b0161b387e801ec6200020065011bef6300020003000300030003000300030005000dec620002001f05adebe50002000bedf70002000200020002000300050337ef630002000200020005003d005301cd0923883dee6c000200030003000300050007000d0011eee7000200030003000300030003000506b9ece3000200030011001decf50002000300051619ece3000200020002000d4be3ed620002000519454919ed620002000200050007000d00c5ed6b000200020003000500490ae5ed62000200020005000babb9ed62000200020005000d0035ee6300020003000500070007000703351613ec6500025c6f6409edea00020002000300030003079fece700020005000700134a23),
    (9153491292874124430131,1552346476569297014508,7601144816304827415673,[3,1505776082272218104123,3011552164544436208217,4517328246816654312413,6023104329088872416513,7528880411361090520601,9034656493633308624727,9153491292874124430131],290,0xebe500020003ee620002000200030005015d58c1ede300020002000200020002000d076dece200020002000300471297ed6200020005000d03977d45ebe200020005ede6000200020003000700071567ebed0002000714b1ed620002000200030515ebe20002004304a3effd0002000200020002000200030007000b00110011edeb00020002000200030003000512b9ed630002000200020007001ded620002000200030377edea00020002000300030003000500efebe200020002ed6600020003000b000d006b2ba5ed650002000200020003000bebe50002001fed630002000200020005000decf10002000200020003ece20002000700d3a0d9ed65000200020003000d002500350003ece2000204a36c77ac8bece20002000300070be10fd1ece3000200020002ebe700020005ece500020003000302830419ece5000200020003d085ec63000200020002ec670002000700170757ebe200020002ed630002000300030017ece2000200020003020bece200020002000300470047ee6300020002000200020002007f01df0e6bf16300020002000200020002000200020002000b001101910a630d85eee700020002000200020002000300030017141beee300020002000200050005001d37f1eee50002000200020002000200020003000b1147ec6700020005003d3e23ef6500020003000300030003002b01c102dd9749ec6200020002000dec76000200030003ec660002000200032363ed6200020005000d03977d45ebe200020005ede6000200020003000700071567ebed0002000714b1),
    (12997957635881254425671,2204331996728400405576,10793625639152854020179,[3,2138202036826548393517,4276404073653096787043,6414606110479645180579,8552808147306193574047,10691010184132741967461,12829212220959290360881,12997957635881254425671],277,0xed63000200030dc7ec630002000200052a83ed670002000200020003002b0065edec0002000200020005000b000d127dec6e00020005ebeb00020003ebe200020017ebe20002000345e3ed65000200020003000b7885eb650002ebe5000200597633ee6500020002000200030003000316bdec6500020007ef7500020002000200030003000300030003000b0011ece2000200020005044fec620002000200031df9ed62000200020007021dec650002000300251d39ed66000200030003001d35bdece20002000300030007023bebe2000200fbee62000200030007000b00a300fbede50002000200020003000300110257ec6200020003000d4db30003ede200020002000300130071a8b5ed6b000200030003000516dbec620002000200891a03ec6200020059eceb0002000500050061ebe5000200590f4fece700020011006100a7325dece7000200030007ede5000200020003000300070ad923efed63000200020002003d0059ed620002000200030007000703a1ede300020003001f00951b9d4021ec65000200070047ec65000200020003ece20002000200050047009dee6600020002000300030005000b017bede2000200020003000d2eb1ebe50002000719a9ed6e00020002000300070017002bf0670002000200020002000300030005000d0191022305dbece200020005000d0b1b2c0fec6e00020005ebeb00020003ebe200020017ebe20002000345e3ed65000200020003000b7885eb650002ebe5000200597633),
    (18457099842951380347967,3130151435354327692224,15326948407597052655839,[3,3036246892293697861463,6072493784587395722933,9108740676881093584403,12144987569174791445897,15181234461468489307393,18217481353762187168873,18457099842951380347967],352,0xece20002000304bded63000200020002000200054fafebe200020049ec620002000202ddeeeb0002000200020002000200030003000509d9ec650002001fece60002000200020005ee6b00020002000200030005000500050049ede5000200020002000300034b13eeed000200020002000200020002000300250d81eff300020002000200020002000200030007000b03cbed620002000200030003ece2000200050005003b065bece7000200050005002b0d85ece200020002ebe500020007ec620002000200950971c149ec63000200030005ed6b00020002000200050007ece3000200030005003b0137ebe7000203fbeee2000200020003000300050005001f0035ece200020002000300adec620002000712fd8c9f0003ece50002001d0257ed620002000200050007000700e3ee6200020002000300030005000501bbebe200020005ede20002000200030003000700110017ebe200020002ee6500020002000300030007ebe50002006101f7ece20002000300030003156bee7700020002000200030003000d014b02a1ebe20002000bece20002000300050283ef660002000200020002000500050005001ded63000200030005000500050059ede700020002000200030003000d1723ec63000200020002ece30002000200020002ede300020003000501cd3f59ec6b00020005000d023bee65000200020002000200020002000373f3f0670002000200020002000200020002000200030003003bed650002002b006d0133018ded620002000500050007016f02f9ed63000200020002002bef63000200020002000200020002000200020002ec63000200020002bc99ed63000200030007001f0035ed6200020002000500070035020bec650002001fece60002000200020005ee6b00020002000200030005000500050049ede5000200020002000300034b13eeed000200020002000200020002000300250d81)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group9 {n : ℕ} (ha : 15326948407597052655743 ≤ n) (hz : n < 510903807595432500993383) : Ladder.Covered n := by
  exact checked 15326948407597052655743 510903807595432500993383 [
    (26209081776990958286531,4444815038203147024956,21764266738787811261619,[3,4311470587057052614271,8622941174114105228573,12934411761171157842853,17245882348228210457071,21557352935285263071301,25868823522342315685517,26209081776990958286531],277,0xece30002000300035461ec6300020003002bebe200020013ece20002001313f914b71a11ebea00020005ece500020002000303f5ece200020002036d946ded62000200020005000b0029ebe5000200073209ede50002000200030007000dec63000200030007083feb650002ebe2000202e3ede20002000700290029003b0065028dede3000200020002003b06fd5125ec6a000200030003ece2000200020005009debe50002002bece300020002001f00250043ee63000200030003000300070083843beeea000200020003000300050005000703d7ec66000200030007c2ff0003ed6d00020005001119cfed630002000200020017003b00e3ece70002000200030005ebe200020cf70f47ed62000200020007000d0013ec660002000300f1efeb0002000200020002000300030005000700135215ece200020002000300032e7feee200020002000300030017016104cf2b27ec66000200030007ec620002000303ad359beee300020003000300030005001d00b502f9ed6700020002000200030061ee6b000200020002000300050059026b040feee200020002000300050005000d031d11c3ee6500020002000200030007061f08e109f5ec6200020002ec6200020002000beee30002000200020002000200020002000201a5ec6b000200050883ede7000200020002000300030ce3ec62000200030005224febea00020005ece500020002000303f5ece200020002036d946ded62000200020005000b0029ebe5000200073209),
    (37216896123327156163241,6311637354248466359910,30905258769078689803439,[3,6122288233621012369211,12244576467242024738431,18366864700863037107547,24489152934484049476711,30611441168105061845837,36733729401726074214983,37216896123327156163241],313,0xece20002000200031c81ede2000200030007002b01c102c5ed620002000b000d0011017f018ded6300020002000200050013ec62000200030047eee700020002000200020003000d0167ece700020002000200030bdded62000200020003000300a70493ee620002000300030003000700adece20002000200050029ec620002000300031069ede5000200020002000200020003ec6500020002000bebe200020002ed67000200020002000200032c35ec650002000bebe20002004fece500020017001700610083eceb0002008901b707790d85ec670002ed63000200020002000203298357ed63000200020002000200170119ec650002000d0c0710c10003ec62000200050007ede30002000300030013ec6200020002002b015dec630002000300530277ede300020003000300050005002f0281eee3000200030005000d000d001d01dfece3000200020002000beded000200020002000300030003067fec630002000300e50fa3ede200020003000300070035008bed6200020002002523ad75f5ed63000200020002000200023b2ded67000200030005ec67000200020003ec6200020002028d0c2feb670002860fece7000200030003006debe20002001d042dece200020002ebe5000208adec62000200050005ebe2000200023c0dece3000200020007000701b1ede70002000200020003000b00590119ec65000200956a67ede3000200020002000200050445ec63000200020002ec620002000202d7ee6a0002000200020002000300030007089fed6300020002000200050013ec62000200030047eee700020002000200020003000d0167ece700020002000200030bdded62000200020003000300a70493),
    (52847992495124559434837,8962525043032820171826,43885467452091739263121,[3,8693649291741835566683,17387298583483671133363,26080947875225506700051,34774597166967342266723,43468246458709177833439,52161895750451013400213,52847992495124559434837],327,0xee6500020002000200020003000d01e7ec62000200020007ece300020003000518dfee6500020002000200020003000b0017ebeb0002000dec650002000b001f0097ece200020002eb620002ee63000200020002000200050005008b00c7ece3000200030005000b1e2bece30002000200020b93269bece300020003ed660002000300030011001152bb3127ec63000200020002f0630002000200020002000200020002000200050005001f0fa3ece2000200070013ec6500020003000dec6200020002000b07cdeb6d0002ece7000200070013017bef6b0002000200020002000700070007001100170043ee670002000200020002000300030005ece30002000200050017f16a0002000200020002000200020002000200030011002903712acd642b0003ed620002007100a301a50397ed62000200020003000501d3ece60002000200030003ece300020002000200830241ec62000200030003ed7100020002000200020003eced00020005025169d3ede30002000200020002002b0185eb620002ec620002000200290593ed62000200050005010f1e01ece70002000500050097ef63000200020002000200020002000d001f00434b07ed62000200070043011bece6000200030005001100e5eee300020002000200020002000b000b003bece200020003000b000b1a6bec6600020003ec66000200050c73ebe3000200032735ebe50002eb650002a10fed65000200020003000d001d13c3ede20002000200030003006d0761ee65000200020002000200030007000bece20002000200050011ed65000200020002000305dbec630002000200024c01ece200020002eb620002ee63000200020002000200050005008b00c7ece3000200030005000b1e2bece30002000200020b93269b),
    (75044149343076872878061,12726785561106605647962,62317363781970267230159,[3,12344981994273407478551,24689963988546814957159,37034945982820222435753,49379927977093629914333,61724909971367037392867,74069891965640444871397,75044149343076872878061],313,0xede5000200020002000300039b45ee6500020002000200020003000300b5f0e700020002000200020002000200020002000200030035003dece3000200030003000508cbed62000200020005023bece3000200020002000537d5ed6200020002000300030b7bec6200020029047f047fede300020003000b000d8d915347ece2000200020005ec6500020003004f00a3eb6200028f15ec6200020007ed6700020002000200020003ec6200020005004f0067ece7000200050035010debe200020003ed660002000300050005002feb650002eb650002de3bece7000202810599ed63000200020002000b000d4bd9ece3000200030133019907eb0003ed6d0002000500050047ece300020002000b001302a5ee630002000200020002000d000d0f31ee6e0002000200020003000300030005021dede3000200030003005900fb03aded6a00020002000300d300e3ed63000200020002000b02b3074bee650002000200020003000d19c7ec6300020003001312bfec62000200070013f06300020002000200020002000200020005000500130013006bec6200020002ece30002000200020002ece30002000300030003ed6e0002000200020003001f006becf300020005000d1eddece700020005002b00fb0653ed620002000b0011ed630002000200020002001300c7ed6d0002000200020003009706a1ece200020003000306bb37dfede60002000200030007001dee8700020002000200030005000b00110335ee6300020002000200020005000700f1ebe20002001feb620002ec670002000200051343ed62000200020005023bece3000200020002000537d5ed6200020002000300030b7bec6200020029047f047f),
    (106562692067169155285327,18072035496771379174872,88490656570397776110541,[3,17529874431868237799629,35059748863736475599353,52589623295604713399131,70119497727472951198823,87649372159341188998489,105179246591209426798189,106562692067169155285327],321,0xede3000200030003001f003b0bcfec6500021bd1ebe600020003ece3000200020002000b033ded670002000200030003000d016febe50002ee65000200020002000200030003000300b5ec67000200050463ed660002000200030287d387eb620002ee66000200020002000200020005000b0029ef7100020002000200020003000700290971db91ee6700020002000200050005002b020b3173ec62000200020025edfd0002000200020002000317f3ed6c0002000300030005741bede500020002000200020003001ff063000200020002000200020002000200020007000700070007eee200020002000300030005001102a1ec6200020002015d1c2dec620002008301f77e7d0003ee620002000200030003079f094dec63000200030003ef6d000200020002000200020002000300050011002bec650002000b001d32cfede50002000200020003ec6200020002002503e5ece300020003000500170551ed6200020007000b001f00e525abede300020003000500070049ede60002000200020005000d003b00e3ef630002000200050005000500110011001100ef0347eb650002ebe200020005edea000200020003000300030005ee6300020003000300030003000500b3ece200020002001108bded6500020002000200020003ece7000200020003000d9991edf60002000200020003ede30002000200020007001100c104d54b85ed6200020002000b001300493533ee66000200020003000d01079929eb620002ece2000200020005000d0209ede50002000200020003000b02e304d5ebe50002ee65000200020002000200030003000300b5ec67000200050463ed660002000200030287d387eb620002ee66000200020002000200020005000b0029),
    (151319022735380195350937,25662290405415356869974,125656732329964838480999,[3,24892421693252896163893,49784843386505792327831,74677265079758688491717,99569686773011584655629,124462108466264480819591,149354530159517376983533,151319022735380195350937],299,0xed650002000200030067ebe700020007ece200020002000d02cf0a3def67000200030003000500050007000b002b00650251ed63000200020002d483ece200020002001f002b00e5ed6600020002000300050295ece2000200020025008b015dec6200020003ec620002002b006701cdee620002000200030025004700670cb3ee65000200020002000200030003001100efebe500020007ee65000200020002000d00130277eee50002000200020003000300030003003b0355ec6b000200050043ece200020002000300071273ed730002000d00130013ebe300020003ebe500020035ed63000200030005000500110025ed6200020002000500050065ec63000200020002ee6e000200050005000700070007000700170003ede200020002000300070043ece5000200020003003b06fbed660002000300030007a7fbec62000200030125016fed730002000501eb0551079fedee0002000300030017003518f56a67ed6200020002000b000d0d2dece2000200051675952ded63000200020002000500135a9dee660002000200030003002b00831127ed620002000200030005008bec63000200030005ebe200022f574807ec6d000200050011ed650002001100bfef670002000200020002000200030003000500050011ee6500020002000200020003000d0029004fec6200020002003b078bed6500020002000300030101ee62000200050007000b000d0397ec6c0002000300110509ed6a000200020007000d002503dfed63000200020002d483ece200020002001f002b00e5ed6600020002000300050295ece2000200020025008b015d),
    (214873012284239873587817,36440452375689803374110,178432559908550070213809,[3,35347238804419109272967,70694477608838218545869,106041716413257327818761,141388955217676437091753,176736194022095546364857,212083432826514655637867,214873012284239873587817],297,0xed660002000200031345ed6e000200020003000500070883ebe2000201ebede20002000300030007005301d3033bed63000200020002000ded6300020003000300350137ece500020002000300130151ed67000200050005000d017bece3000200020002000259d1ece200020003001d002bede70002000200020003002903fbebe500020007ece200020002001f008bece20002000200030007ec620002000200173bffebe500021dd7ed6300020002000200020002ed62000200020059016fecec000200030005000b03cbebff0002006bbfa1ede30002000200020002ebf1000204b11607ebe70002006d038fece300020003007102b322910003ece500020095ece5000200070007000b0115d939eee3000200020002000200020002013d017b03a1ed6200020002001d09eb283febe20002010dede2000200020003000300050833ec66000200020003254feef6000200020002000300030005ece30002000300050005dd87ec62000200020133038beb620002ed6300020002000200050005eb62000297cdede500020002000200030013ede300020002000200020007001f00c1ede2000200020003000500070305eced000200050011040f1f85ed66000200020002000b0ae5eee300020002000200020002000b000d1d7def6b0002000200020002000200020003001f0049bb69ed620002003d00f12051ede200020003000300030005001f03e5ece200020003000505d10923ed63000200020002000ded6300020003000300350137ece500020002000300130151ed67000200050005000d017bece3000200020002000259d1),
    (305119677443620619226527,51745442373479521200888,253374235070141098025729,[3,50193079102275135564871,100386158204550271129849,150579237306825406694729,200772316409100542259641,250965395511375677824603,301158474613650813389641,305119677443620619226527],360,0xebe200020003ec650002007fece600020005001700c5011bed620002000300030003136deb620002ee630002000200020002000200020007ed6a000200030003000500070067ec650002000b00bfebe20002000bed62000200030005001febe20002000d1ec5ec630002000300bfebe500020007ece3000200020002004f06adef85000200020002000200020003000300030007ee6300020002000200020005002fede500020002000200030003000303fdede2000200020003000700070977a6cfece20002000204b1ebeb0002000bedf60002000200020003001d013d0a63ec650002002b007febe2000200077db7f0e3000200020002000200020002000200020007000b00250035ede30002000300030003000d0a63ece3000200030005001febe20002001dede2000200020003000500050007001f0003ef6300020003000300030005001f06490f0deceb0002000200020003ebe2000200130683ece3000200030003000d0a9fee670002000200020003000300030003ed670002000500050025ed6a0002000200020003002500c7ed6200020007000d001f010dee620002000200030003000300070007003bece30002000200020013ed620002000d002b09a3ec6700020007001f01d3ec62000200030003ec62000200020003ec6500020017003b0bcfede30002000200020005ece70002000500050007023988edede3000200020002001300350083ec6b0002000500072605ece5000200030003016feb620002ece2000200020007ece300020003000500073ab7ef670002000200020002000200020003002b029599d7ee6d00020002000200030005ec6300020003004700dfecee000200050007001f001fec6300020003015bec62000200030005ecf10002000300030005ec6a0002000300030f29ec650002000b00bfebe20002000bed62000200030005001febe20002000d1ec5ec630002000300bfebe500020007ece3000200020002004f06ad),
    (433269941969941276099217,73478528170340919952062,359791413799600356147187,[3,71274172325230692353581,142548344650461384707143,213822516975692077060721,285096689300922769414237,356370861626153461767767,427645033951384154121331,433269941969941276099217],304,0xede20002000200030003001156d5ed660002000300070013049dee62000200020003000300050059014b18e5ede3000200020002000200130025ebe500020003efee00020002000200030005000b0017001d00250f4dece200020002000504250943ed6200020003000b033dede70002000200020002000300050d8bec620002000200efece2000200020005002bede30002000200020002000200431517ec650002469dece2000200030007000ded65000200020002000300034baded6200020002000300050011ef6500020002000200030003000300030007001300b3ede300020003004704b10f53ece3000200030005000523a7ece20002000200030003eee60002000200020002000200020002000516330003efe70002000200030005000b00a30107015107eb0989ede50002000200020002000200033d79ee66000200030007002b00491fd39247ef6b0002000200020003000500050005000700470949eee3000200020002000200050007003ded62000200020005000b002f871dec6b000200020003ece50002000200020003ebe50002070941e7ee6200020002000301151e25ebe7000200071f01ece600020003000300032e01ece300020002000700290089ec65000201e7ebe5000200076179ebe200020003ed6200020003008b00c55cc9aeb9ece30002000300050047eee300020002000200020005000700c1045dece700020007001700a7ede3000200020002000200020002ed620002000200030003001f01b1ede3000200020002000200130025ebe500020003efee00020002000200030005000b0017001d00250f4dece200020002000504250943),
    (615243317597316606643847,104339510001884105650464,510903807595432500993413,[3,101209324701827582481023,202418649403655164962029,303627974105482747443031,404837298807310329923981,506046623509137912404947,607255948210965494885959,615243317597316606643847],315,0xec6300020003ece30002000200020007ec63000200020002ebe200020002ef650002000200020002000200030003000700170025ebe200020003eb620002ed6200020002006700e50185ebe2000200051d95ed650002001101250265ec66000200030005ec6200020002002f06fbed62000200020005000b0d553401f06b000200020002000300030003000d000d004700b3ee6b0002000200020003000500070007000debe500020097ec63000200020005ece300020002000202390277ec6200020002000bed630002000200020445eb620002ece200020002000b0049259dec6500020003002bec71000200030ef91105ed62000200020011d0813ab7ece50002001100bf817fa9eb0003ebe50002035feee500020002000200020002000300030013ebe2000227a7ed6c000200030005002f006bec62000200020005ede30002000200020002000d001d001dec62000200020251ec6200020013188fede50002000200020003000b78adee6300020002000200020005000700c5018defee0002000300050007000700070007000b002f02efeee5000200030003000300070067015b02a504a3ece200020002000504ebed6600020002000300050011ed630002000300030013001dec62000200030083ee6a0002000200020003002900350089011bece200020003004f096bec67000200070043edee0002000500050007004919edef6300020002000200020002000200020007000d00efece30002000300adec620002000200c701c9ede3000200020002002b00470f0dece20002000200030003ebe2000200470d0fed650002001101250265ec66000200030005ec6200020002002f06fbed62000200020005000b0d553401)] (by decide +kernel) ha hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 90000000 in
private theorem group10 {n : ℕ} (ha : 510903807595432500993383 ≤ n) (hz : n < 4188603059794870976843759) : Ladder.Covered n := by
  exact checked 510903807595432500993383 4188603059794870976843759 [
    (873645510988189575157007,148162104202675426829760,725483406785514148327337,[3,143717241076595164025101,287434482153190328050019,431151723229785492074957,574868964306380656099853,718586205382975820124721,862303446459570984149627,873645510988189575157007],336,0xede200020003000d00530455ee63000200020002000200050007001d0e35ed6200020002004300a700bf00f1ece5000200d3032beded000200020002000200030005017feb650002ed6200020005002500251c2def0b00020002000200030003000300030007001fede7000200020002000200030167ec62000200020c0bef6300020002000200020002000200020002014befe5000200020002000300030003000300030003000def6500020002000200020002000200030003000b0065ece20002000200110463ece5000200070089009def65000200020002000200020002000300250943ed63000200020002002b004f0053ed63000200020002000b0011ec8500020005000dee67000200030007000d0025044908adec63000200030003ec6200020002033704ff0003efea000200020003000300050005006100a700c12329ed62000200020011001304630f47ec62000202efece3000200020002017fec62000200030003ece30002000200020007136debe500020003ef630002000200020002000200020002001d02e302f5ede200020002002f0829ec6200020007000d03d7ebe200020035609dece2000200020005000b298fee62000200020007001300250049ede70002000200020003000300490139ede20002000300030007000d156b69c5eef10002000200020002000300050013ece200020003001d00d3ed670002000200020003000b03a9ec62000200020005ebe50002003decf7000200050011003b02c5ebe200020013eb650002ed6500020007000b003bed62000200020003000500050295ece300020002000201b1ede200020002001300170017006701b7ece5000200d3032beded000200020002000200030005017feb650002ed6200020005002500251c2def0b00020002000200030003000300030007001f),
    (1240576625603229192190811,210390187967799104463684,1030186437635430087727207,[3,204078482328765131329807,408156964657530262659623,612235446986295393989401,816313929315060525319181,1020392411643825656648957,1224470893972590787978859,1240576625603229192190811],321,0xede30002000300110011001100c1ece3000200020002ec660002000300a326cbec6b0002011501b12db3ec6200020005ee65000200020002000200030003000700e5ed6500020002000200030003ed6200020003000700070035ec66000200030005ec63000200020007ede200020002000300030005003bd1c3ede2000200020003009700d3010dede20002000200070007009decea0002000200030017020bede20002000300030005000b000d00d3ee6300020002000200020002002f00e9ec6200020002ebe200020002ece2000200030013003d18adebeb0002000bece20002000200030049ed630002000200020007000d0167ece30002000300137ca3ef6f0002000200020003000300070007000db21fece20002000200050007ebeb0002000babc10003ed65000200030003ef6500020002000200020002000300170061007f05bfe23debe2000201df13f3ec6500020089ece200020005000d00130097ee63000200020002000200070007a247ede300020002000200020005000dec7300020005000d038bef6d0002000200020003000300050005ece2000200020003006505c9c979ebe500021e2bed63000200020002000200021d09eee30002000200050007001f0565058158a3ede30002000200020002000d05c93605ece200020002363b982febe20002ec6300020003003555a9ec7100020005031310c9ed620002000d00470ac156ffeee70002000200020002000300030005023bebe200020005ed62000200020003000300430443ec6200020005ee65000200020002000200030003000700e5ed6500020002000200030003ed6200020003000700070035ec66000200030005ec63000200020007ede200020002000300030005003bd1c3),
    (1761618808356585449209637,298754066914274726244618,1462864741442310722965063,[3,289791444906846484457341,579582889813692968914643,869374334720539453371931,1159165779627385937829251,1448957224534232422286531,1738748669441078906743871,1761618808356585449209637],318,0xeee5000200020002000200020003000302c5ee62000200020003000500110017ebe20002023912fdece200020002000d002979cdece200020002ebe30002000385f9ec6d0002002f006b0137ed63000200020002052f142f30b9ece3000200030007ece200020005000d000d006dec62000200020067ee6d0002000200020003001100bf11a7ed630002000200020002002b08e9ebe20002000bede300020003000500c70125ec6200020003000383e9ef6500020002000200030003000b000b0047006d045decf10002000300490185ed62000200020005007feee3000200030003000300030005000500070013ede6000200020002000500470049763d0003ee620002000200030005002f00df01ebed62000200250409052905511aadece20002001100530151ec62000200070a6fece30002000200020002ee6500020002000300030003001f0049eb770002ec6200020007004907f7ee63000200030003000300050007000dede300020002000200020025eee3000200020002000200020002000d00130025ee6300020002000200020002001f009def6300020002000200020002000200020002000b00e9eee200020005000500050011017f17a524c5ec65000200030013ede5000200020002000200030003ece2000200070007001101c9ee6200020005000b000b003d04b188ebec62000200170043ee760002000200020003000500110011110bece700020005001d0043ebe200020002ed6a00020002000200030011ec6200020003ec6200020002000dec6300020003016703a9ec63000200030025ed630002000300030007000b011bece200020002ebe30002000385f9ec6d0002002f006b0137ed63000200020002052f142f30b9),
    (2501498707866351334533521,424230775018270111396518,2077267932848081223137117,[3,411503851767722008054637,823007703535444016109301,1234511555303166024163973,1646015407070888032218623,2057519258838610040273281,2469023110606332048327919,2501498707866351334533521],330,0xece60002000200031b55ece20002000200110011ece30002000300071c2bece20002000200058f99ed66000200020003000300050283ee630002000200020002000501f340b7eee600020002000200020007000d002bec620002000200e30239ece2000200020017001f0029ede200020003000d000d000deb650002ebe50002000b3139ee6500020002000200030017008b0a39ed62000200020003000b0025015dece70002008b18fded630002000200020002003b1d5dede2000200020003000300030003ed65000200020002000303d7654ded620002000200e3038fee62000200020003000500050005001d01a5ece30002000300030107ed6d0002000200020003002972fd0003ebe200020002ee6200020003004f004f01b762d7e189ebe50002000bedea000200020002000300070013003deee700020002000300050005000b001debe200020002ec630002000300070b9bec620002000202a5ebe200020013ece700020005000705e7062fef62000200020007000b00470067007f014bec6500020003000d2a2febe300020003ebe5000200533cb5ede50002000b000b000b13d9ebe500020007ece3000200020002000b0d21ebe200020003ec620002000b000bec63000200020002ece2000200020007006d033df0e7000200020002000200020002000200030005000d001f0035eced0002000300050005ed6200020003001f00250115ede3000200020002000200020071bd8bede300020003000300030003ec62000200130029ece6000200030005004f00dfece20002000200050005ed6500020002000300072e6fed630002000200020011001d002fee630002000200020002000501f340b7eee600020002000200020007000d002bec620002000200e30239ece2000200020017001f0029),
    (3552128165170218891348317,602407700525943554925690,2949720464644275336422657,[3,584335469510165248278079,1168670939020330496556073,1753006408530495744834023,2337341878040660993111947,2921677347550826241389897,3506012817060991489667879,3552128165170218891348317],335,0xed670002000200020003000df0620002000200030005000500050007000d004f0101ed67000200050005000b002f0053ebe200020013c4d3ed62000200020013004fed6d0002000200020003000305d1ef620002000300030005000b000d0017001f1d95ec620002000300050a57ec6600020003ed63000200030007001300130047ed62000200050005002f02f9ec7300020005009dec63000200030199ece3000200020002000b038bece500020007000b002fece20002000d0035006bebe50002ebe300020003ece3000200020002002f032bece200020002000b02e76cafef6300020002000200020002000200020002002febe200020053ece3000200030003ec630002000200027151ed670002000700110013007fece3000200030025002f003b0003ed6300020003000d003505bfed620002000300070007ece200020002000b001102c5ece30002000300110017ece300020002000200071253ed6d00020002000200030095ed6200020003000300170119ece2000200b3038b095fec6200020011004905adece5000200350259ee630002000200020002000500110011cec9eb650002ec650002000d00e3ede2000200020003000500050007038bedec0002000300070007059feb620002ec620002000200053611ece3000200030053ed6a000200020002000300110115ede200020002000300030005000500c5ed63000200020002000dede3000200030005001300130017142feb620002ed6300020002000206834ad5a6dfebe7000201d3ef6500020002000200020002000200030989eb6d0002ec6b000200130047023bef630002000200020002000200020002000200b5db25ed62000200020013004fed6d0002000200020003000305d1ef620002000300030005000b000d0017001f1d95ec620002000300050a57),
    (5044021994541710824844507,855418934746839848000748,4188603059794870976843803,[3,829756366704434652560783,1659512733408869305121513,2489269100113303957682263,3319025466817738610242993,4148781833522173262803733,4978538200226607915364597,5044021994541710824844507],310,0xebe300020003ed6300020002000201f31741eee2000200020005000b000b002b00530c25ece200020002000301370161ece20002001300a7ebe20002001febf10002001d12dfebe20002000dec620002000216edece500020003000d002b574dee6200020002000300030007000b2e39ece20002000d002bebe5000200ef11f5eee5000200020002000200030017001f001f003bede300020002000200020002000dec620002ec62000200039733ede300020002000200020002001300654283ee6b000200020002000300030005000726b3ed62000200030003002fec6d0002000500118c7bebe200020002ee6b0002000200020002000300030003eb670002ec67000200d319dbebe20002000520c50003ebe50002001dede3000200030011004701a504ebec6a000200030005ed660002000300050047119b328dee63000200020002000700970dc9ede70002000200020002000300130301ec6200020002ebe200020107010febe20002001f08c3ede6000200030003004f00530d4fef71000200020002000200020003000501df157dece3000200030017001d04c7f0650002000200020002000300030003000b0125ece300020003000300110151ece200020005000500050c6debe300020003ece200020002002f00490161ed6200020002009debe200020ef9eef1000200020002000200020003000500070013ec6300020003001d187ded6200020002000500110011085def6200020002000300030003000d048b0679ece2000200030005007f0ed1ebe200020e5943b5ece20002001300a7ebe20002001febf10002001d12dfebe20002000dec620002000216edece500020003000d002b574d)] (by decide +kernel) ha hz

set_option maxHeartbeats 2200000 in
theorem cover {n : ℕ} (ha : 301705526 ≤ n) (hb : n ≤ 3191931803815352037338669) :
    Ladder.Covered n := by
  by_cases h0 : n < 10055337023
  · exact group0 (by omega) h0
  by_cases h1 : n < 335175204863
  · exact group1 (by omega) h1
  by_cases h2 : n < 11172620720351
  · exact group2 (by omega) h2
  by_cases h3 : n < 372424701004991
  · exact group3 (by omega) h3
  by_cases h4 : n < 12414290968567799
  · exact group4 (by omega) h4
  by_cases h5 : n < 413814175855245587
  · exact group5 (by omega) h5
  by_cases h6 : n < 13793955095204128547
  · exact group6 (by omega) h6
  by_cases h7 : n < 459803477673755906531
  · exact group7 (by omega) h7
  by_cases h8 : n < 15326948407597052655743
  · exact group8 (by omega) h8
  by_cases h9 : n < 510903807595432500993383
  · exact group9 (by omega) h9
  exact group10 (by omega) (by omega)

end BigRungs

namespace Strips

theorem extended {n : ℕ} (lo : 301705526 ≤ n) (hi : n ≤ 3191931803815352037338669) :
    Ready n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply step (BigRungs.cover lo hi)
    intro m hm h
    rcases lt_or_ge m 301705526 with hlt|hge
    · exact interval h hlt
    · exact ih m hm hge (by omega)

end Strips

theorem OMA.solution : OMA.R_mo_450427_R2_H2_R2.H4 := by
  intro n a b hlo hhi ha hb hab _ had _
  exact Strips.answer (Strips.extended hlo hhi) ha hb hab had
