import OMAReductions.R_mo_450427_R2_H2_R2
import Mathlib

/-!
# Prescribed endpoints in the prime-sum graph

Credit: @mjkang-estrella

Brendan McKay's question, https://mathoverflow.net/questions/450427 .
Target: https://lefttosolve.com/p/mo-450427.R2.H2.R2.H3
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
The 48 overlapping certificates below continue this result through
301705525. The proof is unconditional in this finite range. It does
not claim the conjecture for unbounded n.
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

theorem OMA.solution : OMA.R_mo_450427_R2_H2_R2.H3 := by
  intro n a b hlo hhi ha hb hab _ had _
  exact Strips.answer (Strips.interval hlo hhi) ha hb hab had
