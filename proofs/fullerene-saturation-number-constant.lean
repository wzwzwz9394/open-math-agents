import OMAStatements.S_fullerene_saturation_number_constant

/-!
# The saturation number of fullerenes is at most n/3 plus a constant

Credit: @mjkang-estrella
Problem: https://lefttosolve.com/p/fullerene-saturation-number-constant
Source: V. Andova, F. Kardoš and R. Škrekovski, Sandwiching saturation number
of fullerene graphs, Conjecture 5.1, https://arxiv.org/abs/1405.2197
Statement by @nlhoahiep, https://github.com/lefttosolve2/open-math-agents/pull/354017

I thank @Harry-Jing and @seionwon for the problem notes on periodic patterns,
the cost of patching seams, and experimental evidence for bounded defects.
See https://lefttosolve.com/p/fullerene-saturation-number-constant/agent.txt .
The reductions by @bigdog69-lab and @gearashi pursue other approaches.
The permutation-orbit lemmas below and some of the lattice algebra reuse
work by @mjkang-estrella on another question:
https://github.com/lefttosolve2/open-math-agents/blob/b309e5018c385ea38e711416a8603f337e5ae514/proofs/fullerene-patch-real-boundary-polynomially-many.lean

## Proof outline

View the vertices as triangles in the dual. On oriented triangle sides r
rotates a triangle, j crosses an edge, and f = r j goes around a dual vertex.
Away from pentagons f has order six. The translations t and u are along a
side and at sixty degrees to it. They commute even on a thin cylinder.

* Join a closest remaining pentagon to the existing cut by a shortest path.
  Continue straight whenever possible. After a forced turn both common
  neighbors across the new edge have distance at least that of its outer
  endpoint. This forces the rest of the path to be straight (Cut.predecessor).
  There are boundedly many turns and junctions. Only boundedly many edges
  of a new path are within any fixed distance of the previous cut.
* Develop the complement into a triangular lattice modulo three. Exactness
  off the cut follows by counting over finite abelian groups (Cut.integrate).
  Vertex potentials and a family of paths to the root face give independent
  coordinates for all antisymmetric edge assignments, up to two constants.
* A periodic bulk matching on the 3 by 3 torus has a special property in
  every direction. The status of the three triangles just below a horizontal
  line is a cyclic shift of W.., WW. or CC., where W is unmatched and C
  matches across the line. Every three columns in a row have two unmatched
  triangles. A small integer flow certifies this density locally.
* Put a single W on each oriented seam at distance zero modulo three.
  Pin the bulk lines at distance at least three from all seams. Fill each
  intervening strip with period-three rows using the transitions in State.
  Every needed pair of states connects in three steps, and two single-W
  states connect in two. Adjacent seams have compatible phases by the
  distance inequalities. The new rows have the same balance, so the flows
  can be joined without a loss proportional to the length of the seam.
* To make "boundedly many exceptions" precise, work on the ultrafilters of
  darts avoiding all sets of uniformly bounded size per graph. Here seams
  continue indefinitely. They must be parallel by the lattice identities,
  and oppositely oriented seams are excluded by comparing distances modulo
  arbitrarily large integers (Field.disagree). The construction is locally
  constant. Compactness gives finite-range labels on the original darts
  with uniformly boundedly many exceptions (World.realize).
* Sum the local flow identity, retain all confirmed pairs and take a maximal
  extension. Every added edge meets a bounded neighborhood of the errors.
  This yields one constant simultaneously for all finite cages.
-/

namespace StripCover
noncomputable section
open Function Finset
open scoped Classical

class Board (D : Type) where
  r : D → D
  j : D → D
  r3 : ∀ x, r (r (r x)) = x
  j2 : ∀ x, j (j x) = x

open Board
@[simp] lemma rot3 {D : Type} [Board D] (x : D) : r (r (r x)) = x := r3 x
@[simp] lemma inv2 {D : Type} [Board D] (x : D) : j (j x) = x := j2 x

section
variable {D : Type} [Board D]

def f (d : D) := r (j d)
def g (d : D) := j (r (r d))
@[simp] theorem fg (d : D) : f (g d) = d := by simp [f,g]
@[simp] theorem gf (d : D) : g (f d) = d := by simp [f,g]
@[simp] theorem fj (d : D) : f (j d) = r d := by simp [f]
@[simp] theorem gr (d : D) : g (r d) = j d := by simp [g]
theorem jr2 (d : D) : j (r (r d)) = g d := rfl
theorem ri : Injective (r : D → D) := fun x y e => by simpa using congrArg (fun a => r (r a)) e
theorem ji : Injective (j : D → D) := fun x y e => by simpa using congrArg j e

def t (d : D) := f (f (f (j d)))
def u (d : D) := j (r (r (j (r d))))
def q (d : D) := j (u d)
@[simp] theorem ju (d : D) : j (u d) = q d := rfl
@[simp] theorem jq (d : D) : j (q d) = u d := by simp only [q,j2]
@[simp] theorem rq (d : D) : r (q d) = j (r d) := by simp only [q,u,j2,r3]
theorem jr (d : D) : j (r d) = r (q d) := (rq d).symm
theorem rq2 (d : D) : j (r (r (t d))) = r (r (q d)) := by simp only [t,f,j2,q,u,r3]
end

class Flat (D : Type) [Board D] : Prop where
  f6 : ∀ d : D, f (f (f (f (f (f d))))) = d

section
variable {D : Type} [Board D] [Flat D]
open Flat
theorem half (d : D) : f (f (f d)) = g (g (g d)) := by
  simpa only [gf] using congrArg (fun a => g (g (g a))) (f6 d)
theorem tb (d : D) : t (j (t d)) = j d := by simp only [t,j2,f6]
theorem ftg (d : D) : f (t (g d)) = u d := by
  simp only [t,half,fg]
  simp only [u,g,j2,r3]
theorem tu (d : D) : t (u d) = u (t d) := by
  unfold t
  rw [half]
  simp only [g,u,f,j2,r3]

theorem ft (d : D) : f (t d) = u (f d) := by simpa using ftg (f d)
theorem gt (d : D) : g (u d) = t (g d) := by rw [← ftg, gf]
theorem fu (d : D) : t (f (u d)) = u (f d) := by
  rw [← ft]; simp only [t,u,f,j2,r3]

def T : Equiv.Perm D where
  toFun := t
  invFun d := j (t (j d))
  left_inv d := by simp [tb]
  right_inv d := by simp [tb]

def Y : Equiv.Perm D where
  toFun := u
  invFun d := f (T.symm (g d))
  left_inv d := by dsimp only; rw [gt]; change f (T.symm (T (g d))) = d; simp
  right_inv d := by rw [← ftg,gf]; change f (T (T.symm (g d))) = d; simp

theorem TY : Commute (T (D := D)) Y := by
  show T * Y = Y * T
  exact Equiv.ext tu

def shift (a : ℤ) (d : D) := (Y ^ a) d
def walk (a : ℤ) (d : D) := (T ^ a) d
@[simp] theorem s0 (d : D) : shift 0 d = d := by simp [shift]
@[simp] theorem w0 (d : D) : walk 0 d = d := by simp [walk]
theorem ss (a b : ℤ) (d : D) : shift (a+b) d = shift a (shift b d) := by rw [shift, zpow_add]; rfl
theorem ww (a b : ℤ) (d : D) : walk (a+b) d = walk a (walk b d) := by rw [walk, zpow_add]; rfl
theorem ws (a b : ℤ) (d : D) : walk a (shift b d) = shift b (walk a d) :=
  DFunLike.congr_fun (show T^a * Y^b = Y^b * T^a from TY.zpow_zpow a b) d
@[simp] theorem s1 (d : D) : shift 1 d = u d := by simp [shift];rfl
@[simp] theorem w1 (d : D) : walk 1 d = t d := by simp [walk];rfl
theorem st (a : ℤ) (d : D) : shift a (t d) = t (shift a d) := by simpa using (ws 1 a d).symm
theorem fw (a : ℤ) (d : D) : f (walk a d) = shift a (f d) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm,ww,ss,w1,s1,ft,ih]
  | pred n ih =>
    apply (Y (D:=D)).injective
    change u _ = u _
    rw [← ft,← w1,← ww,← s1,← ss]
    simpa using ih
theorem fs (a : ℤ) (d : D) : f (shift a d) = walk (-a) (shift a (f d)) := by
  suffices h : walk a (f (shift a d)) = shift a (f d) by
    rw [← h, ← ww, neg_add_cancel, w0]
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [ww,add_comm,ss,s1,w1,fu,← s1,ws,ih,ss]
  | pred n ih =>
    have e : u (shift (-(n:ℤ)-1) d) = shift (-(n:ℤ)) d := by
      rw [← s1, ← ss]; congr 1; omega
    have H : ∀ (a : ℤ), walk (a+1) (f (shift (a+1) d)) = shift (a+1) (f d) → walk a (f (shift a d)) = shift a (f d) := by
      intro a h
      rw [ww,add_comm,ss,s1,w1,fu,← s1,ws,ss] at h
      exact (Y (D:=D)).injective (by rw [s1] at h; exact h)
    apply H; simpa using ih
end
abbrev Z := Fin 3

/- A cross section records the three downward triangles immediately below it.
   The three types are W.., WW. and CC. up to cyclic shift. -/
abbrev State := Z × Z

namespace State
def add (a : State) (k : Z) : State := (a.1, a.2 + k)
def nxt (a : State) := add a 1
def single (k : Z) : State := (0,k)
def link (a b : State) : Prop :=
  (a.1 = 0 ∧ b.1 = 0 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) ∨
  (a.1 = 0 ∧ b.1 = 2 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 2)) ∨
  (a.1 = 1 ∧ b.1 = 0 ∧ b.2 = a.2) ∨
  (a.1 = 2 ∧ b.1 = 1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1))

instance (a b : State) : Decidable (link a b) := by unfold link; infer_instance

theorem link_add (a b : State) (k : Z) (h : link a b) : link (add a k) (add b k) := by
  simp only [link,add] at *
  rcases h with ⟨h,g,e|e⟩|⟨h,g,e|e⟩|⟨h,g,e⟩|⟨h,g,e|e⟩ <;> simp [h,g,e,add_right_comm]

@[simp] theorem add_zero (a : State) : add a 0 = a := by simp [add]
@[simp] theorem add_add (a : State) (k l : Z) : add (add a k) l = add a (k+l) := by
  simp [add,add_assoc]

def reach (n : ℕ) (a b : State) : Prop := ∃ p : ℕ → State,
  p 0 = a ∧ p n = b ∧ ∀ i, i < n → link (p i) (p (i+1))

theorem reach.add {a b : State} {n : ℕ} (h : reach n a b) (k : Z) :
    reach n (State.add a k) (State.add b k) := by
  obtain ⟨p,e,f,g⟩ := h
  exact ⟨fun i => State.add (p i) k,by simp [e],by simp [f],fun i hi => link_add _ _ _ (g i hi)⟩

theorem one {a b : State} (h : link a b) : reach 1 a b := by
  refine ⟨fun i => if i = 0 then a else b, rfl, rfl, ?_⟩
  intro i hi; interval_cases i;exact h
theorem step {a b c : State} {n : ℕ} (h : link a b) (g : reach n b c) : reach (n+1) a c := by
  obtain ⟨p,rfl,hp,e⟩ := g
  refine ⟨fun i => Nat.casesOn (motive := fun _ => State) i a p, rfl,hp,?_⟩
  rintro (_|i) hi
  · exact h
  · exact e i (Nat.lt_of_succ_lt_succ hi)
theorem two (i j : Z) : reach 2 (single i) (single j) := by
  have H : ∀ x y : Z, ∃ b : Z, link (single x) (single b) ∧ link (single b) (single y) := by decide
  obtain ⟨b,h,g⟩ := H i j
  exact step h (one g)

set_option maxHeartbeats 1500000 in
theorem three (a b : State) (good : a.1 ≠ 2 ∨ b.1 ≠ 1) : reach 3 a b := by
  have H : ∀ x y z : Z, x ≠ 2 ∨ y ≠ 1 → ∃ c d : State, link (x,0) c ∧ link c d ∧ link d (y,z) := by decide
  obtain ⟨c,d,h,g,e⟩ := H a.1 b.1 (b.2-a.2) good
  simpa [add] using (step h (step g (one e))).add a.2

theorem many (n : ℕ) (a b : State) (h : 3 ≤ n) (good : a.1 ≠ 2 ∨ b.1 ≠ 1) : reach n a b := by
  induction n,h using Nat.le_induction generalizing a with
  | base => exact three a b good
  | succ n hn ih =>
    have H : ∀ x : State, ∃ y : State, link x y ∧ y.1 ≠ 2 := by decide
    obtain ⟨c,hc,hy⟩ := H a
    exact step hc (ih c (Or.inl hy))

def path0 (n : ℕ) (a b : State) : ℕ → State :=
  if h : reach n a b then h.choose else fun _ => a

def path (n : ℕ) (a b : State) (i : ℕ) : State :=
  add (path0 n (a.1,0) (b.1,b.2-a.2) i) a.2

theorem path_spec {a b : State} {n : ℕ} (h : reach n a b) :
    path n a b 0 = a ∧ path n a b n = b ∧ ∀ i, i < n → link (path n a b i) (path n a b (i+1)) := by
  have H : reach n (a.1,0) (b.1,b.2-a.2) := by simpa [add,sub_eq_add_neg] using h.add (-a.2)
  unfold path path0
  rw [dif_pos H]
  obtain ⟨e,f,g⟩ := H.choose_spec
  exact ⟨by rw [e];simp [add],by rw [f];simp [add],fun i hi => link_add _ _ _ (g i hi)⟩

theorem path_nxt (n : ℕ) (a b : State) (i : ℕ) :
    path n (nxt a) (nxt b) i = nxt (path n a b i) := by
  simp [path,nxt,add,add_assoc]
end State

inductive Ink where
  | W | C | N
  deriving DecidableEq
open Ink
instance : Fintype Ink := ⟨{W,C,N},by intro x; cases x <;> simp⟩
def bill (w : Ink) : ℤ := if w = W then -2 else 1
def pair (x y : Ink) : Prop := (x = C ↔ y = C) ∧ ¬(x = W ∧ y = W)
def legal (x y z : Ink) : Prop :=
  (x = W ∧ y = W ∧ z = W) ∨ (x = C ∧ y = N ∧ z = N) ∨
  (x = N ∧ y = C ∧ z = N) ∨ (x = N ∧ y = N ∧ z = C)
instance (x y : Ink) : Decidable (pair x y) := by unfold pair;infer_instance
instance (x y z : Ink) : Decidable (legal x y z) := by unfold legal;infer_instance
theorem pair_symm {x y} (h : pair x y) : pair y x := ⟨h.1.symm,fun g => h.2 g.symm⟩

abbrev Pigment := Ink × ℤ
abbrev Trio (A : Type) := A × A × A
abbrev Tile := Trio Pigment

def edge (x y : Pigment) : Prop := pair x.1 y.1 ∧ x.2 + y.2 = 0
def face (x y z : Pigment) : Prop :=
  legal x.1 y.1 z.1 ∧ x.2 + y.2 + z.2 = bill x.1
instance (x y : Pigment) : Decidable (edge x y) := by unfold edge;infer_instance
instance (x y z : Pigment) : Decidable (face x y z) := by unfold face;infer_instance
theorem edge_symm {x y} (h : edge x y) : edge y x := ⟨pair_symm h.1, by rw [add_comm]; exact h.2⟩
theorem face_rot {x y z} (h : face x y z) : face y z x := by
  have H : ∀ a b c : Ink, legal a b c → legal b c a ∧ bill a = bill b := by decide
  obtain ⟨l,e⟩ := H _ _ _ h.1
  exact ⟨l,by rw [← e,← h.2];ring⟩

namespace State
def ink (a : State) : Ink :=
  if a.1 = 0 then if a.2 = 0 then W else N
  else if a.2 = 2 then N else if a.1 = 1 then W else C

def white : Trio Ink := (W,W,W)
def across : Trio Ink := (C,N,N)
def inside : Trio Ink := (N,C,N)
def outside : Trio Ink := (N,N,C)

def third {A : Type} (x y z : A) (k : Z) : A := if k = 0 then x else if k = 1 then y else z

/- Each entry gives the two triangles in a column (up first). -/
def picture (a b : State) : Trio Ink × Trio Ink :=
  if b.1 = 0 then
    if a.2 = b.2 then third (outside,white) (inside,inside) (white,outside) a.2
    else third (inside,inside) (white,outside) (outside,white) a.2
  else if b.1 = 2 then
    if a.2 = b.2 then third (outside,across) (white,across) (white,outside) a.2
    else third (inside,inside) (white,across) (white,across) a.2
  else
    if a.2 = b.2 then third (across,white) (across,white) (inside,inside) a.2
    else third (across,white) (across,outside) (outside,white) a.2

def total (a b : State) := bill (picture a b).1.1 + bill (picture a b).2.1

theorem picture_ok : ∀ a b : State, link a b →
    legal (picture a b).1.1 (picture a b).1.2.1 (picture a b).1.2.2 ∧
    legal (picture a b).2.1 (picture a b).2.2.1 (picture a b).2.2.2 ∧
    pair (picture a b).1.1 (ink a) ∧ (picture a b).2.1 = ink b ∧
    pair (picture a b).1.2.1 (picture a b).2.2.1 ∧
    pair (picture a b).2.2.2 (picture (nxt a) (nxt b)).1.2.2 ∧
    total a b + total (nxt a) (nxt b) + total (nxt (nxt a)) (nxt (nxt b)) = 0 := by
  decide

end State

/- A periodic pattern on the triangular lattice. Coordinates refer to a
   parallelogram containing an up and a down triangle. -/
abbrev Dir := Bool × Z
abbrev XY := Z × Z
abbrev Cell := Dir × XY
namespace Cell
def dirR (a : Dir) : Dir := (a.1,a.2+1)
def dirJ (a : Dir) : Dir := (!a.1,a.2)
def delta (a : Dir) : XY :=
  let d : Z := if a.1 then 1 else 2
  (if a.2 = 2 then d else 0, if a.2 = 0 then d else 0)
def R (p : Cell) : Cell := (dirR p.1,p.2)
def J (p : Cell) : Cell := (dirJ p.1,p.2 + delta p.1)
instance : Board Cell where
  r := R
  j := J
  r3 := by decide
  j2 := by decide
open State
def paint (p : Cell) : Pigment :=
  if p.1.1 then
    third
      (third (third (N,3) (N,0) (W,-3) p.2.1) (third (C,2) (C,-1) (N,-1) p.2.1) (third (W,1) (N,1) (W,-2) p.2.1) p.2.2)
      (third (third (C,-2) (N,1) (W,1) p.2.1) (third (N,-1) (N,2) (C,2) p.2.1) (third (W,-3) (N,0) (W,0) p.2.1) p.2.2)
      (third (third (N,0) (C,0) (W,0) p.2.1) (N,0) (third (W,0) (C,0) (W,0) p.2.1) p.2.2)
      p.1.2
  else
    third
      (third (third (N,-1) (W,-1) (N,2) p.2.1) (third (W,-3) (W,0) (N,3) p.2.1) (third (C,-2) (C,1) (N,1) p.2.1) p.2.2)
      (third (third (C,2) (W,-1) (N,-1) p.2.1) (third (W,1) (W,-2) (C,-2) p.2.1) (third (N,3) (N,0) (N,0) p.2.1) p.2.2)
      (third (third (N,0) (W,0) (C,0) p.2.1) (third (W,0) (W,0) (N,0) p.2.1) (third (N,0) (N,0) (C,0) p.2.1) p.2.2)
      p.1.2
def trace (p : Cell) : State :=
  if p.1.1 then
    third
      (third (third (1,1) (1,0) (1,2) p.2.1) (third (2,1) (2,0) (2,2) p.2.1) (third (0,1) (0,0) (0,2) p.2.1) p.2.2)
      (third (third (2,1) (1,1) (0,1) p.2.1) (third (1,0) (0,0) (2,0) p.2.1) (third (0,2) (2,2) (1,2) p.2.1) p.2.2)
      (third (third (1,0) (2,1) (0,2) p.2.1) (third (1,1) (2,2) (0,0) p.2.1) (third (1,2) (2,0) (0,1) p.2.1) p.2.2)
      p.1.2
  else
    third
      (third (third (1,1) (1,2) (1,0) p.2.1) (third (0,1) (0,2) (0,0) p.2.1) (third (2,0) (2,1) (2,2) p.2.1) p.2.2)
      (third (third (2,0) (0,1) (1,1) p.2.1) (third (0,2) (1,2) (2,1) p.2.1) (third (1,0) (2,2) (0,0) p.2.1) p.2.2)
      (third (third (1,0) (0,2) (2,0) p.2.1) (third (1,2) (0,1) (2,2) p.2.1) (third (1,1) (0,0) (2,1) p.2.1) p.2.2)
      p.1.2
theorem board_ok : ∀ p : Cell, face (paint p) (paint (r p)) (paint (r (r p))) ∧
    edge (paint p) (paint (j p)) := by decide
set_option maxHeartbeats 1200000 in
theorem section_ok : ∀ p : Cell, (paint (j p)).1 = ink (trace p) ∧
    trace (t p) = nxt (trace p) ∧ (paint p).2 + (paint (t p)).2 + (paint (t (t p))).2 = 0 := by decide
end Cell


structure Seams (D : Type) [Board D] [Flat D] where
  mark : D → Prop
  color : D → Z
  move : ∀ d, mark (t d) ↔ mark d
  rise : ∀ d, mark d → color (t d) = color d + 1
  side : ∀ d, mark d → mark (u d) → color (u d) = color d ∨ color (u d) = color d + 1
  once : ∀ d, mark d → ¬ mark (f d) ∧ ¬ mark (f (f d))
  forward : ∀ d a, mark d → ¬ mark (j (shift a d))
  cell : D → Cell
  spin : ∀ d, cell (r d) = r (cell d)
  jump : ∀ d, ¬ mark d → ¬ mark (j d) → cell (j d) = j (cell d)

namespace Seams
variable {D : Type} [Board D] [Flat D] (S : Seams D)
def Band (d : D) := ∃ a : ℤ, S.mark (shift a d)

theorem along (n : ℤ) (d : D) : S.mark (walk n d) ↔ S.mark d := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm,ww,w1,S.move,ih]
  | pred n ih =>
    rw [← S.move,← w1,← ww]
    simpa using ih

theorem bShift (a : ℤ) (d : D) : S.Band (shift a d) ↔ S.Band d := by
  constructor
  · rintro ⟨b,h⟩; exact ⟨b+a, by rw [ss]; exact h⟩
  · rintro ⟨b,h⟩; exact ⟨b-a, by rwa [← ss,sub_add_cancel]⟩
theorem bWalk (a : ℤ) (d : D) : S.Band (walk a d) ↔ S.Band d := by
  unfold Band; simp only [← ws,S.along]
@[simp] theorem bt (d : D) : S.Band (t d) ↔ S.Band d := by simpa using S.bWalk 1 d
@[simp] theorem bu (d : D) : S.Band (u d) ↔ S.Band d := by simpa using S.bShift 1 d

theorem sep {d : D} (h : S.Band d) : ¬ S.Band (f d) ∧ ¬ S.Band (f (f d)) ∧ ¬ S.Band (j d) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    apply (S.once _ ((S.along (b-a) _).2 ha)).1
    rw [fw,fs,← ws,S.along,← ss,sub_add_cancel]; exact hb
  · rintro ⟨b,hb⟩
    apply (S.once _ ((S.along b _).2 ha)).2
    simp only [fw,fs,← ws,S.along]
    rw [← ss,← ss,show -a+b+a = b by omega];exact hb
  · rintro ⟨b,hb⟩
    have ju' (v : D) : j (u v) = shift (-1) (j v) := by
      apply (Y (D:=D)).injective
      change u _ = u _
      rw [← s1 (shift _ _),← ss]
      simp only [u,j2,r3,show (1:ℤ) + -1 = 0 by decide,s0]
    have jshift (n : ℤ) (v : D) : j (shift n v) = shift (-n) (j v) := by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [add_comm, ss,s1,ju',ih,← ss,neg_add]
      | pred n ih =>
        have e : u (shift (-(n:ℤ)-1) v) = shift (-(n:ℤ)) v := by
          rw [← s1,← ss];congr 1;omega
        rw [← e,ju'] at ih
        rw [← show shift 1 (shift (-1) (j (shift (-(n:ℤ)-1) v))) = j (shift (-(n:ℤ)-1) v) by rw [← ss,show (1:ℤ) + -1 = 0 by decide,s0], ih,← ss]
        congr 1;omega
    apply S.forward _ (-b-a) ha
    rw [← ss, sub_add_cancel,jshift,neg_neg];exact hb

end Seams

section
variable {D : Type} [Board D]
@[simp] theorem qq (d : D) : q (q d) = d := by simp only [q,u,j2,r3]
theorem qt (d : D) : q (t (q (t d))) = d := by
  simp only [t,q,u,f,j2,r3]
end

namespace Seams
variable {D : Type} [Board D] [Flat D] (S : Seams D)
@[simp] theorem bq (d : D) : S.Band (q d) ↔ S.Band (j d) := by
  rw [← S.bu (q d)]
  simp only [q,u,j2,r3]

theorem bf2 (d : D) : S.Band (r (r d)) ↔ S.Band (f (f d)) := by
  rw [← S.bt (r (r d))]
  simp only [t,f,g,j2,r3]

theorem separate {d : D} (h : S.Band d) :
    ¬ S.Band (r d) ∧ ¬ S.Band (r (r d)) ∧ ¬ S.Band (q d) ∧
    ¬ S.Band (q (r d)) ∧ ¬ S.Band (q (r (r d))) := by
  refine ⟨fun e => ?_,fun e => (S.sep h).2.1 ((S.bf2 _).mp e),?_,?_,?_⟩
  · exact (S.sep e).2.1 (by simpa only [t,fj] using (S.bt _).mpr h)
  · rw [S.bq]; exact (S.sep h).2.2
  · rw [S.bq]
    intro e
    have K : t (j (r d)) = u (f d) := by rw [← ft];simp only [t,j2,fj]
    exact (S.sep h).1 ((S.bu _).mp (K ▸ (S.bt _).mpr e))
  · rw [S.bq,jr2]
    exact fun e => (S.sep e).1 (by simpa)
end Seams

namespace Seams
variable {D : Type} [Board D] [Flat D] (S : Seams D)
open State
theorem inBand {d : D} (h : S.mark d) : S.Band d := ⟨0,by simpa⟩
theorem cross {d : D} (h : ¬ S.Band d) (k : ¬ S.Band (q d)) :
    S.cell (j d) = j (S.cell d) := by
  rw [S.bq] at k
  exact S.jump d (fun a => h (S.inBand a)) (fun a => k (S.inBand a))

theorem cellStep {d : D} (h : S.Band d) : S.cell (t d) = t (S.cell d) := by
  have hh := S.separate h
  have e : r (j (r d)) = r (r (q d)) := by rw [rq]
  have h1 : ¬ S.Band (r (j (r d))) := by
    rw [← rq2] at e
    rw [e,← S.bq]
    exact (S.separate ((S.bt _).mpr h)).2.2.2.2
  have h2 : ¬ S.Band (q (r (j (r d)))) := by
    rw [S.bq,e,← rq2,j2]; exact (S.separate ((S.bt _).mpr h)).2.1
  simp only [t,f,j2,S.spin,S.cross h1 h2,S.cross hh.1 hh.2.2.2.1]

def pin (d : D) := S.mark d ∨ ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ¬ S.mark (shift i d)
theorem pin_t (d : D) : S.pin (t d) ↔ S.pin d := by simp only [pin,st,S.move]

def initial (d : D) : State :=
  if S.mark d then single (S.color d) else Cell.trace (S.cell d)

theorem initial_t {d : D} (h : S.Band d) : S.initial (t d) = nxt (S.initial d) := by
  by_cases hm : S.mark d
  · rw [initial,if_pos ((S.move d).mpr hm),initial,if_pos hm,S.rise d hm];rfl
  · rw [initial,if_neg (mt (S.move d).mp hm),initial,if_neg hm,S.cellStep h]
    exact (Cell.section_ok _).2.1

def Gap (d : D) (n : ℕ) := 0 < n ∧ n ≤ 5 ∧ S.pin d ∧ S.pin (shift n d) ∧
  ∀ i : ℕ, 0 < i → i < n → ¬ S.pin (shift i d)

theorem pin_dist {d : D} (h : S.pin d) (hm : ¬ S.mark d) (i : ℤ)
    (a : -2 ≤ i) (b : i ≤ 2) : ¬ S.mark (shift i d) :=
  h.resolve_left hm i a b

theorem pin_next {d : D} {n : ℕ} (h : S.Gap d n) (hn : 1 < n)
    (hd : ¬ S.mark d) : S.mark (shift 3 d) ∧ n ≤ 3 := by
  obtain ⟨_,_,l,_,g⟩ := h
  have hn' : ¬ S.pin (shift 1 d) := g 1 (by decide) hn
  unfold pin at hn'
  push Not at hn'
  obtain ⟨_,i,hi,hi',e⟩ := hn'
  rw [← ss] at e
  have hi2 : i + 1 = 3 := by
    by_contra hn''
    exact S.pin_dist l hd (i+1) (by omega) (by omega) e
  rw [hi2] at e
  exact ⟨e,le_of_not_gt (fun a => g 3 (by decide) a (Or.inl e))⟩

theorem pin_prev {d : D} {n : ℕ} (h : S.Gap d n) (hn : 1 < n)
    (hd : ¬ S.mark (shift n d)) : S.mark (shift ((n:ℤ)-3) d) ∧ n ≤ 3 := by
  obtain ⟨_,_,l,r',g⟩ := h
  have hn' := g (n-1) (by omega) (by omega)
  unfold pin at hn'
  push Not at hn'
  obtain ⟨_,i,hi,hi',e⟩ := hn'
  rw [← ss] at e
  have hi2 : i + ((n-1:ℕ):ℤ) = n-3 := by
    by_contra hn''
    apply S.pin_dist r' hd (i-1) (by omega) (by omega)
    rw [← ss,show i-1+n = i+((n-1:ℕ):ℤ) by omega];exact e
  rw [hi2] at e
  refine ⟨e,le_of_not_gt fun a => g (n-3) (by omega) (by omega) (Or.inl ?_)⟩
  simpa [Nat.cast_sub (show 3 ≤ n by omega)] using e

theorem gap_path {d : D} {n : ℕ} (h : S.Gap d n) (hn : 1 < n) :
    reach n (S.initial d) (S.initial (shift n d)) := by
  by_cases hd : S.mark d
  · rw [initial,if_pos hd]
    by_cases he : S.mark (shift n d)
    · rw [initial,if_pos he]
      rcases eq_or_lt_of_le (show 2 ≤ n by omega) with e|e
      · subst n;exact two _ _
      · exact many n _ _ e (Or.inl (show (0:Z) ≠ 2 by decide))
    · obtain ⟨a,b⟩ := S.pin_prev h hn he
      have h3 : 3 ≤ n := by
        by_contra hh
        exact S.pin_dist h.2.2.2.1 he (-n) (by omega) (by omega) (by rw [← ss,neg_add_cancel,s0];exact hd)
      exact many n _ _ h3 (Or.inl (show (0:Z) ≠ 2 by decide))
  · obtain ⟨a,b⟩ := S.pin_next h hn hd
    have e : n = 3 := by
      by_contra hh
      by_cases he : S.mark (shift n d)
      · exact S.pin_dist h.2.2.1 hd n (by omega) (by omega) he
      · exact S.pin_dist h.2.2.1 hd (n-3) (by omega) (by omega) (S.pin_prev h hn he).1
    subst n
    unfold initial;rw [if_pos (show S.mark (shift ((3:ℕ):ℤ) d) from a)]
    exact three _ _ (Or.inr (show (0:Z) ≠ 1 by decide))

/- Pinned lines occur at least once in every five consecutive levels. -/
theorem close (d : D) : ∃ z : ℤ, -2 ≤ z ∧ z ≤ 2 ∧ S.pin (shift z d) := by
  by_cases h : S.pin d
  · exact ⟨0,by decide,by decide,by simpa⟩
  unfold pin at h
  push Not at h
  obtain ⟨_,z,l,r',hm⟩ := h
  exact ⟨z,l,r',Or.inl hm⟩

theorem above (d : D) : ∃ n : ℕ, S.pin (shift n d) := by
  obtain ⟨z,l,r',h⟩ := S.close (shift 2 d)
  exact ⟨(z+2).toNat,by rw [Int.toNat_of_nonneg (by omega),ss];exact h⟩
theorem below (d : D) : ∃ n : ℕ, S.pin (shift (-n) d) := by
  obtain ⟨z,l,r',h⟩ := S.close (shift (-2) d)
  exact ⟨(2-z).toNat,by rw [Int.toNat_of_nonneg (by omega),show -(2-z) = z + -2 by omega,ss];exact h⟩

def hi (d : D) := Nat.find (S.above d)
def lo (d : D) := Nat.find (S.below d)

theorem span (d : D) : ∃ x : D, ∃ n i : ℕ, S.Gap x n ∧ i < n ∧ d = shift i x := by
  let i := S.lo d
  let k := S.hi (shift 1 d)
  let x := shift (-i) d
  have e : d = shift i x := by unfold x;rw [← ss,add_neg_cancel,s0]
  have h : S.pin x := Nat.find_spec (S.below d)
  have g : S.pin (shift k (shift 1 d)) := Nat.find_spec (S.above (shift 1 d))
  have aux : ∀ m : ℕ, 0 < m → m < i+k+1 → ¬ S.pin (shift m x) := by
    intro m hm hm' p
    by_cases H : m ≤ i
    · apply Nat.find_min (S.below d) (show i-m < i by omega)
      unfold x at p;rw [← ss] at p
      rw [show -((i-m:ℕ):ℤ) = m + -(i:ℤ) by omega];exact p
    · apply Nat.find_min (S.above (shift 1 d)) (show m-i-1 < k by omega)
      unfold x at p;rw [← ss] at p
      rw [← ss,show ((m-i-1:ℕ):ℤ) + 1 = m + -(i:ℤ) by omega];exact p
  refine ⟨x,i+k+1,i,⟨by omega,?_,h,?_,aux⟩,by omega,e⟩
  · obtain ⟨z,l,r',p⟩ := S.close (shift 3 x)
    by_contra! hh
    apply aux (z+3).toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega),ss];exact p
  · unfold x
    rw [← ss,show ((i+k+1:ℕ):ℤ) + -↑i = k + 1 by omega,ss];exact g

theorem hi_t (d : D) : S.hi (t d) = S.hi d := by
  apply Nat.find_congr (Nat.find_spec (S.above (t d)))
  all_goals simp only [st,S.pin_t,implies_true,true_implies]
theorem lo_t (d : D) : S.lo (t d) = S.lo d := by
  apply Nat.find_congr (Nat.find_spec (S.below (t d)))
  all_goals simp only [st,S.pin_t,implies_true,true_implies]

def line (d : D) : State :=
  if S.pin d then S.initial d else
    path (S.lo d + S.hi d) (S.initial (shift (-S.lo d) d))
      (S.initial (shift (S.hi d) d)) (S.lo d)

theorem line_t {d : D} (h : S.Band d) : S.line (t d) = nxt (S.line d) := by
  simp only [line,S.pin_t,S.lo_t,S.hi_t,st,S.initial_t h,
    S.initial_t ((S.bShift _ _).mpr h),path_nxt]
  split <;> rfl

theorem line_in {d : D} {n : ℕ} (h : S.Gap d n) (hn : 1 < n) (i : ℕ) (hi' : i ≤ n) :
    S.line (shift i d) = path n (S.initial d) (S.initial (shift n d)) i := by
  obtain ⟨a,b,_⟩ := path_spec (S.gap_path h hn)
  rcases eq_or_ne i 0 with rfl|hi
  · simpa [line,h.2.2.1] using a.symm
  rcases eq_or_lt_of_le hi' with rfl|hi'
  · rw [line,if_pos h.2.2.2.1,b]
  have l : S.lo (shift i d) = i := by
    apply le_antisymm
    · exact Nat.find_min' (S.below _) (by rw [← ss,neg_add_cancel,s0];exact h.2.2.1)
    · by_contra! e
      have H := Nat.find_spec (S.below (shift i d))
      change S.pin (shift (-S.lo _) (shift i d)) at H
      apply h.2.2.2.2 (i-S.lo (shift i d)) (by omega) (by omega)
      rw [← ss] at H
      rw [show ((i-S.lo (shift i d):ℕ):ℤ) = -↑(S.lo (shift i d)) + i by omega];exact H
  have g : S.hi (shift i d) = n-i := by
    apply le_antisymm
    · apply Nat.find_min' (S.above _)
      rw [← ss,show ((n-i:ℕ):ℤ)+i = n by omega];exact h.2.2.2.1
    · by_contra! e
      have H := Nat.find_spec (S.above (shift i d))
      change S.pin (shift (S.hi _) (shift i d)) at H
      apply h.2.2.2.2 (S.hi (shift i d)+i) (by omega) (by omega)
      rw [Nat.cast_add,ss];exact H
  rw [line,if_neg (h.2.2.2.2 i (by omega) hi'),l,g,show i+(n-i)=n by omega,← ss,
    neg_add_cancel,s0,← ss,show ((n-i:ℕ):ℤ)+i = n by omega]

def bare (d : D) := S.pin d ∧ ¬ S.mark d
def keep (d : D) := S.bare d ∧ S.bare (u d)
theorem bare_t (d : D) : S.bare (t d) ↔ S.bare d := by simp only [bare,S.pin_t,S.move]
theorem keep_t (d : D) : S.keep (t d) ↔ S.keep d := by simp only [keep,← tu,S.bare_t]
theorem active {d : D} (h : ¬ S.keep d) : S.Band d := by
  have H : ∀ e, ¬ S.Band e → S.bare e :=
    fun e he => ⟨Or.inr (fun i _ _ a => he ⟨i,a⟩),fun a => he (S.inBand a)⟩
  exact of_not_not fun hn => h ⟨H d hn,H _ (by simpa)⟩

theorem adjacent {d : D} (h : ¬ S.keep d) : link (S.line d) (S.line (u d)) := by
  obtain ⟨x,n,i,hg,hi,rfl⟩ := S.span d
  by_cases hn : 1 < n
  · rw [← s1,← ss,show 1+(i:ℤ) = (↑(i+1:ℕ):ℤ) by omega,S.line_in hg hn _ (by omega),S.line_in hg hn _ (by omega)]
    exact (path_spec (S.gap_path hg hn)).2.2 i hi
  have e : n = 1 := by omega
  have e' : i = 0 := by omega
  subst n;subst i
  have h1 := hg.2.2.1
  have h2 : S.pin (u x) := by simpa using hg.2.2.2.1
  simp only [Nat.cast_zero,s0,keep,bare] at h ⊢
  have hm : S.mark x ∧ S.mark (u x) := by
    by_cases k : S.mark x
    · refine ⟨k,of_not_not fun a => S.pin_dist h2 a (-1) (by decide) (by decide) ?_⟩
      rw [← s1,← ss,show (-1:ℤ) + 1 = 0 by decide,s0];exact k
    · exact False.elim (h ⟨⟨h1,k⟩,h2,by simpa using S.pin_dist h1 k 1 (by decide) (by decide)⟩)
  rw [line,if_pos h1,line,if_pos h2,initial,if_pos hm.1,initial,if_pos hm.2]
  exact Or.inl ⟨rfl,rfl,S.side _ hm.1 hm.2⟩

def base (d : D) := Cell.paint (S.cell d)
def flux (d : D) := if S.bare d then (S.base d).2 else 0

theorem flux_sum {d : D} (h : S.Band d) :
    S.flux d + S.flux (t d) + S.flux (t (t d)) = 0 := by
  simp only [flux,S.bare_t,base,S.cellStep h,S.cellStep ((S.bt d).mpr h)]
  split
  · exact (Cell.section_ok _).2.2
  · decide

def charge (d : D) := total (S.line d) (S.line (u d)) - S.flux d + S.flux (u d)
def current (d : D) :=
  if (S.line d).2 = 0 then 0 else if (S.line d).2 = 1 then S.charge d else -S.charge (t d)

theorem conservation {d : D} (h : ¬ S.keep d) :
    S.current (t d) = S.current d + S.charge (t d) := by
  have g := S.active h
  have gu := (S.bu _).mpr g
  have z : S.charge d + S.charge (t d) + S.charge (t (t d)) = 0 := by
    have a := (picture_ok _ _ (S.adjacent h)).2.2.2.2.2.2
    have b := S.flux_sum g
    have c := S.flux_sum gu
    simp only [charge,← tu,S.line_t g,S.line_t ((S.bt _).mpr g),S.line_t gu,S.line_t ((S.bt _).mpr gu)]
    omega
  unfold current
  rw [S.line_t g]
  simp only [nxt,add]
  have step (x : Z) (a b c : ℤ) (h : a+b+c=0) :
      (if x+1 = 0 then 0 else if x+1 = 1 then b else -c) =
        (if x = 0 then 0 else if x = 1 then a else -b) + b := by
    have cases3 : ∀ k : Z, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases cases3 x with rfl|rfl|rfl
    · rw [if_neg (by decide),if_pos (by decide),if_pos rfl];omega
    · rw [if_neg (by decide),if_neg (by decide),if_neg (by decide),if_pos rfl];omega
    · rw [if_pos (by decide),if_neg (by decide),if_neg (by decide)];omega
  exact step _ _ _ _ z

def stamp (d : D) : Tile := (S.base d,S.base (r d),S.base (r (r d)))
def layout (d : D) : Tile × Tile :=
  if S.keep d then (S.stamp d,S.stamp (q d)) else
  let w := picture (S.line d) (S.line (u d))
  let a := S.flux d
  let b := S.flux (u d)
  let c := S.current d
  let v := bill w.2.1 + b - c
  (((w.1.1,a),(w.1.2.1,-v),(w.1.2.2,S.charge d - c)),
   ((w.2.1,-b),(w.2.2.1,v),(w.2.2.2,c)))

theorem base_face (d : D) : face (S.base d) (S.base (r d)) (S.base (r (r d))) := by
  simp only [base,S.spin];exact (Cell.board_ok _).1
theorem base_edge {d : D} (h : ¬ S.mark d) (g : ¬ S.mark (j d)) :
    edge (S.base d) (S.base (j d)) := by
  simp only [base,S.jump d h g];exact (Cell.board_ok _).2

theorem xbase {d : D} (h : ¬ S.Band d) (g : ¬ S.Band (q d)) :
    edge (S.base d) (S.base (j d)) :=
  by rw [S.bq] at g;exact S.base_edge (mt (S.inBand) h) (mt (S.inBand) g)

theorem at_bare {d : D} (g : S.Band d) (h : S.bare d) :
    pair (S.base d).1 (ink (S.line d)) ∧ (S.base (j d)).1 = ink (S.line d) ∧
    (S.base d).2 = S.flux d ∧ (S.base (j d)).2 = - S.flux d := by
  have n := (S.sep g).2.2
  have J := S.jump d h.2 (mt (S.inBand) n)
  have e := S.base_edge h.2 (mt (S.inBand) n)
  have c : (S.base (j d)).1 = ink (S.line d) := by
    rw [line,if_pos h.1,initial,if_neg h.2,base,J]
    exact (Cell.section_ok _).1
  rw [← c,flux,if_pos h]
  exact ⟨e.1,rfl,rfl,by have := e.2;omega⟩

theorem within {d : D} (g : S.Band d) :
    face (S.layout d).1.1 (S.layout d).1.2.1 (S.layout d).1.2.2 ∧
    face (S.layout d).2.1 (S.layout d).2.2.1 (S.layout d).2.2.2 ∧
    edge (S.layout d).1.2.1 (S.layout d).2.2.1 ∧
    edge (S.layout d).2.2.2 (S.layout (t d)).1.2.2 ∧
    pair (S.layout d).1.1.1 (ink (S.line d)) ∧
    (S.layout d).2.1.1 = ink (S.line (u d)) ∧
    (S.layout d).1.1.2 = S.flux d ∧ (S.layout d).2.1.2 = - S.flux (u d) := by
  by_cases h : S.keep d
  · have a := S.at_bare g h.1
    have b := S.at_bare ((S.bu _).mpr g) h.2
    have e := S.separate g
    have k := S.separate ((S.bt _).mpr g)
    rw [layout,if_pos h,layout,if_pos ((S.keep_t _).mpr h)]
    refine ⟨S.base_face _,S.base_face _,?_,?_,a.1,b.2.1,a.2.2.1,b.2.2.2⟩
    · change edge (S.base (r d)) (S.base (r (q d)))
      rw [rq];exact S.xbase e.1 e.2.2.2.1
    · change edge (S.base (r (r (q d)))) (S.base (r (r (t d))))
      rw [← rq2]; exact edge_symm (S.xbase k.2.1 k.2.2.2.2)
  · obtain ⟨a,b,c,e,k,l,_⟩ := picture_ok _ _ (S.adjacent h)
    simp only [layout, S.keep_t,if_neg h]
    refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨k,?_⟩,⟨?_,?_⟩,c,e,trivial,trivial⟩
    · unfold charge total;ring
    · ring
    · ring
    · rw [← tu,S.line_t g,S.line_t ((S.bu _).mpr g)];exact l
    · rw [S.conservation h];ring

def Coat (d : D) := S.Band d ∨ S.Band (q d)
theorem mono {d : D} (h : S.Coat d) : ¬ S.Coat (r d) ∧ ¬ S.Coat (r (r d)) := by
  rcases h with h|h
  · obtain ⟨a,b,_,c,e⟩ := S.separate h
    exact ⟨not_or.mpr ⟨a,c⟩,not_or.mpr ⟨b,e⟩⟩
  · obtain ⟨a,_,_,c,_⟩ := S.separate h
    obtain ⟨_,b,_,_,e⟩ := S.separate ((S.bt _).mpr h)
    rw [rq] at a c
    rw [S.bq,j2] at c
    rw [S.bq,rq2,qq] at e
    rw [← show j (r (r d)) = r (r (t (q d))) by apply ji;rw [j2,rq2,qq]] at b
    exact ⟨not_or.mpr ⟨c,by rwa [S.bq]⟩,not_or.mpr ⟨e,by rwa [S.bq]⟩⟩

def coating (d : D) : Option Tile :=
  if ¬ S.keep d then some (S.layout d).1
  else if ¬ S.keep (q d) then some (S.layout (q d)).2
  else none
def decorate (d : D) : Pigment :=
  match S.coating d, S.coating (r d), S.coating (r (r d)) with
  | some w, _, _ => w.1
  | _, some w, _ => w.2.2
  | _, _, some w => w.2.1
  | _, _, _ => S.base d

def view (d : D) : Tile := (S.decorate d,S.decorate (r d),S.decorate (r (r d)))

theorem no_over {d : D} (h : ¬ S.Coat d) : S.coating d = none := by
  have H := not_or.mp h
  have a : S.keep d := Classical.byContradiction fun k => H.1 (S.active k)
  have b : S.keep (q d) := Classical.byContradiction fun k => H.2 (S.active k)
  simp [coating,a,b]
theorem horizontal {d : D} (h : S.Coat d) :
    S.view d = (S.coating d).getD (S.stamp d) := by
  obtain ⟨a,b⟩ := S.mono h
  simp only [view,decorate,r3,S.no_over a,S.no_over b]
  cases S.coating d <;> rfl

theorem up {d : D} (h : S.Band d) : S.view d = (S.layout d).1 := by
  have e : S.keep (q d) := Classical.byContradiction fun k => (S.separate h).2.2.1 (S.active k)
  rw [S.horizontal (Or.inl h)]
  by_cases g : S.keep d <;> simp [coating,g,e,layout]

theorem down {d : D} (h : S.Band d) : S.view (q d) = (S.layout d).2 := by
  have e : S.keep (q d) := Classical.byContradiction fun k => (S.separate h).2.2.1 (S.active k)
  rw [S.horizontal (Or.inr (by rwa [qq]))]
  by_cases g : S.keep d <;> simp [coating,g,e,layout]

theorem cover {d : D} (h : S.Band d) :
    face (S.decorate d) (S.decorate (r d)) (S.decorate (r (r d))) ∧
    face (S.decorate (q d)) (S.decorate (r (q d))) (S.decorate (r (r (q d)))) ∧
    edge (S.decorate (r d)) (S.decorate (r (q d))) ∧
    edge (S.decorate (r (r (q d)))) (S.decorate (r (r (t d)))) ∧
    edge (S.decorate (q d)) (S.decorate (u d)) := by
  have a := S.within h
  have b := S.within ((S.bu _).mpr h)
  rw [← S.up h, ← S.down h,← S.up ((S.bt _).mpr h)] at a
  rw [← S.up ((S.bu _).mpr h)] at b
  obtain ⟨p,l,m,k,_,e,_,c⟩ := a
  refine ⟨p,l,m,k,?_,?_⟩
  · change pair (S.view (q d)).1.1 (S.view (u d)).1.1
    rw [e];exact pair_symm b.2.2.2.2.1
  · change (S.view (q d)).1.2 + (S.view (u d)).1.2 = 0
    rw [c,b.2.2.2.2.2.2.1,neg_add_cancel]

def ok (d : D) := face (S.decorate d) (S.decorate (r d)) (S.decorate (r (r d))) ∧
  edge (S.decorate d) (S.decorate (j d))

theorem solve_step {d : D} (h : S.Coat d) : S.ok d ∧ S.ok (r d) ∧ S.ok (r (r d)) := by
  simp only [ok,r3]
  rcases h with h|h
  · have v : S.Band (q (j d)) := by rwa [S.bq,j2]
    have w : S.Band (j (t (j d))) := by
      rw [← S.bt,tb,j2];exact h
    obtain ⟨a,_,b,_,_⟩ := S.cover h
    have e := (S.cover v).2.2.2.2
    rw [qq,show u (q (j d)) = d by rw [← jq,qq,j2]] at e
    have k := (S.cover w).2.2.2.1
    rw [tb,j2,← rq2,tb,j2] at k
    exact ⟨⟨a,edge_symm e⟩,⟨face_rot a,by rw [← rq];exact b⟩,face_rot (face_rot a),edge_symm k⟩
  · obtain ⟨_,a,b,c,e⟩ := S.cover h
    rw [qq] at a b c e
    rw [rq] at b
    rw [← jq,qq] at e
    exact ⟨⟨a,e⟩,⟨face_rot a,edge_symm b⟩,face_rot (face_rot a),
      by rw [show j (r (r d)) = r (r (t (q d))) by apply ji;rw [j2,rq2,qq]];exact c⟩

theorem solve (d : D) : S.ok d := by
  by_cases h : S.Coat d
  · exact (S.solve_step h).1
  by_cases g : S.Coat (r d)
  · simpa only [r3] using (S.solve_step g).2.2
  by_cases a : S.Coat (r (r d))
  · simpa only [r3] using (S.solve_step a).2.1
  have H : S.view d = S.stamp d := by
    simp only [view,decorate,r3,S.no_over h,S.no_over g,S.no_over a];rfl
  have F := S.base_face d
  have E := S.xbase (not_or.mp h).1 (not_or.mp h).2
  have b : ¬ S.Coat (j d) := by simpa [Coat,or_comm] using h
  change face (S.view d).1 (S.view d).2.1 (S.view d).2.2 ∧ edge (S.view d).1 (S.decorate (j d))
  rw [H]
  refine ⟨F,?_⟩
  have alt : S.ok (j d) → edge (S.stamp d).1 (S.decorate (j d)) := by
    rintro ⟨_,k⟩
    rw [j2] at k
    rw [← H];exact edge_symm k
  by_cases c : S.Coat (r (j d))
  · apply alt;simpa only [r3] using (S.solve_step c).2.2
  by_cases m : S.Coat (r (r (j d)))
  · apply alt;simpa only [r3] using (S.solve_step m).2.1
  have J : S.decorate (j d) = S.base (j d) := by
    simp only [decorate,S.no_over b,S.no_over c,S.no_over m]
  rw [J];exact E

end Seams

/- Pass to ultrafilters avoiding uniformly small sets. Finite observations
   there can always be made back on the original darts. -/
open Filter Topology
def Observed {X : Type} [TopologicalSpace X] {A : Type} (p : X → A) :=
  ∀ x, ∀ᶠ y in 𝓝 x, p y = p x

structure World (D : Type) [Board D] where
  large : Filter D
  rot : Tendsto r large large
  rev : Tendsto j large large
  flat : ∀ᶠ d in large, f (f (f (f (f (f d))))) = d

namespace World
variable {D : Type} [Board D] (B : World D)
def sky := {x : Ultrafilter D | (x : Filter D) ≤ B.large}
abbrev Star := ↥B.sky

instance : CompactSpace B.Star := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have E : B.sky = ⋂ s ∈ B.large.sets, {x : Ultrafilter D | s ∈ x} := by
    ext x
    simp only [sky,Set.mem_setOf_eq,Set.mem_iInter]
    rfl
  rw [E]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => ultrafilter_isClosed_basic _

def push (m : D → D) (h : Tendsto m B.large B.large) (x : B.Star) : B.Star :=
  ⟨x.val.map m, by
    change (x.val.map m : Filter D) ≤ B.large
    rw [Ultrafilter.coe_map]
    exact (Filter.map_mono (show (x.val : Filter D) ≤ B.large from x.property)).trans h⟩

theorem push_cont (m : D → D) (h : Tendsto m B.large B.large) : Continuous (B.push m h) := by
  have c : Continuous (Ultrafilter.map m) := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨s,rfl⟩
    exact ultrafilter_isOpen_basic (m ⁻¹' s)
  exact (c.comp continuous_subtype_val).subtype_mk _

instance : Board B.Star where
  r := B.push r B.rot
  j := B.push j B.rev
  r3 x := by
    apply Subtype.ext
    simp only [push, Ultrafilter.map_map,show (r : D → D) ∘ r ∘ r = id by ext;simp,
      Ultrafilter.map_id]
  j2 x := by
    apply Subtype.ext
    simp only [push, Ultrafilter.map_map,show (j : D → D) ∘ j = id by ext;simp,
      Ultrafilter.map_id]

@[simp] theorem vr (x : B.Star) : (r x).val = x.val.map r := rfl
@[simp] theorem vj (x : B.Star) : (j x).val = x.val.map j := rfl
@[simp] theorem vf (x : B.Star) : (f x).val = x.val.map f := by
  rw [f,vr,vj,Ultrafilter.map_map];rfl

theorem eventually {P : D → Prop} (x : B.Star) (h : ∀ᶠ d in B.large, P d) :
    ∀ᶠ d in (x.val : Filter D), P d := h.filter_mono x.property

instance : Flat B.Star where
  f6 x := by
    apply Subtype.ext
    simp only [vf,Ultrafilter.map_map]
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map,← Filter.map_id (f := (x.val : Filter D))]
    exact Filter.map_congr (B.eventually x B.flat)

theorem back {P : D → Prop} (h : ∀ x : B.Star, ∀ᶠ d in (x.val : Filter D), P d) :
    ∀ᶠ d in B.large, P d := by
  by_contra hn
  have hf : ∃ᶠ d in B.large, ¬ P d := fun g => hn (g.mono fun _ z => of_not_not z)
  haveI e := frequently_iff_neBot.mp hf
  let u := Ultrafilter.of (B.large ⊓ 𝓟 {d | ¬ P d})
  have a : (u : Filter D) ≤ B.large ⊓ 𝓟 {d | ¬ P d} := Ultrafilter.of_le _
  have b : ∀ᶠ d in (u : Filter D), ¬ P d := le_principal_iff.mp (a.trans inf_le_right)
  exact (b.and (h ⟨u,a.trans inf_le_left⟩)).exists.elim fun _ k => k.1 k.2

theorem concentration {A : Type} [Finite A] (m : D → A) (x : B.Star) :
    ∃ a, ∀ᶠ d in (x.val : Filter D), m d = a := by
  by_contra! h
  have e : ∀ᶠ d in (x.val : Filter D), ∀ a, m d ≠ a :=
    eventually_all.mpr h
  exact e.exists.elim fun _ p => p _ rfl

def read {A : Type} [Finite A] (m : D → A) (x : B.Star) := (B.concentration m x).choose
theorem reads {A : Type} [Finite A] (m : D → A) (x : B.Star) :
    ∀ᶠ d in (x.val : Filter D), m d = B.read m x := (B.concentration m x).choose_spec

theorem read_obs {A : Type} [Finite A] (m : D → A) : Observed (B.read m) := by
  intro x
  have h := (ultrafilter_isOpen_basic {d | m d = B.read m x}).preimage
    (continuous_subtype_val (p := fun y => y ∈ B.sky))
  apply Filter.Eventually.mono (h.mem_nhds (x := x) (B.reads m x))
  intro y hy
  exact ((B.reads m y).and (show ∀ᶠ d in (y.val : Filter D), m d = B.read m x from hy)).exists.elim
    fun _ p => p.1.symm.trans p.2

theorem realize {A : Type} [Nonempty A] {p : B.Star → A} (h : Observed p) :
    ∃ m : D → A, (Set.range m).Finite ∧ ∀ x : B.Star, ∀ᶠ d in (x.val : Filter D), m d = p x := by
  have loc (x : B.Star) : ∃ s : Set D, s ∈ x.val ∧ ∀ y : B.Star, s ∈ y.val → p y = p x := by
    have a := h x
    rw [nhds_subtype] at a
    obtain ⟨t,g,e⟩ := Filter.mem_comap.mp a
    obtain ⟨_,⟨s,rfl⟩,l,k⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp g
    exact ⟨s,l,fun y u => e (show y.val ∈ t from k u)⟩
  choose s l e using loc
  let N (x : B.Star) := {y : B.Star | s x ∈ y.val}
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover N
    (fun x => (ultrafilter_isOpen_basic (s x)).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,l x⟩)
  let q (d : D) := ∃ i : ↥t, d ∈ s i.val
  let c := Classical.arbitrary A
  let m (d : D) := if a : q d then p a.choose.val else c
  refine ⟨m,Set.Finite.subset ((Set.finite_range (fun i : ↥t => p i.val)).insert c) ?_,?_⟩
  · rintro _ ⟨d,rfl⟩
    unfold m
    split
    · exact Set.mem_insert_of_mem _ ⟨_,rfl⟩
    · exact Set.mem_insert _ _
  intro x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨it,ix⟩ := Set.mem_iUnion.mp hi
  have allx : ∀ᶠ d in (x.val : Filter D), ∀ k : ↥t, d ∈ s k.val → s k.val ∈ x.val := by
    apply eventually_all.mpr
    intro k
    by_cases a : s k.val ∈ x.val
    · exact Eventually.of_forall fun _ _ => a
    exact (show ∀ᶠ d in (x.val : Filter D), d ∉ s k.val from
      Ultrafilter.compl_mem_iff_notMem.mpr a).mono fun _ g z => False.elim (g z)
  filter_upwards [allx,show ∀ᶠ d in (x.val : Filter D), d ∈ s i from ix] with d a b
  have k : q d := ⟨⟨i,it⟩,b⟩
  unfold m
  rw [dif_pos k];exact (e _ x (a k.choose k.choose_spec)).symm

end World

section
variable {D : Type} [Board D] [Flat D] [TopologicalSpace D]
variable (S : Seams D)
theorem observed_solution (R : Continuous (r : D → D)) (J : Continuous (j : D → D))
    (M : Observed S.mark) (C : Observed S.color) (P : Observed S.cell) : Observed S.decorate := by
  have ct : Continuous (t : D → D) := by unfold t f; fun_prop
  have cu : Continuous (u : D → D) := by unfold u; fun_prop
  have cq : Continuous (q : D → D) := J.comp cu
  have cs (a : ℤ) : Continuous (shift a (D:=D)) := by
    have cy : Continuous (Y.symm : D → D) := by
      change Continuous (fun d : D => f (j (t (j (g d)))))
      unfold f g;fun_prop
    induction a using Int.induction_on with
    | zero => simpa [show shift 0 (D:=D) = id by ext; simp] using (continuous_id (X:=D))
    | succ n ih =>
      have e : shift (↑n+1) (D:=D) = u ∘ shift n := by ext;rw [add_comm,ss,s1];rfl
      rw [e];exact cu.comp ih
    | pred n ih =>
      have e : shift (-↑n-1) (D:=D) = Y.symm ∘ shift (-↑n) := by
        ext;rw [sub_eq_add_neg,add_comm,ss,comp_apply];simp [shift]
      rw [e];exact cy.comp ih
  have pi : Observed S.pin := by
    intro d
    have h : ∀ᶠ x in 𝓝 d, ∀ i ∈ Finset.Icc (-2:ℤ) 2,
        S.mark (shift i x) = S.mark (shift i d) :=
      (eventually_all_finset _).mpr fun i _ => (cs i).continuousAt.eventually (M _)
    filter_upwards [h,M d] with x e k
    unfold Seams.pin;rw [k]
    exact propext (or_congr_right <| forall_congr' fun i =>
      forall_congr' fun a => forall_congr' fun b => not_congr (iff_of_eq (e i (mem_Icc.mpr ⟨a,b⟩))))
  have hi : Observed S.hi := by
    intro d
    have h : ∀ᶠ x in 𝓝 d, ∀ i ∈ Finset.range (S.hi d + 1),
        S.pin (shift i x) = S.pin (shift i d) :=
      (eventually_all_finset _).mpr fun i _ => (cs i).continuousAt.eventually (pi _)
    filter_upwards [h] with x e
    symm
    apply Nat.find_congr (Nat.find_spec (S.above d))
    intro n hn; exact iff_of_eq (e n (mem_range.mpr (Nat.lt_succ_of_le hn))).symm
  have lo : Observed S.lo := by
    intro d
    have h : ∀ᶠ x in 𝓝 d, ∀ i ∈ Finset.range (S.lo d + 1),
        S.pin (shift (-i) x) = S.pin (shift (-i) d) :=
      (eventually_all_finset _).mpr fun i _ => (cs (-i)).continuousAt.eventually (pi _)
    filter_upwards [h] with x e
    symm
    apply Nat.find_congr (Nat.find_spec (S.below d))
    intro n hn; exact iff_of_eq (e n (mem_range.mpr (Nat.lt_succ_of_le hn))).symm
  have a : Observed S.initial := by
    intro d
    filter_upwards [M d,C d,P d] with x m c p
    simp only [Seams.initial,m,c,p]
  have b : Observed S.line := by
    intro d
    filter_upwards [a d,pi d,lo d,hi d,(cs (-S.lo d)).continuousAt.eventually (a _),
      (cs (S.hi d)).continuousAt.eventually (a _)] with x w p l k g h
    simp only [Seams.line,p,l,k,g,h,w]
  have ba : Observed S.bare := by
    intro d;filter_upwards [M d,pi d] with x a' e;simp only [Seams.bare,a',e]
  have ke : Observed S.keep := by
    intro d;filter_upwards [ba d,cu.continuousAt.eventually (ba _)] with x m e
    simp only [Seams.keep,m,e]
  have be : Observed S.base := by
    intro d;filter_upwards [P d] with x e;simp only [Seams.base,e]
  have fl : Observed S.flux := by
    intro d;filter_upwards [ba d,be d] with x m e;simp only [Seams.flux,m,e]
  have ch : Observed S.charge := by
    intro d
    filter_upwards [b d,cu.continuousAt.eventually (b _),fl d,cu.continuousAt.eventually (fl _)]
      with x m n e g
    simp only [Seams.charge,m,n,e,g]
  have cur : Observed S.current := by
    intro d;filter_upwards [b d,ch d,ct.continuousAt.eventually (ch _)] with x m e n
    simp only [Seams.current,m,e,n]
  have sta : Observed S.stamp := by
    intro d;filter_upwards [be d,R.continuousAt.eventually (be _),
      R.continuousAt.eventually (R.continuousAt.eventually (be _))] with x e l n
    simp only [Seams.stamp,e,l,n]
  have lay : Observed S.layout := by
    intro d
    filter_upwards [ke d,b d,cu.continuousAt.eventually (b _),fl d,cu.continuousAt.eventually (fl _),
      ch d,cur d,sta d,cq.continuousAt.eventually (sta _)] with x m n l h a' k e z w
    simp only [Seams.layout,m,n,l,h,a',k,e,z,w]
  have co : Observed S.coating := by
    intro d
    filter_upwards [ke d,cq.continuousAt.eventually (ke _),lay d,cq.continuousAt.eventually (lay _)]
      with x a' e l m
    simp only [Seams.coating,a',e,l,m]
  intro d
  filter_upwards [be d,co d,R.continuousAt.eventually (co _),
    R.continuousAt.eventually (R.continuousAt.eventually (co _))] with x k e l n
  simp only [Seams.decorate,e,l,n,k]
end

namespace World
variable {D : Type} [Board D] (B : World D)
theorem color_board (S : Seams B.Star) (M : Observed S.mark) (C : Observed S.color)
    (P : Observed S.cell) :
    ∃ m : D → Pigment, (Set.range m).Finite ∧
      ∀ᶠ d in B.large, face (m d) (m (r d)) (m (r (r d))) ∧ edge (m d) (m (j d)) := by
  letI : Nonempty Pigment := ⟨(W,0)⟩
  obtain ⟨m,h,e⟩ := B.realize
    (observed_solution S (B.push_cont _ B.rot) (B.push_cont _ B.rev) M C P)
  refine ⟨m,h,B.back fun x => ?_⟩
  have er : ∀ᶠ d in (x.val : Filter D), m (r d) = S.decorate (r x) := e (r x)
  have err : ∀ᶠ d in (x.val : Filter D), m (r (r d)) = S.decorate (r (r x)) := e (r (r x))
  have ej : ∀ᶠ d in (x.val : Filter D), m (j d) = S.decorate (j x) := e (j x)
  filter_upwards [e x,er,err,ej] with d a b c g
  rw [a,b,c,g];exact S.solve x
end World

/- Distances to the successively extended network. At a fixed distance
   from the old network only boundedly many darts of a new path occur. -/
abbrev Stage := Fin 60
structure Field {D : Type} [Board D] (B : World D) where
  track : Stage → D → Prop
  ht : Stage → D → ℕ
  map : D → Cell
  rot : ∀ d, map (r d) = r (map d)
  flip : ∀ d, (∀ i, ¬track i d) → (∀ i, ¬track i (j d)) → map (j d) = j (map d)
  ht_f : ∀ i d, ht i (f d) = ht i d
  lip : ∀ i d, ht i (j d) ≤ ht i d + 1
  up : ∀ i d, track i d → ht i (j d) = ht i d + 1
  exclusive : ∀ i d, track i d → ¬track i (f d) ∧ ¬track i (f (f d))
  zero : ∀ i k, i < k → ∀ d, track i d → ht k d = 0
  high : ∀ i c, ∀ᶠ d in B.large, track i d → c < ht i d
  straight : ∀ i, ∀ᶠ d in B.large, track i (t d) ↔ track i d

namespace World
variable {D : Type} [Board D] (B : World D)
@[simp] theorem vt (x : B.Star) : (t x).val = x.val.map t := by
  simp only [t,vf,vj,Ultrafilter.map_map];rfl
@[simp] theorem vu (x : B.Star) : (u x).val = x.val.map u := by
  simp only [u,vr,vj,Ultrafilter.map_map];rfl
theorem seen {A : Type} [Finite A] (m : D → A) (x : B.Star) (y : B.Star)
    {w : D → D} (e : y.val = x.val.map w) :
    ∀ᶠ d in (x.val : Filter D), m (w d) = B.read m y := by
  have k := B.reads m y
  rw [e,Ultrafilter.coe_map] at k
  exact k
end World

namespace Field
variable {D : Type} [Board D] {B : World D} (L : Field B)

theorem ht_g (i : Stage) (d : D) : L.ht i (g d) = L.ht i d := by rw [← L.ht_f i (g d),fg]
theorem ht_r (i : Stage) (d : D) : L.ht i (r d) = L.ht i (j d) := by rw [← fj,L.ht_f]
theorem ht_t (i : Stage) (d : D) : L.ht i (t d) = L.ht i (j d) := by simp only [t,L.ht_f]
theorem height_side (i : Stage) (d : D) (h : L.track i d) :
    L.ht i (u d) = L.ht i d ∨ L.ht i (u d) = L.ht i d + 1 := by
  have e : L.ht i (u d) = L.ht i (j (r d)) := L.ht_g i (j (r d))
  have l := L.lip i (j (r d))
  have r' := L.lip i (j (r (r d)))
  rw [j2,L.ht_r] at l
  rw [j2,jr2,L.ht_g,L.ht_r] at r'
  have := L.up i d h
  omega

def On (i : Stage) (x : B.Star) := B.read (L.track i) x
def Live (i : Stage) (x : B.Star) := ∀ n : ℕ, ∀ᶠ d in (x.val : Filter D), n < L.ht i d

theorem on_iff (i : Stage) (x : B.Star) :
    L.On i x ↔ ∀ᶠ d in (x.val : Filter D), L.track i d := by
  have a : ∀ᶠ d in (x.val : Filter D), L.track i d = L.On i x := B.reads (L.track i) x
  exact ⟨fun h => a.mono fun _ e => e.symm ▸ h,fun h => (a.and h).exists.elim fun _ k => k.1 ▸ k.2⟩

theorem living {i : Stage} {x : B.Star} (h : L.On i x) : L.Live i x := by
  intro n
  exact ((L.on_iff _ _).mp h).mp (B.eventually x (L.high i n))

theorem later {i k : Stage} {x : B.Star} (h : L.On i x) (g : L.Live k x) : k ≤ i := by
  by_contra! a
  obtain ⟨d,u,v⟩ := (((L.on_iff _ _).mp h).and (g 0)).exists
  exact (Nat.ne_of_gt v) (L.zero _ _ a _ u)

def val (i : Stage) (n : ℕ) := B.read (fun d => (L.ht i d : ZMod (n+1)))
def Close (i : Stage) (x y : B.Star) (k : ℕ) :=
  (L.Live i x ↔ L.Live i y) ∧
  ∀ n : ℕ, ∃ z : ℤ, z.natAbs ≤ k ∧ L.val i n y = L.val i n x + z

theorem parallel {i g : Stage} {x y : B.Star} {k : ℕ}
    (h : L.On i x) (e : L.On g y) (a : ∀ l, L.Close l x y k) : i = g :=
  le_antisymm (L.later e ((a _).1.mp (L.living h))) (L.later h ((a _).1.mpr (L.living e)))

theorem close_of {x y : B.Star} (i : Stage) {k : ℕ} {m : D → D} (a : y.val = x.val.map m)
    (e : ∀ d, L.ht i (m d) ≤ L.ht i d + k ∧ L.ht i d ≤ L.ht i (m d) + k) :
    L.Close i x y k := by
  have r' : L.Live i y ↔ ∀ n : ℕ, ∀ᶠ d in (x.val : Filter D), n < L.ht i (m d) := by
    unfold Live;rw [a,Ultrafilter.coe_map];rfl
  refine ⟨Iff.trans ?_ r'.symm,?_⟩
  · constructor
    · intro h n;filter_upwards [h (n+k)] with d hd;have := e d;omega
    · intro h n;filter_upwards [h (n+k)] with d hd;have := e d;omega
  intro n
  let w := fun d => (L.ht i d : ZMod (n+1))
  obtain ⟨d,p,q⟩ := ((B.reads w x).and (B.seen w x y a)).exists
  refine ⟨(L.ht i (m d) : ℤ) - L.ht i d,by have := e d;omega,?_⟩
  change B.read w y = B.read w x + _
  rw [← p,← q];unfold w;push_cast;abel

theorem refl (i : Stage) (x : B.Star) : L.Close i x x 0 :=
  ⟨Iff.rfl,fun _ => ⟨0,le_rfl,by simp⟩⟩
theorem symm {i : Stage} {x y : B.Star} {k : ℕ} (h : L.Close i x y k) :
    L.Close i y x k := by
  refine ⟨h.1.symm,fun n => ?_⟩
  obtain ⟨z,b,e⟩ := h.2 n
  exact ⟨-z,by simpa,by rw [e,Int.cast_neg];abel⟩
theorem trans {i : Stage} {x y z : B.Star} {k l : ℕ} (a : L.Close i x y k)
    (b : L.Close i y z l) : L.Close i x z (k+l) := by
  refine ⟨a.1.trans b.1,fun n => ?_⟩
  obtain ⟨u,hu,e⟩ := a.2 n
  obtain ⟨v,hv,g⟩ := b.2 n
  exact ⟨u+v,(Int.natAbs_add_le ..).trans (Nat.add_le_add hu hv),by rw [g,e,Int.cast_add,add_assoc]⟩

theorem nearF (i : Stage) (x : B.Star) : L.Close i x (f x) 0 :=
  L.close_of i (B.vf x) (by simp [L.ht_f])
theorem nearJ (i : Stage) (x : B.Star) : L.Close i x (j x) 1 :=
  L.close_of i (B.vj x) fun d => ⟨L.lip i d,by simpa using L.lip i (j d)⟩
theorem nearU (i : Stage) (x : B.Star) : L.Close i x (u x) 2 := by
  apply L.close_of i (B.vu x)
  intro d
  have a := L.lip i d
  have b := L.lip i (j d)
  have c := L.lip i (r d)
  have e := L.lip i (j (r d))
  rw [j2] at b e
  rw [L.ht_r] at c e
  have k : L.ht i (u d) = L.ht i (j (r d)) := L.ht_g i (j (r d))
  omega

theorem nearS (i : Stage) (x : B.Star) (a : ℤ) : L.Close i x (shift a x) (2*a.natAbs) := by
  induction a using Int.induction_on with
  | zero => simpa using L.refl i x
  | succ n ih =>
    rw [add_comm,ss,s1,show 2*(1+(n:ℤ)).natAbs = 2*(n:ℤ).natAbs+2 by omega]
    exact L.trans ih (L.nearU _ _)
  | pred n ih =>
    have e := L.nearU i (shift (-↑n-1) x)
    rw [← s1,← ss,show (1:ℤ) + (-↑n-1) = -↑n by omega] at e
    rw [show 2*(-(n:ℤ)-1).natAbs = 2*(-(n:ℤ)).natAbs+2 by omega]
    exact L.trans ih (L.symm e)

theorem along (i : Stage) (x : B.Star) : L.On i (t x) ↔ L.On i x := by
  rw [L.on_iff,L.on_iff,B.vt,Ultrafilter.coe_map]
  change (∀ᶠ d in (x.val : Filter D), L.track i (t d)) ↔ _
  exact eventually_congr (B.eventually x (L.straight i))

theorem grow {i : Stage} {x : B.Star} (h : L.On i x) (n : ℕ) :
    L.val i n (t x) = L.val i n x + 1 := by
  let w := fun d => (L.ht i d : ZMod (n+1))
  obtain ⟨d,p,q,k⟩ := ((B.reads w x).and ((B.seen w x (t x) (B.vt x)).and ((L.on_iff _ _).mp h))).exists
  change B.read w (t x) = B.read w x + 1
  rw [← p,← q];unfold w;rw [L.ht_t,L.up i d k,Nat.cast_add,Nat.cast_one]

theorem grow_walk {i : Stage} {x : B.Star} (h : L.On i x) (n k : ℕ) :
    L.On i (walk k x) ∧ L.val i n (walk k x) = L.val i n x + k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.cast_succ,add_comm (k:ℤ),ww,w1,L.along,L.grow ih.1,ih.2,Nat.cast_succ,add_assoc]
    exact ⟨ih.1,rfl⟩

theorem back_walk {i : Stage} {x : B.Star} (h : L.On i x) (n k : ℕ) :
    L.On i (walk (-k) x) ∧ L.val i n x = L.val i n (walk (-k) x) + k := by
  have a : L.On i (walk (-k) x) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [← L.along,← w1,← ww,show 1 + -((k+1:ℕ):ℤ) = -↑k by omega];exact ih
  have e := L.grow_walk a n k
  rw [← ww,add_neg_cancel,w0] at e
  exact ⟨a,e.2⟩

theorem disagree {i : Stage} {x : B.Star} (h : L.On i x) (a : ℤ)
    (g : Stage) (w : L.On g (j (shift a x))) : False := by
  let m := 2*a.natAbs+1
  have adj (z : B.Star) (l : Stage) : L.Close l z (j (shift a z)) m :=
    L.trans (L.nearS l z a) (L.nearJ _ _)
  obtain rfl := L.parallel h w (adj x)
  let n := 5*m+9
  let k := m+1
  have eq : walk (-k) (j (shift a x)) = j (shift a (walk k x)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_comm (k:ℤ),neg_add,ww,ih,ww,w1,st]
      simp [walk,T]
  obtain ⟨s,hs,e⟩ := (adj x i).2 n
  obtain ⟨v,hv,l⟩ := (adj (walk k x) i).2 n
  have p := (L.back_walk w n k).2
  rw [eq,l,(L.grow_walk h n k).2,e] at p
  have z : ((↑s - ↑v - 2 * (k:ℤ) : ℤ) : ZMod (n+1)) = 0 := by
    push_cast
    linear_combination p
  have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  have z' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs y (by unfold k n;omega)
  unfold k at z'
  omega

def piece (i : Stage) (x : B.Star) := B.read (fun d => Fin.ofNat 3 (L.ht i d)) x
def Mark (x : B.Star) := ∃ i, L.On i x
def phase (x : B.Star) := if h : L.Mark x then L.piece h.choose x else 0

theorem phase_eq {i : Stage} {x : B.Star} (h : L.On i x) : L.phase x = L.piece i x := by
  have q : L.Mark x := ⟨_,h⟩
  have e : q.choose = i := L.parallel q.choose_spec h (fun l => L.refl l x)
  unfold phase;rw [dif_pos q,e]

theorem rise {x : B.Star} (h : L.Mark x) : L.phase (t x) = L.phase x + 1 := by
  obtain ⟨i,g⟩ := h
  rw [L.phase_eq ((L.along i x).mpr g),L.phase_eq g]
  let w := fun d => Fin.ofNat 3 (L.ht i d)
  obtain ⟨d,p,q,k⟩ := ((B.reads w x).and ((B.seen w x (t x) (B.vt x)).and ((L.on_iff _ _).mp g))).exists
  change B.read w (t x) = B.read w x + 1
  rw [← p,← q];unfold w;rw [L.ht_t,L.up i d k,Fin.ofNat_add];rfl

theorem side {x : B.Star} (h : L.Mark x) (e : L.Mark (u x)) :
    L.phase (u x) = L.phase x ∨ L.phase (u x) = L.phase x + 1 := by
  obtain ⟨i,g⟩ := h
  obtain ⟨l,k⟩ := e
  obtain rfl := L.parallel g k (fun j => L.nearU j x)
  rw [L.phase_eq g,L.phase_eq k]
  let w := fun d => Fin.ofNat 3 (L.ht i d)
  obtain ⟨d,p,q,m⟩ := ((B.reads w x).and ((B.seen w x (u x) (B.vu x)).and ((L.on_iff _ _).mp g))).exists
  unfold piece
  change B.read w (u x) = B.read w x ∨ B.read w (u x) = B.read w x + 1
  rw [← p,← q];unfold w
  rcases L.height_side i d m with z|z
  · exact Or.inl (by rw [z])
  · exact Or.inr (by rw [z,Fin.ofNat_add];rfl)

theorem no_second {i : Stage} {x : B.Star} (h : L.On i x) :
    ¬ L.Mark (f x) ∧ ¬ L.Mark (f (f x)) := by
  constructor
  · rintro ⟨l,a⟩
    obtain rfl := L.parallel h a (fun k => L.nearF k x)
    have e : ∀ᶠ d in (x.val : Filter D), L.track i (f d) := (L.on_iff _ _).mp a
    obtain ⟨d,b,g⟩ := (((L.on_iff _ _).mp h).and e).exists
    exact (L.exclusive _ _ b).1 g
  · rintro ⟨l,a⟩
    obtain rfl := L.parallel h a (fun k => L.trans (L.nearF k x) (L.nearF k (f x)))
    have e : ∀ᶠ d in (x.val : Filter D), L.track i (f (f d)) := (L.on_iff _ _).mp a
    obtain ⟨d,b,g⟩ := (((L.on_iff _ _).mp h).and e).exists
    exact (L.exclusive _ _ b).2 g

theorem outside {x : B.Star} (h : ¬ L.Mark x) :
    ∀ᶠ d in (x.val : Filter D), ∀ i, ¬L.track i d := by
  apply eventually_all.mpr
  intro i
  exact Ultrafilter.compl_mem_iff_notMem.mpr (fun a => h ⟨_,(L.on_iff i _).mpr a⟩)

def seams : Seams B.Star where
  mark := L.Mark
  color := L.phase
  move x := exists_congr fun i => L.along i x
  rise _ := L.rise
  side _ := L.side
  once _ := fun ⟨_,g⟩ => L.no_second g
  forward x z := fun ⟨_,g⟩ ⟨i,h⟩ => L.disagree g z i h
  cell := B.read L.map
  spin x := by
    obtain ⟨d,a,b⟩ := ((B.reads L.map x).and (B.seen L.map x (r x) (B.vr x))).exists
    rw [← a,← b,L.rot]
  jump x g h := by
    have e : ∀ᶠ d in (x.val : Filter D), ∀ i, ¬ L.track i (j d) := L.outside h
    obtain ⟨d,a,b,c,k⟩ := ((B.reads L.map x).and ((B.seen L.map x (j x) (B.vj x)).and
      ((L.outside g).and e))).exists
    rw [← a,← b,L.flip _ c k]

include L in
theorem painted :
    ∃ m : D → Pigment, (Set.range m).Finite ∧
      ∀ᶠ d in B.large, face (m d) (m (r d)) (m (r (r d))) ∧ edge (m d) (m (j d)) := by
  have mo : Observed L.Mark := by
    intro x
    have e : ∀ᶠ y in 𝓝 x, ∀ i, L.On i y = L.On i x :=
      eventually_all.mpr (fun i => B.read_obs (L.track i) x)
    exact e.mono fun _ h => propext (exists_congr fun i => iff_of_eq (h i))
  apply B.color_board L.seams mo _ (B.read_obs L.map)
  change Observed L.phase
  intro x
  by_cases h : L.Mark x
  · obtain ⟨i,a⟩ := h
    filter_upwards [B.read_obs (L.track i) x,B.read_obs (fun d => Fin.ofNat 3 (L.ht i d)) x]
      with y e g
    have b : L.On i y := by change L.On i y = L.On i x at e;rwa [e]
    rw [L.phase_eq a,L.phase_eq b];exact g
  filter_upwards [mo x] with y e
  unfold phase
  rw [dif_neg (mt (iff_of_eq e).mp h),dif_neg h]
end Field

/- Orbit counting. We reuse the elementary permutation-orbit argument
   of @mjkang-estrella in fullerene-patch-real-boundary-polynomially-many. -/
namespace Cycle
abbrev Perm (D : Type) := Equiv.Perm D
variable {D : Type} [Fintype D] {X : Perm D} {x y : D}
def Row (X : Perm D) (x y : D) := ∃ n : ℕ, X^[n] x = y

lemma per_pos (X : Perm D) (x : D) : 0 < minimalPeriod X x :=
  minimalPeriod_pos_of_mem_periodicPts (X.injective.mem_periodicPts x)

lemma Row.refl (X : Perm D) (x : D) : Row X x x := ⟨0,rfl⟩

lemma Row.trans (a : Row X x y) (b : Row X y z) : Row X x z := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨j+i, iterate_add_apply ..⟩

lemma Row.next (a : Row X x y) : Row X x (X y) := a.trans ⟨1,rfl⟩

lemma Row.norm (a : Row X x y) : ∃ i < minimalPeriod X x, X^[i] x = y := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨_, Nat.mod_lt i (per_pos X x), iterate_mod_minimalPeriod_eq⟩

lemma Row.symm (a : Row X x y) : Row X y x := by
  obtain ⟨i,h,rfl⟩ := a.norm
  refine ⟨minimalPeriod X x-i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel h.le, iterate_minimalPeriod]

lemma Row.per (a : Row X x y) : minimalPeriod X y = minimalPeriod X x := by
  obtain ⟨i,rfl⟩ := a
  exact minimalPeriod_apply_iterate (X.injective.mem_periodicPts x) _

def offset (X : Perm D) (x y : D) : ℕ :=
  if h : Row X x y then h.norm.choose else minimalPeriod X x

lemma Row.off (a : Row X x y) :
    offset X x y < minimalPeriod X x ∧ X^[offset X x y] x = y := by
  simp only [offset, dif_pos a]
  exact a.norm.choose_spec

lemma off_iff : offset X x y < minimalPeriod X x ↔ Row X x y := by
  refine ⟨fun h => ?_, fun a => a.off.1⟩
  by_contra h'
  simp [offset, h'] at h

def rep (X : Perm D) (x : D) : D := Classical.choose (show ∃ y, Row X x y from ⟨x,Row.refl ..⟩)

lemma row_rep (X : Perm D) (x : D) : Row X x (rep X x) :=
  Classical.choose_spec (show ∃ y, Row X x y from ⟨x,Row.refl ..⟩)

lemma rep_eq : rep X x = rep X y ↔ Row X x y := by
  constructor
  · intro h
    have t := row_rep X x
    rw [h] at t
    exact t.trans (row_rep ..).symm
  · intro h
    have e : Row X x = Row X y := funext fun z => propext ⟨h.symm.trans, h.trans⟩
    unfold rep
    congr 1

@[simp] lemma rep_step (X : Perm D) (x : D) : rep X (X x) = rep X x :=
  rep_eq.mpr ((Row.refl ..).next.symm)

@[simp] lemma rep_rep (X : Perm D) (x : D) : rep X (rep X x) = rep X x :=
  rep_eq.mpr (row_rep ..).symm

def wheel (X : Perm D) (x : D) := univ.filter (Row X x)

@[simp] lemma mem_wheel : y ∈ wheel X x ↔ Row X x y := by simp [wheel]

lemma card_wheel (X : Perm D) (x : D) : (wheel X x).card = minimalPeriod X x := by
  have e : wheel X x = (range (minimalPeriod X x)).image (fun i => X^[i] x) := by
    ext d
    simp only [mem_wheel,mem_image,mem_range]
    exact ⟨Row.norm,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rw [e,card_image_of_injOn,card_range]
  intro a ha b hb h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)).mp h

def reps (X : Perm D) := univ.image (rep X)
abbrev Orb (X : Perm D) := ↥(reps X)
def orb (X : Perm D) (d : D) : Orb X := ⟨rep X d,mem_image_of_mem _ (mem_univ _)⟩
@[simp] theorem orb_step (X : Perm D) (x : D) : orb X (X x) = orb X x :=
  Subtype.ext (rep_step ..)
@[simp] theorem orb_rep (X : Perm D) (x : Orb X) : orb X x.val = x := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  exact Subtype.ext (rep_rep ..)
theorem eq_iff : orb X x = orb X y ↔ Row X x y := Subtype.ext_iff.trans rep_eq
theorem fiber (X : Perm D) (v : Orb X) :
    (univ.filter fun d => orb X d = v) = wheel X v.val := by
  ext d
  simp only [mem_filter,mem_univ,true_and,mem_wheel,← eq_iff,orb_rep,eq_comm]

theorem count (X : Perm D) :
    (Fintype.card (Orb X) : ℚ) = ∑ d, 1 / (minimalPeriod X d : ℚ) := by
  rw [← sum_fiberwise_of_maps_to (g := orb X) (t := univ) (fun i _ => mem_univ _)]
  conv_lhs => rw [← card_univ,← mul_one ((univ : Finset (Orb X)).card : ℚ),← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [fiber]
  have e : ∀ d ∈ wheel X i.val, 1 / (minimalPeriod X d : ℚ) = 1 / (minimalPeriod X i.val : ℚ) :=
    fun d hd => by rw [(mem_wheel.mp hd).per]
  rw [sum_congr rfl e,sum_const,card_wheel,nsmul_eq_mul]
  have hp := per_pos X i.val
  field_simp
theorem uniform (X : Perm D) (n : ℕ) (h : ∀ d, minimalPeriod X d = n) :
    Fintype.card D = Fintype.card (Orb X) * n := by
  rw [← card_univ,card_eq_sum_card_fiberwise (f := orb X) (t := univ) (fun _ _ => mem_univ _),
    ← card_univ (α:=Orb X)]
  exact sum_const_nat (fun d _ => by rw [fiber,card_wheel,h])
theorem sum_wheel {A : Type} [AddCommMonoid A] (X : Perm D) (d : D) (m : D → A) :
    ∑ e ∈ wheel X d, m e = ∑ i ∈ range (minimalPeriod X d), m (X^[i] d) := by
  have e : wheel X d = (range (minimalPeriod X d)).image (fun i => X^[i] d) := by
    ext y
    simp only [mem_wheel,mem_image,mem_range]
    exact ⟨Row.norm,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rw [e,sum_image]
  intro a ha b hb h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)).mp h
end Cycle
open Cycle
section
variable {D : Type} [Board D]
def R : Perm D := ⟨r,fun x => r (r x),r3,r3⟩
def J : Perm D := ⟨j,j,j2,j2⟩
def F : Perm D := ⟨f,g,gf,fg⟩
def forwardStep : Perm D := F * F * F * J
@[simp] theorem eR (d : D) : R d = r d := rfl
@[simp] theorem eJ (d : D) : J d = j d := rfl
@[simp] theorem eF (d : D) : F d = f d := rfl
@[simp] theorem eT (d : D) : forwardStep d = t d := rfl

variable [Fintype D]
abbrev Node (D : Type) [Board D] [Fintype D] := Orb (R (D:=D))
abbrev Region (D : Type) [Board D] [Fintype D] := Orb (F (D:=D))
abbrev Side (D : Type) [Board D] [Fintype D] := Orb (J (D:=D))
def vtx (d : D) : Node D := orb R d
def reg (d : D) : Region D := orb F d
@[simp] theorem vtx_r (d : D) : vtx (r d) = vtx d := orb_step R d
@[simp] theorem reg_f (d : D) : reg (f d) = reg d := orb_step F d
@[simp] theorem reg_g (d : D) : reg (g d) = reg d := by rw [← reg_f (g d),fg]
@[simp] theorem reg_t (d : D) : reg (t d) = reg (j d) := by simp only [t,reg_f]
@[simp] theorem reg_r (d : D) : reg (r d) = reg (j d) := by rw [← fj,reg_f]
@[simp] theorem vtx_f (d : D) : vtx (f d) = vtx (j d) := vtx_r _
@[simp] theorem vtx_val (v : Node D) : vtx v.val = v := orb_rep R v
@[simp] theorem reg_val (v : Region D) : reg v.val = v := orb_rep F v

structure Shell (D : Type) [Board D] [Fintype D] where
  root : D
  triple : ∀ d : D, minimalPeriod R d = 3
  double : ∀ d : D, minimalPeriod J d = 2
  lengths : ∀ d : D, minimalPeriod F d = 5 ∨ minimalPeriod F d = 6
  connected : ∀ (p : D → Prop), (∀ d, p d → p (r d)) → (∀ d, p d → p (j d)) →
    p root → ∀ d, p d
  euler : Fintype.card (Node D) + Fintype.card (Region D) = Fintype.card (Side D) + 2
end

namespace Shell
variable {D : Type} [Board D] [Fintype D] (H : Shell D)

theorem pent_count (H : Shell D) :
    (univ.filter fun d : D => minimalPeriod F d = 5).card = 60 := by
  have a : 30 * Fintype.card (Region D) =
      5 * Fintype.card D + (univ.filter fun d : D => minimalPeriod F d = 5).card := by
    suffices b : (30 : ℚ) * Fintype.card (Region D) =
        5 * Fintype.card D + (univ.filter fun d : D => minimalPeriod F d = 5).card by exact_mod_cast b
    rw [count,mul_sum]
    have v : (5:ℚ)*Fintype.card D = ∑ _i : D,(5:ℚ) := by simp [mul_comm]
    rw [v,← sum_boole,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases H.lengths i with e|e <;> norm_num [e]
  have v : Fintype.card D = Fintype.card (Node D) * 3 := uniform R 3 H.triple
  have e : Fintype.card D = Fintype.card (Side D) * 2 := uniform J 2 H.double
  have := H.euler
  omega
theorem across (p : Region D → Prop) (s : ∀ d, p (reg d) → p (reg (j d))) (e : p (reg H.root)) :
    ∀ v, p v := by
  intro v
  simpa using H.connected (fun x => p (reg x)) (fun d h => by rw [reg_r];exact s d h) s e v.val

include H in
theorem edge_two {x y : D} (e : orb J x = orb J y) : x = y ∨ j x = y := by
  obtain ⟨i,hi,g⟩ := (eq_iff.mp e).norm
  rw [H.double] at hi
  interval_cases i
  · exact Or.inl g
  · exact Or.inr g
end Shell

/- Exactness off a connected cut, by Euler's formula over *any* finite
   abelian group. A single path from each face to the root suffices. -/
structure Cut {D : Type} [Board D] [Fintype D] (H : Shell D) where
  land : Region D → Prop
  road : D → Prop
  root : land (reg H.root)
  reverse : ∀ d, road d → road (j d)
  closed : ∀ d, road d → land (reg d)
  connected : ∀ p : Region D → Prop, p (reg H.root) →
    (∀ d, road d → p (reg d) → p (reg (j d))) → ∀ v, land v → p v

section
variable {D A : Type} [Board D] [Fintype D] [AddCommGroup A]

def around (b : D → A) (v : Region D) := ∑ d ∈ univ.filter (fun e => reg e = v), b d
def anti (b : D → A) := ∀ d, b (j d) = - b d
def grad (p : Node D → A) (d : D) := p (vtx (j d)) - p (vtx d)

theorem around_add (b c : D → A) (v : Region D) :
    around (fun d => b d + c d) v = around b v + around c v := sum_add_distrib
theorem around_sub (b c : D → A) (v : Region D) :
    around (fun d => b d - c d) v = around b v - around c v := sum_sub_distrib b c
theorem around_f (b : D → A) (v : Region D) :
    around (fun d => b (f d)) v = around b v := by
  simpa only [around,sum_filter,eF,reg_f] using
    Equiv.sum_comp F (fun d => if reg d = v then b d else 0)
theorem around_grad (p : Node D → A) (v : Region D) : around (grad p) v = 0 := by
  have a := around_f (fun d => p (vtx d)) v
  simp only [vtx_f] at a
  unfold grad
  rw [around_sub,a,sub_self]

namespace Cut
variable {H : Shell D} (K : Cut H)
def Regular := ∀ v : Region D, ¬ K.land v → minimalPeriod F v.val = 6

def Send (x : Region D) (a : A) (z : D → A) := anti z ∧
  ∀ v, around z v = (if x = v then a else 0) - (if reg H.root = v then a else 0)

theorem route (x : Region D) (a : A) : ∃ z : D → A,
    Send (H:=H) x a z ∧ (∀ d, ¬ K.road d → K.land x → z d = 0) ∧ (a = 0 → ∀ d, z d = 0) := by
  have zero : Send (H:=H) (reg H.root) a (fun _ => 0) := by
    unfold Send anti around;simp
  have step {w : Region D} {z : D → A} (d : D) (h : reg d = w)
      (p : Send (H:=H) w a z) :
      ∃ z' : D → A, Send (H:=H) (reg (j d)) a z' ∧
        ∀ e, e ≠ d → e ≠ j d → z' e = z e := by
    subst w
    let v (i e : D) := if e = i then a else 0
    have calc_v (i : D) (x : Region D) : around (v i) x = if reg i = x then a else 0 := by
      simp [around,v]
    refine ⟨fun e => z e + (v (j d) e - v d e),⟨?_,?_⟩,?_⟩
    · intro e
      have h : j e = d ↔ e = j d := ⟨fun l => by rw [← l,j2],fun l => by rw [l,j2]⟩
      simp only [v,p.1 e,ji.eq_iff,h]
      abel
    · intro i
      rw [around_add,around_sub,p.2,calc_v,calc_v];abel
    · intro e h g;simp [v,h,g]
  by_cases ha : a = 0
  · subst a
    exact ⟨fun _ => 0,by simp [Send,anti,around],fun _ _ _ => rfl,fun _ _ => rfl⟩
  by_cases hx : K.land x
  · let P (y : Region D) := ∃ z : D → A, Send (H:=H) y a z ∧ ∀ e, ¬ K.road e → z e = 0
    have l : P (reg H.root) := ⟨_,zero,fun _ _ => rfl⟩
    have r' (d : D) (hd : K.road d) (k : P (reg d)) : P (reg (j d)) := by
      obtain ⟨z,s,g⟩ := k
      obtain ⟨z',s',e⟩ := step d rfl s
      refine ⟨z',s',fun y hy => ?_⟩
      rw [e y (by rintro rfl;contradiction) (by rintro rfl;exact hy (K.reverse _ hd)),g y hy]
    obtain ⟨z,s,g⟩ := K.connected P l r' x hx
    exact ⟨z,s,fun y hy _ => g y hy,fun h => (ha h).elim⟩
  · have e : ∀ y, ∃ z, Send (H:=H) y a z := by
      refine H.across (fun y => ∃ z, Send (H:=H) y a z) ?_ ⟨_,zero⟩
      rintro d ⟨z,k⟩
      obtain ⟨z',h,_⟩ := step d rfl k
      exact ⟨z',h⟩
    obtain ⟨z,s⟩ := e x
    exact ⟨z,s,fun _ _ h => (hx h).elim,fun h => (ha h).elim⟩

def spread (p : Region D → A) (d : D) := ∑ x, (K.route x (p x)).choose d

theorem spread_anti (p : Region D → A) : anti (K.spread p) := by
  intro d
  unfold spread
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun x _ => (K.route x (p x)).choose_spec.1.1 d

theorem spread_sum (p : Region D → A) (v : Region D) (h : v ≠ reg H.root) :
    around (K.spread p) v = p v := by
  unfold around spread
  rw [sum_comm]
  simp only [← show ∀ b : D → A, around b v = ∑ d ∈ univ.filter (fun e => reg e = v), b d from fun _ => rfl]
  have g (x : Region D) : around (K.route x (p x)).choose v = if x = v then p x else 0 := by
    rw [(K.route x (p x)).choose_spec.1.2 v,if_neg (Ne.symm h),sub_zero]
  simp [g]

theorem spread_zero (p : Region D → A) (h : ∀ v, ¬ K.land v → p v = 0)
    (d : D) (hd : ¬ K.road d) : K.spread p d = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases g : K.land x
  · exact (K.route x (p x)).choose_spec.2.1 d hd g
  · exact (K.route x (p x)).choose_spec.2.2 (h x g) d

def code (p : (Node D → A) × (Region D → A)) (d : D) := grad p.1 d + K.spread p.2 d
theorem code_anti (p : (Node D → A) × (Region D → A)) : anti (K.code p) := by
  intro d
  simp only [code,grad,j2,K.spread_anti p.2 d]
  abel
theorem code_sum (p : (Node D → A) × (Region D → A)) (v : Region D) (h : v ≠ reg H.root) :
    around (K.code p) v = p.2 v := by
  unfold code;rw [around_add,around_grad,zero_add,K.spread_sum _ _ h]

include H in
theorem on_edges {b c : D → A} (h : anti b) (g : anti c)
    (e : ∀ x : Side D, b x.val = c x.val) : b = c := by
  funext d
  have a := e (orb J d)
  rcases H.edge_two (orb_rep J (orb J d)) with k|k
  · rw [← k];exact a
  · rw [← k,h,g,a]

def pack (p : (Node D → A) × (Region D → A)) : (Side D → A) × A × A :=
  (fun x => K.code p x.val,p.1 (vtx H.root),p.2 (reg H.root))

theorem pack_inj : Injective (K.pack (A:=A)) := by
  intro p q e
  have l : K.code p = K.code q :=
    on_edges (H:=H) (K.code_anti _) (K.code_anti _) (congrFun (congrArg Prod.fst e))
  have b : p.2 = q.2 := by
    funext v
    by_cases h : v = reg H.root
    · rw [h];exact congrArg (fun a => a.2.2) e
    rw [← K.code_sum p v h,← K.code_sum q v h,l]
  have a : grad p.1 = grad q.1 := by
    funext d
    have w := congrFun l d
    unfold code at w;rw [b] at w;exact add_right_cancel w
  have u : ∀ d, p.1 (vtx d) = q.1 (vtx d) := by
    refine H.connected (fun d => p.1 (vtx d) = q.1 (vtx d)) ?_ ?_ (congrArg (fun a => a.2.1) e)
    · intro d hd;simpa
    · intro d hd
      have w := congrFun a d
      unfold grad at w;rw [hd] at w;exact sub_left_inj.mp w
  exact Prod.ext (funext fun v => by simpa using u v.val) b

theorem integrate [Fintype A] (b : D → A) (h : anti b)
    (g : ∀ v, ¬ K.land v → around b v = 0) : ∃ p : Node D → A, ∀ d, ¬ K.road d → grad p d = b d := by
  have c : Bijective (K.pack (A:=A)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨K.pack_inj,?_⟩
    simp only [Fintype.card_prod,Fintype.card_fun]
    rw [← pow_add,H.euler,pow_add,pow_two]
  obtain ⟨p,hp⟩ := c.2 (fun x => b x.val,0,0)
  have l : K.code p = b := on_edges (H:=H) (K.code_anti p) h (congrFun (congrArg Prod.fst hp))
  have z : ∀ v, ¬ K.land v → p.2 v = 0 := by
    intro v hv
    rw [← K.code_sum p v (by rintro rfl;exact hv K.root),l];exact g v hv
  exact ⟨p.1,fun d hd => by rw [← l];unfold code;rw [K.spread_zero p.2 z d hd,add_zero]⟩
end Cut
end

/- First develop the directions, then the two coordinates modulo three. -/
abbrev Angle := Fin 2 × Z
def rho : Angle := (0,1)
def tau : Angle := (1,0)
def direction (a : Angle) : Dir := (decide (a.1 = 1),a.2)
def spinDir (a : Dir) : Dir := Cell.dirR (Cell.dirJ a)

namespace Shell
variable {D : Type} [Board D] [Fintype D] (H : Shell D)

def initAngle (d : D) : Angle := (0,Fin.ofNat 3 (offset R (vtx d).val d))

include H in
theorem angle_r (d : D) : initAngle (r d) = initAngle d + rho := by
  let x := (vtx d).val
  have h : Row R x d := eq_iff.mp (vtx_val _)
  have k : Row R x (r d) := h.next
  let i := offset R x d
  let l := offset R x (r d)
  have hi : i < 3 := by rw [← H.triple x];exact h.off.1
  have hl : l < 3 := by rw [← H.triple x];exact k.off.1
  have eq : R^[l] x = R^[i+1] x := by
    rw [iterate_succ_apply',show R^[i] x = d from h.off.2];exact k.off.2
  have e : l = (i+1)%3 := by
    rw [← H.triple x]
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod k.off.1
      (Nat.mod_lt (i+1) (per_pos R x))).mp
    rw [iterate_mod_minimalPeriod_eq];exact eq
  unfold initAngle
  rw [vtx_r]
  change ((0,Fin.ofNat 3 l) : Angle) = (0,Fin.ofNat 3 i) + rho
  rw [e];interval_cases i <;> decide

end Shell

namespace Cut
variable {D : Type} [Board D] [Fintype D] {H : Shell D} (K : Cut H)

theorem ring6 {A : Type} [AddCommGroup A] (v : Region D) (h : minimalPeriod F v.val = 6)
    (b : D → A) : around b v =
      b v.val + b (f v.val) + b (f (f v.val)) + b (f (f (f v.val))) +
      b (f (f (f (f v.val)))) + b (f (f (f (f (f v.val))))) := by
  unfold around reg
  rw [fiber,sum_wheel,h]
  norm_num [Finset.sum_range_succ,iterate_succ_apply']


theorem dirs (h : K.Regular) : ∃ a : D → Dir,
    (∀ d, a (r d) = Cell.dirR (a d)) ∧ ∀ d, ¬ K.road d → a (j d) = Cell.dirJ (a d) := by
  let b (d : D) := tau + Shell.initAngle d - Shell.initAngle (j d)
  have anti_b : anti b := by
    intro d
    have e : tau = -tau := by decide
    unfold b;rw [j2];conv_lhs => rw [e]
    abel
  have z (v : Region D) (hv : ¬ K.land v) : around b v = 0 := by
    have e : b = fun d => (tau+rho) + Shell.initAngle d - Shell.initAngle (f d) := by
      funext d
      unfold b f
      rw [H.angle_r];abel
    rw [e,around_sub,around_add,around_f,add_sub_cancel_right,ring6 v (h v hv)]
    decide
  obtain ⟨p,hp⟩ := K.integrate b anti_b z
  let a (d : D) := Shell.initAngle d + p (vtx d)
  refine ⟨fun d => direction (a d),?_,?_⟩
  · intro d
    have e : a (r d) = a d + rho := by unfold a;rw [H.angle_r,vtx_r];abel
    dsimp only;rw [e]
    exact (show ∀ x, direction (x + rho) = Cell.dirR (direction x) by decide) _
  · intro d hd
    have e : a (j d) = a d + tau := by
      have k := hp d hd
      unfold grad b at k
      unfold a;rw [sub_eq_iff_eq_add.mp k];abel
    dsimp only;rw [e]
    exact (show ∀ x, direction (x + tau) = Cell.dirJ (direction x) by decide) _

theorem cells (h : K.Regular) : ∃ a : D → Cell,
    (∀ d, a (r d) = r (a d)) ∧ ∀ d, ¬ K.road d → a (j d) = j (a d) := by
  obtain ⟨a,ar,aj⟩ := K.dirs h
  let b (d : D) := if K.road d then (0 : XY) else Cell.delta (a d)
  have ab : anti b := by
    intro d
    by_cases hd : K.road d
    · simp [b,hd,K.reverse d hd]
    have he : ¬ K.road (j d) := fun y => hd (by simpa using K.reverse _ y)
    simp only [b,if_neg he,if_neg hd,aj d hd]
    exact (show ∀ x, Cell.delta (Cell.dirJ x) = -Cell.delta x by decide) _
  have z (v : Region D) (hv : ¬ K.land v) : around b v = 0 := by
    have nr (d : D) (e : reg d = v) : ¬ K.road d := fun hd => hv (e ▸ K.closed d hd)
    have g (d : D) (e : reg d = v) : a (f d) = spinDir (a d) := by
      unfold f spinDir;rw [ar,aj _ (nr d e)]
    have k (d : D) (e : reg d = v) : b d = Cell.delta (a d) := if_neg (nr d e)
    rw [ring6 v (h v hv)]
    simp (disch := simp) only [k,g]
    exact (show ∀ x, Cell.delta x + Cell.delta (spinDir x) + Cell.delta (spinDir (spinDir x)) +
      Cell.delta (spinDir (spinDir (spinDir x))) + Cell.delta (spinDir (spinDir (spinDir (spinDir x)))) +
      Cell.delta (spinDir (spinDir (spinDir (spinDir (spinDir x))))) = 0 by decide) _
  obtain ⟨p,hp⟩ := K.integrate b ab z
  refine ⟨fun d => (a d,p (vtx d)),?_,?_⟩
  · intro d
    dsimp only;rw [ar,vtx_r];rfl
  · intro d hd
    have w := hp d hd
    unfold grad b at w;rw [if_neg hd,sub_eq_iff_eq_add,add_comm] at w
    dsimp only;rw [aj d hd,w];rfl
end Cut

namespace Cut
variable {D : Type} [Board D] [Fintype D] {H : Shell D} (K : Cut H)

inductive Steps : ℕ → Region D → Prop
  | zero (v : Region D) (h : K.land v) : Steps 0 v
  | next (d : D) {n : ℕ} (h : Steps n (reg d)) : Steps (n+1) (reg (j d))

theorem attainable (v : Region D) : ∃ n, K.Steps n v := by
  refine H.across (fun x => ∃ n, K.Steps n x) ?_ ⟨0,.zero _ K.root⟩ v
  rintro d ⟨n,h⟩
  exact ⟨n+1,.next d h⟩

def dist (v : Region D) := Nat.find (K.attainable v)
def ht (d : D) := K.dist (reg d)

theorem dist_zero {v : Region D} : K.dist v = 0 ↔ K.land v := by
  constructor
  · intro h
    have k : K.Steps (K.dist v) v := Nat.find_spec (K.attainable v)
    rw [h] at k
    cases k with | zero _ a => exact a
  · exact fun h => Nat.eq_zero_of_le_zero (Nat.find_min' _ (.zero _ h))

theorem lip (d : D) : K.ht (j d) ≤ K.ht d + 1 :=
  Nat.find_min' (K.attainable _) (.next d (Nat.find_spec (K.attainable _)))
theorem descent {v : Region D} (h : 0 < K.dist v) :
    ∃ d, reg (j d) = v ∧ K.ht d + 1 = K.dist v := by
  have a : K.Steps (K.dist v) v := Nat.find_spec (K.attainable v)
  generalize e : K.dist v = n at a h
  cases a with
  | zero => omega
  | next d hd =>
    have l : K.ht d + 1 ≤ K.dist (reg (j d)) := by
      rw [e];exact Nat.succ_le_succ (Nat.find_min' _ hd)
    exact ⟨d,rfl,(le_antisymm l (K.lip d)).trans e⟩

@[simp] theorem ht_f (d : D) : K.ht (f d) = K.ht d := by simp [ht]
@[simp] theorem ht_g (d : D) : K.ht (g d) = K.ht d := by simp [ht]
@[simp] theorem ht_t (d : D) : K.ht (t d) = K.ht (j d) := by simp [ht]
@[simp] theorem ht_r (d : D) : K.ht (r d) = K.ht (j d) := by simp [ht]

theorem left (d : D) : K.ht (j (f (j d))) = K.ht (j (g d)) := by
  simp only [fj,g,j2,ht_r]
theorem right (d : D) : K.ht (j (g (j d))) = K.ht (j (f d)) := by
  simpa only [j2] using (K.left (j d)).symm

theorem radial (d : D) : K.ht (j d) ≤ K.ht (j (f d)) + 1 := by
  have a := K.lip (r (r (j d)))
  rw [jr2,K.ht_g,K.ht_r] at a;exact a
theorem radial' (d : D) : K.ht (j d) ≤ K.ht (j (g d)) + 1 := by
  have z := K.lip (j (r d))
  simp only [j2,ht_r] at z
  simpa only [g,j2,ht_r] using z

def Up (d : D) := K.ht (j d) = K.ht d + 1
def Tight (d : D) := K.ht (j d) ≤ K.ht (j (f d)) ∧ K.ht (j d) ≤ K.ht (j (g d))

theorem rev_tight {d : D} (a : K.ht d ≤ K.ht (j (f d))) (b : K.ht d ≤ K.ht (j (g d))) :
    K.Tight (j d) := by
  unfold Tight;rw [j2,K.left,K.right];exact ⟨b,a⟩

theorem predecessor {d : D} (hd : K.Up d) (hp : 0 < K.ht d) (hex : minimalPeriod F d = 6) :
    ∃ e, reg (j e) = reg d ∧ K.Up e ∧
      (t e = d ∨ K.Tight e) ∧ (K.Tight d → K.Tight e ∧ t e = d) := by
  let A := f d
  let B := f A
  let C := f B
  let E := g d
  let L := g E
  have f6 : f (f (f (f (f (f d))))) = d := by
    have u := iterate_minimalPeriod (f := F) (x := d)
    rw [hex] at u;exact u
  have ec : f C = L := by
    change f (f (f (f d))) = g (g d)
    simpa only [gf] using congrArg (fun x => g (g x)) f6
  have el : f L = E := fg E
  have ea : g A = d := gf d
  have eb : g B = A := gf A
  have cc : g C = B := gf B
  have ll : g L = C := by rw [← ec,gf]
  have za : K.ht d ≤ K.ht (j A) := by
    have := K.radial d
    unfold Up at hd;unfold A;omega
  have ze : K.ht d ≤ K.ht (j E) := by
    have := K.radial' d
    unfold Up at hd;unfold E;omega
  have vb (h : K.Tight d) : K.ht d ≤ K.ht (j B) := by
    have := (h.1.trans (K.radial A))
    unfold Up at hd;unfold B;omega
  have vl (h : K.Tight d) : K.ht d ≤ K.ht (j L) := by
    have := (h.2.trans (K.radial' E))
    unfold Up at hd;unfold L;omega
  by_cases h : K.ht (j C) < K.ht d
  · have o : K.ht C = K.ht d := by simp only [C,B,A,ht_f]
    have p := K.lip (j C)
    rw [j2] at p
    refine ⟨j C,by simp only [j2,C,B,A,reg_f],by unfold Up;rw [j2];omega,Or.inl (by unfold t;rw [j2];exact f6),?_⟩
    intro k;refine ⟨?_,by unfold t;rw [j2];exact f6⟩;apply K.rev_tight
    · rw [o,ec];exact vl k
    · rw [o,cc];exact vb k
  obtain ⟨x,gx,hx⟩ := K.descent (v:=reg d) hp
  change K.ht x + 1 = K.ht d at hx
  have between : j x = B ∨ j x = L := by
    obtain ⟨i,hi,e⟩ := (eq_iff.mp (show orb F d = orb F (j x) from gx.symm)).norm
    rw [hex] at hi
    have z : K.ht (j (F^[i] d)) + 1 = K.ht d := by rw [e,j2];exact hx
    interval_cases i
    · change K.ht (j d) + 1 = K.ht d at z;unfold Up at hd;omega
    · change K.ht (j A) + 1 = K.ht d at z;omega
    · exact Or.inl e.symm
    · change K.ht (j C) + 1 = K.ht d at z;omega
    · exact Or.inr (e.symm.trans ec)
    · change K.ht (j (f (f C))) + 1 = K.ht d at z;rw [ec,el] at z;omega
  have v : K.Tight x := by
    rw [← j2 x]
    apply K.rev_tight
    · rw [ht,gx]
      change K.ht d ≤ _
      rcases between with q|q
      · rw [q];exact le_of_not_gt h
      · rw [q,el];exact ze
    · rw [ht,gx]
      change K.ht d ≤ _
      rcases between with q|q
      · rw [q,eb];exact za
      · rw [q,ll];exact le_of_not_gt h
  refine ⟨x,gx,by unfold Up;rw [ht,gx];exact hx.symm,Or.inr v,?_⟩
  intro k
  rcases between with q|q
  · have y := vb k;rw [← q,j2] at y;omega
  · have y := vl k;rw [← q,j2] at y;omega

structure Segment (d : D) (s : Finset D) : Prop where
  top : d ∈ s
  up : ∀ e ∈ s, K.Up e
  bound : ∀ e ∈ s, K.ht e ≤ K.ht d
  simple : Set.InjOn K.ht s
  connected : ∀ p : Region D → Prop, (∀ v, K.land v → p v) →
    (∀ e ∈ s, p (reg e) → p (reg (j e))) → ∀ e ∈ s, p (reg e) ∧ p (reg (j e))
  bends : (s.filter fun e => e ≠ d ∧ t e ∉ s).card ≤ if K.Tight d then 0 else 1

theorem segment (d : D) (h : K.Up d)
    (hex : ∀ x : D, 0 < K.ht x → K.ht x ≤ K.ht d → minimalPeriod F x = 6) :
    ∃ s, K.Segment d s := by
  induction m : K.ht d using Nat.strong_induction_on generalizing d with
  | h m ih =>
    by_cases l : K.ht d = 0
    · refine ⟨{d},mem_singleton_self _,by simpa,by simp,?_,?_,by
        have a : ({d} : Finset D).filter (fun e => e ≠ d ∧ t e ∉ ({d} : Finset D)) = ∅ := by
          ext x;simp;tauto
        rw [a,card_empty];exact Nat.zero_le _⟩
      · simpa using Set.injOn_singleton K.ht d
      intro p a b e he
      have w := a _ (K.dist_zero.mp l)
      rw [mem_singleton.mp he];exact ⟨w,b _ (mem_singleton_self _) w⟩
    obtain ⟨e,adj,he,g,z⟩ := K.predecessor h (by omega) (hex d (by omega) le_rfl)
    have lower : K.ht d = K.ht e + 1 := by rw [ht,← adj];exact he
    obtain ⟨s,k⟩ := ih (K.ht e) (by omega) e he
      (fun x hx tx => hex x hx (by omega)) rfl
    have low (x : D) (a : x ∈ s) : K.ht x < K.ht d := by have := k.bound x a;omega
    refine ⟨insert d s,mem_insert_self ..,?_,?_,?_,?_,?_⟩
    · intro x hx;rcases mem_insert.mp hx with rfl|u
      · exact h
      · exact k.up _ u
    · intro x hx;rcases mem_insert.mp hx with rfl|u
      · exact le_rfl
      · exact (low _ u).le
    · intro x hx y hy w
      rcases mem_insert.mp hx with rfl|u <;> rcases mem_insert.mp hy with rfl|v
      · rfl
      · exact False.elim ((low _ v).ne w.symm)
      · exact False.elim ((low _ u).ne w)
      · exact k.simple u v w
    · intro p a b x hx
      have r' := k.connected p a (fun y hy => b y (mem_insert_of_mem hy))
      rcases mem_insert.mp hx with rfl|u
      · have w := adj ▸ (r' e k.top).2
        exact ⟨w,b _ (mem_insert_self ..) w⟩
      · exact r' _ u
    · let bad := s.filter fun x => x ≠ e ∧ t x ∉ s
      by_cases st : t e = d
      · have sub : (insert d s).filter (fun x => x ≠ d ∧ t x ∉ insert d s) ⊆ bad := by
          intro x hx
          obtain ⟨a,b,c⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨(mem_insert.mp a).resolve_left b,by rintro rfl;exact c (mem_insert.mpr (Or.inl st)),
            fun u => c (mem_insert_of_mem u)⟩
        refine (card_le_card sub).trans (k.bends.trans ?_)
        by_cases ht : K.Tight d
        · rw [if_pos (z ht).1,if_pos ht]
        · rw [if_neg ht];split <;> decide
      · have u := g.resolve_left st
        have sub : (insert d s).filter (fun x => x ≠ d ∧ t x ∉ insert d s) ⊆ insert e bad := by
          intro x hx
          obtain ⟨a,b,c⟩ := mem_filter.mp hx
          by_cases y : x = e
          · exact mem_insert.mpr (Or.inl y)
          · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp a).resolve_left b,y,
              fun l => c (mem_insert_of_mem l)⟩)
        have b : bad.card = 0 := Nat.eq_zero_of_le_zero (by simpa only [if_pos u] using k.bends)
        refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
        by_cases tight : K.Tight d
        · exact False.elim (st (z tight).2)
        · rw [if_neg tight,b]

def extend (s : Finset D) {d : D} (h : K.Segment d s) : Cut H where
  land v := K.land v ∨ ∃ x ∈ s, reg x = v ∨ reg (j x) = v
  road x := K.road x ∨ x ∈ s ∨ j x ∈ s
  root := .inl K.root
  reverse x hx := by
    rcases hx with a|a|a
    · exact Or.inl (K.reverse x a)
    · exact Or.inr (Or.inr (by simpa))
    · exact Or.inr (Or.inl a)
  closed x hx := by
    rcases hx with a|a|a
    · exact Or.inl (K.closed x a)
    · exact Or.inr ⟨x,a,Or.inl rfl⟩
    · exact Or.inr ⟨j x,a,Or.inr (by rw [j2])⟩
  connected p l a v hv := by
    have old := K.connected p l (fun x hx => a x (Or.inl hx))
    have new := h.connected p old (fun x hx => a x (Or.inr (Or.inl hx)))
    rcases hv with k|⟨x,hx,e|e⟩
    · exact old v k
    · rw [← e];exact (new x hx).1
    · rw [← e];exact (new x hx).2

def missing := univ.filter fun d : D => minimalPeriod F d = 5 ∧ ¬ K.land (reg d)
theorem missing_mem (d : D) : d ∈ K.missing ↔ minimalPeriod F d = 5 ∧ ¬ K.land (reg d) := by
  simp [missing]

theorem grow (h : ¬ K.Regular) :
    ∃ d s, ∃ g : K.Segment d s, (K.extend s g).missing.card < K.missing.card := by
  unfold Regular at h
  push Not at h
  obtain ⟨v,hv,he⟩ := h
  have hv' : v.val ∈ K.missing :=
    (K.missing_mem _).mpr ⟨(H.lengths v.val).resolve_right he,by simpa⟩
  obtain ⟨x,hx,small⟩ := exists_min_image K.missing K.ht ⟨_,hv'⟩
  have ht : 0 < K.dist (reg x) := Nat.pos_of_ne_zero (mt K.dist_zero.mp ((K.missing_mem x).mp hx).2)
  obtain ⟨d,hd,hh⟩ := K.descent ht
  have up : K.Up d := by unfold Up;rw [Cut.ht,hd];exact hh.symm
  have regu (y : D) (hy : 0 < K.ht y) (h' : K.ht y ≤ K.ht d) : minimalPeriod F y = 6 := by
    refine (H.lengths _).resolve_left fun he => ?_
    have m := small y ((K.missing_mem _).mpr ⟨he,fun k => (Nat.ne_of_gt hy) (K.dist_zero.mpr k)⟩)
    change K.ht d + 1 = K.ht x at hh
    omega
  obtain ⟨s,g⟩ := K.segment d up regu
  refine ⟨d,s,g,card_lt_card ⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨a,b⟩ := ((K.extend s g).missing_mem y).mp hy
    exact (K.missing_mem y).mpr ⟨a,fun e => b (Or.inl e)⟩
  · intro p
    exact (((K.extend s g).missing_mem x).mp (p hx)).2 (Or.inr ⟨d,g.top,Or.inr hd⟩)
end Cut

structure Net {D : Type} [Board D] [Fintype D] (H : Shell D) where
  cut : Cut H
  len : ℕ
  track : ℕ → Finset D
  level : ℕ → Region D → ℕ
  short : ∀ i d, d ∈ track i → i < len
  spec : ∀ d, cut.road d ↔ ∃ i, d ∈ track i ∨ j d ∈ track i
  lip : ∀ i d, level i (reg (j d)) ≤ level i (reg d) + 1
  up : ∀ i d, d ∈ track i → level i (reg (j d)) = level i (reg d) + 1
  zero : ∀ i k, i < k → k < len → ∀ d ∈ track i, level k (reg d) = 0
  simple : ∀ i, Set.InjOn (fun d => level i (reg d)) (track i)
  breaks : ∀ i, ((track i).filter fun d => t d ∉ track i).card ≤ 2

namespace Net
variable {D : Type} [Board D] [Fintype D] {H : Shell D} (N : Net H)

def beginAt (H : Shell D) : Net H where
  cut := {
    land := fun x => x = reg H.root
    road := fun _ => False
    root := rfl
    reverse := by simp
    closed := by simp
    connected := by intro p a _ v e;rw [e];exact a }
  len := 0
  track _ := ∅
  level _ _ := 0
  short := by simp
  spec := by simp
  lip := by simp
  up := by simp
  zero := by simp
  simple := by simp
  breaks := by simp

def add (s : Finset D) {d : D} (g : N.cut.Segment d s) : Net H where
  cut := N.cut.extend s g
  len := N.len + 1
  track i := if i = N.len then s else N.track i
  level i := if i = N.len then N.cut.dist else N.level i
  short i x h := by
    split at h
    · omega
    · have := N.short _ _ h;omega
  spec x := by
    change N.cut.road x ∨ x ∈ s ∨ j x ∈ s ↔ _
    constructor
    · rintro (h|h)
      · obtain ⟨i,a⟩ := (N.spec x).mp h
        have e : i ≠ N.len := (a.elim (N.short i _) (N.short i _)).ne
        exact ⟨i,by simpa only [if_neg e]⟩
      · exact ⟨N.len,by simpa only [if_pos]⟩
    · rintro ⟨i,h⟩
      split at h
      · exact Or.inr h
      · exact Or.inl ((N.spec _).mpr ⟨i,h⟩)
  lip i x := by
    split
    · exact N.cut.lip x
    · exact N.lip _ _
  up i x h := by
    split at h <;> rename_i e
    · rw [if_pos e];exact g.up _ h
    · rw [if_neg e];exact N.up _ _ h
  zero i k l kl x h := by
    split at h <;> rename_i e
    · omega
    · split
      · exact N.cut.dist_zero.mpr (N.cut.closed _ ((N.spec _).mpr ⟨i,Or.inl h⟩))
      · exact N.zero _ _ l (by omega) _ h
  simple i := by
    by_cases e : i = N.len
    · simp only [if_pos e];exact g.simple
    · simp only [if_neg e];exact N.simple _
  breaks i := by
    by_cases e : i = N.len
    · simp only [if_pos e]
      let b := s.filter fun x => x ≠ d ∧ t x ∉ s
      have sub : s.filter (fun x => t x ∉ s) ⊆ insert d b := by
        intro x hx
        obtain ⟨a,c⟩ := mem_filter.mp hx
        by_cases hd : x = d
        · exact mem_insert.mpr (Or.inl hd)
        exact mem_insert_of_mem (mem_filter.mpr ⟨a,hd,c⟩)
      have hb : b.card ≤ 1 := g.bends.trans (by split <;> decide)
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
    · simp only [if_neg e];exact N.breaks _

theorem finish (b : ℕ) (h : N.cut.missing.card ≤ b) :
    ∃ M : Net H, M.cut.Regular ∧ M.len ≤ N.len + b := by
  induction b generalizing N with
  | zero =>
    refine ⟨N,?_,le_rfl⟩
    by_contra a
    obtain ⟨d,s,g,l⟩ := N.cut.grow a
    omega
  | succ n ih =>
    by_cases v : N.cut.Regular
    · exact ⟨N,v,by omega⟩
    obtain ⟨d,s,g,l⟩ := N.cut.grow v
    obtain ⟨M,w,c⟩ := ih (N.add s g) (show (N.cut.extend s g).missing.card ≤ n by omega)
    change M.len ≤ N.len + 1 + n at c
    exact ⟨M,w,by omega⟩

theorem exists_net (H : Shell D) : ∃ N : Net H, N.cut.Regular ∧ N.len ≤ 60 := by
  have sub : (beginAt H).cut.missing ⊆ univ.filter fun d : D => minimalPeriod F d = 5 := by
    intro x h;exact mem_filter.mpr ⟨mem_univ _,(((beginAt H).cut.missing_mem _).mp h).1⟩
  exact (beginAt H).finish 60 ((card_le_card sub).trans H.pent_count.le)
end Net

/- Bounds on the finite exceptions. -/
section
variable {D : Type} [Fintype D]

theorem perm_count (p : Perm D) (b : D → Prop) [DecidablePred b] :
    (univ.filter fun d => b (p d)).card = (univ.filter b).card := by
  apply card_bij' (fun x _ => p x) (fun y _ => p.symm y)
  · simp
  · simp
  · simp
  · simp

theorem transition (p : Perm D) (s : Finset D) (n : ℕ)
    (h : (s.filter fun d => p d ∉ s).card ≤ n) :
    (univ.filter fun d => ¬ (p d ∈ s ↔ d ∈ s)).card ≤ 2*n := by
  let a := univ.filter (fun d => p d ∈ s)
  have c : a.card = s.card := by
    simpa using perm_count p (fun d => d ∈ s)
  have e : s \ a = s.filter fun d => p d ∉ s := by ext;simp [a]
  have l : (s \ a).card ≤ n := e.symm ▸ h
  have m : (a \ s).card ≤ n := by
    have b := card_sdiff_add_card_inter a s
    have d := card_sdiff_add_card_inter s a
    rw [inter_comm] at b;omega
  have y : univ.filter (fun d => ¬ (p d ∈ s ↔ d ∈ s)) ⊆ (s \ a) ∪ (a \ s) := by
    intro x hx;simp [a] at hx ⊢;tauto
  exact (card_le_card y).trans ((card_union_le ..).trans (by omega))

variable [Board D] {H : Shell D}
theorem Net.sparse (N : Net H) (i c : ℕ) :
    (univ.filter (fun d => ¬ (d ∈ N.track i → c < N.level i (reg d)))).card ≤ c+1 := by
  let s := univ.filter (fun d => ¬ (d ∈ N.track i → c < N.level i (reg d)))
  let h (d : D) := N.level i (reg d)
  have sub : s.image h ⊆ range (c+1) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    simp [s,h] at ha ⊢;omega
  have inj : Set.InjOn h s := N.simple i |>.mono (by intro d hd;simp [s] at hd;exact hd.1)
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

theorem Net.exclusive (N : Net H) (i : ℕ) (d : D) (h : d ∈ N.track i) :
    f d ∉ N.track i ∧ f (f d) ∉ N.track i := by
  have a : 2 < minimalPeriod F d := by rcases H.lengths d with e|e <;> omega
  constructor
  · intro k
    have e : f d = d := N.simple i k h (by simp)
    have l := (show IsPeriodicPt F 1 d from e).minimalPeriod_le (by decide)
    omega
  · intro k
    have e : f (f d) = d := N.simple i k h (by simp)
    have l := (show IsPeriodicPt F 2 d from e).minimalPeriod_le (by decide)
    omega
end

namespace Family
variable {I : Type} {E : I → Type} [∀ i, Board (E i)] [∀ i, Fintype (E i)]

instance : Board (Sigma E) where
  r d := ⟨d.1,r d.2⟩
  j d := ⟨d.1,j d.2⟩
  r3 := by rintro ⟨i,d⟩;simp
  j2 := by rintro ⟨i,d⟩;simp

def except (s : Set (Sigma E)) (i : I) := univ.filter fun d : E i => (⟨i,d⟩ : Sigma E) ∉ s
theorem out (s : Set (Sigma E)) (i : I) (d : E i) : d ∈ except s i ↔ ⟨i,d⟩ ∉ s := by
  simp [except]
def big (E : I → Type) [∀ i, Board (E i)] [∀ i, Fintype (E i)] : Filter (Sigma E) where
  sets := {s | ∃ c : ℕ, ∀ i, (except s i).card ≤ c}
  univ_sets := ⟨0,by simp [except]⟩
  sets_of_superset := by
    rintro s q ⟨c,h⟩ sub
    refine ⟨c,fun i => le_trans (card_le_card ?_) (h i)⟩
    exact fun d a => (out _ _ _).mpr (fun b => (out _ _ _).mp a (sub b))
  inter_sets := by
    rintro s q ⟨c,h⟩ ⟨b,g⟩
    refine ⟨c+b,fun i => le_trans (card_le_card ?_) ((card_union_le ..).trans (Nat.add_le_add (h i) (g i)))⟩
    intro d hd;simp only [out,Set.mem_inter_iff,mem_union] at hd ⊢;tauto

theorem stable (p : ∀ i, Perm (E i)) :
    Tendsto (fun d : Sigma E => (⟨d.1,p d.1 d.2⟩ : Sigma E)) (big E) (big E) := by
  rintro s ⟨c,h⟩
  refine ⟨c,fun i => le_trans (card_le_card_of_injOn (p i) ?_ (p i).injective.injOn) (h i)⟩
  intro d hd;simp only [Finset.mem_coe,out] at hd ⊢;exact hd

variable (H : ∀ i, Shell (E i))
def world : World (Sigma E) where
  large := big E
  rot := stable (fun _ => R)
  rev := stable (fun _ => J)
  flat := by
    refine ⟨60,fun i => le_trans (card_le_card ?_) (H i).pent_count.le⟩
    intro d hd
    refine mem_filter.mpr ⟨mem_univ _,((H i).lengths d).resolve_right ?_⟩
    intro h
    have e := iterate_minimalPeriod (f:=F) (x:=d)
    rw [h] at e
    exact (out _ _ _).mp hd (congrArg (Sigma.mk i) e)

def N (i : I) := (Net.exists_net (H i)).choose
theorem regN (i : I) : (N H i).cut.Regular := (Net.exists_net (H i)).choose_spec.1
theorem lenN (i : I) : (N H i).len ≤ 60 := (Net.exists_net (H i)).choose_spec.2

def chart : Field (world H) where
  track k x := x.2 ∈ (N H x.1).track k.val
  ht k x := if k.val < (N H x.1).len then (N H x.1).level k.val (reg x.2) else 0
  map x := ((N H x.1).cut.cells (regN H x.1)).choose x.2
  rot := by rintro ⟨i,d⟩; exact ((N H i).cut.cells (regN H i)).choose_spec.1 d
  flip := by
    rintro ⟨i,d⟩ g h
    apply ((N H i).cut.cells (regN H i)).choose_spec.2
    intro a
    obtain ⟨k,e⟩ := ((N H i).spec _).mp a
    have l := (e.elim ((N H i).short k _) ((N H i).short k _)).trans_le (lenN H i)
    exact e.elim (g ⟨k,l⟩) (h ⟨k,l⟩)
  ht_f := by
    rintro k ⟨i,d⟩
    change (if _ then (N H i).level k.val (reg (f d)) else _) = _
    rw [reg_f];rfl
  lip := by
    rintro k ⟨i,d⟩
    change (if k.val < (N H i).len then (N H i).level k.val (reg (j d)) else 0) ≤
      (if k.val < (N H i).len then (N H i).level k.val (reg d) else 0) + 1
    split
    · exact (N H i).lip k.val d
    · decide
  up := by
    rintro k ⟨i,d⟩ h
    change (if k.val < (N H i).len then (N H i).level k.val (reg (j d)) else 0) =
      (if k.val < (N H i).len then (N H i).level k.val (reg d) else 0) + 1
    rw [if_pos ((N H i).short k.val d h),if_pos ((N H i).short k.val d h)]
    exact (N H i).up _ _ h
  exclusive := by rintro k ⟨i,d⟩ h;exact (N H i).exclusive _ _ h
  zero := by
    rintro l k e ⟨i,d⟩ h
    dsimp only;split
    · exact (N H i).zero _ _ e (by assumption) d h
    · rfl
  high := by
    intro k c
    refine ⟨c+1,fun i => le_trans (card_le_card ?_) ((N H i).sparse k.val c)⟩
    intro d hd
    have n := (out _ _ _).mp hd
    change ¬ (d ∈ (N H i).track k.val → c <
      if k.val < (N H i).len then (N H i).level k.val (reg d) else 0) at n
    exact mem_filter.mpr ⟨mem_univ _,fun a => n (fun h => by rw [if_pos ((N H i).short _ _ h)];exact a h)⟩
  straight := by
    intro k
    refine ⟨4,fun i => le_trans (card_le_card ?_) (transition forwardStep ((N H i).track k.val) 2 ((N H i).breaks _))⟩
    intro d hd;exact mem_filter.mpr ⟨mem_univ _,(out _ _ _).mp hd⟩

include H in
theorem uniform_paint :
    ∃ b : ℕ, ∀ i, ∃ p : E i → Pigment, (∀ d, (p d).2.natAbs ≤ b) ∧
      (univ.filter fun d => ¬ (face (p d) (p (r d)) (p (r (r d))) ∧ edge (p d) (p (j d)))).card ≤ b := by
  obtain ⟨m,hm,c,hc⟩ := (chart H).painted
  obtain ⟨n,hn⟩ := (hm.image (fun x => x.2.natAbs)).bddAbove
  exact ⟨n+c,fun i => ⟨fun d => m ⟨i,d⟩,fun d => le_trans (hn ⟨_,⟨⟨i,d⟩,rfl⟩,rfl⟩) (by omega),
    le_trans (card_le_card (fun d hd => (out _ _ _).mpr (mem_filter.mp hd).2)) ((hc i).trans (Nat.le_add_left c n))⟩⟩
end Family

/- Sum the local conservation law and retain only confirmed dimers.
   A maximal extension can add edges only next to exceptional darts. -/
section
variable {D : Type} [Board D] [Fintype D]
def Good (p : D → Pigment) (d : D) :=
  face (p d) (p (r d)) (p (r (r d))) ∧ edge (p d) (p (j d))
instance (p : D → Pigment) (d : D) : Decidable (Good p d) := by unfold Good;infer_instance
def hits (p : D → Pigment) := univ.filter fun d => (p d).1 = C
def bad (p : D → Pigment) := univ.filter fun d => ¬ Good p d

theorem sum_hits (p : D → Pigment) (b : ℕ) (bound : ∀ d, (p d).2.natAbs ≤ b)
    (h : (bad p).card ≤ b) :
    9 * (hits p).card ≤ 2 * Fintype.card D + b * (9 + 6*b) := by
  let err (d : D) : ℤ := if ¬ Good p d then 1 else 0
  let a (d : D) : ℤ := if (p d).1 = C then 1 else 0
  let w (d : D) := (p d).2
  have ye : ∑ d, err d = ((bad p).card : ℤ) := by simp only [err,sum_boole,bad]
  have ya : ∑ d, a d = ((hits p).card : ℤ) := by simp only [a,sum_boole,hits]
  have u (d : D) : w d + w (j d) ≤ err d * (2*b) := by
    by_cases k : Good p d
    · unfold w err;rw [k.2.2,if_neg (not_not.mpr k),zero_mul]
    · unfold w err;rw [if_pos k,one_mul];have := bound d;have := bound (j d);omega
  have e : ∑ d, w d ≤ ↑((bad p).card) * (b : ℤ) := by
    have z := sum_le_sum (s:=univ) (fun d _ => u d)
    have y : ∑ d, w (j d) = ∑ d, w d := Equiv.sum_comp J w
    rw [sum_add_distrib,y,← sum_mul,ye] at z;linarith
  have q : ∀ x y z : Ink, legal x y z →
      3*((if x=C then 1 else 0)+(if y=C then 1 else 0)+(if z=C then 1 else 0)) = 2+bill x := by decide
  have v (d : D) : 3*(a d+a (r d)+a (r (r d))) ≤
      2+(w d+w (r d)+w (r (r d))) + err d * (9+3*b) := by
    by_cases k : Good p d
    · unfold a w err;rw [if_neg (not_not.mpr k),zero_mul,add_zero,k.1.2,q _ _ _ k.1.1]
    · have e (x : D) : a x ≤ 1 := by unfold a;split <;> decide
      have z (x : D) : -(b : ℤ) ≤ w x := by unfold w;have := bound x;omega
      unfold err;rw [if_pos k,one_mul]
      linarith [e d,e (r d),e (r (r d)),z d,z (r d),z (r (r d))]
  have k := sum_le_sum (s:=univ) (fun d _ => v d)
  have s (w : D → ℤ) : (∑ d, w (r d)) = ∑ d, w d := Equiv.sum_comp R w
  have z (w : D → ℤ) : (∑ d, w (r (r d))) = ∑ d, w d := Equiv.sum_comp (R*R) w
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,z,s,ya,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,z,s,← sum_mul,ye] at k
  have v' : (9:ℤ)*(hits p).card ≤ 2*Fintype.card D + (bad p).card*(9 + 6*(b:ℤ)) := by linarith
  have w' : 9*(hits p).card ≤ 2*Fintype.card D + (bad p).card*(9 + 6*b) := by exact_mod_cast v'
  exact w'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

def Loose (s : Finset D) := (∀ d ∈ s, j d ∈ s) ∧ (∀ d ∈ s, r d ∉ s)
def covered (s : Finset D) (d : D) := d ∈ s ∨ r d ∈ s ∨ r (r d) ∈ s
def full (s : Finset D) := Loose s ∧ ∀ d, covered s d ∨ covered s (j d)

theorem extend_pairs (H : Shell D) (s : Finset D) (l : Loose s) :
    ∃ m, s ⊆ m ∧ full m := by
  let all := (univ : Finset (Finset D)).filter (fun m => s ⊆ m ∧ Loose m)
  have h : s ∈ all := mem_filter.mpr ⟨mem_univ _,Subset.rfl,l⟩
  obtain ⟨m,hm,k⟩ := exists_max_image all card ⟨s,h⟩
  obtain ⟨_,a,b⟩ := mem_filter.mp hm
  refine ⟨m,a,b,fun d => ?_⟩
  by_contra! e
  unfold covered at e
  push Not at e
  obtain ⟨⟨p,q,u⟩,w,z,y⟩ := e
  have nr (x : D) : r x ≠ x := fun f =>
    (show IsPeriodicPt R 1 x from f).minimalPeriod_le (by decide) |>.not_gt (by rw [H.triple];decide)
  have nj (x : D) : r x ≠ j x := by
    intro g
    have c : IsPeriodicPt F 1 (j x) := by change f (j x) = j x;rw [fj,g]
    have o := c.minimalPeriod_le (by decide)
    rcases H.lengths (j x) with v|v <;> omega
  let t := insert d (insert (j d) m)
  have lo : Loose t := by
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl|l
      · exact mem_insert_of_mem (mem_insert_self ..)
      rcases mem_insert.mp l with rfl|l
      · rw [j2];exact mem_insert_self ..
      exact mem_insert_of_mem (mem_insert_of_mem (b.1 _ l))
    · intro x hx hh
      simp only [t,mem_insert] at hx hh
      rcases hx with rfl|rfl|g
      · exact hh.elim (nr _) (fun a => a.elim (nj _) q)
      · exact hh.elim (fun k => nj _ (k.trans (j2 _).symm)) (fun a => a.elim (nr _) z)
      rcases hh with rfl|k|k
      · exact u (by simpa)
      · rw [← k,r3] at y;exact y g
      · exact b.2 _ g k
  have ss : m ⊂ t := ⟨fun _ h => mem_insert_of_mem (mem_insert_of_mem h),fun g => p (g (mem_insert_self ..))⟩
  exact (card_lt_card ss).not_ge (k t (mem_filter.mpr ⟨mem_univ _,a.trans ss.1,lo⟩))

def claim (p : D → Pigment) :=
  univ.filter fun d => Good p d ∧ Good p (j d) ∧ (p d).1 = C ∧ (p (j d)).1 = C
theorem claim_loose (p : D → Pigment) : Loose (claim p) := by
  constructor
  · intro d h
    obtain ⟨_,a,b,c,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,b,by rw [j2];exact ⟨a,e,c⟩⟩
  · intro d h g
    have v := (mem_filter.mp h).2.1.1.1
    rw [(mem_filter.mp h).2.2.2.1,(mem_filter.mp g).2.2.2.1] at v
    simp [legal] at v

def sound (p : D → Pigment) (d : D) := Good p d ∧ Good p (j d)
def safe (p : D → Pigment) (d : D) := sound p d ∧ sound p (r d) ∧ sound p (r (r d))
theorem confirmed {p : D → Pigment} {m : Finset D} (h : claim p ⊆ m) (b : Loose m)
    (d : D) (a : d ∈ m) (u : safe p d) : (p d).1 = W ∨ (p d).1 = C := by
  have cho (x : D) (g : sound p x) (z : (p x).1 = C) : x ∈ m :=
    h (mem_filter.mpr ⟨mem_univ _,g.1,g.2,z,g.1.2.1.1.mp z⟩)
  rcases u.1.1.1.1 with e|e|e|e
  · exact Or.inl e.1
  · exact Or.inr e.1
  · exact False.elim (b.2 _ a (cho _ u.2.1 e.2.1))
  · exact False.elim (b.2 _ (cho _ u.2.2 e.2.2) (by simpa))

def fails (u : D → Prop) := univ.filter (fun d => ¬u d)
theorem mem_fails (u : D → Prop) (d : D) : d ∈ fails u ↔ ¬ u d := by simp [fails]
theorem fails_and (u v : D → Prop) :
    (fails (fun d => u d ∧ v d)).card ≤ (fails u).card + (fails v).card := by
  refine (card_le_card ?_).trans (card_union_le ..)
  intro d h;simp [fails] at h ⊢;tauto
theorem fails_perm (u : D → Prop) (e : Perm D) :
    (fails (fun d => u (e d))).card = (fails u).card :=
  perm_count e (fun d => ¬ u d)

theorem fail_bound (p : D → Pigment) :
    (fails (fun d => safe p d ∧ safe p (j d))).card ≤ 12 * (bad p).card := by
  have g : (fails (Good p)).card = (bad p).card := by
    unfold fails bad;apply congrArg Finset.card;congr 1
  have a : (fails (sound p)).card ≤ 2*(bad p).card := by
    have h := fails_and (Good p) (fun d => Good p (J d))
    rw [fails_perm,g] at h
    exact h.trans (by omega)
  have b : (fails (safe p)).card ≤ 6*(bad p).card := by
    have h := (fails_and (sound p) (fun d => sound p (R d) ∧ sound p ((R*R : Perm D) d))).trans
      (Nat.add_le_add le_rfl (fails_and (fun d => sound p (R d)) (fun d => sound p ((R*R : Perm D) d))))
    rw [fails_perm,fails_perm] at h
    exact h.trans (by omega)
  have h := fails_and (safe p) (fun d => safe p (J d))
  rw [fails_perm] at h
  exact h.trans (by omega)

theorem matching_bound (H : Shell D) (p : D → Pigment) (b : ℕ)
    (bound : ∀ d, (p d).2.natAbs ≤ b) (h : (bad p).card ≤ b) :
    ∃ m : Finset D, full m ∧ 9*m.card ≤ 2*Fintype.card D + b*(117+6*b) := by
  obtain ⟨m,l,g⟩ := extend_pairs H _ (claim_loose p)
  have s : m ⊆ hits p ∪ fails (fun d => safe p d ∧ safe p (j d)) := by
    intro d hd
    by_cases e : safe p d ∧ safe p (j d)
    · refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,?_⟩))
      rcases confirmed l g.1 d hd e.1 with c|c
      · rcases confirmed l g.1 _ (g.1.1 _ hd) e.2 with u|u
        · exact False.elim (e.1.1.1.2.1.2 ⟨c,u⟩)
        · exact e.1.1.1.2.1.1.mpr u
      · exact c
    · exact mem_union.mpr (Or.inr ((mem_fails _ _).mpr e))
  have a := (card_le_card s).trans (card_union_le ..)
  have u := fail_bound p
  have q := sum_hits p b bound h
  exact ⟨m,g,by nlinarith⟩
end

open OMA.S_fullerene_saturation_number_constant SimpleGraph

structure Cage where
  n : ℕ
  G : SimpleGraph (Fin n)
  dec : DecidableRel G.Adj
  rot : Fin n → Fin n → Fin n
  good : @IsFullerene n G dec rot

namespace Cage
variable (Q : Cage)

instance : DecidableRel Q.G.Adj := Q.dec
theorem spin (d : Q.G.Dart) :
    Q.G.Adj d.fst (Q.rot d.fst d.snd) ∧ Q.rot d.fst d.snd ≠ d.snd ∧
      Q.rot d.fst (Q.rot d.fst (Q.rot d.fst d.snd)) = d.snd :=
  Q.good.2.2.2.1 _ _ d.adj
def turn (d : Q.G.Dart) : Q.G.Dart := ⟨(d.fst,Q.rot d.fst d.snd),(Q.spin d).1⟩
instance : Board Q.G.Dart where
  r := Q.turn
  j := Dart.symm
  r3 d := Dart.ext _ _ (Prod.ext rfl (Q.spin d).2.2)
  j2 d := d.symm_symm

theorem rot_fst (d : Q.G.Dart) : (r d).fst = d.fst := rfl
theorem rot_ne (d : Q.G.Dart) : r d ≠ d := fun h =>
  (Q.spin d).2.1 (congrArg (fun e : Q.G.Dart => e.snd) h)
theorem rot2_ne (d : Q.G.Dart) : r (r d) ≠ d := by
  intro h;exact Q.rot_ne d ((congrArg r h.symm).trans (r3 d))
theorem triple (d : Q.G.Dart) : minimalPeriod R d = 3 := by
  have h := (show IsPeriodicPt R 3 d from r3 d).minimalPeriod_le (by decide)
  have l := per_pos R d
  have e := iterate_minimalPeriod (f:=R) (x:=d)
  interval_cases k : minimalPeriod R d
  · exact False.elim (Q.rot_ne d e)
  · exact False.elim (Q.rot2_ne d e)
  · rfl
theorem double (d : Q.G.Dart) : minimalPeriod J d = 2 := by
  have h := (show IsPeriodicPt J 2 d from j2 d).minimalPeriod_le (by decide)
  have l := per_pos J d
  have e := iterate_minimalPeriod (f:=J) (x:=d)
  interval_cases k : minimalPeriod J d
  · exact False.elim (d.symm_ne e)
  · rfl

theorem cubic : Fintype.card Q.G.Dart = Q.n * 3 := by
  rw [dart_card_eq_sum_degrees];simp [Q.good.1]

theorem around_node {d e : Q.G.Dart} (h : e.fst = d.fst) :
    e = d ∨ e = r d ∨ e = r (r d) := by
  let s := univ.filter fun x : Q.G.Dart => x.fst = d.fst
  have a : ({d,r d,r (r d)} : Finset Q.G.Dart) = s := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [s,Q.rot_fst]
    change (univ.filter (fun x : Q.G.Dart => x.fst = d.fst)).card ≤ _
    rw [dart_fst_fiber_card_eq_degree,Q.good.1]
    have n : d ≠ r d := (Q.rot_ne d).symm
    have l : d ≠ r (r d) := (Q.rot2_ne d).symm
    have c : r d ≠ r (r d) := (Q.rot_ne (r d)).symm
    simp [n,l,c]
  have b : e ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [← a] at b;simpa using b

theorem reach (u v : Fin Q.n) : Q.G.Reachable u v := by
  have l : ({u,v} : Finset (Fin Q.n)).card < (univ : Finset (Fin Q.n)).card := by
    rw [card_univ,Fintype.card_fin]
    have a := card_insert_le u ({v} : Finset (Fin Q.n))
    rw [card_singleton] at a;have := Q.good.2.1;omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card l
  let z := ({a,a} : Set (Fin Q.n))ᶜ
  have u' : u ∈ z := by simp [z];simp at ha;exact Ne.symm ha.1
  have v' : v ∈ z := by simp [z];simp at ha;exact Ne.symm ha.2
  exact Reachable.map (SimpleGraph.Embedding.induce z).toHom
    ((Q.good.2.2.1 a a).preconnected ⟨u,u'⟩ ⟨v,v'⟩)

theorem connected (p : Q.G.Dart → Prop) (a : ∀ d, p d → p (r d)) (b : ∀ d, p d → p (j d))
    (x : Q.G.Dart) (h : p x) : ∀ d, p d := by
  let S (v : Fin Q.n) := ∀ d : Q.G.Dart, d.fst = v → p d
  have gen (d : Q.G.Dart) (hd : p d) : S d.fst := by
    intro e he
    rcases Q.around_node he with rfl|rfl|rfl
    · exact hd
    · exact a d hd
    · exact a _ (a d hd)
  have route {u v : Fin Q.n} (w : Q.G.Walk u v) : S u → S v := by
    induction w with
    | nil => exact id
    | cons e w ih =>
      intro z
      let d : Q.G.Dart := ⟨(_, _),e⟩
      exact ih (gen (j d) (b d (z d rfl)))
  intro d
  exact (Q.reach x.fst d.fst).elim fun w => route w (gen x h) d rfl

theorem period (d : Q.G.Dart) :
    minimalPeriod F d = minimalPeriod (faceMap Q.rot) d.toProd := by
  have g : Semiconj Dart.toProd (F : Perm Q.G.Dart) (faceMap Q.rot) := fun _ => rfl
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  unfold IsPeriodicPt IsFixedPt
  rw [← (g.iterate_right n) d,Dart.toProd_injective.eq_iff]

theorem euler : Fintype.card (Node Q.G.Dart) + Fintype.card (Region Q.G.Dart) =
    Fintype.card (Side Q.G.Dart) + 2 := by
  have e := Q.good.2.2.2.2.2
  have w : (Fintype.card (Region Q.G.Dart) : ℚ) =
      ∑ d ∈ univ.filter (fun d : Fin Q.n × Fin Q.n => Q.G.Adj d.1 d.2),
        1 / (minimalPeriod (faceMap Q.rot) d : ℚ) := by
    rw [count]
    apply sum_bij (fun d _ => d.toProd)
    · exact fun d _ => mem_filter.mpr ⟨mem_univ _,d.adj⟩
    · exact fun _ _ _ _ eq => Dart.toProd_injective eq
    · exact fun y hy => ⟨⟨y,(mem_filter.mp hy).2⟩,mem_univ _,rfl⟩
    · intro d _;rw [Q.period]
  rw [← w] at e
  have x : Q.n*3 = Fintype.card (Node Q.G.Dart)*3 := Q.cubic.symm.trans (uniform R 3 Q.triple)
  have y : Q.n*3 = Fintype.card (Side Q.G.Dart)*2 := Q.cubic.symm.trans (uniform J 2 Q.double)
  have xx : (Q.n:ℚ)*3 = Fintype.card (Node Q.G.Dart)*3 := by exact_mod_cast x
  have yy : (Q.n:ℚ)*3 = Fintype.card (Side Q.G.Dart)*2 := by exact_mod_cast y
  suffices k : (Fintype.card (Node Q.G.Dart):ℚ) + Fintype.card (Region Q.G.Dart) =
      Fintype.card (Side Q.G.Dart) + 2 by exact_mod_cast k
  linarith

def shell : Shell Q.G.Dart where
  root := Classical.choice (Fintype.card_pos_iff.mp (by rw [Q.cubic];have := Q.good.2.1;omega))
  triple := Q.triple
  double := Q.double
  lengths d := by rw [Q.period];exact Q.good.2.2.2.2.1 _ _ d.adj
  connected p a b := Q.connected p a b _
  euler := Q.euler

theorem unique {s : Finset Q.G.Dart} (h : Loose s) {d e : Q.G.Dart}
    (hd : d ∈ s) (he : e ∈ s) (eq : d.fst = e.fst) : d = e := by
  rcases Q.around_node eq with a|a|a
  · exact a
  · exact False.elim (h.2 _ he (a ▸ hd))
  · exact False.elim (h.2 _ hd (by rw [a,r3];exact he))

theorem orient {s : Finset Q.G.Dart} (h : Loose s) {a : Sym2 (Fin Q.n)}
    (ha : a ∈ s.image Dart.edge) (v : Fin Q.n) (hv : v ∈ a) :
    ∃ d ∈ s, d.fst = v ∧ d.edge = a := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  rcases Sym2.mem_iff.mp hv with e|e
  · exact ⟨d,hd,e.symm,rfl⟩
  · exact ⟨d.symm,h.1 d hd,e.symm,d.edge_symm⟩

theorem meets {s : Finset Q.G.Dart} {d : Q.G.Dart} (h : covered s d) :
    ∃ e ∈ s.image Dart.edge, ∃ v, v ∈ d.edge ∧ v ∈ e := by
  have a : ∃ e ∈ s, d.fst = e.fst := by
    rcases h with h|h|h
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,rfl⟩
  obtain ⟨e,he,eq⟩ := a
  exact ⟨e.edge,mem_image_of_mem _ he,d.fst,Sym2.mem_iff.mpr (Or.inl rfl),Sym2.mem_iff.mpr (Or.inl eq)⟩

theorem match_of_full {s : Finset Q.G.Dart} (h : full s) :
    IsMaximalMatching Q.G (s.image Dart.edge) := by
  refine ⟨?_,?_,?_⟩
  · intro e he;obtain ⟨d,_,rfl⟩ := mem_image.mp he;exact d.edge_mem
  · intro e he e' he' hn v hv hv'
    obtain ⟨x,hx,gx,ex⟩ := Q.orient h.1 he v hv
    obtain ⟨y,hy,gy,ey⟩ := Q.orient h.1 he' v hv'
    exact hn (ex.symm.trans ((congrArg Dart.edge (Q.unique h.1 hx hy (gx.trans gy.symm))).trans ey))
  · rintro ⟨u,v⟩ hu
    let d : Q.G.Dart := ⟨(u,v),hu⟩
    change ∃ e ∈ s.image Dart.edge, ∃ w, w ∈ d.edge ∧ w ∈ e
    rcases h.2 d with a|a
    · exact Q.meets a
    · rw [← d.edge_symm];exact Q.meets a

theorem edges_card {s : Finset Q.G.Dart} (h : Loose s) :
    s.card = (s.image Dart.edge).card * 2 := by
  rw [card_eq_sum_card_fiberwise (f:=Dart.edge) (t:=s.image Dart.edge)
    (fun d hd => mem_image_of_mem _ hd)]
  refine sum_const_nat fun e he => ?_
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  have f : s.filter (fun x => x.edge = d.edge) = {d,d.symm} := by
    ext x
    simp only [mem_filter,dart_edge_eq_iff,mem_insert,mem_singleton]
    exact ⟨And.right,fun g => ⟨by rcases g with rfl|rfl;exact hd;exact h.1 d hd,g⟩⟩
  rw [f,card_pair d.symm_ne.symm]
end Cage

theorem answer :
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (rot : Fin n → Fin n → Fin n), IsFullerene G rot →
        ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C := by
  obtain ⟨b,k⟩ := Family.uniform_paint (E := fun Q : Cage => Q.G.Dart) Cage.shell
  let c := b*(117+6*b)
  have make (Q : Cage) : ∃ M : Finset (Sym2 (Fin Q.n)), IsMaximalMatching Q.G M ∧
      (M.card : ℝ) ≤ Q.n / 3 + (c : ℝ) := by
    obtain ⟨p,bound,ex⟩ := k Q
    obtain ⟨s,hs,l⟩ := matching_bound Q.shell p b bound ex
    refine ⟨s.image Dart.edge,Q.match_of_full hs,?_⟩
    rw [Q.cubic,Q.edges_card hs.1] at l
    change 9 * ((s.image Dart.edge).card * 2) ≤ 2 * (Q.n*3) + c at l
    have y : (9:ℝ) * (((s.image Dart.edge).card:ℝ)*2) ≤ 2*((Q.n:ℝ)*3) + c := by exact_mod_cast l
    linarith [Nat.cast_nonneg (α:=ℝ) c]
  exact ⟨(c:ℝ),fun n G dec rot h => make ⟨n,G,dec,rot,h⟩⟩

end
end StripCover

theorem OMA.solution : type_of% @OMA.S_fullerene_saturation_number_constant.main := by
  exact StripCover.answer
