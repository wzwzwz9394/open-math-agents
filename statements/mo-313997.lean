import Mathlib

/-!
# Link invariants under complete occlusion

Source: https://mathoverflow.net/questions/313997
Credit: @0u-Y

The question explicitly includes links, even an unlink of arbitrarily
many components seen as a single loop. We use polygonal representatives
of nonempty tame unoriented links. The target Y is arbitrary.

Project along the vertical direction. At a crossing the front strand
passes over the other one. Fully hidden strands supply no extra marked
crossings, component counts or multiplicities. We allow the observer
the entire frontmost spatial point on every line of sight, including
its height. This retains the projected trace and the over and under
information at ordinary crossings. The equal views used in the proof
always hide a whole extra sublink strictly behind a fixed visible one.
The front sublink itself and all of its crossing data stay unchanged.

The result needs only invariance under particularly simple motions of
a single rectangular component. Its four vertices move continuously,
it never degenerates or touches the other components, and all those
other components stay fixed. The theorem concludes that every invariant
readable from these views is constant.
-/

namespace OMA.S_mo_313997

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def skew (d : Plane) : Plane := (-d.2,d.1)

def box (p d : Plane) (z r : ℝ) (u : Plane) : Space :=
  (p + u.1 • d + (u.2*r) • skew d, z + u.2*(1-r))

def rim : Set Plane :=
  {u | u.1 ∈ Set.Icc 0 1 ∧ u.2 ∈ Set.Icc 0 1 ∧
    (u.1 = 0 ∨ u.1 = 1 ∨ u.2 = 0 ∨ u.2 = 1)}

def frame (p d : Plane) (z r : ℝ) : Set Space := box p d z r '' rim

open Set

def edge (a d : Space) : Set Space := (fun t : ℝ => a + t • d) '' Icc 0 1

def Polygonal (S : Set Space) : Prop :=
  ∃ E : Finset (Space × Space), S = ⋃ e ∈ E, edge e.1 e.2

/-- A simple polygonal closed curve, parametrized on the boundary of a square. -/
def Loop (f : Plane → Space) : Prop :=
  ContinuousOn f rim ∧ InjOn f rim ∧ Polygonal (f '' rim)

/-- A finite disjoint union of polygonal circles. -/
inductive Link : Set Space → Prop where
  | empty : Link ∅
  | add {L : Set Space} (hl : Link L) (f : Plane → Space) (hf : Loop f)
      (hd : Disjoint L (f '' rim)) : Link (L ∪ f '' rim)

/-- Frontmost point above each position in the plane, looking from positive z. -/
def visible (L : Set Space) : Set Space :=
  {x | x ∈ L ∧ ∀ y ∈ L, x.1 = y.1 → y.2 ≤ x.2}

/-- Only a very restricted family of link isotopies is needed.
One component stays rectangular and moves by continuous changes of its
base point, edge vector, height and tilt. All other components stay fixed.
The frame is required to remain embedded and disjoint throughout. -/
def MotionInvariant {Y : Type*} (V : Set Space → Y) : Prop :=
  ∀ (L : Set Space), Link L →
    ∀ (p d : ℝ → Plane) (z r : ℝ → ℝ), Continuous p → Continuous d →
      Continuous z → Continuous r →
      ContinuousOn (fun a : ℝ × Plane => box (p a.1) (d a.1) (z a.1) (r a.1) a.2)
        ((Icc (0:ℝ) 1) ×ˢ rim) →
      (∀ t ∈ Icc (0:ℝ) 1, d t ≠ 0 ∧ Loop (box (p t) (d t) (z t) (r t)) ∧
        Disjoint L (frame (p t) (d t) (z t) (r t))) →
      V (L ∪ frame (p 0) (d 0) (z 0) (r 0)) = V (L ∪ frame (p 1) (d 1) (z 1) (r 1))

/-- It suffices to compare a link and a sublink of it with exactly the same front view. -/
def Readable {Y : Type*} (V : Set Space → Y) : Prop :=
  ∀ L K, Link L → Link K → K ⊆ L → visible L = visible K → V L = V K

theorem main :
    ∀ {Y : Type*} (V : Set Space → Y), MotionInvariant V → Readable V →
      ∀ L K : Set Space, Link L → L.Nonempty → Link K → K.Nonempty → V L = V K := by
  sorry

end OMA.S_mo_313997
