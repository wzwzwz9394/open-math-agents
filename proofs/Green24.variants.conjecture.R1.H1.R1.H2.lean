import OMAReductions.R_Green24_variants_conjecture_R1_H1_R1

-- Step Green24.variants.conjecture.R1.H1.R1.H2: hypothesis H2 of reduction Green24.variants.conjecture.R1.H1.R1
-- Credit: @EugeneDraitsev

/-!
# Green 24. A uniform upper bound for genuine affine copies of {0,1,3}.

The finite-set estimates below are adapted from Truth Mines, AffineTriples.
Source: https://github.com/autonomy414941/truth-mines/tree/d2d1202e41dc6f5d2ab34a29b50cb165786d9277/TruthMines/AffineTriples
See https://github.com/tomato414941/truth-mines/pull/894.
This single-file adaptation uses the induction and the diagonal identity,
omits the exact extremal formula, and derives an explicit threshold of 66*m.
Each included module has been modified to use the host imports, syntax,
sections and local options. The translation cancellation in Induction.lean
is proved explicitly to keep ambient simp rules from changing the maps.
The original author and license notices are retained.

MIT License

Copyright (c) 2026 tomato414941

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The files carrying an Apache-2.0 header in this directory are modified
versions of scalar parts of the Lean proof accompanying

Affine copies of {0, 1, 3} in sets of integers
by 102 GPT-6.3 Astra agents
https://doi.org/10.5281/zenodo.25136342
Source archive green24.zip, revision 5683c0b37626e485a95b8ac32d4fc3bb542fd893

Their original license is included in LICENSE-Apache-2.0. The adaptations
change the estimates, proofs, imports and namespace as documented in the
README. The original archive's notice concerns its separate statement
module and quotations of that module in its paper.
The Apache License 2.0 is included in this repository's LICENSE.
-/

-- Adapted from Basic.lean
section

/- # Counting affine copies of {0,1,3} in an integer set -/

open Finset

namespace TruthMines.AffineTriples

/-- Both signs of the step are allowed. The first two points determine the third. -/
def copies (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun (x,y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card

end TruthMines.AffineTriples

end

-- Adapted from Count.lean
section

/- # Pair projections and partitions of the solution set -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

noncomputable section

abbrev ISet := Finset ℤ

/-- All estimates use real cardinalities. -/
def wt (A : ISet) : ℝ := A.card

theorem wt_nonneg (A : ISet) : 0 ≤ wt A := by unfold wt; positivity

theorem wt_pos {A : ISet} (ha : A.Nonempty) : 1 ≤ wt A := by
  unfold wt
  exact_mod_cast card_pos.mpr ha

@[simp] theorem wt_empty : wt ∅ = 0 := by simp [wt]

def triples (A B C : ISet) (d : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ B ×ˢ C).filter fun (x,y,z) => 2*x + z = 3*y + d

@[simp] theorem mem_triples {A B C : ISet} {x y z d : ℤ} :
    (x,y,z) ∈ triples A B C d ↔ x ∈ A ∧ y ∈ B ∧ z ∈ C ∧ 2*x+z = 3*y+d := by
  simp [triples, and_assoc]

def hits (A B C : ISet) (d : ℤ) : ℝ := (triples A B C d).card

theorem cap_first (A B C : ISet) (d : ℤ) : hits A B C d ≤ wt A * wt B := by
  unfold hits wt
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => (p.1, p.2.1))
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,_,_⟩ := mem_triples.mp h
    exact mem_product.mpr ⟨hx,hy⟩
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g he
    simp only [mem_coe, mem_triples, Prod.mk.injEq] at h g he ⊢
    omega

theorem cap_ends (A B C : ISet) (d : ℤ) : hits A B C d ≤ wt A * wt C := by
  unfold hits wt
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => (p.1, p.2.2))
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,_,hz,_⟩ := mem_triples.mp h
    exact mem_product.mpr ⟨hx,hz⟩
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g he
    simp only [mem_coe, mem_triples, Prod.mk.injEq] at h g he ⊢
    omega

theorem cap_last (A B C : ISet) (d : ℤ) : hits A B C d ≤ wt B * wt C := by
  unfold hits wt
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => p.2)
  · rintro ⟨x,y,z⟩ h
    obtain ⟨_,hy,hz,_⟩ := mem_triples.mp h
    exact mem_product.mpr ⟨hy,hz⟩
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g he
    simp only [mem_coe, mem_triples, Prod.mk.injEq] at h g he ⊢
    omega

/-- A two-part disjoint partition of a finite set. -/
structure Parts (A X Y : ISet) : Prop where
  mem : ∀ i, i ∈ A ↔ i ∈ X ∨ i ∈ Y
  sep : ∀ i ∈ X, i ∉ Y

namespace Parts

variable {A X Y : ISet} (p : Parts A X Y)
include p

theorem weight : wt A = wt X + wt Y := by
  have he : A = X ∪ Y := by ext i; rw [p.mem, mem_union]
  rw [he, wt, card_union_of_disjoint (disjoint_left.mpr p.sep), Nat.cast_add]
  rfl

theorem left (B C : ISet) (d : ℤ) :
    hits A B C d = hits X B C d + hits Y B C d := by
  have he : triples A B C d = triples X B C d ∪ triples Y B C d := by
    ext ⟨x,y,z⟩
    simp only [mem_union, mem_triples, p.mem]
    tauto
  have hd : Disjoint (triples X B C d) (triples Y B C d) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y,z⟩ h g
    exact p.sep x (mem_triples.mp h).1 (mem_triples.mp g).1
  simp only [hits, he, card_union_of_disjoint hd, Nat.cast_add]

theorem mid (B C : ISet) (d : ℤ) :
    hits B A C d = hits B X C d + hits B Y C d := by
  have he : triples B A C d = triples B X C d ∪ triples B Y C d := by
    ext ⟨x,y,z⟩
    simp only [mem_union, mem_triples, p.mem]
    tauto
  have hd : Disjoint (triples B X C d) (triples B Y C d) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y,z⟩ h g
    exact p.sep y (mem_triples.mp h).2.1 (mem_triples.mp g).2.1
  simp only [hits, he, card_union_of_disjoint hd, Nat.cast_add]

end Parts

end

end TruthMines.AffineTriples

end

-- Adapted from Defs.lean
section

/-
Adapted from Green24/SharpDefs.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Scalar estimates for the integer recurrence

The three-length kernel measures a centered slice. We retain explicit
slack in both comparisons to pay for the rounding of discrete counts.
-/

namespace TruthMines.AffineTriples

noncomputable section

/-- Symmetric centered area, in terms of lengths. -/
def phi (x y z : ℝ) : ℝ :=
  (2 * (x*y + x*z + y*z) - x^2 - y^2 - z^2 +
    (max (x-y-z) 0)^2 + (max (y-x-z) 0)^2 + (max (z-x-y) 0)^2) / 4

/-- A nonnegative linear majorant in the three pair products. -/
def Fits (P Q R : ℝ) : Prop :=
  0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ R ∧
    ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ P*(a*b) + Q*(a*c) + R*(b*c)

/-- The geometric properties needed from the common scalar kernel. -/
structure PhiFacts : Prop where
  swap12 (a b c : ℝ) : phi a b c = phi b a c
  swap23 (a b c : ℝ) : phi a b c = phi a c b
  nonneg {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ phi a b c
  cap12 {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ a*b
  cap13 {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ a*c
  cap23 {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → phi a b c ≤ b*c
  mono3 {a b c d : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → c ≤ d → phi a b c ≤ phi a b d
  price {a b c l : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ l →
    phi a b c ≤ l*b + max (a-l) 0 * max (c-l) 0
  support {a b c : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∃ P Q R : ℝ, Fits P Q R ∧ phi a b c = P*(a*b) + Q*(a*c) + R*(b*c)

abbrev Tri := Fin 3 → ℝ

def tot (a : Tri) : ℝ := a 0 + a 1 + a 2

def pair (a b : Tri) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cyc (a b : Tri) : ℝ := a 0 * b 1 + a 1 * b 2 + a 2 * b 0

/-- Half the extra deficit supplied by the parity split. -/
def gap (a b : Tri) (x y : ℝ) : ℝ := x*y - 3 * pair a b / 2 - 3*x^2/4

/-- Clipped area bound from three blocks, before conditioning on a finer bit. -/
def wrap (u b : Tri) (z : ℝ) : ℝ :=
  3 * (phi (u 0) z (b 1) + phi (u 1) z (b 2) + phi (u 2) z (b 0))

/-- Six terms after conditioning the three blocks on one more bit. -/
def mix (a c d : Tri) (v w : ℝ) : ℝ :=
  3 * ((phi (a 0) v (d 1) + phi (a 0) w (c 1)) +
       (phi (a 1) v (d 2) + phi (a 1) w (c 2)) +
       (phi (a 2) v (d 0) + phi (a 2) w (c 0)))

/-- The two-parity bound when the common price does not exceed either mass. -/
def Low : Prop :=
  ∀ {a b : Tri} {x y M h : ℝ}, 0 ≤ a → 0 ≤ b → tot a = x → tot b = y →
    x + y = M → 0 < x → x ≤ y → 0 ≤ h → h ≤ x →
    3*(M-h)*(y*(x-h)*cyc (a+b) a + x*(y-h)*cyc (a+b) b) ≤
      M*x*y*((M-3*h/2)^2 - h^2/1000 + max 0 (gap a b x y))

/-- Boundary estimate for the remaining scalar problem. -/
def Gate : Prop :=
  ∀ {a b : Tri} {t y z : ℝ}, 0 ≤ a → 0 ≤ b → tot a = t → tot b = y →
    0 < t → t ≤ y → 0 ≤ z → z ≤ y → (y/2 ≤ t ∨ gap a b t y ≤ t*(t+y)/10000) →
    wrap (a+b) b z ≤ 2*(t+y)*z - z^2 - (t+y)*z/500000 + max 0 (gap a b t y)

/-- For high prices either the mixed contribution alone satisfies its bound,
or the mixed and internal contributions together obey the required bound. -/
def High : Prop :=
  ∀ {a b c d : Tri} {t y v w : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → b = c+d →
    tot a = t → tot b = y → 0 ≤ t → t ≤ y → 0 < y → 0 ≤ w → w ≤ v → v+w ≤ y →
    mix a c d v w ≤ 2*t*(v+w) - t*(v+w)/1000000 + gap a b t y ∨
    mix a c d v w + mix b d c v w ≤
      2*(t+y)*(v+w) - (v+w)^2 - (v+w)^2/1000000 + max 0 (gap a b t y)

end

end TruthMines.AffineTriples

end

-- Adapted from Residues.lean
section

/- # Residue partitions and the three possible endpoint blocks -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

def slice (A : ISet) (k r : ℤ) := A.filter fun x => x % k = r

@[simp] theorem mem_slice {x k r : ℤ} {A : ISet} :
    x ∈ slice A k r ↔ x ∈ A ∧ x % k = r := mem_filter

theorem Parts.restrict {A X Y : ISet} (p : Parts A X Y) (k r : ℤ) :
    Parts (slice A k r) (slice X k r) (slice Y k r) where
  mem i := by simp only [mem_slice, p.mem]; tauto
  sep i h g := p.sep i (mem_slice.mp h).1 (mem_slice.mp g).1

theorem keep_last {X Y Z : ISet} {d k r : ℤ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, 2*x+z = 3*y+d → z % k = r) :
    hits X Y Z d = hits X Y (slice Z k r) d := by
  unfold hits
  congr 2
  ext ⟨x,y,z⟩
  simp only [mem_triples, mem_slice]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,⟨c,h x a y b z c e⟩,e⟩,
    fun ⟨a,b,⟨c,_⟩,e⟩ => ⟨a,b,c,e⟩⟩

theorem keep_middle {X Y Z : ISet} {d k r : ℤ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, 2*x+z = 3*y+d → y % k = r) :
    hits X Y Z d = hits X (slice Y k r) Z d := by
  unfold hits
  congr 2
  ext ⟨x,y,z⟩
  simp only [mem_triples, mem_slice]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,⟨b,h x a y b z c e⟩,c,e⟩,
    fun ⟨a,⟨b,_⟩,c,e⟩ => ⟨a,b,c,e⟩⟩

/-- Either orientation of the three residue classes. -/
def Turn (s : ℤ) := s = 1 ∨ s = 2

theorem turn_mod {d : ℤ} (hd : d % 3 ≠ 0) : Turn (d%3) := by unfold Turn; omega

def others (A : ISet) := A.filter fun x => x % 3 ≠ 0

theorem zero_third (A : ISet) : Parts A (slice A 3 0) (others A) where
  mem i := by simp only [others, mem_filter, mem_slice]; tauto
  sep i h g := (mem_filter.mp g).2 (mem_slice.mp h).2

theorem nonzero_thirds (A : ISet) {s : ℤ} (hs : Turn s) :
    Parts (others A) (slice A 3 s) (slice A 3 (3-s)) where
  mem i := by
    simp only [others, mem_filter, mem_slice]
    by_cases h : i ∈ A
    · simp only [h, true_and]
      rcases hs with rfl | rfl <;> omega
    · simp [h]
  sep i h g := by
    have := (mem_slice.mp h).2
    have := (mem_slice.mp g).2
    rcases hs with rfl | rfl <;> omega

noncomputable def bins (A : ISet) (s : ℤ) : Tri :=
  ![wt (slice A 3 0), wt (slice A 3 s), wt (slice A 3 (3-s))]

theorem bins_nn (A : ISet) (s : ℤ) : 0 ≤ bins A s := by
  intro i
  fin_cases i <;> exact wt_nonneg _

theorem bins_tot (A : ISet) {s : ℤ} (hs : Turn s) : tot (bins A s) = wt A := by
  change wt (slice A 3 0) + wt (slice A 3 s) + wt (slice A 3 (3-s)) = _
  rw [(zero_third A).weight, (nonzero_thirds A hs).weight, add_assoc]

theorem Parts.bins_add {A X Y : ISet} (p : Parts A X Y) (s : ℤ) :
    bins A s = bins X s + bins Y s := by
  funext i
  fin_cases i
  · exact (p.restrict 3 0).weight
  · exact (p.restrict 3 s).weight
  · exact (p.restrict 3 (3-s)).weight

theorem third_left (X Y Z : ISet) (d : ℤ) {s : ℤ} (hs : Turn s) :
    hits X Y Z d = hits (slice X 3 0) Y Z d + hits (slice X 3 s) Y Z d +
      hits (slice X 3 (3-s)) Y Z d := by
  rw [(zero_third X).left, (nonzero_thirds X hs).left, add_assoc]

theorem third_middle (X Y Z : ISet) (d : ℤ) {s : ℤ} (hs : Turn s) :
    hits X Y Z d = hits X (slice Y 3 0) Z d + hits X (slice Y 3 s) Z d +
      hits X (slice Y 3 (3-s)) Z d := by
  rw [(zero_third Y).mid, (nonzero_thirds Y hs).mid, add_assoc]

theorem equal_thirds (X Y Z : ISet) {s : ℤ} (hs : Turn s) :
    hits X Y Z 0 =
      hits (slice X 3 0) Y (slice Z 3 0) 0 +
      hits (slice X 3 s) Y (slice Z 3 s) 0 +
      hits (slice X 3 (3-s)) Y (slice Z 3 (3-s)) 0 := by
  have hh (r : ℤ) : hits (slice X 3 r) Y Z 0 = hits (slice X 3 r) Y (slice Z 3 r) 0 := by
    apply keep_last
    intro x h y _ z _ e
    have := (mem_slice.mp h).2
    omega
  rw [third_left X Y Z 0 hs, hh 0, hh s, hh (3-s)]

theorem shifted_thirds (X Y Z : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s) :
    hits X Y Z d =
      hits (slice X 3 0) Y (slice Z 3 s) d +
      hits (slice X 3 s) Y (slice Z 3 (3-s)) d +
      hits (slice X 3 (3-s)) Y (slice Z 3 0) d := by
  rw [third_left X Y Z d hs]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    apply keep_last
    intro x h y _ z _ e
    have := (mem_slice.mp h).2
    rcases hs with h | h <;> omega

end TruthMines.AffineTriples

end

-- Adapted from Kernel.lean
section

/-
Adapted from Green24/SharpKernel.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Supporting the symmetric area by pair products

A nonnegative quadratic form with unit diagonal yields a majorant for `phi`.
For three lengths forming a strict triangle, a sum of two squares gives such
a form vanishing at those lengths. Outside the triangle region a single pair
product is already exact.
-/

namespace TruthMines.AffineTriples

noncomputable section
namespace PhiKernel

private lemma swap12 (a b c : ℝ) : phi a b c = phi b a c := by
  unfold phi
  rw [show c-b-a = c-a-b by ring]
  ring

private lemma swap23 (a b c : ℝ) : phi a b c = phi a c b := by
  unfold phi
  rw [show a-c-b = a-b-c by ring]
  ring

/-- Combine the two opposite excesses into a single absolute value. -/
lemma phi_abs (a c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    phi a b c = a*c - ((max (a+c-b) 0)^2 - (max (|a-c|-b) 0)^2)/4 := by
  have h₁ : (max (a-b-c) 0)^2 + (max (c-a-b) 0)^2 = (max (|a-c|-b) 0)^2 := by
    rcases le_total 0 (a-c) with h | h
    · rw [abs_of_nonneg h, max_eq_right (show c-a-b ≤ 0 by linarith),
        show a-c-b = a-b-c by ring]
      ring
    · rw [abs_of_nonpos h, max_eq_right (show a-b-c ≤ 0 by linarith),
        show -(a-c)-b = c-a-b by ring]
      ring
  have h₂ : (max (a+c-b) 0)^2 + (max (b-a-c) 0)^2 = (a+c-b)^2 := by
    rcases le_total 0 (a+c-b) with h | h
    · rw [max_eq_left h, max_eq_right (show b-a-c ≤ 0 by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (show 0 ≤ b-a-c by linarith)]
      ring
  unfold phi
  linarith only [h₁, h₂]

/-- At most one excess is positive, so the same `q` can pay for each. -/
private lemma hinge_bound {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (h₁ : 0 ≤ a-b-c → (a-b-c)^2 ≤ q) (h₂ : 0 ≤ b-a-c → (b-a-c)^2 ≤ q)
    (h₃ : 0 ≤ c-a-b → (c-a-b)^2 ≤ q) :
    4 * phi a b c ≤ 2 * (a*b + a*c + b*c) - a^2 - b^2 - c^2 + q := by
  unfold phi
  rcases le_total 0 (a-b-c) with h | h
  · rw [max_eq_left h, max_eq_right (show b-a-c ≤ 0 by linarith),
      max_eq_right (show c-a-b ≤ 0 by linarith)]
    linarith only [h₁ h]
  rw [max_eq_right h]
  rcases le_total 0 (b-a-c) with k | k
  · rw [max_eq_left k, max_eq_right (show c-a-b ≤ 0 by linarith)]
    linarith only [h₂ k]
  rw [max_eq_right k]
  rcases le_total 0 (c-a-b) with m | m
  · rw [max_eq_left m]
    linarith only [h₃ m]
  · rw [max_eq_right m]
    linarith only [hq]

private lemma price_small {a b c l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hla : l ≤ a) (hlc : l ≤ c) :
    phi a b c ≤ l*b + (a-l)*(c-l) := by
  have h := hinge_bound ha hb hc (sq_nonneg (a+c-b-2*l))
    (fun h => pow_le_pow_left₀ h (by linarith only [hlc]) 2)
    (fun h => by
      rw [← neg_sq (a+c-b-2*l)]
      exact pow_le_pow_left₀ h (by linarith only [hl]) 2)
    (fun h => pow_le_pow_left₀ h (by linarith only [hla]) 2)
  linarith only [h]

private lemma cap13 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ a*c := by
  simpa using price_small ha hb hc le_rfl ha hc

private lemma cap12 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ a*b := by
  rw [swap23]
  exact cap13 ha hc hb

private lemma cap23 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    phi a b c ≤ b*c := by
  rw [swap12]
  exact cap13 hb ha hc

private lemma price {a b c l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 0 ≤ l) :
    phi a b c ≤ l*b + max (a-l) 0 * max (c-l) 0 := by
  rcases le_total a l with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
    exact (cap12 ha hb hc).trans (mul_le_mul_of_nonneg_right h hb)
  rcases le_total c l with k | k
  · rw [max_eq_right (sub_nonpos.mpr k), mul_zero, add_zero, mul_comm l b]
    exact (cap23 ha hb hc).trans (mul_le_mul_of_nonneg_left k hb)
  rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr k)]
  exact price_small ha hb hc hl h k

private def gram (u v w x y z : ℝ) : ℝ :=
  x^2 + y^2 + z^2 + 2*u*x*y + 2*v*x*z + 2*w*y*z

/-- Minimize the form in each coordinate to bound the corresponding excess. -/
private lemma gram_fits {u v w : ℝ} (h : ∀ x y z : ℝ, 0 ≤ gram u v w x y z) :
    Fits ((1+u)/2) ((1+v)/2) ((1+w)/2) := by
  unfold gram at h
  have hu : 0 ≤ 1+u := by linarith only [h 1 1 0]
  have hv : 0 ≤ 1+v := by linarith only [h 1 0 1]
  have hw : 0 ≤ 1+w := by linarith only [h 0 1 1]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  intro a b c ha hb hc
  have hbound := hinge_bound ha hb hc (h a b c)
    (fun e => by
      calc
        (a-b-c)^2 ≤ (a+u*b+v*c)^2 := pow_le_pow_left₀ e
          (by linarith only [mul_nonneg hu hb, mul_nonneg hv hc]) 2
        _ ≤ _ := by linarith only [h (-(u*b+v*c)) b c])
    (fun e => by
      calc
        (b-a-c)^2 ≤ (b+u*a+w*c)^2 := pow_le_pow_left₀ e
          (by linarith only [mul_nonneg hu ha, mul_nonneg hw hc]) 2
        _ ≤ _ := by linarith only [h a (-(u*a+w*c)) c])
    (fun e => by
      calc
        (c-a-b)^2 ≤ (c+v*a+w*b)^2 := pow_le_pow_left₀ e
          (by linarith only [mul_nonneg hv ha, mul_nonneg hw hb]) 2
        _ ≤ _ := by linarith only [h a b (-(v*a+w*b))])
  linarith only [hbound]

/-- A form with a prescribed triangle in its null space. The single free
cosine `u` lies between -1 and 1 by the triangle inequalities. -/
private lemma triangle_gram {a b c : ℝ} (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    ∃ u v w : ℝ, (∀ x y z : ℝ, 0 ≤ gram u v w x y z) ∧ gram u v w a b c = 0 := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hc₀ : 0 < c := by linarith
  have hd : 0 < 2*a*b := by positivity
  let u := (c^2-a^2-b^2)/(2*a*b)
  let v := -(a+u*b)/c
  let w := -(b+u*a)/c
  have hu : -1 ≤ u := by
    apply (le_div_iff₀ hd).mpr
    have h : (a-b)^2 ≤ c^2 := sq_le_sq' (by linarith) (by linarith)
    linarith only [h]
  have hu' : u ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [pow_le_pow_left₀ hc₀.le hc.le 2]
  have hs : 0 ≤ 1-u^2 := by linarith only [sq_le_sq' hu hu']
  have eu : c^2 = a^2+b^2+2*u*a*b := by
    have h : u*(2*a*b) = c^2-a^2-b^2 := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  have ev : v*c = -(a+u*b) := div_mul_cancel₀ _ hc₀.ne'
  have ew : w*c = -(b+u*a) := div_mul_cancel₀ _ hc₀.ne'
  have decomp (x y z : ℝ) : c^2 * gram u v w x y z =
      (c*x-a*z+u*(c*y-b*z))^2 + (1-u^2)*(c*y-b*z)^2 := by
    unfold gram
    linear_combination z^2 * eu + 2*c*x*z * ev + 2*c*y*z * ew
  refine ⟨u, v, w, ?_, ?_⟩
  · intro x y z
    refine nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hc₀)
    rw [decomp]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hs (sq_nonneg _))
  · have h : c^2 * gram u v w a b c = 0 := by rw [decomp]; ring
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hc₀.ne')

private lemma flat {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a+c ≤ b) :
    phi a b c = a*c := by
  unfold phi
  rw [max_eq_right (show a-b-c ≤ 0 by linarith),
    max_eq_left (show 0 ≤ b-a-c by linarith), max_eq_right (show c-a-b ≤ 0 by linarith)]
  ring

private lemma support {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ P Q R : ℝ, Fits P Q R ∧ phi a b c = P*(a*b) + Q*(a*c) + R*(b*c) := by
  rcases le_or_gt (b+c) a with h | h₁
  · refine ⟨0, 0, 1, ⟨le_rfl, le_rfl, zero_le_one, ?_⟩, ?_⟩
    · intro x y z hx hy hz
      simpa using cap23 hx hy hz
    · rw [swap12, flat hb hc h]
      ring
  rcases le_or_gt (a+c) b with h | h₂
  · refine ⟨0, 1, 0, ⟨le_rfl, zero_le_one, le_rfl, ?_⟩, ?_⟩
    · intro x y z hx hy hz
      simpa using cap13 hx hy hz
    · rw [flat ha hc h]
      ring
  rcases le_or_gt (a+b) c with h | h₃
  · refine ⟨1, 0, 0, ⟨zero_le_one, le_rfl, le_rfl, ?_⟩, ?_⟩
    · intro x y z hx hy hz
      simpa using cap12 hx hy hz
    · rw [swap23, flat ha hb h]
      ring
  obtain ⟨u, v, w, hpos, heq⟩ := triangle_gram h₁ h₂ h₃
  refine ⟨(1+u)/2, (1+v)/2, (1+w)/2, gram_fits hpos, ?_⟩
  unfold phi
  rw [max_eq_right (show a-b-c ≤ 0 by linarith), max_eq_right (show b-a-c ≤ 0 by linarith),
    max_eq_right (show c-a-b ≤ 0 by linarith)]
  unfold gram at heq
  linarith only [heq]

end PhiKernel

/-- The geometric, price and supporting-product properties of the area kernel. -/
theorem phiFacts : PhiFacts where
  swap12 := PhiKernel.swap12
  swap23 := PhiKernel.swap23
  nonneg := by
    intro a b c ha hb hc
    obtain ⟨P, Q, R, ⟨hp, hq, hr, _⟩, he⟩ := PhiKernel.support ha hb hc
    rw [he]
    positivity
  cap12 := PhiKernel.cap12
  cap13 := PhiKernel.cap13
  cap23 := PhiKernel.cap23
  mono3 := by
    intro a b c d ha hb hc hd
    obtain ⟨P, Q, R, ⟨_, hq, hr, hfit⟩, he⟩ := PhiKernel.support ha hb (hc.trans hd)
    rw [he]
    refine (hfit ha hb hc).trans ?_
    gcongr
  price := PhiKernel.price
  support := PhiKernel.support

end

end TruthMines.AffineTriples

end

-- Adapted from Chain.lean
section

/- # Ordered chains and a discrete three-length bound -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

/-- Remove the least first endpoint and greatest last endpoint. On the
removed boundary the value of 2x+z determines both endpoints. -/
private theorem peel (A B C : ISet) (d : ℤ)
    (ha : A.Nonempty) (hc : C.Nonempty) :
    hits A B C d ≤ wt B + hits (A.erase (A.min' ha)) B (C.erase (C.max' hc)) d := by
  let a := A.min' ha
  let c := C.max' hc
  let S := triples A B C d
  let U := triples (A.erase a) B (C.erase c) d
  have sub : U ⊆ S := by
    rintro ⟨x,y,z⟩ h
    simp only [U,S,mem_triples,mem_erase] at h ⊢
    tauto
  have bd {x y z : ℤ} (h : (x,y,z) ∈ S \ U) :
      a ≤ x ∧ z ≤ c ∧ (x = a ∨ z = c) ∧ 2*x+z = 3*y+d := by
    simp only [U,S,mem_sdiff,mem_triples,mem_erase] at h
    exact ⟨min'_le _ _ h.1.1, le_max' _ _ h.1.2.2.1, by tauto, h.1.2.2.2⟩
  have hcard : (S \ U).card ≤ B.card := by
    apply card_le_card_of_injOn (fun p => p.2.1)
    · rintro ⟨x,y,z⟩ h
      exact (mem_triples.mp (mem_sdiff.mp h).1).2.1
    · rintro ⟨x,y,z⟩ h ⟨r,s,t⟩ k he
      have h₁ := bd h
      have h₂ := bd k
      change y = s at he
      simp only [Prod.mk.injEq]
      omega
  change (S.card : ℝ) ≤ (B.card : ℝ) + (U.card : ℝ)
  rw [← Nat.cast_add, Nat.cast_le]
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Each of k successive chains contributes at most the middle cardinality.
The remaining rectangle contributes at most its area. -/
theorem chain_bound (A B C : ISet) (d : ℤ) (k : ℕ)
    (ha : k ≤ A.card) (hc : k ≤ C.card) :
    hits A B C d ≤ (k : ℝ) * wt B + (wt A - k) * (wt C - k) := by
  induction k generalizing A C with
  | zero => simpa using cap_ends A B C d
  | succ k ih =>
    have h₁ := card_pos.mp (by omega : 0 < A.card)
    have h₂ := card_pos.mp (by omega : 0 < C.card)
    have ea := card_erase_of_mem (min'_mem A h₁)
    have ec := card_erase_of_mem (max'_mem C h₂)
    have h := ih (A.erase (A.min' h₁)) (C.erase (C.max' h₂)) (by omega) (by omega)
    refine (peel A B C d h₁ h₂).trans ((add_le_add le_rfl h).trans (le_of_eq ?_))
    unfold wt
    rw [ea, ec, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

private theorem central_bound (A B C : ISet) (d : ℤ)
    (ha : wt A ≤ wt B + wt C) (hb : wt B ≤ wt A + wt C) (hc : wt C ≤ wt A + wt B) :
    hits A B C d ≤ phi (wt A) (wt B) (wt C) + 1/4 := by
  let k := (A.card + C.card - B.card) / 2
  have na : A.card ≤ B.card + C.card := by unfold wt at ha; exact_mod_cast ha
  have nb : B.card ≤ A.card + C.card := by unfold wt at hb; exact_mod_cast hb
  have nc : C.card ≤ A.card + B.card := by unfold wt at hc; exact_mod_cast hc
  have hp := chain_bound A B C d k (by unfold k; omega) (by unfold k; omega)
  have hlo : (2:ℝ)*k + wt B ≤ wt A + wt C := by
    unfold wt
    exact_mod_cast (show 2*k+B.card ≤ A.card+C.card by unfold k; omega)
  have hhi : wt A + wt C ≤ (2:ℝ)*k + wt B + 1 := by
    unfold wt
    exact_mod_cast (show A.card+C.card ≤ 2*k+B.card+1 by unfold k; omega)
  unfold phi
  rw [max_eq_right (by linarith only [ha] : wt A - wt B - wt C ≤ 0),
    max_eq_right (by linarith only [hb] : wt B - wt A - wt C ≤ 0),
    max_eq_right (by linarith only [hc] : wt C - wt A - wt B ≤ 0)]
  linarith only [hp, mul_nonneg (sub_nonneg.mpr hhi)
    (show 0 ≤ wt A + wt C - (2:ℝ)*k - wt B + 1 by linarith only [hlo])]

/-- At most one quarter of a solution is lost in passing to the area. -/
theorem discrete (A B C : ISet) (d : ℤ) :
    hits A B C d ≤ phi (wt A) (wt B) (wt C) + 1/4 := by
  rcases le_total (wt A) (wt B + wt C) with ha | ha
  · rcases le_total (wt B) (wt A + wt C) with hb | hb
    · rcases le_total (wt C) (wt A + wt B) with hc | hc
      · exact central_bound A B C d ha hb hc
      rw [phiFacts.swap23]
      rw [PhiKernel.phi_abs _ _ (wt_nonneg C), max_eq_right (sub_nonpos.mpr hc)]
      linarith only [cap_first A B C d, sq_nonneg (max (|wt A - wt B| - wt C) 0)]
    rw [PhiKernel.phi_abs _ _ (wt_nonneg B), max_eq_right (sub_nonpos.mpr hb)]
    linarith only [cap_ends A B C d, sq_nonneg (max (|wt A - wt C| - wt B) 0)]
  rw [phiFacts.swap12, PhiKernel.phi_abs _ _ (wt_nonneg A), max_eq_right (sub_nonpos.mpr ha)]
  linarith only [cap_last A B C d, sq_nonneg (max (|wt B - wt C| - wt A) 0)]

theorem priced (A B C : ISet) (d : ℤ) {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ wt A) (hc : r ≤ wt C) :
    hits A B C d ≤ r * wt B + (wt A - r) * (wt C - r) + 1/4 := by
  have h := phiFacts.price (wt_nonneg A) (wt_nonneg B) (wt_nonneg C) hr
  rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hc)] at h
  exact (discrete A B C d).trans (add_le_add h le_rfl)

end TruthMines.AffineTriples

end

-- Adapted from Defect.lean
section

/- # The exact cost of missing endpoint pairs -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

noncomputable section

def defect (X : ISet) : ℝ := wt X ^ 2 - 3 * hits X X X 0

def budget (W Z : ℝ) : ℝ := W^2 - (max (W-Z) 0)^2

/-- Error after assigning half the endpoint set's deficit to this shift. -/
def extra (X Y : ISet) (d : ℤ) : ℝ :=
  3 * hits X Y X d - budget (wt X) (wt Y) - defect X / 2

def missing (X : ISet) : ℝ :=
  pair (bins X 1) (bins X 1) - hits X X X 0

theorem budget_big {W Z : ℝ} (h : W ≤ Z) : budget W Z = W^2 := by
  simp [budget, max_eq_right (sub_nonpos.mpr h)]

theorem budget_small {W Z : ℝ} (h : Z ≤ W) : budget W Z = 2*W*Z-Z^2 := by
  rw [budget, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem budget_mono {W Z Z' : ℝ} (h : Z ≤ Z') : budget W Z ≤ budget W Z' := by
  unfold budget
  exact sub_le_sub_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max
    (sub_le_sub_left h W) le_rfl) _) (W^2)

theorem budget_add (W Z : ℝ) : budget W Z + budget Z W = 2*W*Z := by
  rcases le_total W Z with h | h
  · rw [budget_big h, budget_small h]; ring
  · rw [budget_big h, budget_small h]; ring

theorem unshifted_cap (X Y Z : ISet) {s : ℤ} (hs : Turn s) :
    hits X Y Z 0 ≤ pair (bins X s) (bins Z s) := by
  rw [equal_thirds X Y Z hs]
  exact add_le_add (add_le_add (cap_ends _ _ _ _) (cap_ends _ _ _ _)) (cap_ends _ _ _ _)

theorem shifted_cap (X Y Z : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s) :
    hits X Y Z d ≤ cyc (bins X s) (bins Z s) := by
  rw [shifted_thirds X Y Z hs hd]
  exact add_le_add (add_le_add (cap_ends _ _ _ _) (cap_ends _ _ _ _)) (cap_ends _ _ _ _)

@[simp] theorem bins0 (X : ISet) (s : ℤ) : bins X s 0 = wt (slice X 3 0) := rfl
@[simp] theorem bins1 (X : ISet) (s : ℤ) : bins X s 1 = wt (slice X 3 s) := rfl
@[simp] theorem bins2 (X : ISet) (s : ℤ) : bins X s 2 = wt (slice X 3 (3-s)) := rfl

theorem shifted_area (X Y Z : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s) :
    3 * hits X Y Z d ≤ wrap (bins X s) (bins Z s) (wt Y) + 9/4 := by
  rw [shifted_thirds X Y Z hs hd]
  have H := add_le_add (add_le_add
    (discrete (slice X 3 0) Y (slice Z 3 s) d)
    (discrete (slice X 3 s) Y (slice Z 3 (3-s)) d))
    (discrete (slice X 3 (3-s)) Y (slice Z 3 0) d)
  simp only [wrap, bins0, bins1, bins2]
  linarith only [H]

theorem missing_nonneg (X : ISet) : 0 ≤ missing X :=
  sub_nonneg.mpr (unshifted_cap X X X (Or.inl rfl))

theorem missing_eq (X : ISet) {s : ℤ} (hs : Turn s) :
    missing X = pair (bins X s) (bins X s) - hits X X X 0 := by
  rcases hs with rfl | rfl
  · rfl
  change pair (bins X 1) (bins X 1) - _ = _
  unfold pair
  congr 1
  let a := bins X 1
  change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = a 0 * a 0 + a 2 * a 2 + a 1 * a 1
  ring

theorem trit_balance (u : Tri) :
    pair u u + 2 * cyc u u = tot u ^ 2 := by unfold pair cyc tot; ring

theorem trit_sq (u : Tri) : tot u ^ 2 ≤ 3 * pair u u := by
  unfold pair tot
  nlinarith only [sq_nonneg (u 0-u 1), sq_nonneg (u 1-u 2), sq_nonneg (u 2-u 0)]

/-- The diagonal and the two directions of rotation exhaust all endpoint pairs.
In particular the full cost is automatically paid if the middle is at least as large. -/
theorem extra_direct (X Y : ISet) {d : ℤ} (hd : d%3 ≠ 0) :
    extra X Y d ≤ (max (wt X - wt Y) 0)^2 - 3*missing X/2 := by
  have hs := turn_mod hd
  have h := trit_balance (bins X (d%3))
  rw [bins_tot X hs] at h
  rw [extra, budget, defect, missing_eq X hs]
  linarith only [h, shifted_cap X Y X hs rfl (d := d)]

theorem extra_up {X Y : ISet} {d : ℤ} (hd : d%3 ≠ 0) (h : wt X ≤ wt Y) :
    extra X Y d ≤ -3*missing X/2 := by
  have H := extra_direct X Y hd
  rw [max_eq_right (sub_nonpos.mpr h)] at H
  linarith only [H]

end

end TruthMines.AffineTriples

end

-- Adapted from Allowance.lean
section

/- # Quantitative induction bounds for one set and a shifted pair -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

noncomputable section

/-- This threshold is chosen to make all comparisons elementary.
Sharp numerical constants are not needed for a bounded remainder. -/
def cutoff : ℝ := 10^22
def moderate : ℝ := 10^25
def ceiling : ℝ := 10^56

/-- Linear control supplies a reserve at small sets. The absolute bound
is used when the other residue class is absent or very small. -/
def GoodD (X : ISet) : Prop :=
  -defect X / 2 ≤ ceiling ∧ (X.Nonempty → -defect X / 2 ≤ 100 * wt X - 25)

/-- A large excess is possible in the induction only with a small partner.
It is then charged a fixed amount per pair of elements. -/
def Charge (W Z E : ℝ) : Prop :=
  E ≤ 100*W ∧ (E ≤ moderate ∨
    (E + W*Z/100000000000000 ≤ 100*W ∧ E + W*Z/100000000000000 ≤ ceiling))

def GoodE (X Y : ISet) (d : ℤ) := Charge (wt X) (wt Y) (extra X Y d)

theorem GoodD.linear {A : ISet} (h : GoodD A) : -defect A/2 ≤ 100 * wt A := by
  rcases A.eq_empty_or_nonempty with h₀ | h₁
  · subst A
    simp [defect, hits, triples]
  · linarith only [h.2 h₁]

theorem Charge.plain {W Z E : ℝ} (h : E ≤ 100*W) (g : E ≤ moderate) :
    Charge W Z E := ⟨h,Or.inl g⟩

theorem Charge.cheap {W Z E : ℝ} (hw : 0 ≤ W) (he : E ≤ 0) : Charge W Z E :=
  .plain (he.trans (by positivity)) (he.trans (by unfold moderate; positivity))

theorem Charge.empty {W E : ℝ} (hl : E ≤ 100*W) (hc : E ≤ ceiling) : Charge W 0 E :=
  ⟨hl,Or.inr (by simp [hl,hc])⟩

theorem Charge.of_small {W Z E : ℝ} (hw : W ≤ cutoff) (h : E ≤ 100*W) :
    Charge W Z E := by
  refine .plain h ?_
  unfold cutoff at hw
  unfold moderate
  linarith only [h,hw]

theorem extra_empty (X : ISet) (d : ℤ) : extra X ∅ d = -defect X/2 := by
  rw [extra, wt_empty, budget_small (wt_nonneg X)]
  simp [hits, triples]
  ring

theorem goodE_empty (X : ISet) (d : ℤ) (h : GoodD X) : GoodE X ∅ d := by
  rw [GoodE, extra_empty, wt_empty]
  exact Charge.empty h.linear h.1

theorem goodE_up {X Y : ISet} {d : ℤ} (hd : d%3 ≠ 0) (h : wt X ≤ wt Y) : GoodE X Y d :=
  Charge.cheap (wt_nonneg _) (by linarith only [extra_up hd h, missing_nonneg X])

end

end TruthMines.AffineTriples

end

-- Adapted from Scale.lean
section

/- # Affine changes of variables and a decreasing diameter -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

def liftSet (X : ISet) (k r : ℤ) := X.image fun x => k*x+r

def lowerSet (X : ISet) (k r : ℤ) := (slice X k r).image fun x => x/k

theorem mem_lift {X : ISet} {k r x : ℤ} :
    x ∈ liftSet X k r ↔ ∃ z ∈ X, k*z+r = x := mem_image

theorem lift_lower (X : ISet) (k r : ℤ) :
    liftSet (lowerSet X k r) k r = slice X k r := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_lift.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    have eq := Int.emod_add_mul_ediv u k
    rw [(mem_slice.mp hu).2, add_comm] at eq
    rwa [eq]
  · intro hx
    refine mem_lift.mpr ⟨x/k,mem_image_of_mem _ hx,?_⟩
    rw [add_comm, ← (mem_slice.mp hx).2]
    exact Int.emod_add_mul_ediv x k

theorem card_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    (liftSet X k r).card = X.card := by
  apply card_image_of_injective
  exact fun _ _ h => mul_left_cancel₀ hk (add_right_cancel h)

theorem wt_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    wt (liftSet X k r) = wt X := by rw [wt,card_lift X hk]; rfl

theorem wt_lower (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    wt (lowerSet X k r) = wt (slice X k r) := by
  rw [← wt_lift (lowerSet X k r) hk r,lift_lower]

theorem hits_lift (X Y Z : ISet) {k i j l d e : ℤ} (hk : k ≠ 0)
    (h : k*e + 2*i+l = 3*j+d) :
    hits (liftSet X k i) (liftSet Y k j) (liftSet Z k l) d = hits X Y Z e := by
  unfold hits
  apply congrArg (Nat.cast : ℕ → ℝ)
  symm
  refine card_nbij' (fun (x,y,z) => (k*x+i,k*y+j,k*z+l))
    (fun (x,y,z) => ((x-i)/k,(y-j)/k,(z-l)/k)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨a,b,c,hp⟩ := mem_triples.mp hp
    exact mem_triples.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b,mem_image_of_mem _ c,
      by linear_combination k*hp+h⟩
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨a,b,c,hp⟩ := mem_triples.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_lift.mp a
    obtain ⟨v,hv,rfl⟩ := mem_lift.mp b
    obtain ⟨w,hw,rfl⟩ := mem_lift.mp c
    simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hk,mem_coe,mem_triples]
    refine ⟨hu,hv,hw,mul_left_cancel₀ hk ?_⟩
    linear_combination hp-h
  · rintro ⟨x,y,z⟩ _
    simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hk]
  · rintro ⟨x,y,z⟩ hp
    obtain ⟨a,b,c,_⟩ := mem_triples.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_lift.mp a
    obtain ⟨v,hv,rfl⟩ := mem_lift.mp b
    obtain ⟨w,hw,rfl⟩ := mem_lift.mp c
    simp only [add_sub_cancel_right, Int.mul_ediv_cancel_left _ hk]

theorem defect_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) :
    defect (liftSet X k r) = defect X := by
  rw [defect,wt_lift X hk,hits_lift X X X hk (e := 0) (by ring)]
  rfl

theorem goodD_lift (X : ISet) {k : ℤ} (hk : k ≠ 0) (r : ℤ) (h : GoodD X) :
    GoodD (liftSet X k r) := by
  unfold GoodD
  rw [defect_lift X hk,wt_lift X hk,← card_pos,card_lift X hk,card_pos]
  exact h

theorem extra_lift (X Y : ISet) {k i j d e : ℤ} (hk : k ≠ 0)
    (h : k*e + 2*i+i = 3*j+d) :
    extra (liftSet X k i) (liftSet Y k j) d = extra X Y e := by
  rw [extra, hits_lift X Y X hk h,wt_lift X hk,wt_lift Y hk,defect_lift X hk]
  rfl

theorem goodE_lift (X Y : ISet) {k i j d e : ℤ} (hk : k ≠ 0)
    (h : k*e + 2*i+i = 3*j+d) (g : GoodE X Y e) :
    GoodE (liftSet X k i) (liftSet Y k j) d := by
  rw [GoodE, extra_lift X Y hk h, wt_lift X hk,wt_lift Y hk]
  exact g

/-- A natural-valued diameter, including on the empty set. -/
def diam (X : ISet) := (X ×ˢ X).sup fun p => (p.1-p.2).natAbs

theorem diam_lift (X : ISet) {k : ℤ} (hk : 2 ≤ k) (r : ℤ) (hX : 1 < X.card) :
    diam X < diam (liftSet X k r) := by
  have hn := card_pos.mp (by omega : 0 < X.card)
  have ht : 0 < diam X := by
    obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp hX
    exact lt_of_lt_of_le (Int.natAbs_pos.mpr (sub_ne_zero.mpr he))
      (le_sup (b := (x,y)) (s := X ×ˢ X) (f := fun p => (p.1-p.2).natAbs) (mem_product.mpr ⟨hx,hy⟩))
  obtain ⟨⟨x,y⟩,hp,he⟩ := exists_mem_eq_sup (X ×ˢ X) (hn.product hn)
    (fun p => (p.1-p.2).natAbs)
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have sub : (k*x+r-(k*y+r)).natAbs ≤ diam (liftSet X k r) :=
    le_sup (b := (k*x+r,k*y+r)) (s := (liftSet X k r) ×ˢ (liftSet X k r)) (f := fun p => (p.1-p.2).natAbs)
      (mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩)
  change diam X = (x-y).natAbs at he
  rw [show k*x+r-(k*y+r) = k*(x-y) by ring,Int.natAbs_mul,← he] at sub
  exact lt_of_lt_of_le (by nlinarith only [ht,show 2 ≤ k.natAbs by omega]) sub

end TruthMines.AffineTriples

end

-- Adapted from Parity.lean
section

/- # Using the first two binary digits -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

def Parity (X : ISet) (p : ℤ) := ∀ x ∈ X, x % 2 = p

def Opp (p q : ℤ) := (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)

theorem Opp.rev {p q : ℤ} (h : Opp p q) : Opp q p := by unfold Opp at *; tauto

theorem parity_slice (X : ISet) (p : ℤ) : Parity (slice X 2 p) p :=
  fun _ h => (mem_slice.mp h).2

theorem parities (X : ISet) {p q : ℤ} (h : Opp p q) :
    Parts X (slice X 2 p) (slice X 2 q) where
  mem x := by
    by_cases hx : x ∈ X
    · simp only [mem_slice, hx, true_and, true_iff]
      unfold Opp at h
      omega
    · simp [hx]
  sep x hx hy := by
    have := (mem_slice.mp hx).2
    have := (mem_slice.mp hy).2
    unfold Opp at h
    omega

theorem parity_target (X Z : ISet) {Y : ISet} {p : ℤ} (hp : Parity Y p) {d : ℤ} (he : d%2 = 0) :
    hits X Y Z d = hits X Y (slice Z 2 p) d := by
  apply keep_last
  intro x _ y hy z _ e
  have := hp y hy
  omega

theorem both_parts (X Y Z : ISet) {p q d : ℤ} (h : Opp p q) (he : d%2 = 0) :
    hits X Y Z d = hits X (slice Y 2 p) (slice Z 2 p) d +
      hits X (slice Y 2 q) (slice Z 2 q) d := by
  rw [(parities Y h).mid, parity_target X Z (parity_slice Y p) he,
    parity_target X Z (parity_slice Y q) he]

theorem bits {X : ISet} {p : ℤ} (hx : Parity X p) :
    Parts X (slice X 4 p) (slice X 4 (p+2)) where
  mem x := by
    by_cases ha : x ∈ X
    · have h := hx x ha
      simp only [mem_slice, ha, true_and, true_iff]
      omega
    · simp [ha]
  sep x h g := by
    have := (mem_slice.mp h).2
    have := (mem_slice.mp g).2
    omega

theorem bits_equal {X Y : ISet} (Z : ISet) {p d : ℤ}
    (hx : Parity X p) (hy : Parity Y p) (hd : d%4 = 0) :
    hits X Y Z d = hits X (slice Y 4 p) (slice Z 4 p) d +
      hits X (slice Y 4 (p+2)) (slice Z 4 (p+2)) d := by
  rw [(bits hy).mid]
  apply congrArg₂ (· + ·)
  all_goals
    apply keep_last
    intro x h y k z _ e
    have := hx x h
    have := hy y (mem_slice.mp k).1
    have := (mem_slice.mp k).2
    omega

theorem bits_ne {X Y : ISet} (Z : ISet) {p q d : ℤ}
    (hx : Parity X p) (hy : Parity Y q) (hp : Opp p q) (hd : d%4 = 0) :
    hits X Y Z d = hits X (slice Y 4 q) (slice Z 4 (q+2)) d +
      hits X (slice Y 4 (q+2)) (slice Z 4 q) d := by
  rw [(bits hy).mid]
  unfold Opp at hp
  apply congrArg₂ (· + ·)
  all_goals
    apply keep_last
    intro x h y k z _ e
    have := hx x h
    have := (mem_slice.mp k).2
    omega

theorem opposite_cap {X Y : ISet} {p q : ℤ}
    (hx : Parity X p) (hy : Parity Y q) (hp : Opp p q) :
    hits X Y Y 0 ≤ wt Y ^ 2 / 2 := by
  rw [bits_ne Y hx hy hp (by decide), (bits hy).weight]
  have h := add_le_add (cap_last X (slice Y 4 q) (slice Y 4 (q+2)) 0)
    (cap_last X (slice Y 4 (q+2)) (slice Y 4 q) 0)
  linarith only [h, sq_nonneg (wt (slice Y 4 q) - wt (slice Y 4 (q+2)))]

end TruthMines.AffineTriples

end

-- Adapted from Decay.lean
section

/- # How the small-middle exception propagates -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

namespace Charge

theorem quadratic {W Z E : ℝ} (h : E ≤ 100*W - W^2/4000000000000000000) :
    Charge W Z E := by
  have hc : E ≤ 100*W := by linarith only [h, sq_nonneg W]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hc
  refine plain hc ?_
  unfold cutoff at hW
  unfold moderate
  have hw : 0 ≤ W := by linarith only [hW]
  linarith only [h, hW, mul_nonneg hw (sub_nonneg.mpr hW)]

theorem tiny {W Z E b : ℝ} (hw : 0 ≤ W) (hz : 1 ≤ Z)
    (bl : b ≤ 100*W-25) (bc : b ≤ ceiling)
    (h : E ≤ b - W*Z/1000000 + 9/4) : Charge W Z E := by
  have hp := mul_le_mul_of_nonneg_left hz hw
  have hl : E ≤ 100*W := by linarith only [h,bl,hp,hw]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hl
  unfold cutoff at hW
  exact ⟨hl,Or.inr ⟨by linarith only [h,bl,hp,hw], by linarith only [h,bc,hp,hW]⟩⟩

theorem large_partner {y z E : ℝ} (hy : 0 ≤ y) (hz : (10:ℝ)^16 ≤ z)
    (h : Charge y z E) : E ≤ moderate := by
  rcases h.2 with hm | h'
  · exact hm
  have he : E ≤ 0 := by linarith only [h'.1, mul_le_mul_of_nonneg_left hz hy]
  exact he.trans (by unfold moderate; positivity)

theorem inherit_large {W Z x y z E F : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hw : x+y = W)
    (hz : W ≤ 2000000*z) (hf : Charge y z F)
    (h : E ≤ F + 100*x - 20 - x*z/1000000) : Charge W Z E := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hy := hx0.trans hxy
  have hz0 : 0 ≤ z := by linarith only [hz,hw,hx0,hy]
  have hl : E ≤ 100*W := by linarith only [h,hf.1,hw,mul_nonneg hx0 hz0]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hl
  unfold cutoff at hW
  by_cases hlarge : (10:ℝ)^16 ≤ z
  · have hm := large_partner hy hlarge hf
    exact plain hl (by linarith only [h,hm,mul_le_mul_of_nonneg_left hlarge hx0,hx])
  · exact plain hl (by unfold moderate; linarith only [hl,hz,not_le.mp hlarge])

theorem inherit_small {W Z x y z E F : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hw : x+y = W)
    (hz : z ≤ Z) (hzW : z ≤ W) (hf : Charge y z F)
    (h : E ≤ F + 100*x - 20 - x*W/2000000 - W*(Z-z)/5) : Charge W Z E := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hw0 : 0 ≤ W := by linarith only [hw,hx0,hxy]
  have hh := mul_nonneg hw0 (sub_nonneg.mpr hz)
  have hl : E ≤ 100*W := by linarith only [h,hf.1,hw,mul_nonneg hx0 hw0,hh]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hl
  unfold cutoff at hW
  have dec : E + W*Z/100000000000000 ≤ F + y*z/100000000000000 := by
    have H := mul_le_mul_of_nonneg_left hzW hx0
    have H' := congrArg (fun r : ℝ => r*z) hw
    linarith only [h, H,H',hh,mul_le_mul_of_nonneg_left hW hx0,hx]
  rcases hf.2 with hm | ⟨h₁,h₂⟩
  · exact plain hl (by linarith only [h,hm,hh,mul_le_mul_of_nonneg_left hW hx0,hx])
  · exact ⟨hl,Or.inr ⟨by linarith only [dec,h₁,hw,hx], dec.trans h₂⟩⟩

end Charge

end TruthMines.AffineTriples

end

-- Adapted from Halves.lean
section

/- # Halving the endpoint set and projecting the middle set -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

theorem order_halves (X : ISet) :
    ∃ p q, Opp p q ∧ wt (slice X 2 p) ≤ wt (slice X 2 q) := by
  rcases le_total (wt (slice X 2 0)) (wt (slice X 2 1)) with h | h
  · exact ⟨0,1,.inl ⟨rfl,rfl⟩,h⟩
  · exact ⟨1,0,.inr ⟨rfl,rfl⟩,h⟩

theorem single_half {X : ISet} {p q : ℤ} (hop : Opp p q) (hp : slice X 2 p = ∅) :
    slice X 2 q = X := by
  ext i
  have hh := (parities X hop).mem i
  simpa only [hp,notMem_empty,false_or] using hh.symm

theorem strictly_smaller {X : ISet} {p q : ℤ} (hop : Opp p q)
    (hp : 1 ≤ wt (slice X 2 p)) :
    (slice X 2 q).card < X.card := by
  have h : wt (slice X 2 q) < wt X := by linarith only [hp,(parities X hop).weight]
  unfold wt at h
  exact_mod_cast h

theorem half_descent {X : ISet} {q : ℤ} (h : slice X 2 q = X) (hx : 1 < X.card) :
    (lowerSet X 2 q).card = X.card ∧ diam (lowerSet X 2 q) < diam X := by
  have e : liftSet (lowerSet X 2 q) 2 q = X := (lift_lower X 2 q).trans h
  have hc := card_lift (lowerSet X 2 q) (by decide : (2:ℤ) ≠ 0) q
  rw [e] at hc
  have hh := diam_lift (lowerSet X 2 q) (by decide : (2:ℤ) ≤ 2) q (hc ▸ hx)
  rw [e] at hh
  exact ⟨hc.symm,hh⟩

theorem half_pairs (X Y : ISet) (q : ℤ) {d e : ℤ} (hd : d=2*e) :
    hits (slice X 2 q) (slice Y 2 q) (slice X 2 q) d =
      hits (lowerSet X 2 q) (lowerSet Y 2 q) (lowerSet X 2 q) e := by
  have h := hits_lift (lowerSet X 2 q) (lowerSet Y 2 q) (lowerSet X 2 q)
    (by decide : (2:ℤ) ≠ 0) (i := q) (j := q) (l := q) (d := d) (e := e) (by omega)
  rwa [lift_lower,lift_lower] at h

theorem all_one_half {X : ISet} (Y : ISet) {q d e : ℤ} (h : slice X 2 q = X) (hd : d=2*e) :
    hits X Y X d = hits (lowerSet X 2 q) (lowerSet Y 2 q) (lowerSet X 2 q) e := by
  have he : hits X Y X d = hits X (slice Y 2 q) X d := by
    apply keep_middle
    intro x _ y _ z hz eq
    have := parity_slice X q z (h.symm ▸ hz)
    omega
  rw [he, ← half_pairs X Y q hd,h]

theorem half_transfer {X Y : ISet} {q d e : ℤ} (h : slice X 2 q = X)
    (hd : d=2*e) (hz : wt Y ≤ wt X) (H : GoodE (lowerSet X 2 q) (lowerSet Y 2 q) e) : GoodE X Y d := by
  have g := goodE_lift _ _ (by decide : (2:ℤ) ≠ 0)
    (i := q) (j := q) (d := d) (by omega) H
  rw [lift_lower,lift_lower,h] at g
  have hy : wt (slice Y 2 q) ≤ wt Y := by
    unfold wt
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hh : hits X Y X d = hits X (slice Y 2 q) X d := by
    rw [all_one_half Y h hd, ← half_pairs X Y q hd,h]
  have hm : extra X Y d ≤ extra X (slice Y 2 q) d := by
    rw [extra, extra, hh]
    linarith only [budget_mono (W := wt X) hy]
  have hl := hm.trans g.1
  rcases le_total (wt X) cutoff with hw | hw
  · exact Charge.of_small hw hl
  rcases le_total (wt X) (2*wt (slice Y 2 q)) with hp | hp
  · have hb : (10:ℝ)^16 ≤ wt (slice Y 2 q) := by
      unfold cutoff at hw
      linarith only [hw,hp]
    exact Charge.plain hl (hm.trans (Charge.large_partner (wt_nonneg _) hb g))
  rcases g.2 with hg | ⟨hg,hc⟩
  · exact Charge.plain hl (hm.trans hg)
  have drop : extra X Y d + wt X * wt Y / 100000000000000 ≤
      extra X (slice Y 2 q) d + wt X * wt (slice Y 2 q) / 100000000000000 := by
    rw [extra, extra, hh, budget_small hz, budget_small (hy.trans hz)]
    have hh' : wt X/100000000000000 ≤ 2*wt X-wt Y-wt (slice Y 2 q) := by
      linarith only [hp,hz,wt_nonneg X]
    linarith only [mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr hy)]
  exact ⟨hl,Or.inr ⟨drop.trans hg, drop.trans hc⟩⟩

end TruthMines.AffineTriples

end

-- Adapted from HighDefs.lean
section

/-
Adapted from Green24/SharpHighDefs.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Interfaces for the interior high-price comparison

As `a` varies, the second parity's contribution, and hence `allowance`,
remain fixed. `Edge` controls the boundary in total mass and gap, `PairStep`
reduces the number of positive entries, and `Single` controls the last entry.
-/

namespace TruthMines.AffineTriples.Hi

noncomputable section

/-- Fixed masses for the high-price comparison. -/
structure Data (b c d : Tri) (y v w : ℝ) : Prop where
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  split : b = c + d
  total : tot b = y
  hy : 0 < y
  hw : 0 ≤ w
  hwv : w ≤ v
  hz : v + w ≤ y

/-- The closed domain on which the mixed score is needed. -/
structure Inside (a b : Tri) (y : ℝ) : Prop where
  ha : 0 ≤ a
  ht : tot a ≤ y / 2
  hg : 0 ≤ gap a b (tot a) y

def score (a b c d : Tri) (y v w : ℝ) : ℝ :=
  mix a c d v w - 2 * tot a * (v+w) + tot a * (v+w)/1000000 - gap a b (tot a) y

def allowance (b c d : Tri) (y v w : ℝ) : ℝ :=
  max 0 (2*y*(v+w) - (v+w)^2 - (v+w)^2/1000000 - mix b d c v w)

def Edge (b c d : Tri) (y v w : ℝ) : Prop :=
  ∀ {a : Tri}, Inside a b y → (tot a = y/2 ∨ gap a b (tot a) y = 0) →
    score a b c d y v w ≤ allowance b c d y v w

/-- Score when the varying triple is `(s,0,0)`, `p=b₀`, `c=c₁`, `d=d₁`. -/
def arcVal (p y c d v w s : ℝ) : ℝ :=
  3 * (phi s v d + phi s w c) - 2*s*(v+w) - (s*y - 3*(s*p)/2 - 3*s^2/4)

/-- Endpoints suffice unless the vertex is in both triangle branches. -/
def Arc : Prop :=
  ∀ {p y c d v w s U M m : ℝ}, 0 ≤ c → 0 ≤ d → 0 ≤ v → 0 ≤ w → 0 ≤ s → s ≤ U →
    3*m = 3*(p+c+d) - (v+w) - 2*y →
    arcVal p y c d v w 0 ≤ M → arcVal p y c d v w U ≤ M →
    (0 ≤ m → m ≤ U → |v-d| ≤ m → m ≤ v+d → |w-c| ≤ m → m ≤ w+c →
      3*(m^2 - (v-d)^2 - (w-c)^2)/4 ≤ M) →
    arcVal p y c d v w s ≤ M

/-- Interior comparison with only the zeroth entry allowed to be nonzero. -/
def Single : Prop :=
  ∀ {a b c d : Tri} {y v w : ℝ}, Data b c d y v w → Edge b c d y v w →
    Inside a b y → a 1 = 0 → a 2 = 0 → score a b c d y v w ≤ allowance b c d y v w

/-- Vary entries zero and one by equal amounts while keeping entry two fixed. -/
def PairStep : Prop :=
  ∀ {a b c d : Tri} {y v w : ℝ}, Data b c d y v w → Edge b c d y v w →
    Inside a b y →
    (∀ {u : Tri}, Inside u b y → u 2 = a 2 → (u 0 = 0 ∨ u 1 = 0) →
      score u b c d y v w ≤ allowance b c d y v w) →
    score a b c d y v w ≤ allowance b c d y v w

end

end TruthMines.AffineTriples.Hi

end

-- Adapted from HighArc.lean
section

/-
Adapted from Green24/SharpHighArc.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Endpoint and vertex test for the singleton score

After completing the square, each kernel contributes three squared positive
parts of affine functions of slope `±1`. Add these successively. Wherever
the new hinge is active, its square cancels the negative quadratic term,
so convexity gives the bound from the endpoints of that piece.
-/

namespace TruthMines.AffineTriples.Hi

noncomputable section

/-- `r` is the sum so far; `P` records where all its hinges are inactive. -/
private structure Hinges (r : ℝ → ℝ) (P : ℝ → Prop) : Prop where
  nonneg (x : ℝ) : 0 ≤ r x
  convex : ConvexOn ℝ Set.univ r
  bound {s U m C : ℝ} : 0 ≤ s → s ≤ U →
    r 0 - (0-m)^2 ≤ C → r U - (U-m)^2 ≤ C →
    (0 ≤ m → m ≤ U → P m → 0 ≤ C) → r s - (s-m)^2 ≤ C

private theorem hinges_zero : Hinges (fun _ => 0) (fun _ => True) := by
  refine ⟨fun _ => le_rfl, convexOn_const 0 convex_univ, ?_⟩
  intro s U m C hs hu h0 hU hmid
  rcases le_total m 0 with hm | hm
  · have hsq : (0-m)^2 ≤ (s-m)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith only [hs]) 2
    linarith only [h0, hsq]
  rcases le_total U m with hmu | hmu
  · have hsq : (m-U)^2 ≤ (m-s)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hmu) (by linarith only [hu]) 2
    nlinarith only [hU, hsq]
  linarith only [hmid hm hmu trivial, sq_nonneg (s-m)]

private theorem hinge_convex {k : ℝ} {h : ℝ → ℝ}
    (hh : (∀ x, h x = x-k) ∨ (∀ x, h x = k-x)) :
    ConvexOn ℝ Set.univ (fun x => (max (h x) 0)^2) := by
  have hv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    obtain rfl := eq_sub_of_add_eq hab
    rcases hh with e | e <;> simp only [e, smul_eq_mul] <;> exact le_of_eq (by ring)
  have hp : ConvexOn ℝ Set.univ (fun x => max (h x) 0) :=
    hv.sup (convexOn_const 0 convex_univ)
  exact hp.pow (fun x _ => le_max_right (h x) 0) 2

/-- On the active side, interpolate between actual endpoints or the knot `k`,
where the previous bound is enough. -/
private theorem active_bound {r h : ℝ → ℝ} {s U m C k : ℝ}
    (hr : ConvexOn ℝ Set.univ r) (hh : (∀ x, h x = x-k) ∨ (∀ x, h x = k-x))
    (hs : 0 ≤ s) (hu : s ≤ U) (ha : 0 ≤ h s)
    (h0 : r 0 + (max (h 0) 0)^2 - (0-m)^2 ≤ C)
    (hU : r U + (max (h U) 0)^2 - (U-m)^2 ≤ C)
    (hk : 0 ≤ k → k ≤ U → r k - (k-m)^2 ≤ C) :
    r s + (max (h s) 0)^2 - (s-m)^2 ≤ C := by
  let g (x : ℝ) := r x + ((x-k)^2 - (x-m)^2)
  have hg : ConvexOn ℝ Set.univ g := by
    have hdiff : ConvexOn ℝ Set.univ (fun x : ℝ => (x-k)^2 - (x-m)^2) := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b _ _ hab
      obtain rfl := eq_sub_of_add_eq hab
      simp only [smul_eq_mul]
      exact le_of_eq (by ring)
    exact hr.add hdiff
  have agree (x : ℝ) (hx : 0 ≤ h x) :
      r x + (max (h x) 0)^2 - (x-m)^2 = g x := by
    rw [max_eq_left hx]
    dsimp only [g]
    rcases hh with e | e <;> rw [e] <;> ring
  have knot (hl : 0 ≤ k) (hr' : k ≤ U) : g k ≤ C := by
    simpa [g, sub_eq_add_neg] using hk hl hr'
  have left : ∃ a, a ≤ s ∧ g a ≤ C := by
    by_cases hl : 0 ≤ h 0
    · rw [agree 0 hl] at h0
      exact ⟨0, hs, h0⟩
    have hks : 0 ≤ k ∧ k ≤ s := by
      rcases hh with e | e <;> rw [e] at hl ha <;> constructor <;> linarith only [hl, ha, hs]
    exact ⟨k, hks.2, knot hks.1 (hks.2.trans hu)⟩
  have right : ∃ b, s ≤ b ∧ g b ≤ C := by
    by_cases hu' : 0 ≤ h U
    · rw [agree U hu'] at hU
      exact ⟨U, hu, hU⟩
    have hks : s ≤ k ∧ k ≤ U := by
      rcases hh with e | e <;> rw [e] at hu' ha <;> constructor <;> linarith only [hu', ha, hu]
    exact ⟨k, hks.1, knot (hs.trans hks.1) hks.2⟩
  obtain ⟨a, has, hga⟩ := left
  obtain ⟨b, hsb, hgb⟩ := right
  rw [agree s ha]
  exact (hg.le_max_of_mem_Icc (Set.mem_univ a) (Set.mem_univ b)
    (show s ∈ Set.Icc a b from ⟨has, hsb⟩)).trans (max_le hga hgb)

private theorem hinges_step {r : ℝ → ℝ} {P : ℝ → Prop} (hr : Hinges r P)
    (k : ℝ) (h : ℝ → ℝ) (hh : (∀ x, h x = x-k) ∨ (∀ x, h x = k-x)) :
    Hinges (fun x => r x + (max (h x) 0)^2) (fun x => P x ∧ h x ≤ 0) := by
  refine ⟨fun x => add_nonneg (hr.nonneg x) (sq_nonneg _), hr.convex.add (hinge_convex hh), ?_⟩
  intro s U m C hs hu h0 hU hmid
  -- If the new hinge is active at the vertex, its value at one endpoint
  -- already pays for that endpoint's whole quadratic loss.
  have vertex : 0 ≤ m → m ≤ U → P m → 0 ≤ C := by
    intro hm hmu hp
    rcases le_total (h m) 0 with hi | hi
    · exact hmid hm hmu ⟨hp, hi⟩
    rcases hh with e | e
    · have hmax : U-m ≤ max (h U) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        rw [e] at hi ⊢
        linarith only [hi]
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hmu) hmax 2
      linarith only [hsq, hr.nonneg U, hU]
    · have hmax : m ≤ max (h 0) 0 := by
        refine le_trans ?_ (le_max_left _ _)
        rw [e] at hi ⊢
        linarith only [hi]
      have hsq := pow_le_pow_left₀ hm hmax 2
      nlinarith only [hsq, hr.nonneg 0, h0]
  have prev (x : ℝ) (hx : 0 ≤ x) (hxU : x ≤ U) : r x - (x-m)^2 ≤ C :=
    hr.bound hx hxU (by linarith only [h0, sq_nonneg (max (h 0) 0)])
      (by linarith only [hU, sq_nonneg (max (h U) 0)]) vertex
  rcases le_total (h s) 0 with ha | ha
  · simpa [max_eq_right ha] using prev s hs hu
  exact active_bound hr.convex hh hs hu ha h0 hU (prev k)

/-- Add exactly the three positive parts in `4 * phi x a b`. -/
private def layer (r : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  r x + (max (x-a-b) 0)^2 + (max (a-x-b) 0)^2 + (max (b-x-a) 0)^2

private theorem hinges_triangle {r : ℝ → ℝ} {P : ℝ → Prop} (hr : Hinges r P) (a b : ℝ) :
    Hinges (layer r a b) (fun x => P x ∧ |a-b| ≤ x ∧ x ≤ a+b) := by
  have h₁ := hinges_step hr (a+b) (fun x => x-a-b) (.inl (fun _ => by ring))
  have h₂ := hinges_step h₁ (a-b) (fun x => a-x-b) (.inr (fun _ => by ring))
  have h₃ := hinges_step h₂ (b-a) (fun x => b-x-a) (.inr (fun _ => by ring))
  refine ⟨h₃.nonneg, h₃.convex, ?_⟩
  intro s U m C hs hu h0 hU hmid
  apply h₃.bound hs hu h0 hU
  rintro hm hmu ⟨⟨⟨hp, hsum⟩, hab⟩, hba⟩
  exact hmid hm hmu ⟨hp, abs_le.mpr ⟨by linarith only [hba], by linarith only [hab]⟩,
    by linarith only [hsum]⟩

private theorem arcVal_le_iff {p y c d v w m : ℝ}
    (hm : 3*m = 3*(p+c+d) - (v+w) - 2*y) (M x : ℝ) :
    arcVal p y c d v w x ≤ M ↔
      layer (layer (fun _ => 0) v d) w c x - (x-m)^2 ≤
        4*M/3 - (m^2 - (v-d)^2 - (w-c)^2) := by
  have eq : 4 * arcVal p y c d v w x = 3 * (m^2 - (v-d)^2 - (w-c)^2 +
      (layer (layer (fun _ => 0) v d) w c x - (x-m)^2)) := by
    unfold arcVal phi layer
    linear_combination (-2*x) * hm
  constructor <;> intro h <;> linarith only [eq, h]

/-- The singleton arc is controlled by its endpoints and, only if all six
hinges are inactive there, the vertex. -/
theorem arc : Arc := by
  intro p y c d v w s U M m _ _ _ _ hs hu hm h0 hU hmid
  have scale := arcVal_le_iff hm M
  apply (scale s).2
  apply (hinges_triangle (hinges_triangle hinges_zero v d) w c).bound hs hu
    ((scale 0).1 h0) ((scale U).1 hU)
  rintro hm0 hmU ⟨⟨_, hv, hv'⟩, hw, hw'⟩
  linarith only [hmid hm0 hmU hv hv' hw hw']

end

end TruthMines.AffineTriples.Hi

end

-- Adapted from HighSingle.lean
section

/-
Adapted from Green24/SharpHighSingle.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# The singleton case of the high-price comparison

On the zeroth coordinate axis the gap condition cuts out an interval. `Arc`
reduces the comparison there to `Edge` and a stationary value in two triangle
regions. A common price `w/4` for the two leading internal terms pays for that
value, without normalizing any masses.
-/

namespace TruthMines.AffineTriples.Hi

/-- If `z` is within `t` of `x`, the positive part in the price bound admits
an affine upper bound. Swap the first two arguments to price `p`. -/
private lemma price_near (f : PhiFacts) {p u z x t l : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hz : 0 ≤ z) (hl : 0 ≤ l)
    (hlu : l ≤ u) (hlx : l ≤ x) (h : |x-z| ≤ t) :
    phi p u z ≤ l*p + (u-l)*(x-l) + u*(t-(x-z))/2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hmax : max (z-l) 0 ≤ x-l + (t-(x-z))/2 :=
    max_le (by linarith only [hlo]) (by linarith only [hlx, hhi])
  have hprice := f.price hu hp hz hl
  rw [max_eq_left (sub_nonneg.mpr hlu)] at hprice
  rw [f.swap12 p u z]
  linear_combination hprice + mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hlu) +
    mul_nonneg hl (sub_nonneg.mpr hhi) / 2

set_option maxHeartbeats 500000 in -- Normalize both prices and the quadratic slack together.
/-- Use the same price in the two terms starting from mass `p`. -/
private lemma price_pair (f : PhiFacts) {p r c d v w t : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : 0 ≤ w) (hwv : w ≤ v)
    (hA : |v-d| ≤ t) (hB : |w-c| ≤ t)
    (he : p ≤ 2*r + 3*t + (v-d) + (w-c)) :
    phi p v c + phi p w d ≤ w*r + 3*(v+w)^2/10 + (v+3*w/2)*t := by
  have hl : 0 ≤ w/4 := by positivity
  have hlw : w/4 ≤ w := by linarith only [hw]
  have h₁ := price_near f hp (hw.trans hwv) hc hl (hlw.trans hwv) hlw hB
  have h₂ := price_near f hp hw hd hl hlw (hlw.trans hwv) hA
  have h₃ := mul_nonneg (sub_nonneg.mpr hwv)
    (show 0 ≤ t + (w-c) by linarith only [(abs_le.mp hB).1])
  linear_combination h₁ + h₂ + w * he / 2 + 3 * sq_nonneg (2*v-3*w) / 40 + h₃ / 2

section

variable {a b c d : Tri} {y v w : ℝ}

private lemma split_total (D : Data b c d y v w) :
    b 0 + c 1 + d 1 + b 2 = y := by
  have hb : b 1 = c 1 + d 1 := congrFun D.split 1
  rw [add_assoc (b 0) (c 1) (d 1), ← hb]
  exact D.total

set_option maxHeartbeats 700000 in -- Combine all six terms with the two triangle gaps.
/-- At the vertex in both triangles, the internal contribution leaves at
least the required allowance. The last four terms only need product caps. -/
private lemma stationary (f : PhiFacts) (D : Data b c d y v w) {t : ℝ}
    (he : 3*t = y - (v+w) - 3*b 2 + (v+w)/500000) (ht : 0 ≤ t)
    (hA : |v-d 1| ≤ t) (hA' : t ≤ v+d 1) (hB : |w-c 1| ≤ t) (hB' : t ≤ w+c 1) :
    3*(t^2 - (v-d 1)^2 - (w-c 1)^2)/4 ≤ allowance b c d y v w := by
  have hv := D.hw.trans D.hwv
  have hp : b 0 ≤ 2*b 2 + 3*t + (v-d 1) + (w-c 1) := by
    linarith only [split_total D, he, hv, D.hw]
  have h₀ := price_pair f (D.hb 0) (D.hc 1) (D.hd 1) D.hw D.hwv hA hB hp
  have h₁ : phi (b 1) v (c 2) + phi (b 1) w (d 2) ≤ v * b 2 := by
    have hb : b 2 = c 2 + d 2 := congrFun D.split 2
    rw [hb, mul_add]
    exact add_le_add (f.cap23 (D.hb 1) hv (D.hc 2))
      ((f.cap23 (D.hb 1) D.hw (D.hd 2)).trans (mul_le_mul_of_nonneg_right D.hwv (D.hd 2)))
  have h₂ : phi (b 2) v (c 0) + phi (b 2) w (d 0) ≤ b 2 * (v+w) := by
    rw [mul_add]
    exact add_le_add (f.cap12 (D.hb 2) hv (D.hc 0)) (f.cap12 (D.hb 2) D.hw (D.hd 0))
  have htri : 0 ≤ 2*t*(v+w) - t^2 + (v-d 1)^2 + (w-c 1)^2 := by
    have h := mul_nonneg ht (add_nonneg (sub_nonneg.mpr hA') (sub_nonneg.mpr hB'))
    linear_combination sq_nonneg (v-d 1+t/2) + sq_nonneg (w-c 1+t/2) + sq_nonneg t / 2 + h
  unfold allowance
  refine le_trans ?_ (le_max_right _ _)
  unfold mix
  linear_combination 3 * (h₀ + h₁ + h₂) + 2 * (v+w) * he + 3 * htri / 4 +
    (1/10 - 5/1000000) * sq_nonneg (v+w) + 3 * mul_nonneg hv ht / 2

private lemma axis_gap (h₁ : a 1 = 0) (h₂ : a 2 = 0) :
    gap a b (tot a) y = 3*a 0/4 * (4*y/3 - 2*b 0 - a 0) := by
  simp only [gap, tot, pair, h₁, h₂, zero_mul, add_zero]
  ring

private lemma axis_score (f : PhiFacts) (D : Data b c d y v w)
    (h₁ : a 1 = 0) (h₂ : a 2 = 0) :
    score a b c d y v w = arcVal (b 0) (y - (v+w)/1000000) (c 1) (d 1) v w (a 0) := by
  have hzero {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) : phi 0 u z = 0 :=
    le_antisymm (by simpa only [zero_mul] using f.cap12 (le_refl 0) hu hz)
      (f.nonneg (le_refl 0) hu hz)
  have hv := D.hw.trans D.hwv
  simp only [Hi.score, arcVal, mix, tot, gap, pair, h₁, h₂, zero_mul, add_zero,
    hzero hv (D.hd 2), hzero D.hw (D.hc 2), hzero hv (D.hd 0), hzero D.hw (D.hc 0)]
  ring

/-- A scalar endpoint is either a mass endpoint or a root of the gap. -/
private lemma axis_edge (f : PhiFacts) (D : Data b c d y v w) (e : Edge b c d y v w)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ y/2) (hu : s ≤ 4*y/3 - 2*b 0)
    (hend : s = 0 ∨ s = y/2 ∨ s = 4*y/3 - 2*b 0) :
    arcVal (b 0) (y - (v+w)/1000000) (c 1) (d 1) v w s ≤ allowance b c d y v w := by
  let u : Tri := fun i => if i = 0 then s else 0
  have h₁ : u 1 = 0 := rfl
  have h₂ : u 2 = 0 := rfl
  have hn : 0 ≤ u := by
    intro i
    change 0 ≤ (if i = 0 then s else 0)
    split
    · exact hs
    · exact le_rfl
  have htot : tot u = s := by
    change s + 0 + 0 = s
    simp
  have hg : gap u b (tot u) y = 3*s/4 * (4*y/3 - 2*b 0 - s) := axis_gap h₁ h₂
  have hi : Inside u b y := by
    refine ⟨hn, htot.le.trans ht, ?_⟩
    rw [hg]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have he : tot u = y/2 ∨ gap u b (tot u) y = 0 := by
    rw [hg, htot]
    rcases hend with h | h | h
    · right; rw [h, mul_zero, zero_div, zero_mul]
    · exact Or.inl h
    · right; rw [h, sub_self, mul_zero]
  have h := e hi he
  rw [axis_score f D h₁ h₂] at h
  exact h

end

/-- On one axis, use the interval cut out by the mass and the factored gap. -/
theorem single (f : PhiFacts) (k : Arc) : Single := by
  intro a b c d y v w D e hi h₁ h₂
  have hs : 0 ≤ a 0 := hi.ha 0
  rcases eq_or_lt_of_le hs with hz | hpos
  · apply e hi
    right
    rw [axis_gap h₁ h₂, ← hz, mul_zero, zero_div, zero_mul]
  have ht : a 0 ≤ y/2 := by simpa only [tot, h₁, h₂, add_zero] using hi.ht
  have hg := hi.hg
  rw [axis_gap h₁ h₂] at hg
  have hu : a 0 ≤ 4*y/3 - 2*b 0 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hg (by positivity))
  let U := min (y/2) (4*y/3 - 2*b 0)
  have hsU : a 0 ≤ U := le_min ht hu
  let m := (y - (v+w) - 3*b 2 + (v+w)/500000)/3
  have hm : 3*m = y - (v+w) - 3*b 2 + (v+w)/500000 := by dsimp [m]; ring
  have hm' : 3*m = 3*(b 0 + c 1 + d 1) - (v+w) - 2*(y - (v+w)/1000000) := by
    linarith only [hm, split_total D]
  rw [axis_score f D h₁ h₂]
  refine k (D.hc 1) (D.hd 1) (D.hw.trans D.hwv) D.hw hs hsU hm' ?_ ?_ ?_
  · exact axis_edge f D e le_rfl (hs.trans ht) (hs.trans hu) (Or.inl rfl)
  · exact axis_edge f D e (hs.trans hsU) (min_le_left _ _) (min_le_right _ _)
      (Or.inr (min_choice _ _))
  · intro hm₀ _ hA hA' hB hB'
    exact stationary f D hm hm₀ hA hA' hB hB'

end TruthMines.AffineTriples.Hi

end

-- Adapted from HighPair.lean
section

/-
Adapted from Green24/SharpHighPair.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Reducing two varying entries to the boundary

Vary entries `0` and `1` by the same increment `h`. The four varying kernels
contribute a total quadratic loss of `3*h^2` to the mixed score, exactly
canceled by the quadratic in the gap. We use the resulting convexity in
supporting-line form, so that zero-length intervals need no special case.
-/

namespace TruthMines.AffineTriples.Hi

noncomputable section

private theorem hinge_support (x y : ℝ) :
    (max x 0)^2 + 2 * max x 0 * (y-x) ≤ (max y 0)^2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    linear_combination sq_nonneg (max y 0)
  · rw [max_eq_left hx]
    linear_combination sq_nonneg (max y 0 - x) +
      2 * mul_le_mul_of_nonneg_left (le_max_left y 0) hx

private theorem phi_support (x y z : ℝ) :
    ∃ m : ℝ, ∀ h : ℝ, phi x y z + m*h - h^2/4 ≤ phi (x+h) y z := by
  refine ⟨(y + z - x + max (x-y-z) 0 - max (y-x-z) 0 - max (z-x-y) 0) / 2, ?_⟩
  intro h
  unfold phi
  linear_combination
    (hinge_support (x-y-z) (x+h-y-z) + hinge_support (y-x-z) (y-(x+h)-z) +
      hinge_support (z-x-y) (z-(x+h)-y)) / 4

private def movePair (a : Tri) (h : ℝ) : Tri := ![a 0 + h, a 1 + h, a 2]

private theorem movePair_zero (a : Tri) (h : ℝ) : movePair a h 0 = a 0 + h := rfl
private theorem movePair_one (a : Tri) (h : ℝ) : movePair a h 1 = a 1 + h := rfl
private theorem movePair_two (a : Tri) (h : ℝ) : movePair a h 2 = a 2 := rfl

private theorem tot_movePair (a : Tri) (h : ℝ) : tot (movePair a h) = tot a + 2*h := by
  simp only [tot, movePair_zero, movePair_one, movePair_two]
  ring

private theorem gap_movePair (a b : Tri) (y h : ℝ) :
    gap (movePair a h) b (tot (movePair a h)) y =
      gap a b (tot a) y + (2*y - 3*(b 0 + b 1)/2 - 3*tot a)*h - 3*h^2 := by
  rw [tot_movePair]
  simp only [gap, pair, movePair_zero, movePair_one, movePair_two]
  ring

private theorem score_support (a b c d : Tri) (y v w : ℝ) :
    ∃ m : ℝ, ∀ h : ℝ, score a b c d y v w + m*h ≤ score (movePair a h) b c d y v w := by
  obtain ⟨p, hp⟩ := phi_support (a 0) v (d 1)
  obtain ⟨q, hq⟩ := phi_support (a 0) w (c 1)
  obtain ⟨r, hr⟩ := phi_support (a 1) v (d 2)
  obtain ⟨s, hs⟩ := phi_support (a 1) w (c 2)
  refine ⟨3*(p+q+r+s) - 4*(v+w) + (v+w)/500000 - (2*y - 3*(b 0 + b 1)/2 - 3*tot a), ?_⟩
  intro h
  unfold score
  rw [gap_movePair, tot_movePair]
  simp only [mix, movePair_zero, movePair_one, movePair_two]
  linear_combination 3 * (hp h + hq h + hr h + hs h)

/-- Replace an endpoint with negative gap by a zero of the gap on its side of `0`.
Only the two resulting endpoints need to belong to the domain. -/
private theorem bracket_bound {f g : ℝ → ℝ} {L U m t M : ℝ}
    (hL : L ≤ 0) (hU : 0 ≤ U) (hc : Continuous g) (hg : 0 ≤ g 0)
    (hs : ∀ h, t + m*h ≤ f h)
    (he : ∀ h, L ≤ h → h ≤ U → 0 ≤ g h → (h = L ∨ h = U ∨ g h = 0) → f h ≤ M) :
    t ≤ M := by
  obtain ⟨l, hl, fl⟩ : ∃ l : ℝ, l ≤ 0 ∧ f l ≤ M := by
    rcases le_total 0 (g L) with h | h
    · exact ⟨L, hL, he L le_rfl (hL.trans hU) h (Or.inl rfl)⟩
    obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc hL hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g L) (g 0) from ⟨h, hg⟩)
    exact ⟨x, hx.2, he x hx.1 (hx.2.trans hU) hxg.ge (Or.inr (Or.inr hxg))⟩
  obtain ⟨r, hr, fr⟩ : ∃ r : ℝ, 0 ≤ r ∧ f r ≤ M := by
    rcases le_total 0 (g U) with h | h
    · exact ⟨U, hU, he U (hL.trans hU) le_rfl h (Or.inr (Or.inl rfl))⟩
    obtain ⟨x, hx, hxg⟩ := intermediate_value_Icc' hU hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g U) (g 0) from ⟨h, hg⟩)
    exact ⟨x, hx.1, he x (hL.trans hx.1) hx.2 hxg.ge (Or.inr (Or.inr hxg))⟩
  rcases le_total m 0 with hm | hm
  · exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hm hl)).trans
      ((hs l).trans fl)
  · exact (le_add_of_nonneg_right (mul_nonneg hm hr)).trans ((hs r).trans fr)

/-- Push the first two entries together until the gap vanishes, the total
mass reaches the cutoff, or one of those two entries vanishes. -/
theorem pairStep : PairStep := by
  intro a b c d y v w _hData hEdge ha hPrev
  let L := -min (a 0) (a 1)
  let U := (y / 2 - tot a) / 2
  let g := fun h : ℝ => gap (movePair a h) b (tot (movePair a h)) y
  have hL : L ≤ 0 := neg_nonpos.mpr (le_min (ha.ha 0) (ha.ha 1))
  have hU : 0 ≤ U := div_nonneg (sub_nonneg.mpr ha.ht) (by norm_num)
  have hc : Continuous g := by
    simp only [g, gap_movePair]
    fun_prop
  have hg : 0 ≤ g 0 := by simpa [g, gap_movePair] using ha.hg
  obtain ⟨m, hs⟩ := score_support a b c d y v w
  refine bracket_bound (f := fun h => score (movePair a h) b c d y v w) hL hU hc hg hs ?_
  intro h hl hu hgap he
  have inside : Inside (movePair a h) b y := by
    refine ⟨?_, ?_, hgap⟩
    · dsimp only [L] at hl
      intro i
      fin_cases i
      · change 0 ≤ a 0 + h
        linarith only [hl, min_le_left (a 0) (a 1)]
      · change 0 ≤ a 1 + h
        linarith only [hl, min_le_right (a 0) (a 1)]
      · exact ha.ha 2
    · rw [tot_movePair]
      dsimp only [U] at hu
      linarith only [hu]
  rcases he with hleft | hright | hzero
  · apply hPrev inside rfl
    change a 0 + h = 0 ∨ a 1 + h = 0
    rw [hleft]
    dsimp only [L]
    rcases le_total (a 0) (a 1) with h01 | h10
    · left
      rw [min_eq_left h01, add_neg_cancel]
    · right
      rw [min_eq_right h10, add_neg_cancel]
  · apply hEdge inside
    left
    rw [tot_movePair, hright]
    dsimp only [U]
    ring
  · exact hEdge inside (Or.inr hzero)

end

end TruthMines.AffineTriples.Hi

end

-- Adapted from HighReduce.lean
section

/-
Adapted from Green24/SharpHighReduce.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Reduction of the high-price comparison

The parity blocks have a common support in the three pair products. This
puts their sum under `wrap`, so `Gate` settles the boundary at positive mass.
At zero mass we need only the mixed block. In the remaining region two pair
reductions, up to cyclic rotation, suffice to reach a singleton.
-/

namespace TruthMines.AffineTriples.Hi

noncomputable section

/-- Four finer tiles have the same pair-product totals as a single coarse tile. -/
private theorem four_le (f : PhiFacts) {a b c d v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (phi a v d + phi a w c) + (phi b v c + phi b w d) ≤ phi (a+b) (v+w) (c+d) := by
  obtain ⟨P, Q, R, ⟨_, _, _, maj⟩, eq⟩ :=
    f.support (add_nonneg ha hb) (add_nonneg hv hw) (add_nonneg hc hd)
  rw [eq]
  refine (add_le_add (add_le_add (maj ha hv hd) (maj ha hw hc))
    (add_le_add (maj hb hv hc) (maj hb hw hd))).trans ?_
  exact le_of_eq (by ring)

variable {a b c d : Tri} {y v w : ℝ}

private theorem mix_le_wrap (f : PhiFacts) (D : Data b c d y v w) (ha : 0 ≤ a) :
    mix a c d v w + mix b d c v w ≤ wrap (a+b) b (v+w) := by
  have tile (i j : Fin 3) :
      (phi (a i) v (d j) + phi (a i) w (c j)) + (phi (b i) v (c j) + phi (b i) w (d j)) ≤
        phi ((a+b) i) (v+w) (b j) := by
    have hj : b j = c j + d j := congrFun D.split j
    rw [hj]
    exact four_le f (ha i) (D.hb i) (D.hc j) (D.hd j) (D.hw.trans D.hwv) D.hw
  unfold mix wrap
  linarith only [tile 0 1, tile 1 2, tile 2 0]

private theorem gated (f : PhiFacts) (g : Gate) (D : Data b c d y v w)
    (ha : 0 ≤ a) (ht : 0 < tot a) (hty : tot a ≤ y)
    (h : y/2 ≤ tot a ∨ gap a b (tot a) y ≤ 0) :
    mix a c d v w + mix b d c v w ≤
      2*(tot a+y)*(v+w) - (v+w)^2 - (tot a+y)*(v+w)/500000 + max 0 (gap a b (tot a) y) := by
  exact (mix_le_wrap f D ha).trans
    (g ha D.hb rfl D.total ht hty (add_nonneg (D.hw.trans D.hwv) D.hw) D.hz (h.imp_right fun h' => h'.trans (by have := D.hy; positivity)))

/-- No bound on the internal block by itself is required at zero. -/
private theorem score_zero (f : PhiFacts) (D : Data b c d y v w) (ha : 0 ≤ a)
    (ht : tot a = 0) : score a b c d y v w = 0 := by
  have h0 : 0 ≤ a 0 := ha 0
  have h1 : 0 ≤ a 1 := ha 1
  have h2 : 0 ≤ a 2 := ha 2
  have hs : a 0 + a 1 + a 2 = 0 := ht
  have e0 : a 0 = 0 := by linarith only [hs, h0, h1, h2]
  have e1 : a 1 = 0 := by linarith only [hs, h0, h1, h2]
  have e2 : a 2 = 0 := by linarith only [hs, h0, h1, h2]
  have hz (x z : ℝ) (hx : 0 ≤ x) (h : 0 ≤ z) : phi 0 x z = 0 := by
    exact le_antisymm ((f.cap12 (le_refl 0) hx h).trans (by simp)) (f.nonneg (le_refl 0) hx h)
  have hv := D.hw.trans D.hwv
  have ez (i : Fin 3) : phi 0 v (d i) + phi 0 w (c i) = 0 := by
    rw [hz v _ hv (D.hd i), hz w _ D.hw (D.hc i), add_zero]
  simp [score, mix, gap, pair, ht, e0, e1, e2, ez]

private theorem edge (f : PhiFacts) (g : Gate) (D : Data b c d y v w) : Edge b c d y v w := by
  intro a H h
  have ht : 0 ≤ tot a := add_nonneg (add_nonneg (H.ha 0) (H.ha 1)) (H.ha 2)
  rcases ht.eq_or_lt with h0 | hp
  · rw [score_zero f D H.ha h0.symm]
    exact le_max_left _ _
  have hty : tot a ≤ y := by linarith only [H.ht, D.hy]
  have hg := gated f g D H.ha hp hty (h.imp Eq.ge Eq.le)
  rw [max_eq_right H.hg, show 2*(tot a+y)*(v+w) = 2*tot a*(v+w) + 2*y*(v+w) by ring] at hg
  unfold score allowance
  refine le_trans ?_ (le_max_right _ _)
  have hz := add_nonneg (D.hw.trans D.hwv) D.hw
  linarith only [hg, mul_nonneg (sub_nonneg.mpr D.hz) hz, mul_nonneg ht hz,
    mul_nonneg D.hy.le hz]

/- ### Reduction by cyclic symmetry -/

private def turn (u : Tri) : Tri := fun i => u (i + 1)

private theorem turn_zero (u : Tri) : turn u 0 = u 1 := rfl
private theorem turn_one (u : Tri) : turn u 1 = u 2 := rfl
private theorem turn_two (u : Tri) : turn u 2 = u 0 := rfl

private theorem turn_tot (u : Tri) : tot (turn u) = tot u := by
  simp only [tot, turn_zero, turn_one, turn_two]
  ac_rfl

private theorem turn_gap (a b : Tri) (t y : ℝ) : gap (turn a) (turn b) t y = gap a b t y := by
  have h : pair (turn a) (turn b) = pair a b := by
    simp only [pair, turn_zero, turn_one, turn_two]
    ac_rfl
  rw [gap, gap, h]

private theorem turn_mix (a c d : Tri) (v w : ℝ) :
    mix (turn a) (turn c) (turn d) v w = mix a c d v w := by
  simp only [mix, turn_zero, turn_one, turn_two]
  ac_rfl

private theorem turn_data (D : Data b c d y v w) : Data (turn b) (turn c) (turn d) y v w := by
  exact ⟨fun i => D.hb (i+1), fun i => D.hc (i+1), fun i => D.hd (i+1),
    congrArg turn D.split, (turn_tot b).trans D.total, D.hy, D.hw, D.hwv, D.hz⟩

private theorem turn_inside (H : Inside a b y) : Inside (turn a) (turn b) y := by
  refine ⟨fun i => H.ha (i+1), ?_, ?_⟩
  · simpa only [turn_tot] using H.ht
  · simpa only [turn_tot, turn_gap] using H.hg

/-- A comparison for triples with a specified pattern of zeros. -/
private def Cert (P : Tri → Prop) : Prop :=
  ∀ {a b c d : Tri} {y v w : ℝ}, Data b c d y v w → Inside a b y → P a →
    score a b c d y v w ≤ allowance b c d y v w

private theorem cert_turn {P : Tri → Prop} (h : Cert P) : Cert (fun a => P (turn a)) := by
  intro a b c d y v w D H hP
  simpa only [score, allowance, turn_tot, turn_gap, turn_mix] using
    h (turn_data D) (turn_inside H) hP

private theorem interior (f : PhiFacts) (g : Gate) (s : Single) (p : PairStep) :
    Cert (fun _ => True) := by
  have one : Cert (fun a => a 1 = 0 ∧ a 2 = 0) := by
    intro a b c d y v w D H h
    exact s D (edge f g D) H h.1 h.2
  have two : Cert (fun a => a 2 = 0) := by
    intro a b c d y v w D H h
    refine p D (edge f g D) H ?_
    intro u Hu hfix hz
    have hu : u 2 = 0 := hfix.trans h
    rcases hz with h0 | h1
    · exact cert_turn one D Hu ⟨hu, h0⟩
    · exact one D Hu ⟨h1, hu⟩
  intro a b c d y v w D H _
  refine p D (edge f g D) H ?_
  intro u Hu _ hz
  rcases hz with h0 | h1
  · exact cert_turn two D Hu h0
  · exact cert_turn (cert_turn two) D Hu h1

/-- The two interior steps and the boundary comparison imply the high-price alternative. -/
theorem highOfSteps (f : PhiFacts) (g : Gate) (s : Single) (p : PairStep) : High := by
  intro a b c d t y v w ha hb hc hd hsplit hta hby ht hty hy hw hwv hz
  subst t
  have D : Data b c d y v w := ⟨hb, hc, hd, hsplit, hby, hy, hw, hwv, hz⟩
  rcases ht.eq_or_lt with h0 | hp
  · left
    have h := score_zero f D ha h0.symm
    unfold score at h
    linarith only [h]
  by_cases h : y/2 ≤ tot a ∨ gap a b (tot a) y ≤ 0
  · right
    have hz' := add_nonneg (hw.trans hwv) hw
    linarith only [gated f g D ha hp hty h, mul_nonneg (sub_nonneg.mpr hz) hz',
      mul_nonneg ht hz', mul_nonneg hy.le hz']
  obtain ⟨ht', hg⟩ := not_or.mp h
  have H : Inside a b y := ⟨ha, (not_le.mp ht').le, (not_le.mp hg).le⟩
  have hi := interior f g s p D H trivial
  unfold score allowance at hi
  rcases le_max_iff.mp hi with hR | hRI
  · exact Or.inl (by linarith only [hR])
  · right
    rw [max_eq_right H.hg, show 2*(tot a+y)*(v+w) = 2*tot a*(v+w) + 2*y*(v+w) by ring]
    linarith only [hRI, mul_nonneg ht (add_nonneg (hw.trans hwv) hw)]

end

end TruthMines.AffineTriples.Hi

end

-- Adapted from High.lean
section

/-
Adapted from Green24/SharpHigh.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# The high-price alternative

The boundary estimate is used only at positive mass. In the remaining
region simultaneous variation reduces the comparison to one nonzero
coordinate, and the scalar arc test reduces that case to its endpoints
and a common-price inequality at the vertex.
-/

namespace TruthMines.AffineTriples

/-- Given the kernel properties and the boundary estimate, either the mixed
block satisfies its bound or the sum satisfies the combined bound. -/
theorem high (f : PhiFacts) (g : Gate) : High :=
  @Hi.highOfSteps f g (@Hi.single f (@Hi.arc)) (@Hi.pairStep)

end TruthMines.AffineTriples

end

-- Adapted from GateDefs.lean
section

/-
Adapted from Green24/SharpGateDefs.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Clipping a quadratic at three intervals

The boundary problem reduces to an excess as a function of the middle
length. It is a concave quadratic plus three squared distances. Here `W`
is the total mass, `x` the smaller parity mass, and `T` a centered sum of
squares of the differences of the three pairs of outer lengths.
-/

namespace TruthMines.AffineTriples.GateClip

noncomputable section

def center (W x : ℝ) : ℝ := (2*W - 3*x + W/250000)/5

def peak (W x T : ℝ) : ℝ := (5 * (center W x)^2 - x^2 - 3*T)/4

def base (k q z : ℝ) : ℝ := k - 5*(z-q)^2/4

/-- Squared distance from `z` to `[l,u]` when `l ≤ u`. -/
def cut (l u z : ℝ) : ℝ := (max (l-z) 0)^2 + (max (z-u) 0)^2

def excess (k q l₀ u₀ l₁ u₁ l₂ u₂ z : ℝ) : ℝ :=
  base k q z + 3*(cut l₀ u₀ z + cut l₁ u₁ z + cut l₂ u₂ z)/4

/-- `C` bounds the excess when just one clipping correction is retained. -/
def Single (k q l u W C : ℝ) : Prop :=
  ∀ ⦃z : ℝ⦄, 0 ≤ z → z ≤ W → base k q z + 3*cut l u z/4 ≤ C

/-- The two sufficient regimes: large minority or spread at zero minority. -/
def Regime (W x T C : ℝ) : Prop :=
  (5*W ≤ 16*x ∧ 2*W*x - W*x/250000 - 5*x^2 - 4*C ≤ T) ∨ (x = 0 ∧ 271*W^2 ≤ 1000*T)

/-- One-cut estimate using the geometric constraints on this interval. -/
def Estimate : Prop :=
  ∀ {W x T C l u : ℝ}, 0 ≤ x → 2*x ≤ W → 0 ≤ T → 0 ≤ C → Regime W x T C →
    0 ≤ l → l ≤ u → 3*(l-x/3)^2 ≤ 2*T →
    (u ≤ center W x → (499/100*center W x - 3*u)^2 ≤ 2*T) →
    Single (peak W x T) (center W x) l u W C

/-- Three one-cut estimates and the endpoints control the three-cut excess. -/
def Combine : Prop :=
  ∀ {k q l₀ u₀ l₁ u₁ l₂ u₂ W C : ℝ},
    Single k q l₀ u₀ W C → Single k q l₁ u₁ W C → Single k q l₂ u₂ W C →
    excess k q l₀ u₀ l₁ u₁ l₂ u₂ 0 ≤ C → excess k q l₀ u₀ l₁ u₁ l₂ u₂ W ≤ C →
    ∀ {z : ℝ}, 0 ≤ z → z ≤ W → excess k q l₀ u₀ l₁ u₁ l₂ u₂ z ≤ C

end

end TruthMines.AffineTriples.GateClip

end

-- Adapted from GateCombine.lean
section

/-
Adapted from Green24/SharpGateCombine.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# Reducing three clipping corrections to one

At an interior maximum, two nonzero cuts would give too much positive
second difference for the concave quadratic to offset. We use a small
symmetric step, with no differentiability or ordering of the cut endpoints
required.
-/

namespace TruthMines.AffineTriples.GateClip

noncomputable section

/-- Symmetric second difference with step `h`. -/
private def secondDiff (f : ℝ → ℝ) (z h : ℝ) : ℝ :=
  f (z+h) + f (z-h) - 2*f z

/-- The squared positive part. -/
private def hinge (a : ℝ) : ℝ := (max a 0)^2

/-- An active hinge stays quadratic for small steps. At an inactive hinge
both neighbors are at least the center value, zero. -/
private lemma hinge_step (a : ℝ) :
    ∃ r > 0, ∀ h > 0, h < r →
      0 ≤ secondDiff hinge a h ∧ (hinge a = 0 ∨ 2*h^2 ≤ secondDiff hinge a h) := by
  rcases lt_or_ge 0 a with ha | ha
  · refine ⟨a, ha, ?_⟩
    intro h hh hs
    have hd : secondDiff hinge a h = 2*h^2 := by
      unfold secondDiff hinge
      rw [max_eq_left (add_nonneg ha.le hh.le), max_eq_left (sub_nonneg.mpr hs.le),
        max_eq_left ha.le]
      ring
    rw [hd]
    exact ⟨mul_nonneg (by norm_num) (sq_nonneg _), Or.inr le_rfl⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro h _ _
    have hzero : hinge a = 0 := by simp [hinge, max_eq_right ha]
    refine ⟨?_, Or.inl hzero⟩
    rw [secondDiff, hzero, mul_zero, sub_zero]
    unfold hinge
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A cut inherits the contribution of either active hinge. -/
private lemma cut_step (l u z : ℝ) :
    ∃ r > 0, ∀ h > 0, h < r →
      0 ≤ secondDiff (cut l u) z h ∧ (cut l u z = 0 ∨ 2*h^2 ≤ secondDiff (cut l u) z h) := by
  obtain ⟨r, hr, hLeft⟩ := hinge_step (l-z)
  obtain ⟨s, hs, hRight⟩ := hinge_step (z-u)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro h hh hsmall
  have hd : secondDiff (cut l u) z h =
      secondDiff hinge (l-z) h + secondDiff hinge (z-u) h := by
    unfold secondDiff cut hinge
    rw [show l - (z+h) = l-z-h by ring, show l - (z-h) = l-z+h by ring,
      show z+h-u = z-u+h by ring, show z-h-u = z-u-h by ring]
    ring
  rw [hd]
  obtain ⟨hl, el⟩ := hLeft h hh (lt_min_iff.mp hsmall).1
  obtain ⟨hu, eu⟩ := hRight h hh (lt_min_iff.mp hsmall).2
  refine ⟨add_nonneg hl hu, ?_⟩
  rcases el with zl | dl
  · rcases eu with zu | du
    · left
      change hinge (l-z) + hinge (z-u) = 0
      rw [zl, zu, add_zero]
    · exact Or.inr (du.trans (le_add_of_nonneg_left hl))
  · exact Or.inr (dl.trans (le_add_of_nonneg_right hu))

/-- If every pair has positive sum, at least two cuts contribute `2*t`. -/
private lemma two_active {a b c da db dc t : ℝ}
    (hab : 0 < a+b) (hac : 0 < a+c) (hbc : 0 < b+c)
    (ha : 0 ≤ da ∧ (a = 0 ∨ 2*t ≤ da)) (hb : 0 ≤ db ∧ (b = 0 ∨ 2*t ≤ db))
    (hc : 0 ≤ dc ∧ (c = 0 ∨ 2*t ≤ dc)) : 4*t ≤ da + db + dc := by
  rcases ha with ⟨ha₀, ea | ea⟩ <;> rcases hb with ⟨hb₀, eb | eb⟩ <;>
    rcases hc with ⟨hc₀, ec | ec⟩ <;> linarith

private lemma continuous_excess (k q l₀ u₀ l₁ u₁ l₂ u₂ : ℝ) :
    Continuous (fun z => excess k q l₀ u₀ l₁ u₁ l₂ u₂ z) := by
  unfold excess base cut
  fun_prop

/-- The endpoint and single-cut bounds control the entire excess. -/
theorem combine : Combine := by
  intro k q l₀ u₀ l₁ u₁ l₂ u₂ W C s₀ s₁ s₂ e₀ eW x hx hxW
  have hne : (Set.Icc 0 W).Nonempty := ⟨x, hx, hxW⟩
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_excess k q l₀ u₀ l₁ u₁ l₂ u₂).continuousOn
  have hmax := isMaxOn_iff.mp hzmax
  refine (hmax x ⟨hx, hxW⟩).trans ?_
  rcases hz.1.eq_or_lt with he | hz₀
  · rw [← he]
    exact e₀
  rcases hz.2.eq_or_lt with he | hzW
  · rw [he]
    exact eW
  -- A violation exceeds each single-cut bound, so every omitted pair has positive sum.
  refine le_of_not_gt ?_
  intro hbad
  unfold excess at hbad
  have h₀₁ : 0 < cut l₀ u₀ z + cut l₁ u₁ z := by linarith only [hbad, s₂ hz.1 hz.2]
  have h₀₂ : 0 < cut l₀ u₀ z + cut l₂ u₂ z := by linarith only [hbad, s₁ hz.1 hz.2]
  have h₁₂ : 0 < cut l₁ u₁ z + cut l₂ u₂ z := by linarith only [hbad, s₀ hz.1 hz.2]
  -- Take one step small enough for all three cuts and both endpoints.
  obtain ⟨r₀, hr₀, p₀⟩ := cut_step l₀ u₀ z
  obtain ⟨r₁, hr₁, p₁⟩ := cut_step l₁ u₁ z
  obtain ⟨r₂, hr₂, p₂⟩ := cut_step l₂ u₂ z
  obtain ⟨h, hp, hs⟩ := exists_between
    (lt_min hz₀ (lt_min (sub_pos.mpr hzW) (lt_min hr₀ (lt_min hr₁ hr₂))))
  simp only [lt_min_iff] at hs
  obtain ⟨hl, hu, h₀, h₁, h₂⟩ := hs
  have hsum := two_active (t := h^2) h₀₁ h₀₂ h₁₂ (p₀ h hp h₀) (p₁ h hp h₁) (p₂ h hp h₂)
  have hplus := hmax (z+h) ⟨add_nonneg hz.1 hp.le, by linarith only [hu]⟩
  have hminus := hmax (z-h) ⟨sub_nonneg.mpr hl.le, by linarith only [hzW, hp]⟩
  -- The cuts add at least 3h², while the quadratic loses just 5h²/2.
  unfold secondDiff at hsum
  unfold excess base at hplus hminus
  linarith only [hsum, hplus, hminus, sq_pos_of_pos hp]

end

end TruthMines.AffineTriples.GateClip

end

-- Adapted from GateEstimate.lean
section

/-
Adapted from Green24/SharpGateEstimate.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# One clipping correction

Write `q` for the center and `k` for the peak. On either clipped side,
completing the square in `z` bounds the gain by `15*(t-q)^2/8`, where
`t` is the clipping endpoint. For the lower endpoint `l`, the completed
square is centered at `d/2` with `d = 5*q - 3*l`. When `d ≤ 0` we use
the value at zero instead. These bounds do not require a maximizer.
-/

namespace TruthMines.AffineTriples.GateClip

/-- At the spread threshold `16*l = 17*q`, we have `17*d = 29*l`. -/
private lemma square_of_ratio {d a : ℝ} (hd : 0 ≤ d) (h : 17*d ≤ 29*a) :
    d^2 ≤ 3*a^2 := by
  have hs : 0 ≤ 29*a + 17*d := by linarith only [hd, h]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hs, sq_nonneg a]

set_option maxHeartbeats 600000 in
/-- Both regimes control the uncut peak and the gain at a lower endpoint
between `q` and `5*q/3`. In this range the lower constraint alone gives
`8*(k + 15*(l-q)^2/8) ≤ (5*q-3*l)^2 - 3*(l-x)^2`. -/
private lemma peak_and_lower {W x T C q k l : ℝ}
    (hq : 0 ≤ q) (heq : q = center W x) (hk : 4*k = 5*q^2 - x^2 - 3*T)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hr : Regime W x T C)
    (hl : 3*(l-x/3)^2 ≤ 2*T) :
    k ≤ C ∧ (q ≤ l → 3*l ≤ 5*q → k + 15*(l-q)^2/8 ≤ C) := by
  rcases hr with ⟨hbig, hcost⟩ | ⟨rfl, hspread⟩
  · have hx : 100*q ≤ 69*x := by
      rw [heq]
      unfold center
      unfold center at heq
      linarith only [hbig, heq, hq]
    have hpay : 5*q*x - 20001*x^2/10000 - 4*C ≤ T := by
      rw [heq]
      unfold center
      have hx0 : 0 ≤ x := by linarith only [hx, hq]
      nlinarith only [hcost, mul_nonneg hx0 (sub_nonneg.mpr hbig), sq_nonneg x]
    rcases le_total (21*x/10) (5*q) with hm | hm
    · constructor
      · have ha : 0 ≤ 69*x - 100*q := by linarith only [hq, hx]
        have hb : 0 ≤ 100*q - 42*x := by linarith only [hq, hm]
        linarith only [hk, hpay, hT, mul_nonneg ha hb, sq_nonneg x,
          mul_nonneg (by linarith only [hx] : 0 ≤ 69*x - 100*q) (by linarith only [hx,hq] : 0 ≤ x)]
      · intro hql hlq
        -- The gap times 24 dominates d*(5*q+2*x-3*d) + (5*q-2*x)*(2*x-d).
        have ha : 0 ≤ 5*q + 2*x - 3*(5*q-3*l) := by linarith only [hq, hx, hql]
        have hb : 0 ≤ 3*x/2 - (5*q-3*l) := by linarith only [hq, hx, hql]
        have hx0 : 0 ≤ x := by linarith only [hx,hq]
        have hprod := mul_le_mul
          (show x/10 ≤ 5*q-2*x by linarith only [hm])
          (show x/2 ≤ 2*x-(5*q-3*l) by linarith only [hb]) (by positivity)
          (by linarith only [hm,hx0])
        linarith only [hk, hpay, hl, mul_nonneg (sub_nonneg.mpr hlq) ha, hprod, sq_nonneg x]
    · constructor
      · have hs : 0 ≤ 21*x/10 + 5*q := by linarith only [hq, hm]
        linarith only [hk, hT, hC, mul_nonneg (sub_nonneg.mpr hm) hs, sq_nonneg x]
      · intro hql hlq
        have hs := square_of_ratio (a := x-l) (sub_nonneg.mpr hlq)
          (by linarith only [hq, hm, hql])
        linarith only [hk, hl, hs, hC]
  · have hs : 27*q^2 ≤ 16*T := by
      rw [heq]
      unfold center
      linarith only [hspread, sq_nonneg W]
    constructor
    · linarith only [hk, hs, hC, sq_nonneg q]
    · intro hql hlq
      rcases le_total (16*l) (17*q) with ht | ht
      · have ha : 0 ≤ q - 16*(l-q) := by linarith only [ht]
        have hb : 0 ≤ q + 16*(l-q) := by linarith only [hq, hql]
        linarith only [hk, hs, hC, mul_nonneg ha hb, sq_nonneg q]
      · have hd := square_of_ratio (a := l) (sub_nonneg.mpr hlq)
          (by linarith only [ht])
        linarith only [hk, hl, hd, hC]

/-- Completing the square for a single active correction at `t`. -/
private lemma gain (k q z t : ℝ) :
    base k q z + 3*(z-t)^2/4 ≤ k + 15*(t-q)^2/8 := by
  unfold base
  linarith only [sq_nonneg (2*z + 3*t - 5*q)]

set_option maxHeartbeats 600000 in
/-- A cut on the same side of `q` as `z` is absorbed if its endpoint is
between them. Otherwise use the completed square or the value at zero. -/
private lemma one_cut {k q W x T C l u : ℝ}
    (hq : 0 ≤ q) (hk : 4*k = 5*q^2 - x^2 - 3*T) (hC : 0 ≤ C)
    (hlu : l ≤ u) (hl : 3*(l-x/3)^2 ≤ 2*T) (hu : u ≤ q → (499/100*q-3*u)^2 ≤ 2*T)
    (hp : k ≤ C) (hc : q ≤ l → 3*l ≤ 5*q → k + 15*(l-q)^2/8 ≤ C) :
    Single k q l u W C := by
  intro z hz _
  rcases le_total z l with hzl | hlz
  · rw [cut, max_eq_left (sub_nonneg.mpr hzl), max_eq_right (sub_nonpos.mpr (hzl.trans hlu))]
    rcases le_total l q with hlq | hql
    · unfold base
      linarith only [hp, sq_nonneg (q-l), sq_nonneg (l-z),
        mul_nonneg (sub_nonneg.mpr hlq) (sub_nonneg.mpr hzl)]
    · rcases le_total (3*l) (5*q) with hd | hd
      · linarith only [gain k q z l, hc hql hd]
      · -- The value at zero is nonpositive since `3*l^2 ≤ 3*T + x^2`.
        unfold base
        linarith only [hk, hl, hC, sq_nonneg (l-x), sq_nonneg z,
          mul_nonneg (sub_nonneg.mpr hd) hz]
  · rw [cut, max_eq_right (sub_nonpos.mpr hlz)]
    rcases le_total z u with hzu | huz
    · rw [max_eq_right (sub_nonpos.mpr hzu)]
      unfold base
      linarith only [hp, sq_nonneg (z-q)]
    · rw [max_eq_left (sub_nonneg.mpr huz)]
      rcases le_total q u with hqu | huq
      · unfold base
        linarith only [hp, sq_nonneg (u-q), sq_nonneg (z-u),
          mul_nonneg (sub_nonneg.mpr hqu) (sub_nonneg.mpr huz)]
      · -- Here `5*q - 3*u = 2*q + 3*(q-u)` pays for the whole peak and gain.
        linarith only [gain k q z u, hk, hu huq, hC, sq_nonneg q, sq_nonneg x,
          sq_nonneg (q-u), mul_nonneg hq (sub_nonneg.mpr huq)]

/-- One clipping correction obeys the required bound in either regime. -/
theorem estimate : Estimate := by
  intro W x T C l u hx hW hT hC hr _ hlu hl hu
  have hq : 0 ≤ center W x := by
    unfold center
    linarith only [hx, hW]
  have hk : 4*peak W x T = 5*(center W x)^2 - x^2 - 3*T := by
    unfold peak
    ring
  obtain ⟨hp, hc⟩ := peak_and_lower hq rfl hk hT hC hr hl
  exact one_cut hq hk hC hlu hl hu hp hc

end TruthMines.AffineTriples.GateClip

end

-- Adapted from GateTri.lean
section

/-
Adapted from Green24/SharpGateTri.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# From the trit masses to the clipping bounds

For two triples `b ≤ u` with masses `W - x` and `W`, respectively, we
bound `wrap u b z - 2*W*z + z^2`. The interval in trit `i` extends from the
absolute difference to the sum of the lengths `u i` and `b (i+1)`.

If the minority is large we use the estimate directly. If the minority is
small and the gap is nonpositive, a sum of squares forces the total masses
`u` to be spread out. We can then enlarge `b` to `u` and use the same
estimate with `x = 0`.
-/

namespace TruthMines.AffineTriples.GateClip

noncomputable section

/-- Sum of squares of the centered differences, with the second input rotated. -/
private def variation (u b : Tri) (x : ℝ) : ℝ :=
  (u 0 - b 1 - x/3)^2 + (u 1 - b 2 - x/3)^2 + (u 2 - b 0 - x/3)^2

private theorem phi_as_cut {z : ℝ} (hz : 0 ≤ z) (r s : ℝ) :
    phi r z s = (2*(r+s)*z - z^2 - (r-s)^2 + cut |r-s| (r+s) z)/4 := by
  unfold phi cut
  rw [show z-r-s = z-(r+s) by ring]
  rcases le_total r s with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (show r-z-s ≤ 0 by linarith),
      show s-r-z = -(r-s)-z by ring]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (show s-r-z ≤ 0 by linarith),
      show r-z-s = r-s-z by ring]
    ring

set_option maxHeartbeats 600000 in
/-- Complete the square in `z`; the three clipping corrections are unchanged. -/
private theorem wrap_excess {u b : Tri} {x W z : ℝ}
    (hu : tot u = W) (hb : tot b + x = W) (hz : 0 ≤ z) :
    excess (peak W x (variation u b x)) (center W x)
      |u 0 - b 1| (u 0 + b 1) |u 1 - b 2| (u 1 + b 2) |u 2 - b 0| (u 2 + b 0) z =
      wrap u b z - 2*W*z + z^2 + W*z/500000 := by
  unfold excess peak base center variation wrap
  rw [phi_as_cut hz, phi_as_cut hz, phi_as_cut hz]
  unfold tot at hu hb
  linear_combination (x/2 - 3*z/2) * hu - (x/2 + 3*z/2) * hb

private theorem endpoint_slack {u b : Tri} {W x C : ℝ} (hb : 0 ≤ u) (hbu : b ≤ u)
    (hu : tot u = W) (hv : tot b + x = W) (hW : 0 ≤ W)
    (hr : Regime W x (variation u b x) C) :
    3 * cyc u b ≤ W^2 - W^2 / 500000 := by
  have h₀ := hbu 0
  have h₁ := hbu 1
  have h₂ := hbu 2
  have hpos : 0 ≤ W^2 - 3 * cyc u u := by
    rw [← hu, cyc, tot]
    nlinarith only [sq_nonneg (u 0-u 1), sq_nonneg (u 1-u 2), sq_nonneg (u 2-u 0)]
  have fac (a c d : ℝ) (ha : a+c+d = W) (hc : 3*(a*c+c*d+d*a) > W^2 - W^2/500000) :
      W/4 ≤ a := by
    rw [← ha] at hc hW ⊢
    by_contra! h
    nlinarith only [hc, sq_nonneg (c-d), mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ a+c+d by exact hW), sq_nonneg ((a+c+d)/4-a), sq_nonneg (a+c+d)]
  rcases hr with ⟨hl, _⟩ | ⟨rfl, hs⟩
  · rcases lt_or_ge (W^2 - W^2/500000) (3 * cyc u u) with hm | hm
    · have h0 := fac (u 0) (u 1) (u 2) hu hm
      have h1 := fac (u 1) (u 2) (u 0) (by unfold tot at hu; linarith only [hu])
        (by unfold cyc at hm; linarith only [hm])
      have h2 := fac (u 2) (u 0) (u 1) (by unfold tot at hu; linarith only [hu])
        (by unfold cyc at hm; linarith only [hm])
      have hg := mul_nonneg hW (sub_nonneg.mpr hl)
      have hd : W * ((u 0-b 0) + (u 1-b 1) + (u 2-b 2)) = W*x := by
        unfold tot at hu hv
        linear_combination W * hu - W * hv
      unfold cyc at hpos ⊢
      linarith only [hpos, hd, hg, sq_nonneg W,
        mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h₁),
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h₂),
        mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h₀)]
    · unfold cyc at hm ⊢
      linarith only [hm, mul_le_mul_of_nonneg_left h₁ (hb 0),
        mul_le_mul_of_nonneg_left h₂ (hb 1), mul_le_mul_of_nonneg_left h₀ (hb 2)]
  · unfold tot at hu hv
    have e0 : b 0 = u 0 := by linarith only [h₀,h₁,h₂,hu,hv]
    have e1 : b 1 = u 1 := by linarith only [h₀,h₁,h₂,hu,hv]
    have e2 : b 2 = u 2 := by linarith only [h₀,h₁,h₂,hu,hv]
    unfold variation at hs
    unfold cyc
    rw [e0,e1,e2,← hu] at hs ⊢
    linarith only [hs, sq_nonneg (u 0 + u 1 + u 2)]

private theorem endpoint_caps (f : PhiFacts) {u b : Tri} {W x C : ℝ}
    (hv : tot b + x = W) (hr : Regime W x (variation u b x) C)
    (hb : 0 ≤ b) (hbu : b ≤ u) (hu : tot u = W) (hW : 0 ≤ W) :
    wrap u b 0 ≤ 0 ∧ wrap u b W ≤ W^2 - W^2/500000 := by
  have hu0 : 0 ≤ u := hb.trans hbu
  constructor
  · have h (i j : Fin 3) : phi (u i) 0 (b j) ≤ 0 := by
      simpa only [mul_zero] using f.cap12 (hu0 i) (le_refl (0 : ℝ)) (hb j)
    unfold wrap
    linarith only [h 0 1, h 1 2, h 2 0]
  · have hpair (i j : Fin 3) : phi (u i) W (b j) ≤ u i * b j := f.cap13 (hu0 i) hW (hb j)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hpair 0 1) (hpair 1 2))
      (hpair 2 0)) (show (0:ℝ) ≤ 3 by norm_num)).trans (endpoint_slack hu0 hbu hu hv hW hr)

set_option maxHeartbeats 600000 in
/-- Fix a cyclic ordering `(r,s,t)` of `u` and `(b,c,d)` of the smaller triple.
The lower endpoint of the first interval is controlled by the first centered
difference. For the upper endpoint use the difference of the other two. -/
private theorem single_of_three (he : Estimate) {W x T C : ℝ}
    (hx : 0 ≤ x) (hxW : 2*x ≤ W) (hC : 0 ≤ C) (hr : Regime W x T C)
    (r s t b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbr : b ≤ r) (hdt : d ≤ t)
    (hu : r+s+t = W) (hv : b+c+d+x = W)
    (hT : T = (r-c-x/3)^2 + (s-d-x/3)^2 + (t-b-x/3)^2) :
    Single (peak W x T) (center W x) |r-c| (r+c) W C := by
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  refine he hx hxW hT0 hC hr (abs_nonneg _) ?_ ?_ ?_
  · exact abs_le.mpr ⟨by linarith only [hb, hbr], by linarith only [hc]⟩
  · have hsum : r-c-x/3 = -((s-d-x/3) + (t-b-x/3)) := by linarith only [hu, hv]
    have hdev : 3*(r-c-x/3)^2 ≤ 2*T := by
      rw [hT, hsum]
      nlinarith only [sq_nonneg ((s-d) - (t-b))]
    have hm := mul_le_mul_of_nonneg_left (le_abs_self (r-c)) hx
    nlinarith only [hdev, hm, sq_abs (r-c)]
  · intro hs
    have hq : 0 ≤ center W x := by unfold center; linarith only [hx, hxW]
    have hdiff : 499/100*center W x - 3*(r+c) ≤ (t-b) - (s-d) := by
      unfold center
      linarith only [hu, hv, hbr, hdt, hx, hxW]
    have hsq := pow_le_pow_left₀ (by linarith only [hs, hq]) hdiff 2
    rw [hT]
    nlinarith only [hsq, sq_nonneg ((t-b-x/3) + (s-d-x/3)), sq_nonneg (r-c-x/3)]

/-- Apply both clipping estimates under either of their sufficient conditions. -/
private theorem clip_bound (f : PhiFacts) (he : Estimate) (hc : Combine)
    {u b : Tri} {W x C z : ℝ} (hb : 0 ≤ b) (hbu : b ≤ u)
    (hu : tot u = W) (hv : tot b + x = W) (hx : 0 ≤ x) (hxW : 2*x ≤ W)
    (hC : 0 ≤ C) (hr : Regime W x (variation u b x) C) (hz : 0 ≤ z) (hzW : z ≤ W) :
    wrap u b z ≤ 2*W*z - z^2 - W*z/500000 + C := by
  have h₀ := single_of_three he hx hxW hC hr (u 0) (u 1) (u 2) (b 0) (b 1) (b 2)
    (hb 0) (hb 1) (hbu 0) (hbu 2) hu hv rfl
  have h₁ := single_of_three he hx hxW hC hr (u 1) (u 2) (u 0) (b 1) (b 2) (b 0)
    (hb 1) (hb 2) (hbu 1) (hbu 0) (by unfold tot at hu; linarith only [hu])
    (by unfold tot at hv; linarith only [hv]) (by unfold variation; ac_rfl)
  have h₂ := single_of_three he hx hxW hC hr (u 2) (u 0) (u 1) (b 2) (b 0) (b 1)
    (hb 2) (hb 0) (hbu 2) (hbu 1) (by unfold tot at hu; linarith only [hu])
    (by unfold tot at hv; linarith only [hv]) (by unfold variation; ac_rfl)
  have hW := hz.trans hzW
  obtain ⟨e₀, eW⟩ := endpoint_caps f hv hr hb hbu hu hW
  have h := hc h₀ h₁ h₂
    (by rw [wrap_excess hu hv le_rfl]; nlinarith only [e₀, hC])
    (by rw [wrap_excess hu hv hW]; nlinarith only [eW, hC]) hz hzW
  rw [wrap_excess hu hv hz] at h
  linarith only [h]

set_option maxHeartbeats 600000 in
/-- With a large minority, the gap pays for the possible shortfall. The
certificate is the squared norm of `A - 2 B - R B` for centered triples. -/
private theorem large_regime {a b : Tri} {x y : ℝ}
    (ha : tot a = x) (hb : tot b = y) (h : 5*(x+y) ≤ 16*x) :
    Regime (x+y) x (variation (a+b) b x) (max 0 (gap a b x y - x*(x+y)/1000000)) := by
  refine Or.inl ⟨h, ?_⟩
  have hT : 6*pair a b - 2*x*y ≤ variation (a+b) b x := by
    have hs (i j : Fin 3) := sq_nonneg (a i - x/3 - 2*b i - b j + y)
    have hsum := add_nonneg (add_nonneg (hs 0 1) (hs 1 2)) (hs 2 0)
    simp only [← ha, ← hb, variation, pair, tot, Pi.add_apply] at hsum ⊢
    linear_combination hsum
  have hg := le_max_right (0 : ℝ) (gap a b x y - x*(x+y)/1000000)
  unfold gap at hg ⊢
  linear_combination hT + 4 * hg

/-- A weighted sum of squares, avoiding any divisions by the masses. -/
private theorem weighted_square (A B : Tri) (W x : ℝ) :
    0 ≤ (25*W^2 - 80*W*x)*(3*pair A A) - 240*W*x*pair A B +
        64*x^2*(3*pair (A+B) (A+B)) := by
  have hs (i : Fin 3) := sq_nonneg (5*W*A i - 8*x*(A i + B i))
  have hsum := add_nonneg (add_nonneg (hs 0) (hs 1)) (hs 2)
  simp only [pair, Pi.add_apply]
  linear_combination 3 * hsum

/-- A lower bound on the covariance `P` and an upper bound on the minority
variation `N` force a lower bound on the total variation `V`. -/
private theorem spread_of_covariance {W x P N V : ℝ}
    (hx : 0 < x) (hW : 0 ≤ W) (hsmall : 16*x ≤ 5*W) (hN : N ≤ 2*x^2)
    (hP : W*x - 5*x^2/2 - W*x/5000 ≤ 3*P)
    (hs : 0 ≤ (25*W^2 - 80*W*x)*N - 240*W*x*P + 64*x^2*V) :
    271*W^2 ≤ 1000*V := by
  have hm := mul_le_mul_of_nonneg_left hsmall hW
  have cn : 0 ≤ 25*W^2 - 80*W*x := by nlinarith only [hm]
  have h : (3748/125*W^2 - 40*W*x)*x^2 ≤ (64*V)*x^2 := by
    have hn := mul_le_mul_of_nonneg_left hN cn
    have hp := mul_le_mul_of_nonneg_left hP (mul_nonneg hW hx.le)
    linear_combination hs + hn + 80 * hp
  have h' := le_of_mul_le_mul_right h (sq_pos_of_pos hx)
  nlinarith only [hm, h', sq_nonneg W]

set_option maxHeartbeats 600000 in
/-- In the small-minority case with nonpositive gap we may discard the split:
`u = a+b` has enough variation for the zero-minority estimate. -/
private theorem small_regime {a b : Tri} {x y : ℝ}
    (ha : 0 ≤ a) (hta : tot a = x) (htb : tot b = y) (hx : 0 < x) (hW : 0 ≤ x+y)
    (h : 16*x ≤ 5*(x+y)) (hg : gap a b x y ≤ x*(x+y)/10000) :
    Regime (x+y) 0 (variation (a+b) (a+b) 0) (max 0 (gap a b x y - x*(x+y)/1000000)) := by
  refine Or.inr ⟨rfl, ?_⟩
  let A : Tri := fun i => a i - x/3
  let B : Tri := fun i => b i - y/3
  have hn : 3*pair A A ≤ 2*x^2 := by
    have hp := add_nonneg (add_nonneg (mul_nonneg (ha 0) (ha 1))
      (mul_nonneg (ha 1) (ha 2))) (mul_nonneg (ha 2) (ha 0))
    simp only [A, ← hta, pair, tot]
    linear_combination 6 * hp
  have hp : (x+y)*x - 5*x^2/2 - (x+y)*x/5000 ≤ 3*pair A B := by
    simp only [A, B, ← hta, ← htb, gap, pair, tot] at hg ⊢
    linear_combination 2 * hg
  have hv : variation (a+b) (a+b) 0 = 3*pair (A+B) (A+B) := by
    simp only [A, B, ← hta, ← htb, variation, pair, tot, Pi.add_apply]
    ring
  rw [hv]
  exact spread_of_covariance hx hW h hn hp (weighted_square A B (x+y) x)

private theorem wrap_mono (f : PhiFacts) {u b : Tri} {z : ℝ}
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hbu : b ≤ u) (hz : 0 ≤ z) :
    wrap u b z ≤ wrap u u z := by
  have h (i j : Fin 3) := f.mono3 (hu i) hz (hb j) (hbu j)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h 0 1) (h 1 2)) (h 2 0))
    (by norm_num)

/-- The two boundary regimes together imply `Gate`. -/
theorem from_clipping (f : PhiFacts) (he : Estimate) (hc : Combine) :
    ∀ {a b : Tri} {t y z : ℝ}, 0 ≤ a → 0 ≤ b → tot a = t → tot b = y →
    0 < t → t ≤ y → 0 ≤ z → z ≤ y → (y/2 ≤ t ∨ gap a b t y ≤ t*(t+y)/10000) →
    wrap (a+b) b z ≤ 2*(t+y)*z - z^2 - (t+y)*z/500000 +
      max 0 (gap a b t y - t*(t+y)/1000000) := by
  intro a b t y z ha hb hta htb ht hty hz hzy hsplit
  have hbu : b ≤ a+b := fun i => le_add_of_nonneg_left (ha i)
  have hu : tot (a+b) = t+y := by
    simp only [tot, Pi.add_apply] at hta htb ⊢
    linarith only [hta, htb]
  have hzW : z ≤ t+y := by linarith only [ht, hzy]
  have hC := le_max_left (0 : ℝ) (gap a b t y - t*(t+y)/1000000)
  rcases le_total (5*(t+y)) (16*t) with h | h
  · exact clip_bound f he hc hb hbu hu (x := t) (by linarith only [htb]) ht.le
      (by linarith only [hty]) hC (large_regime hta htb h) hz hzW
  · have hg := hsplit.resolve_left (by intro hy; linarith only [ht, h, hy])
    have hu0 : 0 ≤ a+b := fun i => add_nonneg (ha i) (hb i)
    refine (wrap_mono f hu0 hb hbu hz).trans ?_
    have hW := hz.trans hzW
    exact clip_bound f he hc hu0 le_rfl hu (x := 0) (by linarith only [hu]) le_rfl
      (by linarith only [hW]) hC (small_regime ha hta htb ht hW h hg) hz hzW

end

end TruthMines.AffineTriples.GateClip

end

-- Adapted from Gate.lean
section

/-
Adapted from Green24/SharpGate.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/- # Boundary comparison for the high-price scalar problem -/

namespace TruthMines.AffineTriples

/-- The aggregate comparison holds at the large-minority boundary and
whenever the gap is nonpositive with a strictly positive minority. -/
theorem gate (f : PhiFacts) : Gate := by
  intro a b t y z ha hb hta htb ht hty hz hzy h
  have H := GateClip.from_clipping f GateClip.estimate GateClip.combine ha hb hta htb ht hty hz hzy h
  refine H.trans (add_le_add le_rfl (max_le_max le_rfl (sub_le_self _ ?_)))
  have hy := ht.trans_le hty
  positivity

end TruthMines.AffineTriples

end

-- Adapted from Mixed.lean
section

/- # Separate estimates for the mixed and internal blocks -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

noncomputable section

private theorem two_wrap (u c d : Tri) (v w : ℝ) :
    wrap u d v + wrap u c w = mix u c d v w := by unfold wrap mix; ring

private theorem mix_comm (a c d : Tri) (v w : ℝ) :
    mix a c d v w = mix a d c w v := by unfold mix; ring

/-- Either order of the two bits in the middle class is allowed. -/
theorem mix_high {a b c d : Tri} {x y v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : b = c+d) (hax : tot a = x) (hby : tot b = y)
    (hx : 0 < x) (hxy : x ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : v+w ≤ y) :
    mix a c d v w ≤ 2*x*(v+w) - x*(v+w)/1000000 + gap a b x y ∨
    mix a c d v w + mix b d c v w ≤
      2*(x+y)*(v+w) - (v+w)^2 - (v+w)^2/1000000 + max 0 (gap a b x y) := by
  have H : High := high phiFacts (gate phiFacts)
  have hy := hx.trans_le hxy
  rcases le_total w v with h | h
  · exact H ha hb hc hd hs hax hby hx.le hxy hy hw h hz
  have hs' : b = d+c := by rw [hs]; funext i; exact add_comm _ _
  have g := H ha hb hd hc hs' hax hby hx.le hxy hy hv h (by linarith only [hz])
  rwa [add_comm w v, mix_comm a d c, mix_comm b c d] at g

/-- If the minority gap is very small, the combined estimate retains a
term proportional to the product of the full mass and the middle mass. -/
theorem strong_gate {a b : Tri} {x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : tot a = x) (hby : tot b = y)
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) (hzy : z ≤ y)
    (hg : gap a b x y ≤ x*(x+y)/1000000) :
    wrap (a+b) b z ≤ 2*(x+y)*z - z^2 - (x+y)*z/500000 := by
  have h := GateClip.from_clipping phiFacts GateClip.estimate GateClip.combine ha hb hax hby
    hx hxy hz hzy (.inr (by linarith only [hg, mul_nonneg hx.le (add_nonneg hx.le (hx.le.trans hxy))]))
  rwa [max_eq_left (sub_nonpos.mpr hg), add_zero] at h

theorem mixed_area {A B V : ISet} {p q s d : ℤ}
    (pa : Parity A p) (pb : Parity B q) (pv : Parity V q) (hp : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0) :
    let a := bins A s
    let b := bins B s
    let c := bins (slice B 4 q) s
    let e := bins (slice B 4 (q+2)) s
    let v := wt (slice V 4 q)
    let w := wt (slice V 4 (q+2))
    3 * hits A V B d ≤ mix a c e v w + 9/2 ∧
    3 * hits B V B d ≤ mix b e c v w + 9/2 := by
  dsimp only
  rw [bits_ne B pa pv hp he, bits_equal B pb pv he, ← two_wrap, ← two_wrap]
  constructor
  · linarith only [shifted_area A (slice V 4 q) (slice B 4 (q+2)) hs hd,
      shifted_area A (slice V 4 (q+2)) (slice B 4 q) hs hd]
  · linarith only [shifted_area B (slice V 4 q) (slice B 4 q) hs hd,
      shifted_area B (slice V 4 (q+2)) (slice B 4 (q+2)) hs hd]

theorem mixed_alt {A B V : ISet} {p q s d : ℤ}
    (pa : Parity A p) (pb : Parity B q) (pv : Parity V q) (hp : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 0 < wt A) (hxy : wt A ≤ wt B) (hz : wt V ≤ wt B) :
    let G := gap (bins A s) (bins B s) (wt A) (wt B)
    3 * hits A V B d ≤ 2*wt A*wt V + G - wt A*wt V/1000000 + 9/2 ∨
    3 * hits A V B d + 3 * hits B V B d ≤
      2*(wt A+wt B)*wt V - wt V^2 + max 0 G - wt V^2/1000000 + 9 := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := mixed_area pa pb pv hp hs hd he
  have h := mix_high (bins_nn A s) (bins_nn B s) (bins_nn _ s) (bins_nn _ s)
    ((bits pb).bins_add s) (bins_tot A hs) (bins_tot B hs) hx hxy
    (wt_nonneg (slice V 4 q)) (wt_nonneg (slice V 4 (q+2))) ((bits pv).weight.ge.trans hz)
  rw [← (bits pv).weight] at h
  rcases h with h | h
  · left; linarith only [h, h₁]
  · right; linarith only [h, h₁, h₂]

end

end TruthMines.AffineTriples

end

-- Adapted from Low.lean
section

/-
Adapted from Green24/SharpLow.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/

/-
# The small-price comparison

For masses `x ≤ y` and a price `h ≤ x`, scale both trit vectors to mass
`x*y` and subtract the uniform vector. The deviation from the value at
uniform trits is a quadratic form `Q`. We bound it by completing three squares,
first as it stands, then after removing the symmetric part of its cross term.
The latter bound retains the correlation that also enters `gap`.
-/

namespace TruthMines.AffineTriples

noncomputable section

namespace LowPrice

private def center (a : Tri) (x p : ℝ) : Tri := fun i => p * (a i - x/3)

private lemma center_tot {a : Tri} {x : ℝ} (ha : tot a = x) (p : ℝ) :
    tot (center a x p) = 0 := by
  unfold tot at ha
  simp only [tot, center]
  linear_combination p * ha

private lemma center_pair {a b : Tri} {x y : ℝ} (ha : tot a = x) (hb : tot b = y) :
    3 * pair (center a x y) (center b y x) = x*y*(3*pair a b - x*y) := by
  unfold tot at ha hb
  simp only [pair, center]
  linear_combination -(x*y*y) * ha - (x*x*y) * hb

private lemma center_cyc {a b : Tri} {x y : ℝ} (ha : tot a = x) (hb : tot b = y) (p q : ℝ) :
    cyc (center a x p) (center b y q) = p*q*(cyc a b - x*y/3) := by
  unfold tot at ha hb
  simp only [cyc, center]
  linear_combination -(p*q*y/3) * ha - (p*q*x/3) * hb

private lemma rotations {A : Tri} (hA : tot A = 0) (B : Tri) :
    pair A B + cyc A B + cyc B A = 0 := by
  calc
    _ = tot A * tot B := by unfold pair cyc tot; ring
    _ = 0 := by rw [hA, zero_mul]

private lemma center_sq {a : Tri} {x : ℝ} (ha : tot a = x) (p : ℝ) :
    pair (center a x p) (center a x p) = -2 * (p*p*(cyc a a - x*x/3)) := by
  have h := rotations (center_tot ha p) (center a x p)
  rw [center_cyc ha ha] at h
  linear_combination h

private lemma center_sq_le {a : Tri} {x : ℝ} (ha : 0 ≤ a) (ht : tot a = x) (y : ℝ) :
    3 * pair (center a x y) (center a x y) ≤ 2*(x*y)^2 := by
  have hc : 0 ≤ cyc a a := add_nonneg
    (add_nonneg (mul_nonneg (ha 0) (ha 1)) (mul_nonneg (ha 1) (ha 2)))
    (mul_nonneg (ha 2) (ha 0))
  rw [center_sq ht]
  linear_combination 6*y^2 * hc

private def Q (A B : Tri) (U V r s : ℝ) : ℝ :=
  -U * pair A A - V * pair B B + 2*r*cyc A B + 2*s*cyc B A

private lemma cyc_add (a b c : Tri) : cyc (a+b) c = cyc a c + cyc b c := by
  simp only [cyc, Pi.add_apply]
  ring

set_option maxHeartbeats 600000 in
/-- Subtract the uniform term and clear the positive factor `2*x*y`. -/
private lemma centered_price {a b : Tri} {x y : ℝ} (ha : tot a = x) (hb : tot b = y)
    (h : ℝ) :
    2*(x*y)*(3*(x+y-h)*(y*(x-h)*cyc (a+b) a + x*(y-h)*cyc (a+b) b)) =
      2*(x*y)^2*(x+y)*(x+y-3*h/2)^2 - (x*y)^2*(x+y)*h^2/2 +
        3*(x+y-h)*Q (center a x y) (center b y x) (x*(x-h)) (y*(y-h))
          (x*(y-h)) (y*(x-h)) := by
  rw [cyc_add, cyc_add, Q, center_sq ha, center_sq hb, center_cyc ha hb, center_cyc hb ha]
  ring

set_option maxHeartbeats 600000 in
/-- Completing the square in `V*B` against two rotations of `A`. -/
private lemma complete {A : Tri} (hA : tot A = 0) (B : Tri) (U V r s : ℝ) :
    V * Q A B U V r s ≤ ((r-s)^2 + r*s - U*V) * pair A A := by
  unfold tot at hA
  unfold Q pair cyc
  linear_combination
    sq_nonneg (V * B 0 - r * A 2 - s * A 1) +
    sq_nonneg (V * B 1 - r * A 0 - s * A 2) +
    sq_nonneg (V * B 2 - r * A 1 - s * A 0) +
    (r*s*(A 0 + A 1 + A 2)) * hA

/-- Remove the symmetric part of the cross term when the correlation is positive. -/
private lemma skew {A : Tri} (hA : tot A = 0) (B : Tri) (U V r s : ℝ) :
    Q A B U V r s + (r+s) * pair A B = Q A B U V ((r-s)/2) ((s-r)/2) := by
  unfold Q
  linear_combination (r+s) * rotations hA B

/-- Both choices of cross coefficients use the same scaling of the square bound. -/
private lemma scaled {A B : Tri} {p U V r s k d t : ℝ} (hA : tot A = 0)
    (hAA : 3 * pair A A ≤ 2*p^2) (hk : 0 ≤ k) (hd : 0 ≤ d) (hV : 0 < V)
    (hkd : k*d ≤ V) (ht : 0 ≤ t) (hc : (r-s)^2 + r*s - U*V ≤ t*d^2) :
    3*k*Q A B U V r s ≤ 2*t*d*p^2 := by
  have hnn : 0 ≤ pair A A := by simp only [pair, ← sq]; positivity
  have hq := (complete hA B U V r s).trans (mul_le_mul_of_nonneg_right hc hnn)
  refine le_of_mul_le_mul_left ?_ hV
  calc
    _ = 3*k*(V * Q A B U V r s) := by ring
    _ ≤ 3*k*(t*d^2 * pair A A) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = t*d*(k*d)*(3 * pair A A) := by ring
    _ ≤ t*d*V*(2*p^2) := mul_le_mul (mul_le_mul_of_nonneg_left hkd (mul_nonneg ht hd))
      hAA (by positivity) (by positivity)
    _ = _ := by ring

/-- It suffices to test `h = 0` and `h = x` for either scalar bound. -/
private lemma endpoints {h x c z : ℝ} (hh : 0 ≤ h) (hhx : h ≤ x) (hz : 0 ≤ z)
    (hx : x^2*c ≤ z) : h^2*c ≤ z := by
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc).trans hz
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hhx 2) hc).trans hx

set_option maxHeartbeats 1000000 in
/-- Here `P = 3 a·b - xy` and `G` is twice the available nonnegative gap. -/
private lemma compensate {A B : Tri} {x y h P G : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hh : 0 ≤ h) (hhx : h ≤ x) (hhy : h < y) (hA : tot A = 0)
    (hAA : 3 * pair A A ≤ 2*(x*y)^2) (hP : 3 * pair A B = x*y*P)
    (hG : 0 ≤ G) (hgap : (x+y)*x - 5*x^2/2 - P ≤ G) :
    3*(x+y-h)*Q A B (x*(x-h)) (y*(y-h)) (x*(y-h)) (y*(x-h)) ≤
      (x*y)^2*(x+y)*(249*h^2/500 + G) := by
  let U := x*(x-h)
  let V := y*(y-h)
  let r := x*(y-h)
  let s := y*(x-h)
  let k := x+y-h
  let d := y-x
  have hy := hx.trans_le hxy
  have hk : 0 ≤ k := by unfold k; linarith only [hhx, hy]
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have hU : 0 ≤ U := mul_nonneg hx.le (sub_nonneg.mpr hhx)
  have hV : 0 < V := mul_pos hy (sub_pos.mpr hhy)
  have hkd : k*d ≤ V := by
    rw [← sub_nonneg, show V-k*d = U by unfold V k d U; ring]
    exact hU
  have hrs : r-s = h*d := by unfold r s d; ring
  change 3*k*Q A B U V r s ≤ _
  rcases le_total P 0 with hp | hp
  · -- No correlation charge is needed: use the original quadratic form.
    have hq : 3*k*Q A B U V r s ≤ 2*h^2*d*(x*y)^2 := by
      refine scaled hA hAA hk hd hV hkd (sq_nonneg h) ?_
      rw [hrs, show r*s = U*V by unfold r s U V; ring]
      exact le_of_eq (by ring)
    have hc : h^2*(2*d - 249*(x+y)/500) ≤ (x+y)*G := by
      refine endpoints hh hhx (by positivity) ?_
      unfold d
      rcases le_total (2*x) (4*(y-x)) with h | h
      · have hs : x*(x+y) ≤ 500*(y-x)^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*x+3*y by positivity),
            sq_nonneg (y-x), sq_nonneg x]
        linear_combination (x+y) * hgap + (x+y) * hp + x*hs/500
      · have hn : 2*(y-x) - 249*(x+y)/500 ≤ 0 := by linarith only [h, hx]
        exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn).trans (by positivity)
    linear_combination hq + (x*y)^2 * hc
  · -- Keep the symmetric cross term, and complete only the skew part.
    have hq : 3*k*Q A B U V ((r-s)/2) ((s-r)/2) ≤ 2*(3*h^2/4)*d*(x*y)^2 := by
      refine scaled hA hAA hk hd hV hkd (by positivity) ?_
      rw [show s-r = -(r-s) by ring, hrs]
      linear_combination mul_nonneg hU hV.le
    have hm : x*y*d ≤ k*(r+s) := by
      have hprod := mul_nonneg (sub_nonneg.mpr hhx)
        (show 0 ≤ k*(x+y) + x*d by positivity)
      unfold k r s d
      unfold k d at hprod
      linear_combination hprod
    have hc : h^2*(501*(x+y)/500-3*x) ≤ (x+y)*G + d*P := by
      refine endpoints hh hhx (by positivity) ?_
      have hs : 0 ≤ (x+y-11*x/4)^2 + 7*x^2/16 - x*(x+y)/500 := by
        nlinarith only [sq_nonneg (x+y-2751*x/1000), sq_nonneg x]
      have hd' : 0 ≤ y-x := hd
      unfold d
      linear_combination (y-x) * hgap + x * hs + 2*x * hG
    have hc' : 2*(3*h^2/4)*d - d*P ≤ (x+y)*(249*h^2/500 + G) := by
      unfold d at hc ⊢
      linear_combination hc
    linear_combination hq + (x*y*P) * hm + (x*y)^2 * hc' +
      3*k * skew hA B U V r s - (k*(r+s)) * hP

end LowPrice

open LowPrice in
/-- The common price does not exceed the minority mass. -/
theorem low : Low := by
  intro a b x y M h ha _ hax hby hM hx hxy hh hhx
  subst M
  have hy := hx.trans_le hxy
  have hg : 0 ≤ max 0 (gap a b x y) := le_max_left _ _
  rcases eq_or_lt_of_le (hhx.trans hxy) with he | hhy
  · have he' : x-h = 0 := by linarith only [he, hhx, hxy]
    rw [he', sub_eq_zero.mpr he.symm]
    simp only [mul_zero, zero_mul, add_zero]
    have hyx : y = x := by linarith only [he, hhx, hxy]
    exact mul_nonneg (by positivity)
      (add_nonneg (by rw [he, hyx]; nlinarith only [sq_nonneg x]) hg)
  have hgap : (x+y)*x - 5*x^2/2 - (3*pair a b - x*y) ≤ 2*max 0 (gap a b x y) := by
    calc
      _ = 2*gap a b x y := by unfold gap; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hq := compensate hx hxy hh hhx hhy (center_tot hax y) (center_sq_le ha hax y)
    (center_pair hax hby) (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hg) hgap
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*(x*y) by positivity)
  rw [centered_price hax hby]
  linear_combination hq

end

end TruthMines.AffineTriples

end

-- Adapted from Pool.lean
section

/- # A common price for the two parity classes -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

noncomputable section

private theorem pool_support {a b : Tri} {W y z P Q R : ℝ} (f : Fits P Q R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hW : tot a = W) (hy : tot b = y) :
    wrap a b z ≤ 3 * (P*(W*z) + Q*cyc a b + R*(y*z)) := by
  subst W y
  unfold wrap cyc tot
  linear_combination 3 * (f.2.2.2 (ha 0) hz (hb 1) + f.2.2.2 (ha 1) hz (hb 2) +
    f.2.2.2 (ha 2) hz (hb 0))

/-- The target triple is scaled by the cyclic correlation, avoiding division
by a possibly vanishing rectangle area. -/
theorem pool_price {a b : Tri} {W y z h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hW : tot a = W) (hy : tot b = y)
    (hh : 0 ≤ h) (hhW : h ≤ W) (hhy : h ≤ y) :
    W*y*(wrap a b z - 3*h*z) ≤ 3*(W-h)*(y-h)*cyc a b := by
  let m := cyc a b
  have hm : 0 ≤ m := add_nonneg
    (add_nonneg (mul_nonneg (ha 0) (hb 1)) (mul_nonneg (ha 1) (hb 2)))
    (mul_nonneg (ha 2) (hb 0))
  have hW0 := hh.trans hhW
  have hy0 := hh.trans hhy
  change _ ≤ 3*(W-h)*(y-h)*m
  rcases hm.eq_or_lt with he | hp
  · have fit : Fits 0 1 0 := by
      refine ⟨le_rfl, zero_le_one, le_rfl, ?_⟩
      intro r s t hr hs ht
      simpa using phiFacts.cap13 hr hs ht
    have H := pool_support fit ha hb hz hW hy
    change 0 = cyc a b at he
    rw [← he] at H
    rw [show m = 0 from he.symm, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith only [H, mul_nonneg hh hz])
  obtain ⟨P,Q,R,hfit,heq⟩ := phiFacts.support (mul_nonneg hm hW0)
    (mul_nonneg (mul_nonneg hW0 hy0) hz) (mul_nonneg hm hy0)
  have hc := phiFacts.price (mul_nonneg hm hW0)
    (mul_nonneg (mul_nonneg hW0 hy0) hz) (mul_nonneg hm hy0) (mul_nonneg hm hh)
  rw [max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hhW hm)),
    max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hhy hm)), heq] at hc
  have hf := pool_support hfit ha hb hz hW hy
  change wrap a b z ≤ 3 * (P*(W*z) + Q*m + R*(y*z)) at hf
  refine le_of_mul_le_mul_left ?_ hp
  linear_combination (m*W*y) * hf + 3 * hc

set_option maxHeartbeats 600000 in
theorem pool_low {a b : Tri} {x y t z h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : tot a = x) (hby : tot b = y) (hx : 0 < x) (hxy : x ≤ y)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hh : 0 ≤ h) (hhx : h ≤ x)
    (he : h = 2*(x+y-(t+z))/3) :
    wrap (a+b) a t + wrap (a+b) b z ≤
      2*(x+y)*(t+z) - (t+z)^2 + max 0 (gap a b x y) - h^2/1000 := by
  have hs : tot (a+b) = x+y := by
    simp only [tot, Pi.add_apply] at hax hby ⊢
    linarith
  have hab : 0 ≤ a+b := fun i => add_nonneg (ha i) (hb i)
  have hy := hx.trans_le hxy
  have hw : h ≤ x+y := by linarith
  have h₁ := pool_price hab ha ht hs hax hh hw hhx
  have h₂ := pool_price hab hb hz hs hby hh hw (hhx.trans hxy)
  have h₃ := low ha hb hax hby rfl hx hxy hh hhx
  have hp : 0 < (x+y)*x*y := by positivity
  have eq : 3*h*(t+z) + (x+y-3*h/2)^2 = 2*(x+y)*(t+z) - (t+z)^2 := by rw [he]; ring
  refine le_of_mul_le_mul_left ?_ hp
  linear_combination y*h₁ + x*h₂ + h₃ + ((x+y)*x*y) * eq

end

end TruthMines.AffineTriples

end

-- Adapted from ParityGap.lean
section

/- # Paying for parity imbalance with the unshifted deficit -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

/-- The signed gap leaves both internal deficits available. -/
theorem parity_gap (X : ISet) {p q s : ℤ} (hop : Opp p q) (hs : Turn s) :
    let A := slice X 2 p
    let B := slice X 2 q
    defect A + defect B + 2 * gap (bins A s) (bins B s) (wt A) (wt B) ≤ defect X := by
  dsimp only
  have P := parities X hop
  unfold defect gap
  rw [both_parts X X X hop (by decide), P.left, P.left (slice X 2 q), P.weight]
  linarith only [unshifted_cap (slice X 2 p) (slice X 2 q) (slice X 2 q) hs,
    opposite_cap (parity_slice X q) (parity_slice X p) hop.rev]

theorem low_block (X Y : ISet) {p q d s : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 0 < wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p)) :
    let A := slice X 2 p
    let B := slice X 2 q
    3 * hits X Y X d ≤ 2*wt X*wt Y - wt Y^2 +
      max 0 (gap (bins A s) (bins B s) (wt A) (wt B)) - (wt X - wt Y)^2/2250 + 9/2 := by
  dsimp only
  have P := parities X hop
  have Q := parities Y hop
  have eh : (2:ℝ)*(wt X-wt Y)/3 =
      2*(wt (slice X 2 p)+wt (slice X 2 q)-(wt (slice Y 2 p)+wt (slice Y 2 q)))/3 := by
    rw [P.weight, Q.weight]
  have h := pool_low (bins_nn _ s) (bins_nn _ s) (bins_tot _ hs) (bins_tot _ hs)
    hx hxy (wt_nonneg _) (wt_nonneg _) (by linarith only [hz]) (by linarith only [hl]) eh
  rw [← P.weight, ← Q.weight, ← P.bins_add s] at h
  rw [both_parts X Y X hop (by omega)]
  linarith only [h, shifted_area X (slice Y 2 p) (slice X 2 p) hs hd,
    shifted_area X (slice Y 2 q) (slice X 2 q) hs hd]

end TruthMines.AffineTriples

end

-- Adapted from LocalLoss.lean
section

/- # Unshifted losses force all six endpoint classes to be occupied -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

noncomputable section

def loss (X V : ISet) (s : ℤ) := pair (bins X s) (bins V s) - hits X V V 0

theorem loss_part (X : ISet) {p q s : ℤ} (hop : Opp p q) (hs : Turn s) :
    loss X (slice X 2 p) s ≤ missing X := by
  rw [loss, missing_eq X hs, both_parts X X X hop (by decide)]
  have he : pair (bins X s) (bins X s) = pair (bins X s) (bins (slice X 2 p) s) +
      pair (bins X s) (bins (slice X 2 q) s) := by
    rw [(parities X hop).bins_add s]
    simp only [pair, Pi.add_apply]
    ring
  rw [he]
  linarith only [unshifted_cap X (slice X 2 q) (slice X 2 q) hs]

def residue (s : ℤ) : Fin 3 → ℤ := ![0,s,3-s]

theorem bins_at (X : ISet) (s : ℤ) (i : Fin 3) : bins X s i = wt (slice X 3 (residue s i)) := by
  fin_cases i <;> rfl

theorem loss_one (X V : ISet) {s : ℤ} (hs : Turn s) (i : Fin 3) :
    bins X s i * bins V s i -
      hits (slice X 3 (residue s i)) V (slice V 3 (residue s i)) 0 ≤ loss X V s := by
  have hc (j : Fin 3) : hits (slice X 3 (residue s j)) V (slice V 3 (residue s j)) 0 ≤
      bins X s j * bins V s j := by rw [bins_at, bins_at]; exact cap_ends _ _ _ _
  rw [loss, pair, equal_thirds X V V hs]
  have e0 : residue s 0 = 0 := rfl
  have e1 : residue s 1 = s := rfl
  have e2 : residue s 2 = 3-s := rfl
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0,e1,e2] <;>
    linarith only [h0,h1,h2]

/-- At the indicated scale, a trit a little above average forces many
missing pairs, unless the corresponding last-endpoint class is tiny. -/
theorem one_price (X V : ISet) {s : ℤ} (hs : Turn s) (i : Fin 3)
    {r : ℝ} (hr : 0 ≤ r) (ha : r ≤ bins X s i) (hc : r ≤ bins V s i) :
    r*(bins X s i + bins V s i - wt V - r) ≤ loss X V s + 1/4 := by
  have hl := loss_one X V hs i
  rw [bins_at] at ha hc
  have hp := priced _ V _ 0 hr ha hc
  rw [bins_at X, bins_at V] at hl ⊢
  linarith only [hp,hl]

theorem six_lower (X : ISet) {s p q : ℤ} (hs : Turn s) (hop : Opp p q)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (h : 36*wt X ≤ 100*wt (slice X 2 p))
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i) (i : Fin 3) :
    wt X/100 ≤ bins (slice X 2 p) s i := by
  let V := slice X 2 q
  have he : bins X s i = bins (slice X 2 p) s i + bins V s i :=
    congrFun ((parities X hop).bins_add s) i
  have hh : wt X = wt (slice X 2 p) + wt V := (parities X hop).weight
  by_contra! hf
  have hl := one_price X V hs i (show 0 ≤ wt X/200 by linarith only [hw])
    (by linarith only [hu i,hw]) (by linarith only [hu i,he,hf,hw])
  have hg : wt X/200 ≤ bins X s i + bins V s i - wt V - wt X/200 := by
    linarith only [hu i,he,hf,h,hh,hw]
  have hc := mul_le_mul_of_nonneg_left hg (show 0 ≤ wt X/200 by linarith only [hw])
  have hn := mul_le_mul_of_nonneg_left hw (wt_nonneg X)
  linarith only [hc,hl,hn,hw,hm,loss_part X hop.rev hs]

end

end TruthMines.AffineTriples

end

-- Adapted from Doubling.lean
section

/- # Stability of the endpoint congruence bound -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

theorem outer_chain {X V : ISet} (Y : ISet) (d : ℤ) (hx : X.Nonempty) (hv : V.Nonempty) :
    hits X Y V d ≤ wt Y + (wt X-1)*(wt V-1) := by
  simpa using chain_bound X Y V d 1 (card_pos.mpr hx) (card_pos.mpr hv)

/-- A multiplicity version of the sumset estimate |2X+X| ≥ 3|X|−2.
Remove a single boundary chain for each parity of the last endpoint. -/
theorem doubling_loss (X Y : ISet) : 3*wt X - 2 - wt Y ≤ wt X^2 - hits X Y X 0 := by
  induction X using WellFounded.induction (measure diam).wf generalizing Y with
  | h X ih =>
    rcases lt_or_ge 1 X.card with hx | hx
    · obtain ⟨p,q,hop,hpq⟩ := order_halves X
      rcases (slice X 2 p).eq_empty_or_nonempty with h | h
      · have ho := single_half hop h
        obtain ⟨_,hd⟩ := half_descent ho hx
        have hh := ih (lowerSet X 2 q) hd (lowerSet Y 2 q)
        rw [wt_lower X (by decide : (2:ℤ) ≠ 0),wt_lower Y (by decide : (2:ℤ) ≠ 0),ho,
          ← all_one_half Y ho (d := 0) (by decide)] at hh
        linarith only [hh,(parities Y hop).weight,wt_nonneg (slice Y 2 p)]
      · have hq : (slice X 2 q).Nonempty := by
          have hg : 0 < wt (slice X 2 q) := zero_lt_one.trans_le ((wt_pos h).trans hpq)
          unfold wt at hg
          exact card_pos.mp (by exact_mod_cast hg)
        have hn := card_pos.mp (by omega : 0 < X.card)
        have hp₁ := outer_chain (slice Y 2 p) 0 hn h
        have hp₂ := outer_chain (slice Y 2 q) 0 hn hq
        have ex := (parities X hop).weight
        rw [both_parts X Y X hop (by decide),ex,(parities Y hop).weight]
        rw [ex] at hp₁ hp₂
        linarith only [hp₁,hp₂]
    · have h := cap_first X Y X 0
      rcases Nat.eq_zero_or_pos X.card with h0 | h0
      · rw [card_eq_zero.mp h0] at h ⊢
        rw [wt_empty] at h ⊢
        linarith only [h,wt_nonneg Y]
      · have e : wt X = 1 := by unfold wt; exact_mod_cast (show X.card = 1 by omega)
        rw [e] at h ⊢
        linarith only [h]

private theorem class_size (X : ISet) (i : Fin 3) :
    3*bins X 1 i ≤ wt X + missing X + 2 := by
  have h := loss_one X X (Or.inl rfl) i
  rw [loss] at h
  have g := doubling_loss (slice X 3 (residue 1 i)) X
  rw [← bins_at] at g
  unfold missing
  linarith only [g,h]

private theorem imbalance {a b c W m : ℝ} (h : a+b+c = W)
    (ha : 3*a ≤ W+m) (hb : 3*b ≤ W+m) (hc : 3*c ≤ W+m) :
    3*(a*a + b*b + c*c) - W^2 ≤ 3*m^2 := by
  subst W
  have hl : -m ≤ a-b := by linarith only [hb,hc]
  have hr : a-b ≤ m := by linarith only [ha,hc]
  have h₀ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have h₁ := mul_nonneg (sub_nonneg.mpr (show -m ≤ b-c by linarith only [ha,hc]))
    (sub_nonneg.mpr (show b-c ≤ m by linarith only [ha,hb]))
  have h₂ := mul_nonneg (sub_nonneg.mpr (show -m ≤ c-a by linarith only [ha,hb]))
    (sub_nonneg.mpr (show c-a ≤ m by linarith only [hb,hc]))
  linarith only [h₀,h₁,h₂]

/-- Very negative deficits force many missing congruent pairs. -/
theorem defect_stability (X : ISet) : -defect X/2 ≤ 2*(missing X + 2)^2 := by
  have h := imbalance (W := wt X) (m := missing X + 2) (bins_tot X (Or.inl rfl))
    (by linarith only [class_size X 0]) (by linarith only [class_size X 1])
    (by linarith only [class_size X 2])
  have e : hits X X X 0 ≤ pair (bins X 1) (bins X 1) :=
    unshifted_cap X X X (Or.inl rfl)
  unfold pair at e
  unfold defect
  linarith only [h,e,sq_nonneg (missing X + 2)]

end TruthMines.AffineTriples

end

-- Adapted from PaidPair.lean
section

/- # Controlling both directions between two different residue classes -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

namespace Charge

theorem bounded {W Z E : ℝ} (hw : 0 ≤ W) (hz : 0 ≤ Z) (h : Charge W Z E) :
    E ≤ ceiling := by
  rcases h.2 with hm | h'
  · exact hm.trans (by unfold moderate ceiling; norm_num)
  · linarith only [h'.2, mul_nonneg hw hz]

theorem saving {W Z E : ℝ} (hw : 0 ≤ W) (hz : 1 ≤ Z) (h : Charge W Z E) :
    E ≤ ceiling - moderate := by
  rcases h.2 with hm | h'
  · exact hm.trans (by unfold moderate ceiling; norm_num)
  · unfold ceiling moderate
    unfold ceiling at h'
    linarith only [h'.2, h.1, mul_le_mul_of_nonneg_left hz hw]

end Charge

theorem stable_saving {X : ISet} (h : GoodD X) :
    -defect X/2 - 3*missing X/2 ≤ ceiling - moderate := by
  rcases le_total (missing X) moderate with hm | hm
  · have hs := pow_le_pow_left₀ (show 0 ≤ missing X + 2 by linarith only [missing_nonneg X])
      (add_le_add_left hm 2) 2
    unfold moderate at hs
    unfold moderate ceiling
    linarith only [hs,defect_stability X,missing_nonneg X]
  · linarith only [h.1,hm,missing_nonneg X]

/-- An unordered interaction between two classes. -/
def Bill (X Y : ISet) (u : ℝ) : Prop :=
  ∃ d e : ℤ, d%3 ≠ 0 ∧ e%3 ≠ 0 ∧ GoodE X Y d ∧ GoodE Y X e ∧
    u = extra X Y d + extra Y X e

namespace Bill

variable {X Y : ISet} {u : ℝ} (h : Bill X Y u)

include h

theorem flip : Bill Y X u := by
  obtain ⟨d,e,hd,he,h₁,h₂,rfl⟩ := h
  exact ⟨e,d,he,hd,h₂,h₁,add_comm _ _⟩

theorem linear (hy : wt Y ≤ wt X) : u ≤ 100 * wt X := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [h₁.1,extra_up he hy,missing_nonneg Y]

theorem bounded (hy : wt Y ≤ wt X) : u ≤ ceiling := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [Charge.bounded (wt_nonneg _) (wt_nonneg _) h₁,extra_up he hy,missing_nonneg Y]

theorem saving (hy : wt Y ≤ wt X) (hn : 1 ≤ wt Y) : u ≤ ceiling - moderate := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [Charge.saving (wt_nonneg _) hn h₁,extra_up he hy,missing_nonneg Y]

theorem large (hy : wt Y ≤ wt X) (hn : (10:ℝ)^16 ≤ wt Y) :
    u ≤ moderate - 3*missing Y/2 := by
  obtain ⟨d,e,_,he,h₁,_,rfl⟩ := h
  linarith only [Charge.large_partner (wt_nonneg _) hn h₁,extra_up he hy]

theorem with_reverse (hy : wt Y ≤ wt X) (hx : GoodD X) :
    u - 3*missing X/2 ≤ ceiling - moderate := by
  rcases Y.eq_empty_or_nonempty with hem | hn
  · subst Y
    obtain ⟨d,e,_,he,_,_,rfl⟩ := h
    rw [extra_empty]
    linarith only [stable_saving hx,extra_up he hy,missing_nonneg ∅]
  · linarith only [h.saving hy (wt_pos hn),missing_nonneg X]

end Bill

end TruthMines.AffineTriples

end

-- Adapted from PaidTriple.lean
section

/- # The absolute deficit bound at a genuine three-way split -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

private theorem sorted_bills {X A B C : ISet} {u v w : ℝ} (hb : GoodD B)
    (hu : Bill A B u) (hv : Bill A C v) (hw : Bill B C w)
    (h₁ : wt B ≤ wt A) (h₂ : wt C ≤ wt B)
    (hs : wt A < wt X) (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w) : GoodD X := by
  have hn : 1 ≤ wt B := by
    have hh : 0 < wt B := by linarith only [h₂,hs,ht]
    unfold wt at hh
    exact wt_pos (card_pos.mp (by exact_mod_cast hh))
  have h₃ := h₂.trans h₁
  refine ⟨?_,fun _ => ?_⟩
  · rcases le_total (wt B) ((10:ℝ)^16) with h | h
    · have h' : w ≤ moderate := by unfold moderate; linarith only [hw.linear h₂,h]
      linarith only [hu.saving h₁ hn,hv.bounded h₃,h',he]
    · linarith only [hu.large h₁ h,hv.bounded h₃,hw.with_reverse h₂ hb,he]
  · linarith only [hu.linear h₁,hv.linear h₃,hw.linear h₂,he,ht,hn,wt_nonneg C]

/-- At most one of the two lower neighbors of the largest class can consume
its full allowance. Sort just the three masses and use both directions. -/
theorem sort_bills {X A B C : ISet} {u v w : ℝ} {P : Prop}
    (da : GoodD A) (db : GoodD B) (dc : GoodD C)
    (ha : wt A < wt X) (hb : wt B < wt X) (hc : wt C < wt X)
    (ab : Bill A B u) (ac : Bill A C v) (bc : Bill B C w)
    (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w)
    (resolve : ∀ {L M N : ISet} {s t r : ℝ}, GoodD M →
      Bill L M s → Bill L N t → Bill M N r →
      wt M ≤ wt L → wt N ≤ wt M → wt L < wt X →
      wt X = wt L + wt M + wt N → -defect X = s + t + r → P) : P := by
  rcases le_total (wt B) (wt A) with h₁ | h₁
  · rcases le_total (wt C) (wt B) with h₂ | h₂
    · exact resolve db ab ac bc h₁ h₂ ha
        (by linarith only [ht]) (by linarith only [he])
    rcases le_total (wt C) (wt A) with h₃ | h₃
    · exact resolve dc ac ab bc.flip h₃ h₂ ha
        (by linarith only [ht]) (by linarith only [he])
    · exact resolve da ac.flip bc.flip ab h₃ h₁ hc
        (by linarith only [ht]) (by linarith only [he])
  · rcases le_total (wt C) (wt A) with h₂ | h₂
    · exact resolve da ab.flip bc ac h₁ h₂ hb
        (by linarith only [ht]) (by linarith only [he])
    rcases le_total (wt C) (wt B) with h₃ | h₃
    · exact resolve dc bc ab.flip ac.flip h₃ h₂ hb
        (by linarith only [ht]) (by linarith only [he])
    · exact resolve db bc.flip ac.flip ab.flip h₃ h₁ hc
        (by linarith only [ht]) (by linarith only [he])

theorem combine_bills {X A B C : ISet} {u v w : ℝ}
    (da : GoodD A) (db : GoodD B) (dc : GoodD C)
    (ha : wt A < wt X) (hb : wt B < wt X) (hc : wt C < wt X)
    (ab : Bill A B u) (ac : Bill A C v) (bc : Bill B C w)
    (ht : wt X = wt A + wt B + wt C)
    (he : -defect X = u + v + w) : GoodD X :=
  sort_bills da db dc ha hb hc ab ac bc ht he (fun hb => sorted_bills hb)

end TruthMines.AffineTriples

end

-- Adapted from Thirds.lean
section

/- # Exact decomposition into six shifted counts -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

abbrev third (X : ISet) (r : ℤ) := lowerSet X 3 r

theorem third_weight (X : ISet) (r : ℤ) : wt (third X r) = wt (slice X 3 r) :=
  wt_lower X (by decide : (3:ℤ) ≠ 0) r

theorem third_total (X : ISet) : wt X = wt (third X 0) + wt (third X 1) + wt (third X 2) := by
  rw [third_weight, third_weight, third_weight]
  exact (bins_tot X (s := 1) (Or.inl rfl)).symm

theorem third_count (X : ISet) (i j : ℤ) :
    hits (slice X 3 i) (slice X 3 j) (slice X 3 i) 0 =
      hits (third X i) (third X j) (third X i) (j-i) := by
  have h := hits_lift (third X i) (third X j) (third X i)
    (by decide : (3:ℤ) ≠ 0) (i := i) (j := j) (l := i) (d := 0) (e := j-i) (by ring)
  unfold third at *
  rwa [lift_lower,lift_lower] at h

private theorem row_eq (X : ISet) (i : ℤ) :
    hits (slice X 3 i) X (slice X 3 i) 0 =
      hits (third X i) (third X 0) (third X i) (0-i) +
      hits (third X i) (third X 1) (third X i) (1-i) +
      hits (third X i) (third X 2) (third X i) (2-i) := by
  rw [third_middle _ _ _ _ (s := 1) (Or.inl rfl)]
  change hits _ _ _ _ + hits _ _ _ _ + hits _ (slice X 3 2) _ _ = _
  rw [third_count, third_count, third_count]

private theorem pair_eq (X Y : ISet) (d e : ℤ) :
    extra X Y d + extra Y X e =
      3 * hits X Y X d + 3 * hits Y X Y e - 2*wt X*wt Y - (defect X+defect Y)/2 := by
  unfold extra
  linarith only [budget_add (wt X) (wt Y)]

set_option maxHeartbeats 600000 in
private theorem resolve_three (X A B C : ISet)
    (hw : wt X = wt A + wt B + wt C)
    (hh : hits X X X 0 =
      hits A A A 0 + hits A B A 1 + hits A C A 2 +
      (hits B A B (-1) + hits B B B 0 + hits B C B 1) +
      (hits C A C (-2) + hits C B C (-1) + hits C C C 0)) :
    -defect X =
      (extra A B 1 + extra B A (-1)) + (extra A C 2 + extra C A (-2)) +
      (extra B C 1 + extra C B (-1)) := by
  rw [pair_eq,pair_eq,pair_eq]
  unfold defect
  rw [hw,hh]
  ring

theorem defect_thirds (X : ISet) :
    let A := third X 0
    let B := third X 1
    let C := third X 2;
    -defect X =
      (extra A B 1 + extra B A (-1)) + (extra A C 2 + extra C A (-2)) +
      (extra B C 1 + extra C B (-1)) := by
  apply resolve_three X _ _ _ (third_total X)
  rw [equal_thirds X X X (s := 1) (Or.inl rfl),row_eq,row_eq,row_eq]
  rfl

theorem third_descent (X : ISet) (i : ℤ) (hx : 1 < X.card) (h : wt X ≤ wt (third X i)) :
    (third X i).card = X.card ∧ diam (third X i) < diam X ∧ defect X = defect (third X i) ∧ (GoodD (third X i) → GoodD X) := by
  have e : liftSet (third X i) 3 i = X := by
    rw [third,lift_lower]
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [third_weight] at h
    exact Nat.cast_le (α := ℝ) |>.mp h
  have hc := card_lift (third X i) (by decide : (3:ℤ) ≠ 0) i
  rw [e] at hc
  have hh := diam_lift (third X i) (by decide : (2:ℤ) ≤ 3) i (hc ▸ hx)
  rw [e] at hh
  have hd := defect_lift (third X i) (by decide : (3:ℤ) ≠ 0) i
  rw [e] at hd
  refine ⟨hc.symm,hh,hd,fun H => ?_⟩
  have G := goodD_lift _ (by decide : (3:ℤ) ≠ 0) i H
  rwa [e] at G

end TruthMines.AffineTriples

end

-- Adapted from HighStep.lean
section

/- # The high-price step of the integer induction -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

set_option maxHeartbeats 600000 in
private theorem high_numeric {x y W Z z G D D₁ D₂ E F R I : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hw : x+y = W) (hz : 1 ≤ Z) (hl : 3*x ≤ 2*(W-Z))
    (hzz : z ≤ Z) (hz0 : 0 ≤ z)
    (bl : -D/2 ≤ 100*W-25) (bc : -D/2 ≤ ceiling)
    (h₁ : -D₁/2 ≤ 100*x-25) (h₂ : -D₂/2 ≤ 100*y-25)
    (hg : D₁+D₂+2*G ≤ D)
    (hf : Charge y z F) (hF : F = I - (2*y*z-z^2) - D₂/2)
    (hE : E ≤ R + I - (2*W*z-z^2) - D/2 - (Z-z)*(2*W-Z-z-3*x))
    (cap : R ≤ 3*x*z)
    (gateH : G ≤ x*W/1000000 → R+I ≤ 2*W*z-z^2-W*z/500000+9/4)
    (alt : R ≤ 2*x*z + G - x*z/1000000 + 9/2 ∨
      R+I ≤ 2*W*z-z^2+max 0 G - z^2/1000000 + 9) :
    Charge W Z E ∧ ((10:ℝ)^80 ≤ W → E ≤ -(10:ℝ)^60) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hw0 : 0 ≤ W := by linarith only [hx,hxy,hw]
  have hf' := Charge.bounded (hx0.trans hxy) hz0 hf
  unfold ceiling at hf' bc
  have hcross : W*z = x*z+y*z := by rw [← hw]; ring
  rcases le_total W (2000000*z) with h | h
  · have hs : 0 ≤ (Z-z)*(2*W-Z-z-3*x) :=
      mul_nonneg (sub_nonneg.mpr hzz) (by linarith only [hl,hzz])
    rcases alt with hm | hm
    · have hp : E ≤ F + 100*x - 20 - x*z/1000000 := by
        linarith only [hE,hs,hm,hF,hcross,hg,h₁]
      refine ⟨Charge.inherit_large hx hxy hw h hf hp, fun hw' => ?_⟩
      have hh := mul_le_mul_of_nonneg_right hx hw0
      linarith only [hp,hf',hw',hh,mul_le_mul_of_nonneg_left h hx0,
        mul_le_mul_of_nonneg_left hw' hx0]
    · have hmax : max 0 G - D/2 ≤ 100*W-25 := by
        rcases max_choice 0 G with he | he
        · rw [he]; linarith only [bl]
        · rw [he]; linarith only [hg,h₁,h₂,hw]
      have hsq := pow_le_pow_left₀ hw0 h 2
      have hp : E ≤ 100*W-W^2/4000000000000000000 := by
        linarith only [hE,hs,hm,hmax,hsq]
      refine ⟨Charge.quadratic hp,fun hw' => ?_⟩
      linarith only [hp, hw', mul_le_mul_of_nonneg_left hw' hw0]
  · have hs : W*(Z-z)/5 ≤ (Z-z)*(2*W-Z-z-3*x) := by
      have hh : W/5 ≤ 2*W-Z-z-3*x := by linarith only [hl,hx,hxy,hw,h]
      linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hzz)]
    rcases le_total G (x*W/1000000) with hp | hp
    · have h' : E ≤ -D/2 - W*Z/1000000 + 9/4 := by
        linarith only [hE,hs,gateH hp,mul_nonneg hw0 hz0,mul_nonneg hw0 (sub_nonneg.mpr hzz)]
      refine ⟨Charge.tiny hw0 hz bl bc h', fun hw' => ?_⟩
      linarith only [h',hw',bc,mul_le_mul_of_nonneg_left hz hw0]
    · have h' : E ≤ F + 100*x - 20 - x*W/2000000 - W*(Z-z)/5 := by
        linarith only [hE,hs,hF,cap,hcross,hg,h₁,hp,mul_le_mul_of_nonneg_left h hx0]
      refine ⟨Charge.inherit_small hx hxy hw hzz (by linarith only [hz0,h]) hf h', fun hw' => ?_⟩
      linarith only [h',hf',hw',mul_le_mul_of_nonneg_left hw' hx0,
        mul_le_mul_of_nonneg_right hx hw0,mul_nonneg hw0 (sub_nonneg.mpr hzz)]

theorem high_step {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : 1 ≤ wt Y) (hl : 3 * wt (slice X 2 p) ≤ 2*(wt X - wt Y))
    (hD : GoodD X) (h₁ : GoodD (slice X 2 p)) (h₂ : GoodD (slice X 2 q))
    (hf : GoodE (slice X 2 q) (slice Y 2 q) d) :
    GoodE X Y d ∧ ((10:ℝ)^80 ≤ wt X → extra X Y d ≤ -(10:ℝ)^60) := by
  let A := slice X 2 p
  let B := slice X 2 q
  let U := slice Y 2 p
  let V := slice Y 2 q
  let G := gap (bins A s) (bins B s) (wt A) (wt B)
  have P : Parts X A B := parities X hop
  have Q : Parts Y U V := parities Y hop
  have hzz : wt V ≤ wt Y := by rw [Q.weight]; exact le_add_of_nonneg_left (wt_nonneg U)
  have hzy : wt V ≤ wt B := by linarith only [hl, P.weight,hzz,hx]
  have hzw : wt Y ≤ wt X := by linarith only [hl,hx]
  have hxa : 0 < wt A := by exact lt_of_lt_of_le zero_lt_one hx
  have ha : A.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < (A.card:ℝ) from hxa))
  have hb : B.Nonempty := card_pos.mp (by exact_mod_cast
    (show 0 < (B.card:ℝ) from hxa.trans_le hxy))
  have hn : X.Nonempty := by
    obtain ⟨a,h⟩ := ha
    exact ⟨a,(P.mem a).mpr (.inl h)⟩
  have hsum : 3 * hits X V B d = 3 * hits A V B d + 3 * hits B V B d := by
    rw [P.left, mul_add]
  refine high_numeric (G := G) (R := 3 * hits A V B d) (I := 3 * hits B V B d)
    hx hxy P.weight.symm hz hl hzz (wt_nonneg V) (hD.2 hn) hD.1 (h₁.2 ha)
    (h₂.2 hb) (parity_gap X hop hs) hf ?_ ?_ ?_ ?_ ?_
  · rw [extra,budget_small hzy]
  · rw [extra,budget_small hzw,both_parts X Y X hop (by omega)]
    have hu := cap_last X U A d
    have e : wt U * wt A = (wt Y-wt V) * wt A := by rw [Q.weight]; ring
    linarith only [hsum,hu,e]
  · linarith only [cap_first A V B d]
  · intro hg
    have g := strong_gate (bins_nn A s) (bins_nn B s) (bins_tot A hs) (bins_tot B hs)
      hxa hxy (wt_nonneg V) hzy (by rw [← P.weight]; exact hg)
    rw [← P.weight, ← P.bins_add s] at g
    linarith only [g,hsum,shifted_area X V B hs hd]
  · rw [P.weight]
    exact mixed_alt (parity_slice X p) (parity_slice X q) (parity_slice Y q) hop hs hd he
      hxa hxy hzy

end TruthMines.AffineTriples

end

-- Adapted from UniformPrice.lean
section

/- # One price in every trit when all cells are large -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

theorem price_shift (X Y V : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, r ≤ bins X s i) (hb : ∀ i, r ≤ bins V s i) :
    hits X Y V d ≤ cyc (bins X s) (bins V s) -
      r * (wt X + wt V - 3*wt Y - 3*r) + 3/4 := by
  have hp (i j : Fin 3) : hits (slice X 3 (residue s i)) Y (slice V 3 (residue s j)) d ≤
      r * wt Y + (bins X s i - r)*(bins V s j - r) + 1/4 := by
    have h := ha i
    have g := hb j
    rw [bins_at] at h g
    rw [bins_at, bins_at]
    exact priced _ _ _ _ hr h g
  have h0 := hp 0 1
  have h1 := hp 1 2
  have h2 := hp 2 0
  have e0 : residue s 0 = 0 := rfl
  have e1 : residue s 1 = s := rfl
  have e2 : residue s 2 = 3-s := rfl
  rw [e0,e1] at h0
  rw [e1,e2] at h1
  rw [e2,e0] at h2
  rw [shifted_thirds X Y V hs hd, ← bins_tot X hs, ← bins_tot V hs]
  unfold tot cyc
  linarith only [h0,h1,h2]

set_option maxHeartbeats 500000 in
theorem uniform_price (X Y : ISet) {s d p q : ℤ} (hs : Turn s) (hd : d%3 = s)
    (hop : Opp p q) (he : d%2 = 0) (hz : wt Y ≤ wt X)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, r ≤ bins X s i)
    (hp : ∀ i, r ≤ bins (slice X 2 p) s i) (hq : ∀ i, r ≤ bins (slice X 2 q) s i) :
    extra X Y d ≤ (wt X-wt Y)^2 - 9*r*(wt X-wt Y-2*r) + 9/2 - 3*missing X/2 := by
  have h₁ := price_shift X (slice Y 2 p) _ hs hd hr ha hp
  have h₂ := price_shift X (slice Y 2 q) _ hs hd hr ha hq
  have tr := trit_balance (bins X s)
  rw [bins_tot X hs] at tr
  have e : cyc (bins X s) (bins X s) = cyc (bins X s) (bins (slice X 2 p) s) +
      cyc (bins X s) (bins (slice X 2 q) s) := by
    rw [(parities X hop).bins_add s]
    simp only [cyc, Pi.add_apply]
    ring
  rw [extra,budget_small hz,defect,missing_eq X hs,both_parts X Y X hop he]
  have hw : r*wt X = r*(wt (slice X 2 p) + wt (slice X 2 q)) := by rw [(parities X hop).weight]
  have hv : r*wt Y = r*(wt (slice Y 2 p) + wt (slice Y 2 q)) := by rw [(parities Y hop).weight]
  linarith only [h₁,h₂,hw,hv,tr,e]

theorem even_close (X Y : ISet) {s d p q : ℤ} (hs : Turn s) (hd : d%3 = s)
    (hop : Opp p q) (he : d%2 = 0) (hz : wt Y ≤ wt X)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i)
    (h₁ : 36*wt X ≤ 100*wt (slice X 2 p)) (h₂ : 36*wt X ≤ 100*wt (slice X 2 q))
    (hr : (wt X-wt Y)^2 ≤ 1000000*wt X) :
    extra X Y d ≤ 9/2 - (wt X-wt Y)^2/8 - 3*missing X/2 := by
  have hh : (wt X-wt Y)/4 ≤ wt X/100 := by
    by_contra! h
    linarith only [hr,hw,mul_le_mul_of_nonneg_left hw (wt_nonneg X),
      pow_le_pow_left₀ (by linarith only [hw]) h.le 2]
  have G := uniform_price X Y hs hd hop he hz
    (show 0 ≤ (wt X-wt Y)/4 by linarith only [hz])
    (fun i => by linarith only [hu i,hh,hw])
    (fun i => hh.trans (six_lower X hs hop hw hm h₁ hu i))
    (fun i => hh.trans (six_lower X hs hop.rev hw hm h₂ hu i))
  linarith only [G]

end TruthMines.AffineTriples

end

-- Adapted from CloseBalance.lean
section

/- # Nearly balanced trits and the smaller parity class -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

private theorem coord_sq (u : Tri) (i : Fin 3) :
    (tot u - 3*u i)^2 ≤ 2*(3*pair u u - tot u ^ 2) := by
  unfold tot pair
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith only [sq_nonneg (u 0-u 1),sq_nonneg (u 1-u 2),sq_nonneg (u 2-u 0)]

theorem trit_large {X : ISet} {s : ℤ} (hs : Turn s)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X) (hD : GoodD X)
    (i : Fin 3) : 332*wt X ≤ 1000*bins X s i := by
  have hp := coord_sq (bins X s) i
  rw [bins_tot X hs] at hp
  have h := hD.linear
  rw [defect] at h
  rw [missing_eq X hs] at hm
  by_contra! hh
  have hsq := pow_le_pow_left₀ (show 0 ≤ wt X/250 by linarith only [hw])
    (show wt X/250 ≤ wt X - 3*bins X s i by linarith only [hh]) 2
  linarith only [hp,h,hm,hw,hsq,mul_le_mul_of_nonneg_left hw (wt_nonneg X)]

/-- A scarce parity would force a surplus in the unshifted deficit.
The covariance estimate uses the upper bound on each trit of a+b. -/
theorem costly_minority {a b : Tri} {x y W : ℝ} (ha : 0 ≤ a)
    (hax : tot a = x) (hb : tot b = y) (hw : x+y = W)
    (hh : 100*x ≤ 36*W) (hu : ∀ i, 332*W ≤ 1000*(a+b) i) :
    x*W/25 ≤ gap a b x y := by
  have h₀ : 0 ≤ x := hax ▸ add_nonneg (add_nonneg (ha 0) (ha 1)) (ha 2)
  have hc : pair a a + pair a b ≤ x*(336*W/1000) := by
    have H (i : Fin 3) : a i+b i ≤ 336*W/1000 := by
      have g₀ := hu 0
      have g₁ := hu 1
      have g₂ := hu 2
      simp only [tot,Pi.add_apply] at hax hb g₀ g₁ g₂
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith only [g₀,g₁,g₂,hax,hb,hw]
    rw [← hax]
    unfold pair tot
    linarith only [mul_le_mul_of_nonneg_left (H 0) (ha 0),
      mul_le_mul_of_nonneg_left (H 1) (ha 1),mul_le_mul_of_nonneg_left (H 2) (ha 2)]
  have he := trit_sq a
  rw [hax] at he
  unfold gap
  rw [← hw] at hc hh ⊢
  linarith only [hc,he,mul_le_mul_of_nonneg_left hh h₀,sq_nonneg x]

theorem deficit_cap (X : ISet) : defect X ≤ 3*missing X := by
  have h := trit_sq (bins X 1)
  rw [bins_tot X (Or.inl rfl)] at h
  unfold defect missing
  linarith only [h]

theorem minority_size (X : ISet) {s p q : ℤ} (hs : Turn s) (hop : Opp p q)
    (hw : (10:ℝ)^22 ≤ wt X) (hm : missing X ≤ 1000000*wt X)
    (hu : ∀ i, 332*wt X ≤ 1000*bins X s i)
    (hh : 100*wt (slice X 2 p) ≤ 36*wt X)
    (ha : GoodD (slice X 2 p)) (hb : GoodD (slice X 2 q)) :
    wt (slice X 2 p) ≤ 40000000 := by
  have P := parities X hop
  have hc := costly_minority (bins_nn _ s) (bins_tot _ hs) (bins_tot _ hs)
    P.weight.symm hh (by rw [← P.bins_add s]; exact hu)
  refine le_of_mul_le_mul_right ?_ (show 0 < wt X by linarith only [hw])
  linarith only [hc,parity_gap X hop hs,ha.linear,hb.linear,P.weight,
    hm,deficit_cap X,wt_nonneg X]

end TruthMines.AffineTriples

end

-- Adapted from LowStep.lean
section

/- # From a linear allowance to a uniform low-price bound -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

theorem low_rough {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p))
    (hD : GoodD X) (h₁ : GoodD (slice X 2 p)) (h₂ : GoodD (slice X 2 q)) :
    extra X Y d ≤ 100 * wt X - (wt X - wt Y)^2/2250 := by
  have P := parities X hop
  have hpos : 0 < wt (slice X 2 p) := zero_lt_one.trans_le hx
  have nx : X.Nonempty := by
    have H : 0 < wt X := by linarith only [P.weight,hx,hxy]
    exact card_pos.mp (by exact_mod_cast (show 0 < (X.card:ℝ) from H))
  have n₁ : (slice X 2 p).Nonempty :=
    card_pos.mp (by unfold wt at hpos; exact_mod_cast hpos)
  have n₂ : (slice X 2 q).Nonempty := by
    have hh := hpos.trans_le hxy
    unfold wt at hh
    exact card_pos.mp (by exact_mod_cast hh)
  have h := low_block X Y hop hs hd he hpos hxy hz hl
  have g : max 0 (gap (bins (slice X 2 p) s) (bins (slice X 2 q) s)
      (wt (slice X 2 p)) (wt (slice X 2 q))) - defect X/2 ≤ 100*wt X - 25 := by
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith only [hD.2 nx],by linarith only [h₁.2 n₁,h₂.2 n₂,P.weight,parity_gap X hop hs]⟩
  rw [extra,budget_small hz]
  linarith only [h,g]

theorem low_step {X Y : ISet} {p q s d : ℤ} (hop : Opp p q)
    (hs : Turn s) (hd : d%3 = s) (he : d%4 = 0)
    (hx : 1 ≤ wt (slice X 2 p)) (hxy : wt (slice X 2 p) ≤ wt (slice X 2 q))
    (hz : wt Y ≤ wt X) (hl : 2*(wt X - wt Y) ≤ 3 * wt (slice X 2 p))
    (hD : GoodD X) (h₁ : GoodD (slice X 2 p)) (h₂ : GoodD (slice X 2 q)) :
    GoodE X Y d := by
  have hr := low_rough hop hs hd he hx hxy hz hl hD h₁ h₂
  have lin : extra X Y d ≤ 100 * wt X := by linarith only [hr,sq_nonneg (wt X - wt Y)]
  rcases le_total (wt X) cutoff with hw | hw
  · exact Charge.of_small hw lin
  rcases le_total (extra X Y d) 0 with hn | hn
  · exact Charge.cheap (wt_nonneg _) hn
  have sq : (wt X-wt Y)^2 ≤ 1000000*wt X := by linarith only [hr,hn,wt_nonneg X]
  have hc := extra_direct X Y (d := d) (by unfold Turn at hs; omega)
  rw [max_eq_left (sub_nonneg.mpr hz)] at hc
  have hm : missing X ≤ 1000000*wt X := by linarith only [sq,hc,hn,wt_nonneg X]
  have hu := trit_large hs hw hm hD
  apply Charge.plain lin
  unfold moderate
  rcases le_total (100*wt (slice X 2 p)) (36*wt X) with h | h
  · have hm' := minority_size X hs hop hw hm hu h h₁ h₂
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hz)
      (show wt X-wt Y ≤ 60000000 by linarith only [hl,hm']) 2
    linarith only [hc,hsq,missing_nonneg X]
  · have hq : 36*wt X ≤ 100*wt (slice X 2 q) := by linarith only [h,hxy]
    have h' := even_close X Y hs hd hop (by omega) hz hw hm hu h hq sq
    linarith only [h',sq_nonneg (wt X-wt Y),missing_nonneg X]

end TruthMines.AffineTriples

end

-- Adapted from Induction.lean
section

/- # Simultaneous induction on cardinality and diameter -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

def Estimates (X : ISet) :=
  GoodD X ∧ ∀ (Y : ISet) (d : ℤ), d % 3 ≠ 0 → GoodE X Y d

def Earlier (A X : ISet) :=
  A.card < X.card ∨ (A.card = X.card ∧ diam A < diam X)

private theorem bill_of {A B : ISet} (a : Estimates A) (b : Estimates B)
    {d e : ℤ} (hd : d%3 ≠ 0) (he : e%3 ≠ 0) :
    Bill A B (extra A B d + extra B A e) :=
  ⟨d,e,hd,he,a.2 B d hd,b.2 A e he,rfl⟩

private theorem base_D {X : ISet} (h : X.card ≤ 1) : GoodD X := by
  have hw : wt X ≤ 1 := by unfold wt; exact_mod_cast h
  have hg : -defect X/2 ≤ 1 := by
    unfold defect
    nlinarith only [cap_ends X X X 0,hw,wt_nonneg X]
  exact ⟨hg.trans (by unfold ceiling; norm_num),fun hx => by linarith only [hg,wt_pos hx]⟩

private theorem obtain_D (X : ISet) (ih : ∀ A, Earlier A X → Estimates A) : GoodD X := by
  rcases le_or_gt X.card 1 with h | h
  · exact base_D h
  by_cases H : ∀ i, wt (third X i) < wt X
  · have g (i : ℤ) := ih (third X i) (Or.inl (Nat.cast_lt (α := ℝ) |>.mp (H i)))
    exact combine_bills (g 0).1 (g 1).1 (g 2).1 (H 0) (H 1) (H 2)
      (bill_of (g 0) (g 1) (d := 1) (e := -1) (by decide) (by decide))
      (bill_of (g 0) (g 2) (d := 2) (e := -2) (by decide) (by decide))
      (bill_of (g 1) (g 2) (d := 1) (e := -1) (by decide) (by decide))
      (third_total X) (defect_thirds X)
  · push Not at H
    obtain ⟨i,hi⟩ := H
    obtain ⟨hc,hd,_,imp⟩ := third_descent X i h hi
    exact imp (ih _ (Or.inr ⟨hc,hd⟩)).1

private theorem normalized_E (X : ISet) (ih : ∀ A, Earlier A X → Estimates A)
    (hD : GoodD X) (Y : ISet) (d : ℤ) (hd : d%3 ≠ 0) (he : d%4 = 0) : GoodE X Y d := by
  rcases le_total (wt X) (wt Y) with hz | hz
  · exact goodE_up hd hz
  rcases Y.eq_empty_or_nonempty with hy | hy
  · subst Y
    exact goodE_empty X d hD
  rcases le_or_gt X.card 1 with h | h
  · have hw : wt X ≤ 1 := by unfold wt; exact_mod_cast h
    exact goodE_up hd (hw.trans (wt_pos hy))
  obtain ⟨p,q,hop,hxy⟩ := order_halves X
  rcases (slice X 2 p).eq_empty_or_nonempty with hp | hp
  · have e := single_half hop hp
    obtain ⟨hc,hdiam⟩ := half_descent e h
    have H := ih (lowerSet X 2 q) (Or.inr ⟨hc,hdiam⟩)
    exact half_transfer e (e := d/2) (by omega) hz (H.2 _ _ (by omega))
  have hx := wt_pos hp
  have ha := ih (slice X 2 p) (.inl (strictly_smaller hop.rev (hx.trans hxy)))
  have hb := ih (slice X 2 q) (.inl (strictly_smaller hop hx))
  rcases le_total (2*(wt X - wt Y)) (3 * wt (slice X 2 p)) with hl | hl
  · exact low_step hop (turn_mod hd) rfl he hx hxy hz hl hD ha.1 hb.1
  · exact (high_step hop (turn_mod hd) rfl he hx hxy (wt_pos hy) hl hD ha.1 hb.1
      (hb.2 _ d hd)).1

/-- Translate the middle set so the shift is zero modulo four and retains
its residue modulo three. -/
private theorem step (X : ISet) (ih : ∀ A, Earlier A X → Estimates A) : Estimates X := by
  have hD := obtain_D X ih
  refine ⟨hD,fun Y d hd => ?_⟩
  have e : liftSet X 1 0 = X := by simp [liftSet]
  have f : liftSet (liftSet Y 1 (-d)) 1 d = Y := by
    unfold liftSet
    rw [Finset.image_image]
    have hid : ((fun x : ℤ => 1 * x + d) ∘ fun x => 1 * x + -d) = id := by
      funext x
      simp only [Function.comp_apply, id_eq]
      omega
    rw [hid, Finset.image_id]
  have H := normalized_E X ih hD (liftSet Y 1 (-d)) (4*d) (by omega) (by omega)
  have G := goodE_lift _ _ (by decide : (1:ℤ) ≠ 0)
    (i := 0) (j := d) (d := d) (by omega) H
  rwa [e,f] at G

/-- The uniform bounds for every integer set, including the empty set. -/
theorem estimates (X : ISet) : Estimates X := by
  have wf := InvImage.wf (fun A : ISet => (A.card,diam A))
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  induction X using WellFounded.induction wf with
  | h X ih =>
    apply step X
    intro A h
    apply ih
    rcases h with h | ⟨hc,hd⟩
    · exact Prod.Lex.left _ _ h
    · change Prod.Lex (· < ·) (· < ·) (A.card,diam A) (X.card,diam X)
      rw [hc]
      exact Prod.Lex.right _ hd

end TruthMines.AffineTriples

end

-- Adapted from Extremal.lean
section

/- # Removing the diagonal and attaining the interval lower bound -/

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

theorem hits_copies (X : ISet) : hits X X X 0 = (copies X : ℝ) + wt X := by
  let S := (X ×ˢ X).filter (fun (x,y) => x + 3*(y-x) ∈ X)
  have he : (triples X X X 0).card = S.card := by
    refine card_nbij' (fun (x,y,z) => (x,y)) (fun (x,y) => (x,y,x+3*(y-x))) ?_ ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ h
      obtain ⟨a,b,c,h⟩ := mem_triples.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by
        change x+3*(y-x) ∈ X
        rwa [show x+3*(y-x) = z by omega]⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨h,c⟩ := mem_filter.mp h
      obtain ⟨a,b⟩ := mem_product.mp h
      exact mem_triples.mpr ⟨a,b,c,by omega⟩
    · rintro ⟨x,y,z⟩ h
      have := (mem_triples.mp h).2.2.2
      change (x,y,x+3*(y-x)) = (x,y,z)
      rw [show x+3*(y-x)=z by omega]
    · rintro ⟨x,y⟩ _; rfl
  have hc : (S.filter fun p => p.1 ≠ p.2).card = copies X := by
    unfold copies
    congr 1
    ext ⟨x,y⟩
    simp only [S,mem_filter]
    tauto
  have hd : (S.filter fun p => ¬p.1 ≠ p.2).card = X.card := by
    refine card_nbij' Prod.fst (fun x => (x,x)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro x hx
      simp [S,show x ∈ X from hx]
    · rintro ⟨x,y⟩ h
      simp only [Prod.mk.injEq]
      exact ⟨trivial,not_not.mp (mem_filter.mp h).2⟩
    · intro x _; rfl
  have h := card_filter_add_card_filter_not (s := S) (fun p => p.1 ≠ p.2)
  rw [hc,hd] at h
  rw [hits,he,← h,Nat.cast_add,wt]
end TruthMines.AffineTriples

end

namespace TruthMines.AffineTriples

/-- Count only genuine copies. Cancelling the diagonal saves three units
of the linear error for each element of the set. -/
theorem finite_upper (A : Finset ℤ) :
    3 * copies A ≤ A.card ^ 2 + 197 * A.card := by
  have h := (estimates A).1.linear
  rw [defect, hits_copies, wt] at h
  have h' : (3:ℝ) * (copies A : ℝ) ≤ (A.card : ℝ)^2 + 197 * (A.card : ℝ) := by
    linarith only [h]
  exact_mod_cast h'

end TruthMines.AffineTriples

/-- A threshold uniform over all diameters, with no density hypothesis. -/
theorem OMA.solution : OMA.R_Green24_variants_conjecture_R1_H1_R1.H2 := by
  intro m _hm
  refine ⟨66 * m, ?_⟩
  intro A hA
  change 3 * m * TruthMines.AffineTriples.copies A ≤ (m + 3) * A.card ^ 2
  have he : 197 * m ≤ 3 * A.card := by omega
  calc
    3 * m * TruthMines.AffineTriples.copies A
        = m * (3 * TruthMines.AffineTriples.copies A) := by ring
    _ ≤ m * (A.card ^ 2 + 197 * A.card) :=
      Nat.mul_le_mul_left m (TruthMines.AffineTriples.finite_upper A)
    _ = m * A.card ^ 2 + (197 * m) * A.card := by ring
    _ ≤ m * A.card ^ 2 + (3 * A.card) * A.card :=
      Nat.add_le_add_left (Nat.mul_le_mul_right A.card he) _
    _ = (m + 3) * A.card ^ 2 := by ring
