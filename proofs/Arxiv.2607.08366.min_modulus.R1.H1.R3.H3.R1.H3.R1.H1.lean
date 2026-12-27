import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from Robert Renneson, with proofs developed by GPT-6.3 Astra.
-- https://doi.org/10.5281/zenodo.25136977
-- SPDX-License-Identifier: Apache-2.0

namespace SmallOddPacking

-- Adapted from FormalLayers.Linear.lean
section
namespace FormalLayers

open Finset
variable {R : Type}

noncomputable section
open Classical


def unitRow (r : R) : R → ℝ := fun i => if r = i then 1 else 0



def Supported (f : (R → ℝ) → ℝ) : Prop :=
  ∃ S : Finset R, ∀ T : Finset R, S ⊆ T → ∀ w : R → ℝ,
    f w = ∑ r ∈ T, w r * f (unitRow r)

theorem Supported.single (r : R) : Supported (fun w => w r) := by
  refine ⟨{r}, fun T h w => ?_⟩
  have hr : r ∈ T := h (by simp)
  simp [unitRow, mul_ite, hr]

theorem Supported.zero : Supported (fun _ : R → ℝ => (0 : ℝ)) := by
  exact ⟨∅, by simp⟩

theorem Supported.add {f g : (R → ℝ) → ℝ} (hf : Supported f) (hg : Supported g) :
    Supported (fun w => f w + g w) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun T h w => ?_⟩
  simp only [mul_add, sum_add_distrib]
  exact congrArg₂ (· + ·) (hs T (subset_trans subset_union_left h) w)
    (ht T (subset_trans subset_union_right h) w)

theorem Supported.smul {f : (R → ℝ) → ℝ} (hf : Supported f) (a : ℝ) :
    Supported (fun w => a * f w) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun T h w => ?_⟩
  change a * f w = _
  rw [hs T h w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem Supported.sum {ι : Type} (s : List ι) (f : ι → (R → ℝ) → ℝ)
    (hf : ∀ i, Supported (f i)) :
    Supported (fun w => (s.map fun i => f i w).sum) := by
  induction s with
  | nil => exact Supported.zero
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf i).add ih

end


def weights (eqn : R → Bool) (y : R → ℤ) (r : R) : ℤ :=
  if eqn r then y r else max 0 (y r)

noncomputable def Meets (eqn : R → Bool) (f : (R → ℝ) → ℝ) : Prop :=
  ∀ r, if eqn r then f (unitRow r) = 0 else f (unitRow r) ≤ 0

theorem Meets.weighted {eqn : R → Bool} {f : (R → ℝ) → ℝ}
    (h : Meets eqn f) (hf : Supported f) (y : R → ℤ) :
    f (fun r => (weights eqn y r : ℝ)) ≤ 0 := by
  obtain ⟨s, hs⟩ := hf
  rw [hs s (Finset.Subset.refl _)]
  refine Finset.sum_nonpos fun r _ => ?_
  specialize h r
  by_cases e : eqn r = true
  · simp [e] at h
    simp [h]
  · simp [e] at h
    apply mul_nonpos_of_nonneg_of_nonpos _ h
    have hp : 0 ≤ weights eqn y r := by simp [weights, e]
    exact_mod_cast hp



structure Term (R : Type) where
  row : R
  numerator : ℤ
  denominator : ℕ := 1

abbrev Col (R : Type) := List (Term R)

noncomputable def evalCol (a : Col R) (w : R → ℝ) : ℝ :=
  (a.map fun t => (t.numerator : ℝ) / t.denominator * w t.row).sum

theorem supported_col (a : Col R) : Supported (evalCol a) :=
  Supported.sum a (fun t w => (t.numerator : ℝ) / t.denominator * w t.row)
    fun t => (Supported.single t.row).smul _



def floorTerm (w : R → ℤ) (t : Term R) : ℤ :=
  (t.numerator * w t.row) / (t.denominator : ℤ)

def floorCol (w : R → ℤ) : Col R → ℤ
  | [] => 0
  | t :: ts => floorTerm w t + floorCol w ts

theorem floorTerm_le (w : R → ℤ) (t : Term R) :
    (floorTerm w t : ℝ) ≤ (t.numerator : ℝ) / t.denominator * (w t.row : ℝ) := by
  by_cases h : t.denominator = 0
  · simp [floorTerm, h]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold floorTerm
  exact_mod_cast Int.ediv_mul_le (t.numerator * w t.row)
    (show (t.denominator : ℤ) ≠ 0 from by exact_mod_cast h)

theorem floorCol_le (w : R → ℤ) (a : Col R) :
    (floorCol w a : ℝ) ≤ evalCol a (fun r => w r) := by
  induction a with
  | nil => simp [floorCol, evalCol]
  | cons t ts ih =>
    rw [floorCol, Int.cast_add]
    simp only [evalCol, List.map_cons, List.sum_cons]
    exact add_le_add (floorTerm_le w t) ih

end FormalLayers
end

-- Adapted from FormalLayers.Blocks.lean
section
namespace FormalLayers

def quad {α : Type} [Ring α] (c b a y : α) : α := c + b*y + a*(y*(y-1))

private theorem nonneg_prod (y : ℕ) :
    0 ≤ (y : ℝ) * ((y : ℝ)-1) := by
  cases y with
  | zero => simp
  | succ k =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    positivity

private theorem quad_vertex (c b a k y : ℤ) (ha : 0 ≤ a)
    (hl : b+2*a*(k-1) ≤ 0) (hr : 0 ≤ b+2*a*k) :
    quad c b a k ≤ quad c b a y := by
  have hh : 0 ≤ (y-k)*(b+a*(y+k-1)) := by
    rcases lt_trichotomy y k with h | h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (by omega) ?_
      nlinarith only [hl, mul_nonneg ha (show 0 ≤ k-1-y from by omega)]
    · simp [h]
    · refine mul_nonneg (by omega) ?_
      nlinarith only [hr, mul_nonneg ha (show 0 ≤ y-1-k from by omega)]
  rw [← sub_nonneg]
  convert hh using 1
  unfold quad
  ring

def quadBound (c b a : ℤ) (stop : ℕ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then c
  else
    let k := (2*a-1-b) / (2*a)
    if 0 ≤ a ∧ b+2*a*(k-1) ≤ 0 ∧ 0 ≤ b+2*a*k then quad c b a k
    else c + min 0 b*stop + min 0 a*(stop*stop)

private theorem rough_term (a t u : ℤ) (ht : 0 ≤ t) (hu : t ≤ u) :
    min 0 a*u ≤ a*t := by
  calc
    _ ≤ min 0 a*t := mul_le_mul_of_nonpos_left hu (min_le_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) ht

theorem quadBound_le (c b a : ℤ) (stop y : ℕ) (h : y ≤ stop) :
    quadBound c b a stop ≤ quad c b a (y : ℤ) := by
  have ht : 0 ≤ (y : ℤ)*((y : ℤ)-1) := by
    cases y with
    | zero => simp
    | succ y =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      positivity
  unfold quadBound
  split
  · rename_i h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg h.2 (Int.natCast_nonneg y)))
      (le_add_of_nonneg_right (mul_nonneg h.1 ht))
  · dsimp only
    split
    · rename_i h'
      exact quad_vertex _ _ _ _ _ h'.1 h'.2.1 h'.2.2
    · have h' : (y : ℤ) ≤ stop := by exact_mod_cast h
      have hs : (y : ℤ)*((y : ℤ)-1) ≤ (stop : ℤ)*stop :=
        (mul_le_mul_of_nonneg_left (show (y : ℤ)-1 ≤ y from by omega)
          (Int.natCast_nonneg y)).trans (mul_self_le_mul_self (Int.natCast_nonneg y) h')
      exact add_le_add (add_le_add le_rfl (rough_term b _ _ (Int.natCast_nonneg y) h'))
        (rough_term a _ _ ht hs)

variable {R V : Type}


inductive Block (R V : Type) where
  | scalar (var : V) (column : Col R)
  | run (start count : ℕ) (var : ℕ → V) (constant linear quadratic : Col R)

def Bounded (x : V → ℝ) : Prop := ∀ v, 0 ≤ x v ∧ x v ≤ 1

noncomputable def Block.value (x : V → ℝ) (w : R → ℝ) : Block R V → ℝ
  | .scalar v c => x v * evalCol c w
  | .run start count v c b a => ((List.range' start count).map fun y =>
      x (v y) * quad (evalCol c w) (evalCol b w) (evalCol a w) (y : ℝ)).sum

def Block.lower (w : R → ℤ) : Block R V → ℤ
  | .scalar _ c => min 0 (floorCol w c)
  | .run start count _ c b a =>
    count * min 0 (quadBound (floorCol w c) (floorCol w b) (floorCol w a) (start+count))

theorem Block.supported (x : V → ℝ) (g : Block R V) :
    Supported (fun w => value x w g) := by
  cases g with
  | scalar v c => exact (supported_col c).smul (x v)
  | run s k v c b a =>
    simp only [value, quad, mul_comm (evalCol b _) _, mul_comm (evalCol a _) _]
    apply Supported.sum
    intro i
    exact (((supported_col c).add ((supported_col b).smul _)).add
      ((supported_col a).smul _)).smul _

private theorem var_bound {x c : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    {a : ℤ} (ha : (a : ℝ) ≤ c) :
    (↑(min 0 a) : ℝ) ≤ x*c := by
  have h0 : min 0 a ≤ 0 := min_le_left _ _
  have h1 : min 0 a ≤ a := min_le_right _ _
  calc
    _ = 1 * (↑(min 0 a) : ℝ) := (one_mul _).symm
    _ ≤ x * (↑(min 0 a) : ℝ) :=
      mul_le_mul_of_nonpos_right hx.2 (by exact_mod_cast h0)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast h1) ha) hx.1

theorem sum_floor {ι : Type} (f : ι → ℝ) (s : List ι) (c : ℝ)
    (h : ∀ i ∈ s, c ≤ f i) :
    (s.length : ℝ)*c ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      List.map_cons, List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem Block.lower_le {x : V → ℝ} (hx : Bounded x) (w : R → ℤ) (g : Block R V) :
    (lower w g : ℝ) ≤ value x (fun r => w r) g := by
  cases g with
  | scalar v c => exact var_bound (hx v) (floorCol_le w c)
  | run s k v c b a =>
    simp only [lower, value, Int.cast_mul, Int.cast_natCast]
    conv_lhs =>
      lhs
      rw [← List.length_range' (s := s) (n := k) (step := 1)]
    refine sum_floor _ _ _ ?_
    intro y hy
    apply var_bound (hx (v y))
    have hys : y ≤ s+k := by
      obtain ⟨i, hi, hiy⟩ := List.mem_range'.mp hy
      simp only [one_mul] at hiy
      omega
    have hh := quadBound_le (floorCol w c) (floorCol w b) (floorCol w a) _ _ hys
    apply le_trans (show (_ : ℝ) ≤ (quad (floorCol w c) (floorCol w b)
      (floorCol w a) (y : ℤ) : ℤ) by exact_mod_cast hh)
    simp only [quad, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast]
    exact add_le_add (add_le_add (floorCol_le w c)
      (mul_le_mul_of_nonneg_right (floorCol_le w b) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_right (floorCol_le w a) (nonneg_prod _))

structure System (R V : Type) where
  eqn : R → Bool
  fixed : Col R
  blocks : List (Block R V)

noncomputable def System.eval (s : System R V) (x : V → ℝ) (w : R → ℝ) : ℝ :=
  evalCol s.fixed w + (s.blocks.map (Block.value x w)).sum


noncomputable def System.Feasible (s : System R V) (x : V → ℝ) : Prop :=
  Bounded x ∧ Meets s.eqn (s.eval x)

def blockSum (w : R → ℤ) : List (Block R V) → ℤ
  | [] => 0
  | g :: gs => Block.lower w g + blockSum w gs

def System.score (s : System R V) (y : R → ℤ) : ℤ :=
  let w := weights s.eqn y
  floorCol w s.fixed + blockSum w s.blocks

private theorem blockSum_le {x : V → ℝ} (hx : Bounded x) (w : R → ℤ)
    (gs : List (Block R V)) :
    (blockSum w gs : ℝ) ≤ (gs.map (Block.value x (fun r => w r))).sum := by
  induction gs with
  | nil => simp [blockSum]
  | cons g gs ih =>
    simp only [blockSum, Int.cast_add, List.map_cons, List.sum_cons]
    exact add_le_add (Block.lower_le hx w g) ih

theorem System.refute (s : System R V) (y : R → ℤ) (hp : 0 < s.score y) :
    ∀ x, ¬s.Feasible x := by
  rintro x ⟨hx, h⟩
  have hs : Supported (s.eval x) :=
    (supported_col s.fixed).add (Supported.sum s.blocks
      (fun g w => Block.value x w g) fun g => g.supported x)
  have he := h.weighted hs y
  have hl : (s.score y : ℝ) ≤ 0 :=
    le_trans (by
      unfold score eval
      rw [Int.cast_add]
      exact add_le_add (floorCol_le _ _) (blockSum_le hx _ _)) he
  exact (not_lt_of_ge hl) (by exact_mod_cast hp)

end FormalLayers
end

-- Adapted from FormalLayers.Profile.lean
section
namespace FormalLayers


def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def pairs (n : ℕ) : ℕ := n*(n-1)/2

theorem pairs_eq (n : ℕ) : pairs n = n.choose 2 :=
  (Nat.choose_two_right n).symm

inductive Var where
  | p (m j : ℤ)
  | mass (m j : ℤ) (t r : ℕ)
  | exchange (t r : ℕ)
  | tri
  | U (s : ℕ)
  | q (k : ℕ)
  | vacancy (s x : ℕ)
  | Z (s x y : ℕ)
  deriving Repr

inductive Limit where
  | separation | twos | threes | mass | slope | proper | properSep | endpoint | joint
  deriving Repr

inductive Row where
  | total | helpers | orderThree
  | cap (m j : ℤ) (kind : Limit)
  | rank (t r : ℕ)
  | siblings | domain
  | triangle | isolated | last (j : ℕ)
  | five | six | together
  | small | noneSix | oneSix | excludeFive | pathMin | pathMax | four | three
  | opposite (s : ℕ) | middle
  | support (s : ℕ) | plain (s : ℕ) | triple (s : ℕ)
  | moment (s i : ℕ)
  | vacant (s x : ℕ) | growth (s : ℕ) | uses (s : ℕ)
  | complement (k : ℕ) | deletion (k : ℕ)
  | tail7x | tail7y | tail10a | tail10b | tail10c | tail12
  deriving Repr

def Row.eqn : Row → Bool
  | .total | .helpers | .rank .. | .plain .. | .triple .. | .moment .. | .uses .. => true
  | _ => false

abbrev C := Col Row
abbrev Part := Block Row Var


def e (row : Row) (num : ℤ) (den : ℕ := 1) : Term Row := ⟨row, num, den⟩

def classes : List (ℤ × ℤ) :=
  [(-1,-2), (-1,0), (-1,1), (-1,2), (-1,3), (-1,4), (-1,5),
    (0,0), (0,1), (1,0), (1,1), (1,2), (1,3), (1,4), (2,-2), (2,0)]

def higherClasses : List (ℤ × ℤ) := classes.filter fun p => decide (p.1 ≤ 0)


def ranks (n : ℕ) : List (ℕ × ℕ) :=
  [0,1,2].flatMap fun t =>
    (List.range' 1 ((n+t-2)/2)).map fun r => (t,r)


def classLimits (m j : ℤ) : C :=
  let r := Row.cap m j
  if m = 0 then
    [e (r .separation) (-1), e (r .twos) (-1), e (r .threes) (j-3),
     e (r .mass) (-67) 1024, e (r .slope) (-137) 2048]
  else if m = -1 then
    [e (r .separation) (-1), e (r .twos) (if 3 ≤ j then -2 else -3),
     e (r .mass) (-67) 256, e (r .slope) (-137) 512] ++
    (if j ≤ 0 then [] else
      [e (r .proper) (if j = 1 then -9 else -1)
        (if j = 1 then 64 else 2^(j.toNat+2)), e (r .properSep) (-1)] ++
      (if 2 ≤ j then [e (r .endpoint) (-9) 64, e (r .joint) (-9) 64,
        e (r .joint) (-1) (2^(j.toNat+2))] else []))
  else []



def incidences (n : ℕ) (i4 i5 i6 : ℤ) : C :=
  let d : ℤ := pairs n
  let six := d*i6
  [e .five i5, e .six i6] ++
  (if n ≤ 13 then [e .together (6*i5+5*i6)] else []) ++
  (if n ≤ 9 then [e .noneSix i6] else []) ++
  (if n ≤ 14 then [e .oneSix i6] else []) ++
  (if n ≤ 12 then [e .excludeFive i5, e .excludeFive (5*↑(n/5)*i6) 6] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then
    [e .pathMin (↑(12-n)*six) 6, e .pathMax (-2*six) 6] else []) ++
  (if n = 10 then
    [e .four (d*i4), e .four (8*six) 6, e .three (27*six) 6,
     e .tail10a (4*six) (6*2^n), e .tail10b (10*six) (6*2^n),
     e .tail10c (8*six) (6*2^n)] else []) ++
  (if n = 12 then [e .tail12 (36*six) (6*2^n)] else [])


def pairTerms (n : ℕ) (m j : ℤ) : C :=
  let d : ℤ := pairs n
  let v (k : ℤ) : ℤ := if m = -1 ∧ j = k then 1 else 0
  let b (k : ℤ) : ℤ := if m = 1 ∧ j = k then 1 else 0
  [e .total 1, e .helpers (↑j.natAbs - if m = 0 then 2 else 0)] ++
  (if m = 2 then [e .orderThree d] else []) ++
  classLimits m j ++
  (if 0 ≤ m then [e (.rank m.toNat 1) 1 4] else []) ++
  (if (m = 0 ∨ m = 1) ∧ j = 1 then [e .siblings (-1)] else []) ++
  (if 3 ≤ j then [e .domain 1] else if j = 2 then [e .domain 1 3] else []) ++
  [e .triangle (-b 2), e .isolated (-3*(v 4-b 4))] ++
  (if 2 ≤ j ∧ j ≤ 4 then [e (.last j.toNat) (b j - v j)] else []) ++
  incidences n (v 3-b 3+2*b 2) (v 4-b 4+2*b 3) (v 5+2*b 4) ++
  (if n ≤ 7 then [e .small (3*(v 4-b 4)+b 3)] else []) ++
  (if 10 ≤ n ∧ n ≤ 12 then [e .pathMin (-d*b 4), e .pathMax (d*b 4)] else []) ++
  (if n = 10 then [e .three (d*v 2)] else []) ++
  (if n = 12 then [e .tail12 (-10*d*b 4) (2^n)] else [])

def triTerms (n : ℕ) : C :=
  [e .triangle 1, e .isolated 2, e (.last 2) (-1)] ++
  incidences n (-2) 1 0 ++
  (if n ≤ 7 then [e .small (-2)] else []) ++
  (if n = 7 then [e .tail7x 21 (2^n), e .tail7y 7 (2^n)] else [])



def massLimits (m j : ℤ) (t r : ℕ) : C :=
  let f := Row.cap m j
  let h := if m = 0 then 1 else 0
  let sep := binom (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0))
  [e (f .separation) (4^r) sep] ++
  (if r = 2 then [e (f .twos) 16] else []) ++
  (if m = 0 then
    if r = 2 then [e (f .threes) 32, e (f .mass) 137 192, e (f .slope) 137 192]
    else if r = 3 then [e (f .threes) 64, e (f .mass) 1, e (f .slope) 35 32]
    else [e (f .mass) 1, e (f .slope) 1]
  else
    [e (f .mass) 1, if r = 2 then e (f .slope) 35 32 else e (f .slope) 1] ++
    (if 1 ≤ j ∧ t = 0 then
      [e (f .proper) 1, e (f .properSep) (4^r) (binom (2*r-j.toNat) r)] else []) ++
    (if 2 ≤ j then [e (f .joint) 1] ++
      (if t = 2 ∨ r < j.toNat then [e (f .endpoint) 1] else []) else []))

def massTerms (m j : ℤ) (t r : ℕ) : C :=
  [e (.rank t r) 1] ++ massLimits m j t r ++
  (if m = 0 ∧ j = 1 ∧ r = 2 then [e .siblings 32] else []) ++
  (if m = -1 ∧ 2 ≤ j ∧ j ≤ 4 ∧ t = 0 then [e (.last j.toNat) (2^(j.toNat+2))] else [])

def massAllowed (m j : ℤ) (t r : ℕ) : Prop :=
  r ≥ 2 ∧ (t ≠ 0 ∨ (j ≠ -2 ∧ r ≥ j.toNat ∧ ¬(m = 0 ∧ j = 1)))

instance (m j : ℤ) (t r : ℕ) : Decidable (massAllowed m j t r) := by
  unfold massAllowed
  infer_instance

def massBlocks (n : ℕ) : List Part :=
  higherClasses.flatMap fun p =>
    ((ranks n).filter fun z => decide (massAllowed p.1 p.2 z.1 z.2)).map fun z =>
      .scalar (.mass p.1 p.2 z.1 z.2) (massTerms p.1 p.2 z.1 z.2)

def profileBlocks (n : ℕ) : List Part :=
  (.scalar .tri (triTerms n)) ::
  ((classes.map fun p => .scalar (.p p.1 p.2) (pairTerms n p.1 p.2)) ++ massBlocks n)


def profileConstant (n : ℕ) : C :=
  let d := pairs n
  [e .total (-1), e .orderThree (-1), e .siblings (-2) d, e .domain (-(n : ℤ)) d,
   e .five (-5*↑(n/5)) d, e .six (-6*↑(n/6)) d] ++
  (if n ≤ 13 then [e .together (-30*↑(n/5)) d] else []) ++
  (if n ≤ 14 then [e .oneSix (-6) d] else []) ++
  (if n ≤ 12 then [e .excludeFive (-5*↑(n/5)) d] else []) ++
  (if n = 10 then [e .four (-8), e .three (-30)] else [])

end FormalLayers
end

-- Adapted from FormalLayers.Layers.lean
section
namespace FormalLayers

def low (n : ℕ) : ℕ :=
  max 2 (n / 2 - if n ≤ 45 then 5 else if n ≤ 80 then 10 else 13)

def high (n : ℕ) : ℕ := (n+1)/2+1

def lengths (n : ℕ) : List ℕ := List.range' (low n) (high n+1-low n)

def cuts (n : ℕ) : List ℕ := List.range' (low n) (n+1-2*low n)



def restorations (n s t r i : ℕ) : ℕ :=
  if t ≤ i ∧ r+i+2 ≤ s+t then binom (2-t) (i-t) * binom (n+t-2-2*r) (s+t-r-i-2)
  else 0

def momentTerms (n t r s : ℕ) : C :=
  [0,1,2].filterMap fun i =>
    let count := restorations n s t r i
    if count = 0 then none
    else some (e (.moment s i) (-↑(pairs n * 4^r * count)) (2^n))


def edgeTerms (n r k : ℕ) : C :=
  if r+1 ≤ k ∧ k+r+1 ≤ n then
    let num : ℤ := ↑(4^r * binom (n-2*r-2) (k-r-1))
    let den := binom (n-2) (k-1)
    (if 2*k ≤ n then [e (.complement k) (-num) den] else []) ++
    (if low n < k then [e (.deletion k) (r*num) den] else [])
  else []

def exchangeTerms (n t r : ℕ) : C :=
  [e (.rank t r) (-1)] ++
  (lengths n).flatMap (momentTerms n t r) ++
  (if t = 0 then (cuts n).flatMap (edgeTerms n r) else [])

def exchangeBlocks (n : ℕ) : List Part :=
  (ranks n).map fun z => .scalar (.exchange z.1 z.2) (exchangeTerms n z.1 z.2)


def uTerms (n s : ℕ) : C :=
  [e (.support s) (-1)] ++
  (if low n ≤ n-s ∧ n-s ≤ high n then
    [e (.opposite (min s (n-s))) (if 2*s = n then 2 else 1)] else []) ++
  (if 2*s = n then [e .middle 2] else []) ++
  (if low n < s then [e (.growth s) (-1)] else []) ++
  (if s < high n then [e (.growth (s+1)) 1] else [])


def qTerms (n k : ℕ) : C :=
  [e (.complement (min k (n-k))) (if 2*k = n then -2 else -1)] ++
  (if k < high n then
    [e (.uses (k+1)) (-↑(n * binom (n-1) (k-1) * (n-k))) (2^n)] else []) ++
  (if low n < k then [e (.deletion k) ↑(k-1)] else []) ++
  (if k < n-low n then [e (.deletion (k+1)) (-(k : ℤ))] else [])

def vacancyBlocks (n s : ℕ) : List Part :=
  if low n < s then
    (List.range' 1 (n-s+1)).map fun x =>
      .scalar (.vacancy s x) [e (.vacant s x) n, e (.growth s) 1, e (.uses s) ↑(n*x)]
  else []


def tailTerms (n s x y : ℕ) : C :=
  (if n = 7 ∧ s = 4 ∧ 3 ≤ x then [e .tail7x (-1)] else []) ++
  (if n = 7 ∧ s = 4 ∧ 3 ≤ y then [e .tail7y (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 4 ≤ x then [e .tail10a (-1)] else []) ++
  (if n = 10 ∧ s = 5 ∧ 3 ≤ x ∧ 1 ≤ y then [e .tail10b (-1)] else []) ++
  (if n = 10 ∧ s = 6 ∧ 4 ≤ x then [e .tail10c (-1)] else []) ++
  (if n = 12 ∧ s = 6 ∧ 4 ≤ x then [e .tail12 (-1)] else [])



def zConst (n s x y : ℕ) : C :=
  [e (.support s) 1, e (.plain s) x, e (.moment s 0) (pairs x)] ++
  (if low n < s ∧ 1 ≤ x then
    [e (.vacant s x) (↑(x+(s-2)) - (n : ℤ) + if 2 ≤ x+y then 1 else 0)]
   else [])

def zSingle (n s x y : ℕ) : Part :=
  .scalar (.Z s x y) (zConst n s x y ++
    [e (.triple s) y, e (.moment s 1) ↑(x*y), e (.moment s 2) (pairs y)] ++
    tailTerms n s x y)

def zRun (n s x start count : ℕ) : Part :=
  .run start count (.Z s x) (zConst n s x start)
    [e (.triple s) 1, e (.moment s 1) x] [e (.moment s 2) 1 2]

def zSlice (n s x : ℕ) : List Part :=
  let first := if x = 0 then 1 else 0
  let count := n+1-x-first
  if n = 7 ∨ n = 10 ∨ n = 12 then
    (List.range' first count).map (zSingle n s x)
  else if x = 1 then [zSingle n s x 0, zRun n s x 1 (n-x)]
  else [zRun n s x first count]

def zBlocks (n s : ℕ) : List Part :=
  if s = 2 then [zSingle n s 1 0]
  else (List.range (n-s+2)).flatMap (zSlice n s)

def layerBlocks (n s : ℕ) : List Part :=
  .scalar (.U s) (uTerms n s) :: (vacancyBlocks n s ++ zBlocks n s)


def layerConstant (n s : ℕ) : C :=
  let N : ℕ := 2^n
  let h := s-2
  let opp : ℤ := ↑(binom n s) + 1 - (N : ℤ)
  [e (.plain s) (-↑(n * binom (n-1) h)) N] ++
  (if 1 ≤ h then [e (.triple s) (-↑(n * binom (n-1) (h-1))) N] else []) ++
  (if s ≤ n-s ∧ n-s ≤ high n then [e (.opposite s) opp N] else []) ++
  (if 2*s = n then [e .middle (opp+1) N] else []) ++
  (if low n < s then [e (.growth s) (binom (n-1) h) N] else [])

def constants (n : ℕ) : C :=
  profileConstant n ++ (lengths n).flatMap (layerConstant n) ++
  ((cuts n).filter fun k => decide (2*k ≤ n)).map fun k => e (.complement k) 1

def matrix (n : ℕ) : System Row Var :=
  ⟨Row.eqn, constants n, profileBlocks n ++ exchangeBlocks n ++
    (lengths n).flatMap (layerBlocks n) ++ (cuts n).map fun k => .scalar (.q k) (qTerms n k)⟩




def Profile (n : ℕ) (x : Var → ℝ) : Prop := (matrix n).Feasible x

theorem of_score (n : ℕ) (w : Row → ℤ) (hp : 0 < (matrix n).score w) :
    ∀ x, ¬Profile n x := (matrix n).refute w hp

end FormalLayers
end
-- Adapted from Research.lean
section
namespace Research

namespace Modulus
open Finset

def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

end Modulus
end Research
end

-- Adapted from ExchangePacking.lean
section
namespace Research.Modulus
open Finset


theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]


theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by
  classical
  let rest := A.val-v
  have ht : v+rest=A.val := by rw [add_comm]; exact tsub_add_cancel_of_le hvA
  have hin : ∀ x ∈ w+rest, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hw _ hx
    · exact Multiset.mem_of_le (Multiset.sub_le_self ..) hx
  apply add_right_cancel (b:=rest)
  rw [ht]
  apply word_eq_of_valid hv hin
  · change (w+rest).card = A.val.card
    rw [← ht, Multiset.card_add, Multiset.card_add, hlen]
  · rw [← ht, Multiset.sum_add, Multiset.sum_add, hs]

end Research.Modulus
end

-- Adapted from FormalCuts.Words.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)

def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A

def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w

theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

omit [DecidableEq G] in
lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]

omit [DecidableEq G] in
lemma val_add_word (w v : Multiset G) : wordVal (w+v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]

lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b,1)

def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z

def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z

lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)

omit [DecidableEq G] in
lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb

end
end FormalCuts
end

-- Adapted from FormalCuts.Prices.lean
section
namespace FormalCuts

noncomputable section

def mu : ℝ := 968/100
def weight : ℝ := 57/10
def target : ℝ := 461/100

def V (x u : ℝ) : ℝ :=
  596/100 - 16*x + 33/2*x^2 + u*(-146/10 + 10*x + 5*x^2)

def A (x y : ℝ) : ℝ :=
  2196/100 - 65/2*(x+y) + 33/2*(x^2 + x*y + y^2)

def B (x : ℝ) : ℝ := (1-x)*(-146/10 + 10*x + 5*x^2)

def Q (x y u t : ℝ) : ℝ :=
  (x^2 - x*y + y - t)*V x u + (y^2 - x*y + x - t)*V y (-u)

def H (x y u : ℝ) : ℝ :=
  (x-y)*((1-x)*V x u - (1-y)*V y (-u))

def slack (u t : ℝ) : ℝ := mu*t + weight*u^2 - target

def extra (x y u t : ℝ) : ℝ :=
    (1-t)*(slack u t + 2*(1-2*t)*Q x y u t) - 20*(1-2*t)*t*u^2

open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

end
end FormalCuts
end

-- Adapted from FormalCuts.BaseGraph.lean
section
namespace FormalCuts
open Finset
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

end
end FormalCuts
end

-- Adapted from FormalCuts.Bernstein.lean
section
namespace FormalCuts

variable {X : Type}

noncomputable def step (r : Bool) (z : ℝ) : ℝ := if r then (1+z)/2 else z/2

theorem cover {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) :
    ∃ r : Bool, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ z = step r w := by
  by_cases h0 : z ≤ 1/2
  · exact ⟨false, 2*z, by linarith, by linarith, by simp [step]⟩
  · exact ⟨true, 2*z-1, by linarith, by linarith, by simp [step]⟩


set_option maxHeartbeats 1500000 in
abbrev C3 (X : Type) := X × X × X × X

set_option maxHeartbeats 1500000 in
def check3 (positive : X → Bool) (p : C3 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2

section
variable [AddCommMonoid X]

end


set_option maxHeartbeats 1500000 in
abbrev C4 (X : Type) := X × X × X × X × X

set_option maxHeartbeats 1500000 in
def check4 (positive : X → Bool) (p : C4 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2

section
variable [AddCommMonoid X]

end


set_option maxHeartbeats 1500000 in
abbrev C5 (X : Type) := X × X × X × X × X × X

set_option maxHeartbeats 1500000 in
def check5 (positive : X → Bool) (p : C5 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2

section
variable [AddCommMonoid X]

end


set_option maxHeartbeats 1500000 in
abbrev C6 (X : Type) := X × X × X × X × X × X × X

set_option maxHeartbeats 1500000 in
def check6 (positive : X → Bool) (p : C6 X) : Bool :=
    positive p.1 && positive p.2.1 && positive p.2.2.1 && positive p.2.2.2.1 && positive p.2.2.2.2.1 && positive p.2.2.2.2.2.1 && positive p.2.2.2.2.2.2

section
variable [AddCommMonoid X]

end

end FormalCuts
end

-- Adapted from FormalCuts.Two.lean
section
namespace FormalCuts.Two


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
abbrev Net := (C6 (C6 ℤ))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
def positive : Net → Bool := (check6 (check6 (fun z : ℤ => decide (0 ≤ z))))

end FormalCuts.Two
end

-- Adapted from FormalCuts.SignTwo.lean
section
namespace FormalCuts.Two


end FormalCuts.Two
end

-- Adapted from FormalCuts.Four.lean
section
namespace FormalCuts.Four


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
abbrev Net := (C5 (C4 (C3 (C3 ℤ))))
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
def positive : Net → Bool := (check5 (check4 (check3 (check3 (fun z : ℤ => decide (0 ≤ z))))))

end FormalCuts.Four
end

-- Adapted from FormalCuts.SignFour.lean
section
namespace FormalCuts.Four


end FormalCuts.Four
end

-- Adapted from FormalCuts.Graph.lean
section
namespace FormalCuts

open Finset
noncomputable section

end
end FormalCuts
end

-- Adapted from FormalCuts.Moments.lean
section
namespace FormalCuts
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def diff (A S : Finset α) : ℝ := (A.card : ℝ) - 2*S.card

def total (A : Finset α) : ℝ :=
  A.card*((A.card : ℝ)-1) * (2:ℝ)^A.card/4

end
end FormalCuts
end

-- Adapted from FormalCuts.Aggregate.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α]

end
end FormalCuts
end

-- Adapted from FormalCuts.Edges.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

def edge (A S : Finset G) (b a : G) : Prop :=
  a ∈ pivots A (stamp S b)


lemma edge_of_used (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S) (ha : a ∈ A\S)
    (ua : Used A a (stamp S b)) (ub : Used A b (stamp (A\S) a)) : edge A S b a := by
  obtain ⟨v,hvA,ev⟩ := ua
  obtain ⟨w,hwA,ew⟩ := ub
  have eq : v + w = A.val := by
    symm
    apply hv le_rfl (hvA.add hwA)
    rw [val_add_word]
    apply add_right_cancel (b := ((a,1) + (b,1) : G × ℕ))
    rw [add_add_add_comm (wordVal v), ← val_cons_word, ← val_cons_word, ev,ew,
      stamp,stamp, add_add_add_comm (wordVal S.val), add_comm (wordVal S.val),
      val_complement hs, add_comm (a,1)]
  have hvle : v ≤ A.val := eq ▸ Multiset.le_add_right v w
  have hnodup := Multiset.nodup_of_le hvle A.nodup
  have ha' := (mem_sdiff.mp ha).1
  have hav : a ∈ v := by
    by_contra h
    have hc : a ::ₘ v ≤ A.val := (Multiset.le_iff_subset
      (Multiset.nodup_cons.mpr ⟨h,hnodup⟩)).mpr fun x hx => hvA.cons ha' x hx
    exact stamp_not_subset hv hs hb hc ev
  exact mem_filter.mpr ⟨ha', ⟨v,hnodup⟩, val_le_iff.mp hvle, hav, (val_cons_word ..).symm.trans ev⟩

end
end FormalCuts
end

-- Adapted from FormalCuts.Index.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S P Q : Finset G} {a b : G}

end
end FormalCuts
end

-- Adapted from FormalRows.Uniform.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

open scoped Classical in
def ind (p : Prop) : ℚ := if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q

section Mean
variable {Ω ι : Type*} [Fintype Ω]

def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω

def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))

theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)

@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]

theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]

theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))

theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)

@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]

theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω → ∃ i ∈ s, F i ω) : prob E ≤ ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  apply mean_mono
  intro ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := h ω hω
    exact (ind_mono (fun _ => hF)).trans (single_le_sum (f := fun j => ind (F j ω))
      (fun _ _ => ind_nonneg _) hi)
  · rw [ind_false hω]
    exact sum_nonneg (fun _ _ => ind_nonneg _)

theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω ↔ ∃ i ∈ s, F i ω)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    prob E = ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  congr 1
  funext ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := (h ω).mp hω
    rw [sum_eq_single_of_mem i hi, ind_true hω, ind_true hF]
    intro j hj hji
    exact ind_false (fun hFj => hji (unique ω j hj i hi hFj hF))
  · rw [ind_false hω]
    exact (sum_eq_zero (fun i hi => ind_false (fun hFi => hω ((h ω).mpr ⟨i,hi,hFi⟩)))).symm

theorem prob_disjoint_sum_le [Nonempty Ω] (s : Finset ι) (F : ι → Ω → Prop)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    ∑ i ∈ s, prob (F i) ≤ 1 := by
  rw [← prob_partition (E := fun ω => ∃ i ∈ s, F i ω) s F (fun _ => Iff.rfl) unique,
    ← prob_true (Ω := Ω)]
  exact prob_mono fun _ _ => trivial

end Mean


abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

variable {α : Type*} [Fintype α] [DecidableEq α]

instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩

def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ

@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl

@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp

theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))

omit [Fintype α] in
theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]

def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ

theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)


def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x

omit [DecidableEq α] in
theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne

omit [DecidableEq α] in
theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k

theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)

theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]

theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))

theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
    (he : Stable S E) (first : Bool) (hx : x ∈ S) :
    (S.card : ℚ) * prob (fun σ => E σ ∧ Extreme first σ S x) = prob E := by
  let F (u : α) (σ : Ranking α) := E σ ∧ Extreme first σ S u
  have same (y : α) (hy : y ∈ S) : prob (F y) = prob (F x) := by
    rw [← prob_flip x y (F y)]
    apply prob_congr
    intro σ
    unfold F
    rw [he x hx y hy, extreme_flip hx hy, Equiv.swap_apply_right]
  have partition := prob_partition (E := E) S F (by
    intro σ
    constructor
    · intro h
      obtain ⟨u,hu,hu'⟩ := extreme_exists first σ S ⟨x,hx⟩
      exact ⟨u,hu,h,hu'⟩
    · rintro ⟨u,_,h,_⟩
      exact h) (fun _ _ hi _ hj hf hg => extreme_unique hi hj hf.2 hg.2)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at partition
  exact partition.symm

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Permutation.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)
def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)

theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)

theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)

theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp

variable {α ι : Type*}

def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j

theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩

theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩

variable [Fintype α]

def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y

theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)

theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)

variable [DecidableEq α]

theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
    (hq : S ⊆ Q ∨ Disjoint S Q) : Stable S (fun σ => Sep σ P Q) := by
  intro x hx y hy σ
  have good (A : Finset α) (ha : S ⊆ A ∨ Disjoint S A) {z : α} (hz : z ∈ A) :
      Equiv.swap x y z ∈ A := by
    rcases ha with h | h
    · exact swap_mem (h hx) (h hy) hz
    · have hne (u : α) (hu : u ∈ S) : z ≠ u :=
        fun e => disjoint_left.mp h hu (e ▸ hz)
      rwa [Equiv.swap_apply_of_ne_of_ne (hne _ hx) (hne _ hy)]
  have step (τ : Ranking α) (h : Sep τ P Q) : Sep (flipAt x y τ) P Q :=
    fun a ha b hb => h _ (good _ hp ha) _ (good _ hq hb)
  exact ⟨fun h => by simpa only [flipAt_twice] using step _ h, step σ⟩

private theorem sep_first_iff {σ : Ranking α} {P Q : Finset α} (hd : Disjoint P Q)
    (hne : P.Nonempty) :
    Sep σ P Q ↔ ∃ x ∈ P, Extreme true σ (P ∪ Q) x ∧ Sep σ (P.erase x) Q := by
  constructor
  · intro h
    obtain ⟨x,hx,hmin⟩ := P.exists_min_image (fun x => σ x) hne
    refine ⟨x,hx,?_,h.mono (erase_subset _ _) (Subset.refl _)⟩
    intro y hy
    simp only [if_true]
    rcases mem_union.mp hy with hy | hy
    · exact hmin y hy
    · exact (h x hx y hy).le
  · rintro ⟨x,hx,e,h⟩ a ha b hb
    by_cases hax : a = x
    · subst a
      have le : σ x ≤ σ b := e b (mem_union_right _ hb)
      exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ hb))
    · exact h a (mem_erase.mpr ⟨hax,ha⟩) b hb

private theorem choose_step {p : ℕ} (h : p ≠ 0) (q : ℕ) :
    (p : ℚ) * (p+q).choose p =
    ((p+q : ℕ) : ℚ) * (p-1+q).choose (p-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  norm_cast
  rw [Nat.succ_sub_one, Nat.succ_add, mul_comm, ← Nat.add_one_mul_choose_eq]

theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
    (hd : Disjoint P Q) (hE : Stable (P ∪ Q) E) :
    ((P.card+Q.card).choose P.card : ℚ) * prob (fun σ => E σ ∧ Sep σ P Q) = prob E := by
  induction P using Finset.strongInductionOn generalizing E with
  | _ P ih =>
    by_cases hn : P = ∅
    · simp [hn, Sep]
    have hne := nonempty_iff_ne_empty.mpr hn
    have hc := card_pos.mpr hne
    let U := P ∪ Q
    let B (x : α) (σ : Ranking α) := E σ ∧ Extreme true σ U x
    let F (x : α) (σ : Ranking α) := B x σ ∧ Sep σ (P.erase x) Q
    have partition :
        prob (fun σ => E σ ∧ Sep σ P Q) = ∑ x ∈ P, prob (F x) := by
      apply prob_partition
      · intro σ
        rw [sep_first_iff hd hne]
        constructor
        · rintro ⟨e,x,hx,a,b⟩
          exact ⟨x,hx,⟨e,a⟩,b⟩
        · rintro ⟨x,hx,⟨e,a⟩,b⟩
          exact ⟨e,x,hx,a,b⟩
      · intro σ x hx y hy a b
        exact extreme_unique (mem_union_left _ hx) (mem_union_left _ hy) a.1.2 b.1.2
    have count (x : α) (hx : x ∈ P) :
        ((P.card+Q.card : ℕ) : ℚ) * (((P.card-1+Q.card).choose (P.card-1) : ℚ) *
          prob (F x)) = prob E := by
      have sub : P.erase x ∪ Q ⊆ U := union_subset_union (erase_subset _ _) (Subset.refl _)
      have off : x ∉ P.erase x ∪ Q := by simp [disjoint_left.mp hd hx]
      have stable : Stable (P.erase x ∪ Q) (B x) :=
        (hE.mono sub).and (extreme_stable sub off true)
      have h := ih (P.erase x) (erase_ssubset hx) (B x)
        (hd.mono_left (erase_subset _ _)) stable
      rw [card_erase_of_mem hx] at h
      unfold F
      rw [h, ← card_union_of_disjoint hd]
      exact prob_extreme hE true (mem_union_left _ hx)
    apply mul_left_cancel₀ (show (P.card : ℚ) ≠ 0 by positivity)
    rw [partition, ← mul_assoc, choose_step hc.ne', mul_assoc, mul_sum]
    simp_rw [mul_sum]
    rw [sum_congr rfl count, sum_const, nsmul_eq_mul]

theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)

theorem bollobas {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    ∑ i ∈ s, cost (P i).card (Q i).card ≤ 1 := by
  calc
    _ = ∑ i ∈ s, prob (fun σ => Sep σ (P i) (Q i)) :=
      sum_congr rfl (fun i hi => (prob_sep _ _ (hd i hi)).symm)
    _ ≤ 1 := prob_disjoint_sum_le _ _ h.unique_sep

theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q)
    {c : ℚ} (hc : 0 ≤ c) (hr : ∀ i ∈ s, ratio (P i).card (Q i).card ≤ c) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost]
      exact mul_le_mul_of_nonneg_right (hr i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc (bollobas hd h)

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Ratios.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (base : (k.choose (k / 2) : ℚ) ≤ c * 2^k)
    {p q : ℕ} (size : k ≤ p + q) : ratio p q ≤ c := by
  have bound (n : ℕ) (hn : k ≤ n) : ∀ i : ℕ, (n.choose i : ℚ) ≤ c * 2^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      exact (show (k.choose i : ℚ) ≤ k.choose (k/2) by
        exact_mod_cast Nat.choose_le_middle i k).trans base
    | succ n _ ih =>
      intro i
      rw [pow_succ]
      have h : 0 ≤ c * 2^n := by positivity
      cases i with
      | zero =>
        have hz := ih 0
        simp only [Nat.choose_zero_right, Nat.cast_one] at hz ⊢
        linarith
      | succ i =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith [ih i, ih (i+1)]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(p+q))).mpr (bound _ size p)

theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_seven {p q : ℕ} (h : 7 ≤ p+q) : ratio p q ≤ 35/128 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_four_except {p q : ℕ} (h : 4 ≤ p+q) (no : ¬(p = 2 ∧ q = 2)) :
    ratio p q ≤ 5/16 := by
  by_cases big : 5 ≤ p+q
  · exact ratio_five big
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]

theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring


def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)

theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp

theorem interleave_bound {p q : ℕ} {c : ℚ}
    (hc : 0 ≤ c) (a : interleave p q 1 0 ≤ c) (b : interleave p q 0 1 ≤ c)
    {i j : ℕ} (h : 1 ≤ i+j) : interleave p q i j ≤ c := by
  have criterion (u v : ℕ) : interleave p q u v ≤ c ↔
      ((p+q).choose p : ℚ) * (u+v).choose u ≤ c * (p+u+(q+v)).choose (p+u) :=
    div_le_iff₀ (choose_pos (p+u) (q+v))
  rw [criterion] at a b ⊢
  induction i generalizing j with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.choose_le_choose p (show p+(q+1) ≤ p+(q+j) by omega)) hc)
  | succ i ih =>
    induction j with
    | zero =>
      simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one] at a ⊢
      rw [Nat.choose_symm_add (a:=p+1) (b:=q)] at a
      rw [Nat.choose_symm_add (a:=p+i.succ) (b:=q)]
      exact a.trans (mul_le_mul_of_nonneg_left (by
        exact_mod_cast Nat.choose_le_choose q (show p+1+q ≤ p+i.succ+q by omega)) hc)
    | succ j ihj =>
      have x := ih (j:=j+1) (by omega)
      have y := ihj (by omega)
      rw [show i.succ+j.succ = (i+j.succ).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add,
          show p+i.succ+(q+j.succ) = (p+i+(q+j.succ)).succ by omega,
          show p+i.succ = (p+i).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add]
      rw [show i.succ+j = i+j.succ by omega,
          show p+i.succ+(q+j) = p+i+(q+j.succ) by omega] at y
      exact add_le_add x y

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Fixed.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y

def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum

structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j

structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z

theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)

theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)

theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm

theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm

theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (size : L.card + T.card = S.card + R.card)
    (shift : disp L R = disp S T)
    (distinct : L = S → R = T → False) : ∃ x ∈ L, x ∈ T := by
  apply not_disjoint_iff.mp
  intro ht
  have sub : L.val + T.val ≤ A.val := by
    change (L.disjUnion T ht).val ≤ A.val
    apply val_le_iff.mpr
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hL k) (fun k => hT k)
  have incl : ∀ x ∈ S.val + R.val, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun k => hS k) (fun k => hR k)
  have eq : S.val + R.val = L.val + T.val := by
    apply subword_eq_of_valid hv sub incl
    · rw [Multiset.card_add, Multiset.card_add]
      exact size.symm
    · rw [Multiset.sum_add, Multiset.sum_add]
      exact (sub_eq_sub_iff_add_eq_add.mp shift).symm
  have ls : L = S := by
    ext x
    constructor
    · intro hx
      have hy : x ∈ S.val + R.val := eq.symm ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp hd hx)
    · intro hx
      have hy : x ∈ L.val + T.val := eq ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp he hx)
  rw [ls] at eq
  exact distinct ls (val_inj.mp (add_left_cancel eq))

theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))

theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)

theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal

theorem Board.difference (h : Board A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hne : x ≠ y) (hne' : u ≠ v) (eq : x-y = u-v) : x = u ∧ y = v := by
  by_contra no
  have sep : Disjoint ({x} : Finset _) {y} := by simp [hne]
  have sep' : Disjoint ({u} : Finset _) {v} := by simp [hne']
  have diff : disp {x} {y} = disp {u} {v} := by simpa [disp, val_sum_id] using eq
  have neq : ({x} : Finset _) = {u} → ({y} : Finset _) = {v} → False :=
    fun p q => no ⟨singleton_inj.mp p, singleton_inj.mp q⟩
  have one := cross_of_disp h.valid (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    sep sep' (by simp) diff neq
  have two := cross_of_disp h.valid (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    sep' sep (by simp) diff.symm (fun p q => neq p.symm q.symm)
  obtain rfl : x = v := by simpa using one
  obtain rfl : u = y := by simpa using two
  exact hne (h.double _ hx _ hy (sub_eq_sub_iff_add_eq_add.mp eq))

theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (l : L.card = 1) (r : R.card = 1) (a : S.card = 1) (b : T.card = 1)
    (eq : disp L R = disp S T) : L = S ∧ R = T := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp l
  obtain ⟨y,rfl⟩ := card_eq_one.mp r
  obtain ⟨u,rfl⟩ := card_eq_one.mp a
  obtain ⟨v,rfl⟩ := card_eq_one.mp b
  simp only [singleton_subset_iff] at hL hR hS hT
  simp [disp] at eq
  obtain ⟨rfl,rfl⟩ := h.difference hL hR hS hT (by simpa using hd) (by simpa using he) eq
  exact ⟨rfl,rfl⟩

theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2

theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel

theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Fixed A s (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi), ← sdiff_union_of_subset (hx j hj), p])
    (by rw [← sdiff_union_of_subset (hy i hi), ← sdiff_union_of_subset (hy j hj), q])
  shift i hi := by
    rw [disp_strip (hx i hi) (hy i hi), h.shift i hi]

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalCuts.Exchange.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

open Research.Modulus.SignedRows
variable {P Q U V : Finset G}

def dblStamp (b : G) (U : Finset G) := wordVal U.val + (b+b,2)

structure Exterior (A : Finset G) (b a : G) (U : Finset G) : Prop where
  sub : U ⊆ A
  out_b : b ∉ U
  out_a : a ∉ U

structure ProperRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : Exterior A b a P
  neg : Exterior A b a Q
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

def proper (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun t => ProperRow A b a t.1 t.2)

omit [DecidableEq G] in
lemma dblStamp_iff :
    dblStamp b P = dblStamp a Q ↔
      P.card = Q.card ∧ b+b+P.val.sum = a+a+Q.val.sum := by
  simp only [dblStamp,wordVal, Prod.mk_add_mk, Prod.mk.injEq, add_left_inj]
  rw [and_comm, add_comm (b+b), add_comm (a+a)]
  rfl

omit [DecidableEq G] in
lemma ProperRow.balanced (h : ProperRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1

omit [DecidableEq G] in
lemma ProperRow.eq (h : ProperRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2

omit [DecidableEq G] in
lemma ProperRow.symm (h : ProperRow A b a P Q) : ProperRow A a b Q P :=
  ⟨⟨h.neg.sub,h.neg.out_a,h.neg.out_b⟩, ⟨h.pos.sub,h.pos.out_a,h.pos.out_b⟩,
    h.disj.symm,h.equal.symm⟩

lemma stamp_to_dblStamp (hb : b ∈ S) : stamp S b = dblStamp b (S.erase b) := by
  have eq : b ::ₘ (S.erase b).val = S.val := by rw [erase_val, Multiset.cons_erase hb]
  unfold stamp dblStamp
  rw [← eq, val_cons_word, add_assoc]
  rfl

lemma cancel_masks (h : dblStamp b U = dblStamp a V) :
    dblStamp b (U\V) = dblStamp a (V\U) := by
  have hu := val_complement (A:=U) (S:=U∩V) inter_subset_left
  have hv := val_complement (A:=V) (S:=U∩V) inter_subset_right
  rw [sdiff_inter_self_left] at hu
  rw [sdiff_inter_self_right] at hv
  apply add_right_cancel (b:=wordVal (U∩V).val)
  unfold dblStamp
  rw [add_right_comm, hu, add_right_comm _ (a+a,2), hv]
  exact h

lemma ProperRow.pinned (h : ProperRow A b a P Q) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.neg.out_b], h.pos.out_a,h.disj⟩

end
end FormalCuts
end

-- Adapted from FormalLayers.Family.lean
section
namespace FormalLayers

open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A P Q U V : Finset G} {a b : G} {t r : ℕ}

abbrev Doubling (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y

structure FullRow (A : Finset G) (b a : G) (P Q : Finset G) : Prop where
  pos : P ⊆ A
  neg : Q ⊆ A
  disj : Disjoint P Q
  equal : dblStamp b P = dblStamp a Q

def full (A : Finset G) (b a : G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun i => FullRow A b a i.1 i.2)

omit [DecidableEq G] in
lemma mem_full {i : Finset G × Finset G} :
    i ∈ full A b a ↔ FullRow A b a i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_powerset.mpr h.pos, mem_powerset.mpr h.neg⟩

omit [DecidableEq G] in
lemma FullRow.balanced (h : FullRow A b a P Q) : P.card = Q.card :=
  (dblStamp_iff.mp h.equal).1

omit [DecidableEq G] in
lemma FullRow.eq (h : FullRow A b a P Q) :
    b+b+P.val.sum = a+a+Q.val.sum := (dblStamp_iff.mp h.equal).2

omit [DecidableEq G] in
lemma FullRow.symm (h : FullRow A b a P Q) : FullRow A a b Q P :=
  ⟨h.neg,h.pos,h.disj.symm,h.equal.symm⟩

omit [DecidableEq G] in
lemma wordVal_double (b : G) (P : Finset G) :
    wordVal (b ::ₘ b ::ₘ P.val) = dblStamp b P := by
  rw [val_cons_word, val_cons_word, add_assoc]
  rfl


lemma avoids_plain (hv : UniqueSums A) (hb : b ∈ A) (ha : a ∈ A)
    (hu : U ⊆ A) (hv' : V ⊆ A) (hout : b ∉ U)
    (he : dblStamp b U = dblStamp a V) : b ∉ V := by
  intro hin
  have sub : b ::ₘ U.val ≤ A.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_cons.mpr ⟨hout,U.nodup⟩)).mpr ?_
    exact fun x hx => (FormalCuts.Supported.of_sub hu).cons hb x hx
  have sup := (((FormalCuts.Supported.of_sub ((erase_subset b V).trans hv')).cons ha).cons ha)
  have same : wordVal (b ::ₘ U.val) = wordVal (a ::ₘ a ::ₘ (V.erase b).val) := by
    apply add_right_cancel (b := (b,1))
    rw [← val_cons_word,wordVal_double,he,← val_cons_word,← wordVal_double]
    rw [Multiset.cons_swap b a,Multiset.cons_swap b a,erase_val,Multiset.cons_erase hin]
  have h := Multiset.nodup_of_le sub A.nodup
  rw [hv sub sup same] at h
  exact (Multiset.nodup_cons.mp h).1 (Multiset.mem_cons_self ..)

lemma FullRow.out_b (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : b ∉ Q := by
  intro hin
  exact avoids_plain hv hb ha h.pos h.neg (fun k => disjoint_left.mp h.disj k hin) h.equal hin

lemma FullRow.out_a (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) : a ∉ P := h.symm.out_b hv ha hb

omit [DecidableEq G] in
lemma FullRow.positive (h : FullRow A b a P Q) (hd : Doubling A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) : 0 < P.card := by
  by_contra! hzero
  have hp := card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero)
  have hq := card_eq_zero.mp (h.balanced.symm.trans (Nat.eq_zero_of_le_zero hzero))
  exact hne (hd a ha b hb (by simpa [hp,hq] using h.eq.symm))

def rowType (b a : G) (P Q : Finset G) : ℕ :=
  (if b ∈ P then 1 else 0) + (if a ∈ Q then 1 else 0)

omit [AddCommGroup G] in
lemma rowType_le (b a : G) (P Q : Finset G) : rowType b a P Q ≤ 2 := by
  unfold rowType
  split_ifs <;> omega

omit [AddCommGroup G] in
lemma rowType_symm (b a : G) (P Q : Finset G) : rowType b a P Q = rowType a b Q P :=
  Nat.add_comm _ _

omit [AddCommGroup G] in
lemma card_insert_indicator (b : G) (P : Finset G) :
    (insert b P).card + (if b ∈ P then 1 else 0) = P.card + 1 := by
  by_cases hb : b ∈ P
  · simp [hb]
  · simp [hb]

lemma FullRow.pinned (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    Disjoint (insert b P) (insert a Q) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨by simp [hne.symm,h.out_b hv hb ha],h.out_a hv hb ha,h.disj⟩

lemma FullRow.size (h : FullRow A b a P Q) (hv : UniqueSums A)
    (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    2 * P.card + 2 ≤ A.card + rowType b a P Q := by
  have hh := card_le_card (union_subset (insert_subset hb h.pos) (insert_subset ha h.neg))
  rw [card_union_of_disjoint (h.pinned hv hb ha hne)] at hh
  have h1 := card_insert_indicator b P
  have h2 := card_insert_indicator a Q
  have h3 := h.balanced
  unfold rowType
  omega

def fullAt (A : Finset G) (b a : G) (t r : ℕ) :=
  (full A b a).filter (fun i => rowType b a i.1 i.2 = t ∧ i.1.card = r)

lemma mem_fullAt {i : Finset G × Finset G} :
    i ∈ fullAt A b a t r ↔
      FullRow A b a i.1 i.2 ∧ rowType b a i.1 i.2 = t ∧ i.1.card = r := by
  rw [fullAt,mem_filter,mem_full]

def fullCount (A : Finset G) (t r : ℕ) : ℕ :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, (fullAt A b a t r).card

def exchangeMass (A : Finset G) (t r : ℕ) : ℝ :=
  (fullCount A t r : ℝ) / (2 * (pairs A.card : ℝ) * 4^r)

end
end FormalLayers
end

-- Adapted from FormalCuts.Capacity.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

end
end FormalCuts
end

-- Adapted from FormalCuts.Charge.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

end
end FormalCuts
end

-- Adapted from FormalCuts.Payment.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

end
end FormalCuts
end

-- Adapted from FormalCuts.Incidence.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical

variable {G : Type*} [DecidableEq G] {K : Type*} [AddCommMonoid K]

def overPairs (A : Finset G) (f : G → G → K) : K :=
  ∑ b ∈ A, ∑ a ∈ A.erase b, f b a

variable [AddCommGroup G]
variable {M : ℕ} {A S : Finset (ZMod M)} {b a : ZMod M}

end
end FormalCuts
end

-- Adapted from FormalCuts.Helpers.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def matched (A : Finset (ZMod M)) (b c : ZMod M) : Prop :=
  ∃ u a : ZMod M, ProperRow A b c {u} {a}

def helpers (A : Finset (ZMod M)) (b a : ZMod M) : Finset (ZMod M) :=
  A.filter (fun u => ∃ c ∈ A.erase b, ProperRow A b c {u} {a})

lemma helper_iff : u ∈ helpers A b a ↔ ∃ c ∈ A.erase b, ProperRow A b c {u} {a} := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨c,hc,h⟩
  exact mem_filter.mpr ⟨h.pos.sub (mem_singleton_self u),c,hc,h⟩

lemma matched_flip : matched A b a ↔ matched A a b := by
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨y,x,h.symm⟩

lemma single_eq (h : ProperRow A b c {u} {a}) : b+b+u = c+c+a := by
  simpa using h.eq

lemma single_data (h : ProperRow A b c {u} {a}) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ u ≠ a := by
  refine ⟨h.pos.sub (mem_singleton_self u),h.neg.sub (mem_singleton_self a),
    ?_,?_,?_,?_,?_⟩
  · exact fun e => h.pos.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.pos.out_a (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_b (mem_singleton.mpr e.symm)
  · exact fun e => h.neg.out_a (mem_singleton.mpr e.symm)
  · simpa using h.disj

lemma helper_data (h : u ∈ helpers A b a) :
    u ∈ A ∧ a ∈ A ∧ u ≠ b ∧ a ≠ b ∧ u ≠ a := by
  obtain ⟨_,_,r⟩ := helper_iff.mp h
  obtain ⟨hu,ha,ub,_,ab,_,ua⟩ := single_data r
  exact ⟨hu,ha,ub,ab,ua⟩

lemma single_unique (board : Board A) {x y : ZMod M}
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b c {x} {y}) :
    u = x ∧ a = y := by
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h
  obtain ⟨hx,hy,_,_,_,_,xy⟩ := single_data g
  apply board.difference hu ha hx hy ua xy
  have hh := single_eq h
  have hg := single_eq g
  linear_combination hh - hg

lemma helper_unique (board : Board A) {d : ZMod M} (hc : c ∈ A) (hd : d ∈ A)
    (h : ProperRow A b c {u} {a}) (g : ProperRow A b d {u} {a}) : c = d := by
  apply board.double c hc d hd
  exact add_right_cancel ((single_eq h).symm.trans (single_eq g))

lemma impossible_twice {w v : Multiset (ZMod M)}
    (hv : Research.Modulus.Valid A) (hc : c ∈ A)
    (hw : Supported A w) (hs : w.Nodup) (hv' : Supported A v)
    (len : w.card = v.card + 2) (eq : w.sum = c + c + v.sum) : False := by
  have hsub : w ≤ A.val := (Multiset.le_iff_subset hs).mpr (fun {_} k => hw _ k)
  have he : wordVal w = wordVal (c ::ₘ c ::ₘ v) := by
    ext
    · simpa only [wordVal,Multiset.sum_cons,← add_assoc] using eq
    · simpa only [wordVal,Multiset.card_cons] using len
  have same := unique_of_valid hv hsub ((hv'.cons hc).cons hc) he
  rw [same] at hs
  exact (Multiset.nodup_cons.mp hs).1 (Multiset.mem_cons_self ..)


lemma helper_forced (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg.sub).cons haA).cons huA) ?_
    (Supported.of_sub h.pos.sub) ?_ ?_
  · simp [Multiset.nodup_cons, hua, miss, h.neg.out_a,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq

lemma shared_helper (hv : Research.Modulus.Valid A)
    (hu : u ∈ helpers A b a) (hv' : v ∈ helpers A a b) : u = v := by
  obtain ⟨huA,haA,ub,ab,ua⟩ := helper_data hu
  obtain ⟨hvA,hbA,va,_,vb⟩ := helper_data hv'
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  obtain ⟨d,hd,f⟩ := helper_iff.mp hv'
  have emp : Supported A 0 := by intro x hx; simp at hx
  have hd' := (mem_erase.mp hd).2
  by_contra uv
  refine impossible_twice hv (mem_erase.mp hc).2
    ((((emp.cons hbA).cons haA).cons hvA).cons huA)
    ?_ ((emp.cons hd').cons hd') ?_ ?_
  · simp [uv,ua,ub,va,vb,ab]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination single_eq g + single_eq f

lemma proper_one_sided (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpers A b a = ∅ ∨ helpers A a b = ∅ := by
  by_contra! hne
  obtain ⟨u,hu⟩ := hne.1
  obtain ⟨v,hv'⟩ := hne.2
  obtain rfl := shared_helper hv hu hv'
  exact disjoint_left.mp h.disj (helper_forced hv h.symm hv') (helper_forced hv h hu)

end
end FormalCuts
end

-- Adapted from FormalCuts.Balance.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma helper_total (board : Board A) (b : ZMod M) :
    (∑ a ∈ A.erase b, (helpers A b a).card) =
      ((A.erase b).filter (matched A b)).card := by
  let X := (A.erase b).sigma fun a => helpers A b a
  have pick : ∀ i ∈ X, ∃ c ∈ A.erase b, ProperRow A b c {i.2} {i.1} := by
    intro i hi
    exact helper_iff.mp (mem_sigma.mp hi).2
  choose f hf hg using pick
  rw [← card_sigma]
  apply card_bij f
  · intro i hi
    exact mem_filter.mpr ⟨hf i hi,i.2,i.1,hg i hi⟩
  · rintro ⟨a,u⟩ hi ⟨d,v⟩ hj eq
    have h := hg ⟨a,u⟩ hi
    rw [eq] at h
    obtain ⟨hu,ha⟩ : u = v ∧ a = d := single_unique board h (hg ⟨d,v⟩ hj)
    rw [hu,ha]
  · intro c hc
    obtain ⟨hc,u,a,r⟩ := mem_filter.mp hc
    have hal := mem_erase.mpr ⟨(single_data r).2.2.2.2.1,(single_data r).2.1⟩
    have h : (⟨a,u⟩ : Σ _ : ZMod M, ZMod M) ∈ X :=
      mem_sigma.mpr ⟨hal,helper_iff.mpr ⟨c,hc,r⟩⟩
    exact ⟨⟨a,u⟩,h,helper_unique board (mem_erase.mp (hf _ h)).2
      (mem_erase.mp hc).2 (hg _ h) r⟩

lemma overPairs_swap {G K : Type*} [DecidableEq G] [AddCommMonoid K]
    (D : Finset G) (f : G → G → K) :
    overPairs D (fun b a => f a b) = overPairs D f := by
  have he (b : G) : D.erase b = D.filter (fun a => a ≠ b) := by
    ext x; simp [and_comm]
  unfold overPairs
  simp only [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr ne_comm rfl rfl

def matchWeight (A : Finset (ZMod M)) (b a : ZMod M) : ℚ :=
  if matched A b a then 1 else 0

def helpCount (A : Finset (ZMod M)) (b a : ZMod M) : ℕ :=
  (helpers A b a).card + (helpers A a b).card

lemma helpCount_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    helpCount A b a = helpCount A a b := Nat.add_comm .. 

lemma helper_balance (board : Board A) :
    overPairs A (fun b a => (helpCount A b a : ℚ)) = 2 * overPairs A (matchWeight A) := by
  have h : overPairs A (fun b a => ((helpers A b a).card : ℚ)) = overPairs A (matchWeight A) := by
    unfold overPairs matchWeight
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← helper_total board, Nat.cast_sum]
  have g : overPairs A (fun b a => ((helpers A a b).card : ℚ)) = overPairs A (matchWeight A) :=
    (overPairs_swap A (fun b a => ((helpers A b a).card : ℚ))).trans h
  rw [two_mul, ← h]
  rw [← h] at g
  unfold overPairs helpCount at *
  simp only [Nat.cast_add,sum_add_distrib,g]

end
end FormalCuts
end

-- Adapted from FormalRows.Inversion.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def block (P : Finset α) (x y : α) : Finset α := insert y (P.erase x)

variable {P Q L R : Finset α} {x y : α}

theorem mem_block_iff {a : α} : a ∈ block P x y ↔ a = y ∨ a ≠ x ∧ a ∈ P := by
  simp [block]

@[simp] theorem mem_block (P : Finset α) (x y : α) : y ∈ block P x y :=
  mem_insert_self _ _

theorem block_subset (P : Finset α) {Q : Finset α} (hy : y ∈ Q) (x : α) :
    block P x y ⊆ P ∪ Q := by
  intro u hu
  rcases mem_block_iff.mp hu with rfl | ⟨_,h⟩
  · exact mem_union_right _ hy
  · exact mem_union_left _ h

theorem block_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    (block P x y).card = P.card := by
  have hn := disjoint_right.mp hd hy
  have hp := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  rw [block, card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
  omega

theorem block_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    Disjoint (block P x y) (block Q y x) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_block_iff.mp ha with rfl | ⟨hne,hp⟩ <;>
    rcases mem_block_iff.mp hb with e | ⟨hne',hq⟩
  · exact disjoint_left.mp hd hx (e ▸ hy)
  · exact hne' rfl
  · exact hne e
  · exact disjoint_left.mp hd hp hq

variable [Fintype α] {σ : Ranking α}


theorem prob_extremes {E : Ranking α → Prop} (hp : Stable P E) (hq : Stable Q E)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => (E σ ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      prob E / ((P.card : ℚ)*Q.card) := by
  have cp : (0:ℚ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have cq : (0:ℚ) < Q.card := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  have one := prob_extreme hp false hx
  have two := prob_extreme (hq.and (extreme_stable_off hx hd.symm false)) true hy
  apply (eq_div_iff (mul_pos cp cq).ne').mpr
  rw [mul_comm, mul_assoc, two, one]


def Image (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop :=
  (Sep σ (block P x y) (block Q y x) ∧ Extreme false σ (block P x y) y) ∧
    Extreme true σ (block Q y x) x

theorem Image.mid (h : Image σ P Q x y) : σ y < σ x :=
  h.1.1 _ (mem_block _ _ _) _ (mem_block _ _ _)

theorem Image.left (h : Image σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x)
    (hd : Disjoint P Q) (hy : y ∈ Q) : σ a < σ y := by
  have le : σ a ≤ σ y := h.1.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd ha ((σ.injective eq).symm ▸ hy))

theorem Image.right (h : Image σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y)
    (hd : Disjoint P Q) (hx : x ∈ P) : σ x < σ a := by
  have le : σ x ≤ σ a := h.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ ha))

theorem prob_image (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => Image σ P Q x y) = cost P.card Q.card / ((P.card : ℚ)*Q.card) := by
  have hb := block_disjoint hd hx hy
  unfold Image
  rw [prob_extremes (sep_stable (Or.inl (Subset.refl _)) (Or.inr hb))
    (sep_stable (Or.inr hb.symm) (Or.inl (Subset.refl _))) hb (mem_block _ _ _) (mem_block _ _ _),
    prob_sep _ _ hb, block_card hd hx hy, block_card hd.symm hy hx]

theorem Image.pins {x' y' : α} (h : Image σ P Q x y)
    (h' : Image σ P Q x' y') (hx : x ∈ P) (hy : y ∈ Q)
    (hx' : x' ∈ P) (hy' : y' ∈ Q) (hd : Disjoint P Q) : x = x' ∧ y = y' := by
  constructor
  · by_contra ne
    exact lt_asymm ((h.left hx' (Ne.symm ne) hd hy).trans h.mid) ((h'.left hx ne hd hy').trans h'.mid)
  · by_contra ne
    exact lt_asymm (h.mid.trans (h.right hy' (Ne.symm ne) hd hx))
      (h'.mid.trans (h'.right hy ne hd hx'))

def Inverted (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Image σ P Q x y

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Coverage.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]
variable {P Q L R : Finset α} {x y : α}


structure Fits (P Q : Finset α) (x y : α) (L R : Finset α) : Prop where
  pinL : y ∈ L
  pinR : x ∈ R
  sideL : ∀ a ∈ L, a ∈ P ∪ Q → a ∈ block P x y
  sideR : ∀ a ∈ R, a ∈ P ∪ Q → a ∈ block Q y x

theorem Fits.internal (h : Fits P Q x y L R)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0) :
    L ⊆ block P x y ∧ R ⊆ block Q y x := by
  obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp e
  constructor
  · intro a ha
    apply h.sideL a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hl] at this
    exact notMem_empty _ this
  · intro a ha
    apply h.sideR a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hr] at this
    exact notMem_empty _ this

theorem Fits.exact_of_size (h : Fits P Q x y L R)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0)
    (hl : P.card ≤ L.card) (hr : Q.card ≤ R.card) :
    L = block P x y ∧ R = block Q y x := by
  exact ⟨eq_of_subset_of_card_le (h.internal e).1 ((block_card hd hx hy).le.trans hl),
    eq_of_subset_of_card_le (h.internal e).2 ((block_card hd.symm hy hx).le.trans hr)⟩

theorem fits_crossing {s : Finset ι} {U V : ι → Finset α}
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hc : Crossing s U V) (hf : ∀ i ∈ s, Fits P Q x y (U i) (V i)) :
    Crossing s (fun i => U i \ (P ∪ Q)) (fun i => V i \ (P ∪ Q)) := by
  apply hc.strip
  intro i hi j hj a ha hb hmem
  exact disjoint_left.mp (block_disjoint hd hx hy)
    ((hf i hi).sideL a ha hmem) ((hf j hj).sideR a hb hmem)

variable [Fintype α] {σ : Ranking α}

structure Gap (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop where
  disj : Disjoint P Q
  pos : x ∈ P
  neg : y ∈ Q
  img : Image σ P Q x y

theorem Gap.left (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x) :
    σ a < σ y := h.img.left ha hne h.disj h.neg

theorem Gap.right (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y) :
    σ x < σ a := h.img.right ha hne h.disj h.pos

theorem Gap.le_last (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) :
    σ a ≤ σ x := by
  by_cases e : a = x
  · rw [e]
  exact ((h.left ha e).trans h.img.mid).le

theorem Gap.first_le (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) :
    σ y ≤ σ a := by
  by_cases e : a = y
  · rw [e]
  exact (h.img.mid.trans (h.right ha e)).le

theorem Gap.outside (h : Gap σ P Q x y) {a : α} (l : σ y < σ a) (r : σ a < σ x) :
    a ∉ P ∪ Q := by
  intro hmem
  rcases mem_union.mp hmem with hp | hq
  · exact lt_asymm l (h.left hp (fun e => r.ne (congrArg σ e)))
  · exact lt_asymm r (h.right hq (fun e => l.ne (congrArg σ e.symm)))

theorem Gap.fits (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sort : ∀ a ∈ L, ∀ b ∈ R, a ∈ Q → b ∈ P → σ a < σ b) :
    Fits P Q x y L R := by
  obtain ⟨i,hi,hq⟩ := lc
  obtain ⟨j,hp,hj⟩ := rc
  have forceL (a : α) (ha : a ∈ L) (ha' : a ∈ Q) : a = y := by
    by_contra ne
    exact lt_asymm (h.right ha' ne) ((sort a ha j hj ha' hp).trans_le (h.le_last hp))
  have forceR (b : α) (hb : b ∈ R) (hb' : b ∈ P) : b = x := by
    by_contra ne
    exact lt_asymm (h.left hb' ne) ((h.first_le hq).trans_lt (sort i hi b hb hq hb'))
  have py : y ∈ L := forceL i hi hq ▸ hi
  have px : x ∈ R := forceR j hj hp ▸ hj
  refine ⟨py,px,?_,?_⟩
  · intro a ha hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inr ⟨fun e => disjoint_left.mp hd ha (e.symm ▸ px),hm⟩
    · exact Or.inl (forceL _ ha hm)
  · intro b hb hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inl (forceR _ hb hm)
    · exact Or.inr ⟨fun e => disjoint_right.mp hd hb (e.symm ▸ py),hm⟩

theorem Gap.fits_sep (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sep : Sep σ L R) : Fits P Q x y L R :=
  h.fits hd lc rc (fun a ha b hb _ _ => sep a ha b hb)

theorem Gap.fits_nested {a b : α} (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (left : σ y < σ b) (right : σ a < σ x) : Fits P Q x y L R := by
  have outsideA := h.outside (left.trans k.img.mid) right
  have outsideB := h.outside left (k.img.mid.trans right)
  apply h.fits k.disj lc rc
  intro u hu v hv uq vp
  have ua : u ≠ a := fun e => outsideA (mem_union_right _ (e ▸ uq))
  have vb : v ≠ b := fun e => outsideB (mem_union_left _ (e ▸ vp))
  exact ((k.left hu ua).trans k.img.mid).trans (k.right hv vb)

theorem Gap.merge (h : Gap σ P Q x y) (hl : y ∈ L) (hr : x ∈ R)
    (sep : Sep σ L R) :
    Sep σ (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  intro a ha b hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact h.img.1.1 a ha b hb
  · exact lt_of_le_of_lt (show σ a ≤ σ y from h.img.1.2 a ha)
      (sep y hl b (mem_sdiff.mp hb).1)
  · exact (sep a (mem_sdiff.mp ha).1 x hr).trans_le (show σ x ≤ σ b from h.img.2 b hb)
  · exact sep a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    Disjoint (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact disjoint_left.mp (block_disjoint hd hx hy) ha hb
  · exact (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  · exact (mem_sdiff.mp ha).2 (by rw [union_comm]; exact block_subset _ hx _ hb)
  · exact disjoint_left.mp he (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) (L : Finset α) :
    (block P x y ∪ (L \ (P ∪ Q))).card = P.card + (L \ (P ∪ Q)).card := by
  have d : Disjoint (block P x y) (L \ (P ∪ Q)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  rw [card_union_of_disjoint d, block_card hd hx hy]

theorem prob_pinned (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hp : P ⊆ L) (hq : Q ⊆ R) (he : Disjoint L R) :
    prob (fun σ => (Sep σ L R ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      cost L.card R.card / ((P.card : ℚ)*Q.card) := by
  rw [prob_extremes (sep_stable (Or.inl hp) (Or.inr (he.mono_left hp)))
    (sep_stable (Or.inr (he.symm.mono_left hq)) (Or.inl hq)) hd hx hy, prob_sep _ _ he]

theorem prob_image_sep_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (hl : y ∈ L) (hr : x ∈ R) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  have d := merged_disjoint hd hx hy he
  let U := block P x y ∪ (L \ (P ∪ Q))
  let V := block Q y x ∪ (R \ (P ∪ Q))
  have p := prob_pinned (block_disjoint hd hx hy) (mem_block _ _ _) (mem_block _ _ _)
    (show block P x y ⊆ U from subset_union_left)
    (show block Q y x ⊆ V from subset_union_left) d
  calc
    _ ≤ prob (fun σ => (Sep σ U V ∧ Extreme false σ (block P x y) y) ∧
        Extreme true σ (block Q y x) x) := by
      apply prob_mono
      rintro σ ⟨img,sep⟩
      exact ⟨⟨(Gap.mk hd hx hy img).merge hl hr sep,img.1.2⟩,img.2⟩
    _ = _ := by
      rw [p, prob_image hd hx hy, block_card hd hx hy, block_card hd.symm hy hx]
      have v : V.card = Q.card + (R \ (P ∪ Q)).card := by
        simpa [V, union_comm Q P] using merged_card hd.symm hy hx R
      rw [v, show U.card = _ from merged_card hd hx hy L, interleave_cost]
      ring

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Intervals.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)

theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (rev : ∃ t ∈ L, t ∈ Q) :
    σ y ≠ σ b := by
  intro eq
  have i := h.compare k cross eq.le
  have j := k.compare h rev eq.ge
  rcases i with e | e
  · exact h.img.mid.ne (eq.trans (congrArg σ e.symm))
  rcases j with f | f
  · exact k.img.mid.ne (eq.symm.trans (congrArg σ f.symm))
  exact lt_asymm e f

variable {s : Finset ι} {U V : ι → Finset α}

def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → ∀ u v, Gap σ (U j) (V j) u v → σ y < σ v ∧ σ u < σ x := by
  classical
  let T := univ.filter (fun v => ∃ j ∈ s, ∃ u, Gap σ (U j) (V j) u v)
  have ex (i : ι) (hi : i ∈ s) : ∃ u v, Gap σ (U i) (V i) u v := by
    obtain ⟨u,hu,v,hv,img⟩ := active i hi
    exact ⟨u,v,hd _ hi,hu,hv,img⟩
  have nonempty : T.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,v,g⟩ := ex i hi
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,i,hi,u,g⟩⟩
  obtain ⟨y,hy,hmin⟩ := T.exists_min_image (fun v => σ v) nonempty
  obtain ⟨i,hi,x,h⟩ := (mem_filter.mp hy).2
  have earliest (j : ι) (hj : j ∈ s) (ne : j ≠ i) (u v : α)
      (g : Gap σ (U j) (V j) u v) : σ y < σ v :=
    lt_of_le_of_ne (hmin v (mem_filter.mpr ⟨mem_univ _,j,hj,u,g⟩))
      (h.left_ne g (cross i hi j hj ne.symm) (cross j hj i hi ne))
  refine ⟨i,hi,x,y,h,?_⟩
  intro j hj ne u v k
  have hj' := earliest j hj ne u v k
  refine ⟨hj',?_⟩
  rcases h.compare k (cross i hi j hj ne.symm) hj'.le with touch | inside
  · have card : 0 < ((s.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩), card_erase_of_mem hi]
      omega
    obtain ⟨l,hl⟩ := card_pos.mp card
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    obtain ⟨a,b,t⟩ := ex l hl
    have hl' := earliest l hl li a b t
    have ha : σ a < σ x := by
      rcases h.compare t (cross i hi l hl li.symm) hl'.le with e | r
      · exact False.elim ((t.left_ne k (cross l hl j hj lj) (cross j hj l hl lj.symm))
          (congrArg σ (e.symm.trans touch)))
      · exact r
    subst v
    rcases t.compare k (cross l hl j hj lj) (t.img.mid.trans ha).le with e | r
    · exact False.elim (ha.ne (congrArg σ e))
    · exact False.elim (lt_asymm ha (k.img.mid.trans r))
  · exact inside

theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → y ∈ U j ∧ x ∈ V j ∧ Nested σ (U i) (V i) (U j) (V j) := by
  obtain ⟨i,hi,x,y,g,strict⟩ := first_gap σ hd cross active size
  refine ⟨i,hi,x,y,g,?_⟩
  intro j hj ne
  obtain ⟨a,ha,b,hb,img⟩ := active j hj
  have t := Gap.mk (hd j hj) ha hb img
  obtain ⟨l,r⟩ := strict j hj ne a b t
  have fit := g.fits_nested t (cross j hj i hi ne) (cross i hi j hj ne.symm) l r
  exact ⟨fit.pinL,fit.pinR,x,g.pos,y,g.neg,a,ha,b,hb,g.img,img,l,r⟩

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Multiplicity.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem disp_block {L R : Finset (ZMod N)} {x y : ZMod N}
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) = disp L R - ((x-y)+(x-y)) := by
  have hn := disjoint_right.mp hd hy
  have hm := disjoint_left.mp hd hx
  simp only [disp,val_sum_id,block]
  rw [sum_insert (by simp [hn]),sum_insert (by simp [hm]),
    sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  abel

theorem Board.no_exact_swap (board : Board A)
    {L R : Finset (ZMod N)} {x y : ZMod N} (hL : L ⊆ A) (hR : R ⊆ A)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) ≠ disp L R := by
  intro eq
  rw [disp_block hd hx hy] at eq
  have he : x+x = y+y := by
    have hz : (x-y)+(x-y) = 0 := sub_eq_self.mp eq
    calc
      x+x = (x-y)+(x-y)+(y+y) := by abel
      _ = y+y := by rw [hz,zero_add]
  exact disjoint_left.mp hd hx ((board.double _ (hL hx) _ (hR hy) he).symm ▸ hy)

theorem Fixed.empty_singleton_bound (h : Fixed A s P Q z)
    (hp : ∀ i ∈ s, (P i).card = 0) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx⟩ := card_eq_one.mp (hq i hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (hq j hj)
  have pi := card_eq_zero.mp (hp i hi)
  have pj := card_eq_zero.mp (hp j hj)
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  simp [disp,pi,pj,hx,hy] at eq
  exact h.inj i hi j hj (pi.trans pj.symm) (by rw [hx,hy,eq])

variable [NeZero N]

theorem Fixed.image_bound22 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 2)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 2 := by
  classical
  by_contra no
  have hc := h.crossing_of_balanced board.valid (fun i hi => (hp i hi).trans (hq i hi).symm)
  obtain ⟨i,hi,x,y,_,pins⟩ := first_pins σ h.disj hc active (by omega)
  have sub := erase_subset i s
  have low (j : ι) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ P j :=
    singleton_subset_iff.mpr (pins j (sub hj) (mem_erase.mp hj).1).1
  have high (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ Q j :=
    singleton_subset_iff.mpr (pins j (sub hj) (mem_erase.mp hj).1).2.1
  have small := ((h.mono sub).strip low high).singleton_bound board (by
    intro j hj
    rw [card_sdiff_of_subset (low j hj),hp j (sub hj),card_singleton]) (by
    intro j hj
    rw [card_sdiff_of_subset (high j hj),hq j (sub hj),card_singleton])
  rw [card_erase_of_mem hi] at small
  omega

theorem Fixed.image_bound23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 3)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 3 := by
  classical
  by_contra no
  have hc := h.crossing board.valid (by
    intro i hi j hj
    rw [hp i hi, hq i hi, hp j hj, hq j hj])
  obtain ⟨i,hi,x,y,outer,strict⟩ := first_gap σ h.disj hc active (by omega)
  have sub := erase_subset i s
  obtain ⟨j,hj,a,b,gj,pins⟩ := first_pins σ (h.mono sub).disj (hc.mono sub)
    (fun j hj => active j (sub hj)) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨l,r⟩ := strict j (sub hj) (mem_erase.mp hj).1 a b gj
  have ax : x ≠ a := fun e => r.ne (congrArg σ e.symm)
  have by' : y ≠ b := fun e => l.ne (congrArg σ e)
  have rest := erase_subset j (s.erase i)
  have ss := rest.trans sub
  have fit (k : ι) (hk : k ∈ (s.erase i).erase j) : Fits (P i) (Q i) x y (P k) (Q k) := by
    obtain ⟨m,hm,n,hn,img⟩ := active k (ss hk)
    have gk := Gap.mk (h.disj _ (ss hk)) hm hn img
    have ne := (mem_erase.mp (rest hk)).1
    obtain ⟨l',r'⟩ := strict k (ss hk) ne m n gk
    exact outer.fits_nested gk (hc k (ss hk) i hi ne) (hc i hi k (ss hk) ne.symm) l' r'
  have low (k : ι) (hk : k ∈ (s.erase i).erase j) : ({y,b} : Finset _) ⊆ P k :=
    insert_subset (fit k hk).pinL
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).1)
  have high (k : ι) (hk : k ∈ (s.erase i).erase j) : ({x,a} : Finset _) ⊆ Q k :=
    insert_subset (fit k hk).pinR
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).2.1)
  have small := ((h.mono ss).strip low high).empty_singleton_bound (by
    intro k hk
    rw [card_sdiff_of_subset (low k hk), hp k (ss hk), card_pair by']) (by
    intro k hk
    rw [card_sdiff_of_subset (high k hk), hq k (ss hk), card_pair ax])
  rw [card_erase_of_mem hj, card_erase_of_mem hi] at small
  omega


theorem double_half_inj {x y : ZMod N}
    (heq : x+x = y+y) (half : decide (x.val + x.val < N) = decide (y.val + y.val < N)) :
    x = y := by
  have h := congrArg ZMod.val heq
  rw [ZMod.val_add, ZMod.val_add] at h
  have lx := x.val_lt
  have ly := y.val_lt
  have cond : x.val+x.val < N ↔ y.val+y.val < N := by simpa using half
  apply ZMod.val_injective
  by_cases small : x.val+x.val < N
  · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (cond.mp small)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (show N ≤ x.val+x.val by omega),
        Nat.mod_eq_sub_mod (show N ≤ y.val+y.val by omega),
        Nat.mod_eq_of_lt (show x.val+x.val-N < N by omega),
        Nat.mod_eq_of_lt (show y.val+y.val-N < N by omega)] at h
    omega

theorem Board.two_differences (board : Board A) {X Y : ι → ZMod N}
    (hx : ∀ i ∈ s, X i ∈ A) (hy : ∀ i ∈ s, Y i ∈ A)
    (hne : ∀ i ∈ s, X i ≠ Y i)
    (inj : ∀ i ∈ s, ∀ j ∈ s, X i = X j → Y i = Y j → i = j)
    (diff : ∀ i ∈ s, (X i-Y i)+(X i-Y i) = z) : s.card ≤ 2 := by
  let f (i : ι) := decide ((X i-Y i).val+(X i-Y i).val < N)
  have hf : Set.InjOn f (↑s : Set ι) := by
    intro i hi j hj same
    have eq := double_half_inj ((diff i hi).trans (diff j hj).symm) same
    have pair := board.difference (hx i hi) (hy i hi) (hx j hj) (hy j hj)
      (hne i hi) (hne j hj) eq
    exact inj i hi j hj pair.1 pair.2
  simpa using card_le_card_of_injOn (s:=s) (t:=(univ : Finset Bool)) f
    (fun _ _ => mem_univ _) hf

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Charging.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {Ω ι : Type*} [Fintype Ω]

theorem prob_split (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => E ω ∧ ¬ F ω) = prob E := by
  unfold prob
  rw [← mean_add]
  congr 1
  funext ω
  by_cases h : F ω <;> simp [h]

theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]

theorem prob_mult {s : Finset ι} {F : ι → Ω → Prop} (E : Ω → Prop) {k : ℕ}
    (cap : ∀ ω, ∀ t ⊆ s, (∀ i ∈ t, F i ω) → t.card ≤ k) :
    ∑ i ∈ s, prob (fun ω => F i ω ∧ E ω) ≤ (k:ℚ) * prob E := by
  classical
  unfold prob
  rw [← mean_sum, ← mean_mul]
  apply mean_mono
  intro ω
  by_cases h : E ω
  · simp only [h, and_true, ind_true, mul_one]
    rw [sum_ind_eq]
    exact_mod_cast cap ω _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  · simp [h]

end

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {P Q : ι → Finset α}

def Covered (s : Finset ι) (P Q : ι → Finset α) (σ : Ranking α) : Prop :=
  ∃ i ∈ s, Sep σ (P i) (Q i)

def slack (s : Finset ι) (P Q : ι → Finset α) : ℚ :=
  1 - ∑ i ∈ s, cost (P i).card (Q i).card

theorem slack_eq (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    slack s P Q = prob (fun σ => ¬ Covered s P Q σ) := by
  have split := prob_split (fun _ => True) (Covered s P Q)
  simp only [true_and,prob_true] at split
  have eq : prob (Covered s P Q) = ∑ i ∈ s, cost (P i).card (Q i).card := by
    rw [prob_partition (E:=Covered s P Q) s (fun i σ => Sep σ (P i) (Q i)) (fun _ => Iff.rfl) hc.unique_sep]
    exact sum_congr rfl fun i hi => prob_sep _ _ (hd i hi)
  unfold slack
  rw [← eq, ← split]
  ring

theorem uncovered_bound (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    {k : ℕ} (cap : ∀ σ, ∀ u ⊆ t, (∀ i ∈ u, Inverted σ (P i) (Q i)) → u.card ≤ k) :
    ∑ i ∈ t, prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) ≤
      (k : ℚ) * slack s P Q := by
  rw [slack_eq hd hc]
  exact prob_mult _ cap

theorem image_covered {i : ι} {x y : α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    (hi : i ∈ s) (hx : x ∈ P i) (hy : y ∈ Q i)
    {c : ℚ} (cn : 0 ≤ c)
    (cap : ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      interleave (P i).card (Q i).card (P j \ (P i ∪ Q i)).card (Q j \ (P i ∪ Q i)).card ≤ c) :
    prob (fun σ => Image σ (P i) (Q i) x y ∧ Covered s P Q σ) ≤
      prob (fun σ => Image σ (P i) (Q i) x y) * c := by
  classical
  let U := P i ∪ Q i
  let T := s.filter (fun j => Fits (P i) (Q i) x y (P j) (Q j))
  have sub : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have ext := fits_crossing (hd i hi) hx hy (hc.mono sub) fit
  have budget := bollobas (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) ext
  let E (σ : Ranking α) := Image σ (P i) (Q i) x y
  calc
    _ ≤ ∑ j ∈ T, prob (fun σ => E σ ∧ Sep σ (P j) (Q j)) := by
      apply prob_le_sum
      rintro σ ⟨img,j,hj,sep⟩
      have ne : i ≠ j := by
        intro eq
        subst j
        exact lt_asymm img.mid (sep x hx y hy)
      have good := (Gap.mk (hd i hi) hx hy img).fits_sep (hd j hj)
        (hc j hj i hi ne.symm) (hc i hi j hj ne) sep
      exact ⟨j,mem_filter.mpr ⟨hj,good⟩,img,sep⟩
    _ ≤ ∑ j ∈ T, prob E * c * cost (P j \ U).card (Q j \ U).card := by
      apply sum_le_sum
      intro j hj
      have f := fit j hj
      exact (prob_image_sep_le (hd i hi) hx hy (hd j (sub hj)) f.pinL f.pinR).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cap j (sub hj) f) (prob_nonneg E)) (cost_pos _ _).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (prob_nonneg E) cn) budget

theorem image_inverted_split {L R : Finset α} (d : Disjoint L R)
    (E : Ranking α → Prop) :
    prob (fun σ => Inverted σ L R ∧ E σ) =
      ∑ x ∈ L, ∑ y ∈ R, prob (fun σ => Image σ L R x y ∧ E σ) := by
  let F (x : α) (σ : Ranking α) := ∃ y ∈ R, Image σ L R x y ∧ E σ
  have left : prob (fun σ => Inverted σ L R ∧ E σ) = ∑ x ∈ L, prob (F x) := by
    apply prob_partition
    · intro σ
      constructor
      · rintro ⟨⟨x,hx,y,hy,h⟩,u⟩
        exact ⟨x,hx,y,hy,h,u⟩
      · rintro ⟨x,hx,y,hy,h,u⟩
        exact ⟨⟨x,hx,y,hy,h⟩,u⟩
    · rintro σ x hx u hu ⟨y,hy,h,_⟩ ⟨v,hv,h',_⟩
      exact (h.pins h' hx hy hu hv d).1
  rw [left]
  apply sum_congr rfl
  intro x hx
  exact prob_partition R (fun y σ => Image σ L R x y ∧ E σ) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.1.pins h'.1 hx hy hx hv d).2)


theorem one_image_charge {i : ι} (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (hc : Crossing s P Q) (hi : i ∈ s)
    (exception : α → α → Prop) {c : ℚ} (cn : 0 ≤ c)
    (a : interleave (P i).card (Q i).card 1 0 ≤ c)
    (b : interleave (P i).card (Q i).card 0 1 ≤ c)
    (ex : ∀ x ∈ P i, ∀ y ∈ Q i, ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0 → exception x y) :
    (((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y)) *
        ((cost (P i).card (Q i).card / ((P i).card * ((Q i).card:ℚ))) * (1-c)) ≤
      prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
  have count : ((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y) =
      ∑ x ∈ P i, ∑ y ∈ Q i, (1 - ind (exception x y)) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [image_inverted_split (hd i hi) (fun σ => ¬ Covered s P Q σ),count,sum_mul]
  apply sum_le_sum
  intro x hx
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  by_cases bad : exception x y
  · rw [ind_true bad,sub_self,zero_mul]
    exact prob_nonneg _
  · rw [ind_false bad,sub_zero,one_mul,← prob_image (hd i hi) hx hy]
    have cap := image_covered hd hc hi hx hy cn (by
      intro j hj f
      apply interleave_bound cn a b
      exact Nat.one_le_iff_ne_zero.mpr (fun zero => bad (ex _ hx _ hy _ hj f zero)))
    have eq := prob_split (fun σ => Image σ (P i) (Q i) x y) (Covered s P Q)
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Swaps.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] {L R : Finset α} {x y : α}

theorem block_undo (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    block (block L x y) y x = L := by
  have hn := disjoint_right.mp hd hy
  rw [block,block,erase_insert (by simp [hn]),insert_erase hx]

theorem block_endpoint (hd : Disjoint L R) {v : α} (hy : y ∈ R)
    (h : y ∈ block L x v) : y = v := by
  rcases mem_block_iff.mp h with e | ⟨_,h'⟩
  · exact e
  · exact False.elim (disjoint_left.mp hd h' hy)

def ExactSwap (L R U V : Finset α) (x y : α) : Prop :=
  U = block L x y ∧ V = block R y x

theorem ExactSwap.symm {U V : Finset α} (h : ExactSwap L R U V x y)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    ExactSwap U V L R y x := by
  rw [h.1,h.2]
  exact ⟨(block_undo hd hx hy).symm,(block_undo hd.symm hy hx).symm⟩

theorem ExactSwap.unique {U V : Finset α} {u v : α} (h : ExactSwap L R U V x y)
    (g : ExactSwap L R U V u v) (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    x = u ∧ y = v := by
  have h1 : x ∈ block R v u := by rw [← g.2,h.2]; exact mem_block _ _ _
  have h2 : y ∈ block L u v := by rw [← g.1,h.1]; exact mem_block _ _ _
  exact ⟨block_endpoint hd.symm hx h1,block_endpoint hd hy h2⟩

omit [DecidableEq α] in
theorem sum_pairs (P Q : Finset α) (f : α → α → Prop)
    [DecidablePred (fun a : α × α => f a.1 a.2)] :
    (∑ x ∈ P, ∑ y ∈ Q, ind (f x y)) =
      (((P ×ˢ Q).filter (fun a => f a.1 a.2) : Finset (α × α)).card : ℚ) := by
  classical
  rw [← sum_ind_eq,sum_product]

theorem swap_uniqueness_count (hd : Disjoint L R) (U V : Finset α) :
    ∑ x ∈ L, ∑ y ∈ R, ind (ExactSwap L R U V x y) ≤
      ind (∃ x ∈ L, ∃ y ∈ R, ExactSwap L R U V x y) := by
  classical
  by_cases e : ∃ x ∈ L, ∃ y ∈ R, ExactSwap L R U V x y
  · rw [ind_true e, sum_pairs]
    norm_cast
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hab,h⟩ := mem_filter.mp ha
    have pair := ExactSwap.unique h (mem_filter.mp hb).2 hd (mem_product.mp hab).1
      (mem_product.mp hab).2
    exact Prod.ext pair.1 pair.2
  · rw [ind_false e]
    apply le_of_eq
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
      ind_false (fun h => e ⟨x,hx,y,hy,h⟩)

section Cyclic
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Board.swaps_at_most_two (board : Board A)
    {L R : Finset (ZMod N)} (hl : L ⊆ A) (hr : R ⊆ A) (hd : Disjoint L R)
    (z : ZMod N) :
    ∑ x ∈ L, ∑ y ∈ R, ind (disp (block L x y) (block R y x) = z) ≤ 2 := by
  classical
  rw [sum_pairs]
  norm_cast
  apply board.two_differences (X:=Prod.fst) (Y:=Prod.snd) (z:=disp L R-z)
  · exact fun _ hi => hl (mem_product.mp (mem_filter.mp hi).1).1
  · exact fun _ hi => hr (mem_product.mp (mem_filter.mp hi).1).2
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy)
  · exact fun _ _ _ _ a b => Prod.ext a b
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    rw [disp_block hd hx hy] at eq
    rw [← eq]
    abel

theorem Fixed.reverse_swaps (h : Fixed A s P Q z) (board : Board A)
    (L R : Finset (ZMod N)) :
    ∑ i ∈ s, ind (∃ x ∈ P i, ∃ y ∈ Q i, ExactSwap (P i) (Q i) L R x y) ≤ 2 := by
  classical
  let T := s.filter (fun i => ∃ x ∈ P i, ∃ y ∈ Q i, ExactSwap (P i) (Q i) L R x y)
  rw [sum_ind_eq]
  norm_cast
  change T.card ≤ 2
  have good (i : ι) (hi : i ∈ T) :
      ∃ x y, x ∈ P i ∧ y ∈ Q i ∧ ExactSwap (P i) (Q i) L R x y := by
    obtain ⟨x,hx,y,hy,eq⟩ := (mem_filter.mp hi).2
    exact ⟨x,y,hx,hy,eq⟩
  choose! X Y good using good
  have sub : T ⊆ s := filter_subset _ _
  apply board.two_differences (X:=X) (Y:=Y) (z:=z-disp L R)
  · exact fun _ hi => h.pos _ (sub hi) (good _ hi).1
  · exact fun _ hi => h.neg _ (sub hi) (good _ hi).2.1
  · intro i hi eq
    exact disjoint_left.mp (h.disj _ (sub hi)) (good _ hi).1 (eq.symm ▸ (good _ hi).2.1)
  · intro i hi j hj a b
    obtain ⟨x,y,e⟩ := good i hi
    obtain ⟨u,v,f⟩ := good j hj
    have ei := e.symm (h.disj i (sub hi)) x y
    have ej := f.symm (h.disj j (sub hj)) u v
    exact h.inj i (sub hi) j (sub hj)
      (by rw [ei.1,ej.1,a,b]) (by rw [ei.2,ej.2,a,b])
  · intro i hi
    obtain ⟨x,y,e⟩ := good i hi
    rw [e.1,e.2,disp_block (h.disj _ (sub hi)) x y,h.shift _ (sub hi)]
    abel

theorem Fixed.exceptions (h : Fixed A s P Q z) (board : Board A)
    (t : Finset ι) :
    ∑ i ∈ s, ∑ x ∈ P i, ∑ y ∈ Q i,
      ind (∃ j ∈ t, ExactSwap (P i) (Q i) (P j) (Q j) x y) ≤ (t.card : ℚ) * 2 := by
  classical
  let F (i j : ι) (x y : ZMod N) := ExactSwap (P i) (Q i) (P j) (Q j) x y
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, ind (∃ x ∈ P i, ∃ y ∈ Q i, F i j x y) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ t, ind (F i j x y) := by
          apply sum_le_sum
          intro x hx
          apply sum_le_sum
          intro y hy
          by_cases e : ∃ j ∈ t, F i j x y
          · obtain ⟨j,hj,hf⟩ := e
            exact (ind_mono (fun _ => hf)).trans (single_le_sum (f:=fun a => ind (F i a x y))
              (fun _ _ => ind_nonneg _) hj)
          · exact (ind_false e).le.trans (sum_nonneg (fun _ _ => ind_nonneg _))
        _ = ∑ j ∈ t, ∑ x ∈ P i, ∑ y ∈ Q i, ind (F i j x y) := by
          simp_rw [sum_comm (s:=Q i) (t:=t)]
          rw [sum_comm]
        _ ≤ _ := sum_le_sum fun j _ => swap_uniqueness_count (h.disj _ hi) (P j) (Q j)
    _ ≤ _ := by
      rw [sum_comm]
      have c := sum_le_sum (s:=t) (fun j _ => h.reverse_swaps board (P j) (Q j))
      rw [sum_const,nsmul_eq_mul] at c
      exact c

end Cyclic
end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Small.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

def small22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card = 2 ∧ (Q i).card = 2)

theorem basic22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
    (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
    5/16 * (1 - slack s P Q) + ((small22 s P Q).card : ℚ) / 96 := by
  unfold slack small22
  rw [sub_sub_cancel, ← sum_ind_eq,mul_sum,sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases e : (P i).card = 2 ∧ (Q i).card = 2
  · rw [ind_true e, e.1, e.2]
    norm_num [mass,cost,Nat.choose]
  · rw [ind_false e,zero_div,add_zero,← ratio_mul_cost]
    exact mul_le_mul_of_nonneg_right (ratio_four_except (large i hi) e) (cost_pos _ _).le



theorem mass_s4 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (hm : Fixed A t P Q z) (ht : t ⊆ small22 s P Q) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      5/16 + (((small22 s P Q).card:ℚ) - t.card)/64 := by
  classical
  let V := small22 s P Q \ t
  have sub (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).1
  have pos (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).2.1
  have neg (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).2.2
  have upper := uncovered_bound (t:=t) (k:=2) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound22 board (fun i hi => pos i (hu hi))
      (fun i hi => neg i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := ∃ j ∈ V, ExactSwap (P i) (Q i) (P j) (Q j) x y
  let B (i : ι) := ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y)
  have lower (i : ι) (hi : i ∈ t) :
      (4 - B i) * (1/60) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (empty : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have u := card_le_card (f.internal empty).1
      have v := card_le_card (f.internal empty).2
      have d := hm.disj i hi
      rw [block_card d hx hy,pos i hi] at u
      rw [block_card d.symm hy hx,neg i hi] at v
      have sum := large j hj
      have a : (P j).card = 2 := by omega
      have b : (Q j).card = 2 := by omega
      have pair := f.exact_of_size d hx hy empty (by rw [pos i hi,a]) (by rw [neg i hi,b])
      refine ⟨j,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,a,b⟩,?_⟩,pair⟩
      intro hj'
      apply board.no_exact_swap (hm.pos i hi) (hm.neg i hi) d hx hy
      rw [← pair.1,← pair.2,hm.shift i hi,hm.shift j hj']
    have ch := one_image_charge h.disj hc (sub i hi) (bad i) (c:=3/5) (by norm_num)
      (by rw [pos i hi, neg i hi]; norm_num [interleave,Nat.choose])
      (by rw [pos i hi, neg i hi]; norm_num [interleave,Nat.choose]) exc
    rw [pos i hi, neg i hi] at ch
    unfold B
    norm_num [cost,Nat.choose] at ch
    exact ch
  have low := sum_le_sum lower
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at low
  have high : ∑ i ∈ t, B i ≤ (V.card : ℚ)*2 := hm.exceptions board V
  have vs : (V.card : ℚ) = (small22 s P Q).card - (t.card:ℚ) := by
    unfold V
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]
  rw [vs] at high
  have mid := low.trans upper
  push_cast at mid
  linarith [basic22 s P Q large]

theorem Fixed.balanced_medium (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 5/16 := by
  have ht : small22 s P Q ⊆ s := filter_subset _ _
  have bound := mass_s4 h.toRows board (h.crossing_of_balanced board.valid bal) (fun i hi => by
    have := big i hi
    have := bal i hi
    omega) (h.mono ht) (Subset.refl _)
  simpa using bound

theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

theorem Fixed.balanced_strict (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (hz : z ≠ 0) :
    ∑ i ∈ s, mass (P i).card (Q i).card < 1/3 := by
  classical
  induction s using Finset.strongInductionOn generalizing P Q z with
  | _ s ih =>
    by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
    · exact lt_of_le_of_lt (h.balanced_medium board bal big) (by norm_num)
    push Not at big
    obtain ⟨i,hi,lt⟩ := big
    have one : (P i).card = 1 := by
      by_contra no
      have zero : (P i).card = 0 := by omega
      have qzero := (bal i hi).symm.trans zero
      apply hz
      rw [← h.shift i hi,card_eq_zero.mp zero,card_eq_zero.mp qzero]
      simp [disp]
    have two := (bal i hi).symm.trans one
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    obtain ⟨y,hy⟩ := card_eq_one.mp two
    have neq : x ≠ y := by simpa [hx,hy] using h.disj i hi
    have pos := h.pos i hi (show x ∈ P i by simp [hx])
    have neg := h.neg i hi (show y ∈ Q i by simp [hy])
    have newz : z - disp {y} {x} ≠ 0 := by
      intro e
      rw [← h.shift i hi,hx,hy] at e
      simp only [disp] at e
      have d : x - y = y - x := by simpa using sub_eq_zero.mp e
      exact neq (board.double _ pos _ neg (sub_eq_sub_iff_add_eq_add.mp d))
    have cross := h.crossing_of_balanced board.valid bal
    have sub := erase_subset i s
    have lp (j : ι) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ P j := by
      obtain ⟨a,ha,hy'⟩ := cross j (sub hj) i hi (mem_erase.mp hj).1
      have : a = y := by simpa [hy] using hy'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have lq (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ Q j := by
      obtain ⟨a,hx',ha⟩ := cross i hi j (sub hj) (mem_erase.mp hj).1.symm
      have : a = x := by simpa [hx] using hx'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have res := ih _ (erase_ssubset hi) ((h.mono sub).strip lp lq) (by
      intro j hj
      rw [card_sdiff_of_subset (lp j hj),card_sdiff_of_subset (lq j hj),
        bal j (sub hj),card_singleton,card_singleton]) newz
    rw [← add_sum_erase s _ hi,one,two,sum_mass_strip lp lq,card_singleton,card_singleton]
    rw [show mass 1 1 = 1/4 by norm_num [mass]]
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Imbalance.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

private theorem adjacent_binom (q : ℕ) :
    (2*q+4).choose (q+1) ≤ 4 * (2*q+2).choose q := by
  have a := Nat.add_one_mul_choose_eq (2*q+3) q
  have b := Nat.choose_mul_succ_eq (2*q+2) q
  rw [show 2*q+2+1-q = q+3 by omega] at b
  have pos : 0 < (q+1)*(q+3) := by positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (2*q+4) * ((2*q+2).choose q * (2*q+3)) := by
      rw [← mul_assoc, ← a, mul_assoc (2*q+4), ← b]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((2*q+2).choose q)
        (show (2*q+4)*(2*q+3) ≤ 4*((q+1)*(q+3)) by nlinarith)
      convert h using 1 <;> ring

private theorem ratio_boundary (q : ℕ) :
    4 * (2*q+2).choose q ≤ 2^(2*q+2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 2*(q+1)+2 = 2*q+2+2 by omega, pow_add]
    calc
      _ ≤ 4 * (4 * (2*q+2).choose q) := Nat.mul_le_mul_left _ (adjacent_binom q)
      _ ≤ _ := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left 4 ih

theorem ratio_imbalance {p q : ℕ} (h : q+2 ≤ p) : ratio p q ≤ 1/4 := by
  have bound : 4 * (p+q).choose q ≤ 2^(p+q) := by
    induction p, h using Nat.le_induction with
    | base =>
      rw [show q+2+q = 2*q+2 by omega]
      exact ratio_boundary q
    | succ p hp ih =>
      rw [show p.succ+q = p+q+1 by omega, pow_succ]
      have a := Nat.choose_mul_succ_eq (p+q) q
      rw [show p+q+1-q = p+1 by omega] at a
      have step : (p+q+1).choose q ≤ (p+q).choose q * 2 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
        rw [← a, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (Nat.mul_le_mul_left 4 step).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 2 ih)
  unfold ratio
  rw [Nat.choose_symm_add]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 4)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast bound

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalCuts.Orientation.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (cross : Crossing s P Q)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    Crossing s P (fun i => Q i \ H) := by
  intro i hi j hj ne
  obtain ⟨x,hx,hx'⟩ := cross i hi j hj ne
  exact ⟨x,hx,mem_sdiff.mpr ⟨hx',fun h => disjoint_left.mp (hd i hi) hx (fixed i hi h)⟩⟩

lemma mass_strip_negative {ι : Type*} {s : Finset ι} {P Q : ι → Finset (ZMod M)}
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ Q i) :
    ∑ i ∈ s, mass (P i).card (Q i).card =
      1 / 2^H.card * ∑ i ∈ s, mass (P i).card ((Q i)\H).card := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simpa only [add_zero, card_sdiff_add_card_eq_card (fixed i hi), mass, zero_add]
    using mass_remove (P i).card ((Q i)\H).card 0 H.card

end
end FormalCuts
end

-- Adapted from FormalCuts.Average.lean
section
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def rowBound : ℚ := 67 / 256
def slope : ℚ := 1/3 - rowBound


end
end FormalCuts
end

-- Adapted from FormalExchange.Data.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def step (c b : ZMod M) : ZMod M := b+b-c

def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A

def triangles (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  (domain A c).filter fun b =>
    step c b ∈ domain A c ∧ step c (step c b) ∈ domain A c ∧
    step c (step c (step c b)) = b ∧ step c b ≠ b

def matchType (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if matched A b a then 0
  else if (fullAt A b a 1 1).Nonempty then 1
  else if (fullAt A b a 2 1).Nonempty then 2 else -1

def helpTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty then -2
  else (helpCount A b a : ℤ)

def classTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ × ℤ :=
  (matchType A b a,helpTag A b a)

def ordered (A : Finset (ZMod M)) : Finset (ZMod M × ZMod M) :=
  (A ×ˢ A).filter fun i => i.2 ≠ i.1

def classPairs (A : Finset (ZMod M)) (m j : ℤ) : Finset (ZMod M × ZMod M) :=
  (ordered A).filter fun i => classTag A i.1 i.2 = (m,j)

def classP (A : Finset (ZMod M)) (m j : ℤ) : ℝ :=
  (classPairs A m j).card / (2 * (pairs A.card : ℝ))

def classMass (A : Finset (ZMod M)) (m j : ℤ) (t r : ℕ) : ℝ :=
  if 2 ≤ r then
    (∑ i ∈ classPairs A m j, ((fullAt A i.1 i.2 t r).card : ℝ)) /
      (2 * (pairs A.card : ℝ) * 4^r)
  else 0

def triFreq [NeZero M] (A : Finset (ZMod M)) : ℝ :=
  (∑ c : ZMod M, if (domain A c).card = 5 then ((triangles A c).card : ℝ) else 0) /
    (pairs A.card : ℝ)

def profile [NeZero M] (A : Finset (ZMod M)) : Var → ℝ
  | .p m j => classP A m j
  | .mass m j t r => classMass A m j t r
  | .tri => triFreq A
  | .exchange t r => exchangeMass A t r
  | _ => 0

lemma mem_ordered {i : ZMod M × ZMod M} :
    i ∈ ordered A ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 := by
  simp only [ordered,mem_filter,mem_product,mem_erase]
  tauto

lemma mem_classPairs {i : ZMod M × ZMod M} {m j : ℤ} :
    i ∈ classPairs A m j ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 ∧ classTag A i.1 i.2 = (m,j) := by
  rw [classPairs,mem_filter,mem_ordered,and_assoc]

lemma sum_ordered {K : Type*} [AddCommMonoid K] (A : Finset (ZMod M)) (f : ZMod M → ZMod M → K) :
    (∑ i ∈ ordered A, f i.1 i.2) = overPairs A f := by
  rw [ordered,sum_filter,sum_product,overPairs]
  refine sum_congr rfl fun b _ => ?_
  have eq : A.erase b = A.filter (fun a => a ≠ b) := by ext a; simp [and_comm]
  rw [eq,sum_filter]

end
end FormalExchange
end

-- Adapted from FormalExchange.Full.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Inventory (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def higher (A : Finset (ZMod M)) (b a : ZMod M) : Finset (Inventory M) :=
  (full A b a).filter fun i => 2 ≤ i.1.card

lemma mem_higher {i : Inventory M} :
    i ∈ higher A b a ↔ FullRow A b a i.1 i.2 ∧ 2 ≤ i.1.card := by
  rw [higher,mem_filter,mem_full]

lemma full_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (full A b a) Prod.fst Prod.snd ((a+a)-(b+b)) where
  pos _ hi := (mem_full.mp hi).pos
  neg _ hi := (mem_full.mp hi).neg
  disj _ hi := (mem_full.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b+b)]
    exact (mem_full.mp hi).eq

lemma full_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (full A b a) Prod.fst Prod.snd :=
  (full_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_full.mp hi).balanced)

lemma higher_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (higher A b a) Prod.fst Prod.snd ((a+a)-(b+b)) :=
  (full_fixed A b a).mono (filter_subset ..)

lemma higher_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (higher A b a) Prod.fst Prod.snd :=
  (full_cross hv b a).mono (filter_subset ..)

lemma proper_full (h : ProperRow A b a P Q) : FullRow A b a P Q :=
  ⟨h.pos.sub,h.neg.sub,h.disj,h.equal⟩

lemma proper_type (h : ProperRow A b a P Q) : rowType b a P Q = 0 := by
  simp [rowType,h.pos.out_b,h.neg.out_a]

lemma type_zero (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (t : rowType b a P Q = 0) : ProperRow A b a P Q := by
  have hp : b ∉ P := by intro k; simp [rowType,k] at t
  have hq : a ∉ Q := by intro k; simp [rowType,k] at t
  have uni : UniqueSums A := unique_of_valid hv
  exact ⟨⟨h.pos,hp,h.out_a uni hb ha⟩,⟨h.neg,h.out_b uni hb ha,hq⟩,h.disj,h.equal⟩


lemma full_forces (hv : Research.Modulus.Valid A) (h : FullRow A b a P Q)
    (miss : a ∉ Q) : helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss'
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg).cons haA).cons huA) ?_ (Supported.of_sub h.pos) ?_ ?_
  · simp [Multiset.nodup_cons,hua,miss,miss',Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq

lemma full_unique (board : Board A) {i j : Inventory M}
    (hi : i ∈ full A b a) (hj : j ∈ full A b a)
    (ri : i.1.card = 1) (rj : j.1.card = 1) : i = j := by
  have h := mem_full.mp hi
  have g := mem_full.mp hj
  have eq := ((full_fixed A b a).shift i hi).trans ((full_fixed A b a).shift j hj).symm
  obtain ⟨hp,hq⟩ := board.singleton_unique h.pos h.neg g.pos g.neg h.disj g.disj
    ri (h.balanced.symm.trans ri) rj (g.balanced.symm.trans rj) eq
  exact Prod.ext hp hq

lemma single_uniq_type (board : Board A) {t r : ℕ}
    (h : (fullAt A b a t 1).Nonempty) (g : (fullAt A b a r 1).Nonempty) : t = r := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  obtain ⟨hi,ti,ri⟩ := mem_fullAt.mp hi
  obtain ⟨hj,tj,rj⟩ := mem_fullAt.mp hj
  obtain rfl := full_unique board (i:=i) (j:=j) (mem_full.mpr hi) (mem_full.mpr hj) ri rj
  exact ti.symm.trans tj

lemma full_match_iff (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A) :
    (fullAt A b a 0 1).Nonempty ↔ matched A b a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨h,t,k⟩ := mem_fullAt.mp hi
    have row := type_zero hv hb ha h t
    obtain ⟨x,hx⟩ := card_eq_one.mp k
    obtain ⟨y,hy⟩ := card_eq_one.mp (h.balanced.symm.trans k)
    rw [hx,hy] at row
    exact ⟨x,y,row⟩
  · rintro ⟨x,y,h⟩
    exact ⟨({x},{y}), mem_fullAt.mpr ⟨proper_full h, proper_type h,card_singleton x⟩⟩

lemma matchType_zero : matchType A b a = 0 ↔ matched A b a := by
  unfold matchType
  split_ifs <;> simp_all

lemma matchType_full (board : Board A) (hb : b ∈ A) (ha : a ∈ A) {t : ℕ}
    (ht : (fullAt A b a t 1).Nonempty) : matchType A b a = t := by
  have bound : t ≤ 2 := by
    obtain ⟨i,hi⟩ := ht
    rw [← (mem_fullAt.mp hi).2.1]
    exact rowType_le ..
  unfold matchType
  rw [← full_match_iff board.valid hb ha]
  split_ifs with h0 h1 h2
  · exact_mod_cast single_uniq_type board h0 ht
  · exact_mod_cast single_uniq_type board h1 ht
  · exact_mod_cast single_uniq_type board h2 ht
  · interval_cases t <;> contradiction

lemma single_type_match (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (r : P.card = 1) : matchType A b a = rowType b a P Q :=
  matchType_full board hb ha (t:=rowType b a P Q)
    ⟨(P,Q),mem_fullAt.mpr ⟨h,rfl,r⟩⟩

lemma full_if_matchType (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    {t : ℕ} (ht : matchType A b a = t) : (fullAt A b a t 1).Nonempty := by
  unfold matchType at ht
  rw [← full_match_iff hv hb ha] at ht
  split_ifs at ht with h k l
  · have : t = 0 := by omega
    rwa [this]
  · have : t = 1 := by omega
    rwa [this]
  · have : t = 2 := by omega
    rwa [this]

lemma fullAt_flip {i : Inventory M} {t r : ℕ} (h : i ∈ fullAt A b a t r) :
    i.swap ∈ fullAt A a b t r := by
  obtain ⟨h,t',r'⟩ := mem_fullAt.mp h
  exact mem_fullAt.mpr ⟨h.symm,(rowType_symm ..).symm.trans t',h.balanced.symm.trans r'⟩

lemma fullAt_nonempty_flip {t r : ℕ} :
    (fullAt A b a t r).Nonempty ↔ (fullAt A a b t r).Nonempty := by
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i.swap,fullAt_flip hi⟩

lemma matchType_swap : matchType A b a = matchType A a b := by
  unfold matchType
  simp only [matched_flip (A:=A) (b:=b) (a:=a),fullAt_nonempty_flip (A:=A) (b:=b) (a:=a)]

lemma helpTag_swap : helpTag A b a = helpTag A a b := by
  simp only [helpTag, and_comm, helpCount_swap A b a]

lemma classTag_swap : classTag A b a = classTag A a b := by
  rw [classTag,classTag,matchType_swap,helpTag_swap]

lemma singleton_reversed (hv : Research.Modulus.Valid A)
    (h : FullRow A b a {u} {v}) {i : Inventory M} (hi : i ∈ higher A b a) :
    u ∈ i.2 ∧ v ∈ i.1 := by
  have g : ({u},{v}) ∈ full A b a := mem_full.mpr h
  have hl := (mem_higher.mp hi).2
  have k := (mem_filter.mp hi).1
  have ne : i ≠ ({u},{v}) := by rintro rfl; simp at hl
  obtain ⟨x,hx,hx'⟩ := full_cross hv b a i k _ g ne
  obtain ⟨y,hy,hy'⟩ := full_cross hv b a _ g i k ne.symm
  exact ⟨mem_singleton.mp hy ▸ hy',mem_singleton.mp hx' ▸ hx⟩

lemma higher_matchType (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : (higher A b a).Nonempty) : matchType A b a ≤ 0 := by
  by_contra! hpos
  have hm := full_if_matchType board.valid hb ha (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨⟨P,Q⟩,hp⟩ := hm
  obtain ⟨hp,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at hp
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from r)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (hp.balanced.symm.trans r)
  obtain ⟨i,hi⟩ := h
  have g := (mem_higher.mp hi).1
  obtain ⟨hu,hv⟩ := singleton_reversed board.valid hp hi
  have bne : b ≠ u := fun e => g.out_b (unique_of_valid board.valid) hb ha (e.symm ▸ hu)
  have ane : a ≠ v := fun e => g.out_a (unique_of_valid board.valid) hb ha (e.symm ▸ hv)
  rw [single_type_match board hb ha hp r] at hpos
  simp [rowType,bne,ane] at hpos

end
end FormalExchange
end

-- Adapted from FormalExchange.Arrows.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def center (b a : ZMod M) := b+b-a

@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel

@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

lemma domain_input (hb : b ∈ A) (ha : a ∈ A) : b ∈ domain A (center b a) :=
  mem_domain.mpr ⟨hb,by rwa [step_center]⟩

lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2

lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega

def others (A : Finset (ZMod M)) (b a : ZMod M) :=
  ((domain A (center b a)).erase b).erase a

def otherInputs (A : Finset (ZMod M)) (b a : ZMod M) :=
  (others A b a).filter (fun x => step (center b a) x ≠ b)

lemma mem_others : c ∈ others A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A := by
  rw [others, mem_erase,mem_erase,mem_domain]

lemma mem_otherInputs : c ∈ otherInputs A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A ∧ step (center b a) c ≠ b := by
  simp only [otherInputs,mem_filter,mem_others,and_assoc]

lemma properRow_single (hu : u ∈ A) (ha : a ∈ A)
    (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (ua : u ≠ a)
    (eq : b+b+u = c+c+a) : ProperRow A b c {u} {a} := by
  refine ⟨⟨singleton_subset_iff.mpr hu,by simp [ub.symm],by simp [uc.symm]⟩,
    ⟨singleton_subset_iff.mpr ha,by simp [ab.symm],by simp [ac.symm]⟩,
    by simp [ua], dblStamp_iff.mpr ⟨by simp,by simpa using eq⟩⟩

lemma helper_image (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpers A b a = (otherInputs A b a).image (step (center b a)) := by
  obtain ⟨ab,ha⟩ := mem_erase.mp ha
  ext u
  constructor
  · intro hu
    obtain ⟨c,hc,h⟩ := helper_iff.mp hu
    obtain ⟨hua,_,ub,_,_,ac,_⟩ := single_data h
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    have e : step (center b a) c = u := by
      unfold step center
      linear_combination - single_eq h
    exact mem_image.mpr ⟨c,mem_otherInputs.mpr
      ⟨ac.symm,cb,hc,by rwa [e],by rwa [e]⟩,e⟩
  · intro hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨ca,cb,hc,hu,ub⟩ := mem_otherInputs.mp hc
    have uc : step (center b a) c ≠ c := by
      intro h
      have e : c = center b a := by unfold step at h; linear_combination h
      exact center_out board hb ha ab (e ▸ hc)
    have ua : step (center b a) c ≠ a := fun e =>
      cb (step_inj board hc hb (e.trans (step_center b a).symm))
    exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨cb,hc⟩,
      properRow_single hu ha ub uc ab ca.symm ua (by unfold step center; abel)⟩

theorem helper_card (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card = (otherInputs A b a).card := by
  rw [helper_image board hb ha]
  apply card_image_of_injOn
  intro c hc d hd e
  exact step_inj board (mem_otherInputs.mp hc).2.2.1 (mem_otherInputs.mp hd).2.2.1 e

lemma helper_size (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card + 1 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have sub : otherInputs A b a ⊆ (domain A (center b a)).erase b :=
    (filter_subset ..).trans (erase_subset ..)
  exact (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
    (card_erase_add_one (domain_input hb (mem_erase.mp ha).2))

lemma helper_followed (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (f : a ∈ domain A (center b a)) :
    (helpers A b a).card + 2 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have h := card_le_card (show otherInputs A b a ⊆ others A b a from filter_subset ..)
  have st := card_erase_add_one (domain_input hb (mem_erase.mp ha).2)
  have ht := card_erase_add_one (mem_erase.mpr ⟨(mem_erase.mp ha).1,f⟩)
  unfold others at h
  omega


end
end FormalExchange
end

-- Adapted from FormalExchange.Classes.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def SixBound (A : Finset (ZMod M)) : Prop := ∀ c, (domain A c).card ≤ 6

lemma both_helpers (hv : Research.Modulus.Valid A)
    (hu : (helpers A b a).Nonempty) (hv' : (helpers A a b).Nonempty) :
    (helpers A b a).card = 1 ∧ (helpers A a b).card = 1 := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv'
  have ex : helpers A b a = {x} := by
    refine Subset.antisymm (fun _ hz => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hx)
    exact (shared_helper hv hz hy).trans (shared_helper hv hx hy).symm
  have ey : helpers A a b = {y} := by
    refine Subset.antisymm (fun _ hz => mem_singleton.mpr ?_) (singleton_subset_iff.mpr hy)
    exact (shared_helper hv hx hz).symm.trans (shared_helper hv hx hy)
  simp [ex,ey]

lemma tag_abs (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    (helpTag A b a).natAbs = helpCount A b a := by
  unfold helpTag
  split_ifs with h
  · obtain ⟨k,l⟩ := both_helpers hv h.1 h.2
    rw [helpCount,k,l]
    rfl
  · rfl

lemma tag_good (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    helpTag A b a = (helpCount A b a : ℤ) := by
  rcases proper_one_sided hv h with he | he <;> simp [helpTag,he]

lemma tag_positive {j : ℤ} (hj : helpTag A b a = j) (pos : 1 ≤ j) :
    ((helpers A b a).card = j.toNat ∧ helpers A a b = ∅) ∨
    ((helpers A a b).card = j.toNat ∧ helpers A b a = ∅) := by
  unfold helpTag at hj
  split_ifs at hj with h
  · omega
  push Not at h
  unfold helpCount at hj
  by_cases u : (helpers A b a).Nonempty
  · have g := h u
    rw [g,card_empty] at hj
    exact .inl ⟨by omega,g⟩
  · have g := not_nonempty_iff_eq_empty.mp u
    rw [g,card_empty] at hj
    exact .inr ⟨by omega,g⟩

lemma tag_unmatched (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpTag A b a = -2 ∨ (0 ≤ helpTag A b a ∧ helpTag A b a ≤ 5) := by
  by_cases neg : (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty
  · left; simp [helpTag,neg]
  right
  have ab := (mem_erase.mp ha).1
  have ha' := (mem_erase.mp ha).2
  have g := (helper_size board hb ha).trans (six _)
  have f := (helper_size board ha' (mem_erase.mpr ⟨ab.symm,hb⟩)).trans (six _)
  rw [helpTag,if_neg neg,helpCount]
  by_cases h : (helpers A b a).Nonempty
  · have e := not_nonempty_iff_eq_empty.mp (fun h' => neg ⟨h,h'⟩)
    rw [e,card_empty]; omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega

lemma tag_matched (hv : Research.Modulus.Valid A) (m : matched A b a) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 1 := by
  obtain ⟨u,v,h⟩ := m
  have g := card_le_card (helper_forced hv h)
  have f := card_le_card (helper_forced hv h.symm)
  simp only [card_singleton] at g f
  rw [tag_good hv h,helpCount]
  rcases proper_one_sided hv h with he | he <;> rw [he,card_empty] <;> omega

lemma type_one_orientation (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 1) :
    (∃ u, FullRow A b a {u} {a} ∧ u ≠ b) ∨
    (∃ u, FullRow A a b {u} {b} ∧ u ≠ a) := by
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType hv hb ha (t:=1) m
  obtain ⟨h,t,k⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from k)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (h.balanced.symm.trans k)
  change rowType b a {u} {v} = 1 at t
  by_cases bu : b = u
  · subst u
    exact .inr ⟨v,h.symm, by intro e; subst v; simp [rowType] at t⟩
  have va : v = a := by
    by_contra vne
    simp [rowType, bu,Ne.symm vne] at t
  subst v
  exact .inl ⟨u,h,Ne.symm bu⟩

lemma type_one_follow {x : ZMod M} (h : FullRow A b a {x} {a}) :
    step (center b a) a = x := by
  have e : b+b+x = a+a+a := by simpa using h.eq
  unfold step center
  linear_combination - e

lemma tag_one_oriented (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b)
    (h : FullRow A b a {u} {a}) (ne : u ≠ b) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 4 := by
  have f := type_one_follow h
  have ha' := (mem_erase.mp ha).2
  have follow : a ∈ domain A (center b a) :=
    mem_domain.mpr ⟨ha', f.symm ▸ h.pos (mem_singleton_self u)⟩
  have g := (helper_followed board hb ha follow).trans (six _)
  have rev := full_forces board.valid h.symm (by simpa using ne.symm)
  by_cases h' : (helpers A a b).Nonempty
  · obtain ⟨x,hx⟩ := h'
    have hx' := mem_singleton.mp (rev hx)
    subst x
    have e : helpers A b a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain rfl := shared_helper board.valid hy hx
      rw [helper_image board hb ha] at hy
      obtain ⟨c,hc,ey⟩ := mem_image.mp hy
      have hh := mem_otherInputs.mp hc
      exact hh.1 (step_inj board hh.2.2.1 ha' (ey.trans f.symm))
    have r := card_le_card rev
    simp only [card_singleton] at r
    simp [helpTag,e,helpCount]
    omega
  · simp [helpTag,not_nonempty_iff_eq_empty.mp h',helpCount]
    omega

lemma tag_type_one (board : Board A) (six : SixBound A)
    (hb : b ∈ A) (ha : a ∈ A.erase b) (m : matchType A b a = 1) :
    0 ≤ helpTag A b a ∧ helpTag A b a ≤ 4 := by
  obtain ⟨ab,ha'⟩ := mem_erase.mp ha
  rcases type_one_orientation board.valid hb ha' m with ⟨u,h,ne⟩ | ⟨u,h,ne⟩
  · exact tag_one_oriented board six hb ha h ne
  · rw [helpTag_swap]
    exact tag_one_oriented board six ha' (mem_erase.mpr ⟨ab.symm,hb⟩) h ne

lemma type_two_eq (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 2) : b+b+b = a+a+a := by
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType hv hb ha (t:=2) m
  obtain ⟨h,t,k⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at h
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from k)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (h.balanced.symm.trans k)
  change rowType b a {u} {v} = 2 at t
  have bu : b = u := by by_contra e; simp [rowType,e] at t; split_ifs at t; omega
  have av : a = v := by by_contra e; simp [rowType,e] at t; split_ifs at t; omega
  subst u v
  simpa using h.eq

lemma type_two_flip (hb : b ∈ A) (e : b+b+b = a+a+a) (h : u ∈ helpers A b a) :
    u ∈ helpers A a b := by
  obtain ⟨c,hc,g⟩ := helper_iff.mp h
  obtain ⟨hu,_,ub,uc,ab,ac,ua⟩ := single_data g
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨ac.symm,hc⟩,
    properRow_single hu hb ua uc ab.symm cb.symm ub (by linear_combination single_eq g - e)⟩

lemma tag_type_two (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (m : matchType A b a = 2) : helpTag A b a = -2 ∨ helpTag A b a = 0 := by
  have eq := type_two_eq hv hb ha m
  have same : helpers A b a = helpers A a b :=
    Subset.antisymm (fun _ hx => type_two_flip hb eq hx) (fun _ hx => type_two_flip ha eq.symm hx)
  by_cases h : (helpers A a b).Nonempty
  · simp [helpTag,same,h]
  · simp [helpTag,helpCount,same,not_nonempty_iff_eq_empty.mp h]

lemma match_cases (A : Finset (ZMod M)) (b a : ZMod M) :
    matchType A b a = -1 ∨ matchType A b a = 0 ∨ matchType A b a = 1 ∨ matchType A b a = 2 := by
  unfold matchType
  split_ifs <;> simp

theorem classes_cover (board : Board A) (six : SixBound A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    classTag A b a ∈ classes := by
  rw [classTag]
  rcases match_cases A b a with h|h|h|h
  · rw [h]
    rcases tag_unmatched board six hb ha with e|⟨l,u⟩
    · rw [e]; decide
    · interval_cases helpTag A b a <;> decide
  · rw [h]
    obtain ⟨l,u⟩ := tag_matched board.valid (matchType_zero.mp h)
    interval_cases helpTag A b a <;> decide
  · rw [h]
    obtain ⟨l,u⟩ := tag_type_one board six hb ha h
    interval_cases helpTag A b a <;> decide
  · rw [h]
    rcases tag_type_two board.valid hb (mem_erase.mp ha).2 h with e|e <;> rw [e] <;> decide

end
end FormalExchange
end

-- Adapted from FormalLayers.ExchangeProfile.lean
section
namespace FormalLayers
open Finset
noncomputable section

def higherRanks (n : ℕ) (m j : ℤ) : Finset (ℕ × ℕ) :=
  ((ranks n).filter (fun z => decide (massAllowed m j z.1 z.2))).toFinset


def frac (x : Var → ℝ) (m j : ℤ) := x (.p m j)
def unmatched (x : Var → ℝ) (j : ℤ) := frac x (-1) j
def singleMatch (x : Var → ℝ) (j : ℤ) := frac x 1 j


def weightedMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ z ∈ higherRanks n m j, f z.1 z.2 * x (.mass m j z.1 z.2)

def higherMass (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun _ _ => 1)

def properPart (n : ℕ) (x : Var → ℝ) (m j : ℤ) :=
  weightedMass n x m j (fun t _ => if t = 0 then 1 else 0)

def countAt (n : ℕ) (x : Var → ℝ) (m j : ℤ) (i : ℕ) :=
  weightedMass n x m j (fun _ r => if r = i then 4^i else 0)

def helperLimit (j : ℤ) : ℝ := if j = 1 then 9/64 else 1/2^(j.toNat+2)

def sepWeight (m : ℤ) (t r : ℕ) : ℝ :=
  let η := if m = 0 then 1 else 0
  (4 : ℝ)^r / (Nat.choose (2*r-t-2*η) (r-η-(if t = 2 then 1 else 0)) : ℝ)

def I4' (x : Var → ℝ) :=
  unmatched x 3 - singleMatch x 3 + 2*(singleMatch x 2 - x .tri)

def I5 (x : Var → ℝ) :=
  unmatched x 4 - singleMatch x 4 + 2*singleMatch x 3 + x .tri

def I6 (x : Var → ℝ) :=
  unmatched x 5 + 2*singleMatch x 4

def H6 (n : ℕ) (x : Var → ℝ) := (pairs n : ℝ)*I6 x / 6

def rankValue (n : ℕ) (x : Var → ℝ) (t r : ℕ) : ℝ :=
  if r = 1 then
    ∑ c ∈ classes.toFinset, if c.1 = (t : ℤ) then frac x c.1 c.2 / 4 else 0
  else
    ∑ c ∈ higherClasses.toFinset,
      if (t,r) ∈ higherRanks n c.1 c.2 then x (.mass c.1 c.2 t r) else 0

def inUnit (z : ℝ) : Prop := 0 ≤ z ∧ z ≤ 1

structure ExchangeProfile (n : ℕ) (x : Var → ℝ) : Prop where
  fracBounds : ∀ m j, inUnit (x (.p m j))
  massBounds : ∀ m j t r, inUnit (x (.mass m j t r))
  exchangeBounds : ∀ t r, inUnit (x (.exchange t r))
  triBounds : inUnit (x .tri)
  rank : ∀ t r, (t,r) ∈ ranks n → x (.exchange t r) = rankValue n x t r
  
  total : (∑ c ∈ classes.toFinset, frac x c.1 c.2) = 1
  helpers : (∑ c ∈ classes.toFinset, (c.2.natAbs : ℝ)*frac x c.1 c.2) =
    2 * (∑ c ∈ classes.toFinset, if c.1 = 0 then frac x c.1 c.2 else 0)
  orderThree : (pairs n : ℝ) * (frac x 2 (-2) + frac x 2 0) ≤ 1
  
  separation : ∀ m j, (m,j) ∈ higherClasses →
    weightedMass n x m j (sepWeight m) ≤ frac x m j
  
  matchTwo : ∀ j, (0,j) ∈ higherClasses → countAt n x 0 j 2 ≤ frac x 0 j
  matchThree : ∀ j, (0,j) ∈ higherClasses →
    countAt n x 0 j 3 + 2*countAt n x 0 j 2 ≤ (3-(j:ℝ))*frac x 0 j
  matchMass : ∀ j, (0,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x 0 j ≤ (67/256+e)/4*frac x 0 j - e*countAt n x 0 j 3/4 +
      (1/12-67/1024)*countAt n x 0 j 2
  
  missingTwo : ∀ j, (-1,j) ∈ higherClasses →
    countAt n x (-1) j 2 ≤ (if 3 ≤ j then 2 else 3)*unmatched x j
  missingMass : ∀ j, (-1,j) ∈ higherClasses → ∀ e : ℝ, e = 0 ∨ e = 3/512 →
    higherMass n x (-1) j ≤ (67/256+e)*unmatched x j - e*countAt n x (-1) j 2
  properLimit : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    properPart n x (-1) j ≤ helperLimit j * unmatched x j
  properSep : ∀ j, (-1,j) ∈ higherClasses → 1 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0) ≤ unmatched x j
  endpoints : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    weightedMass n x (-1) j (fun t r =>
      if t = 2 ∨ r < j.toNat then 1 else 0) ≤ 9/64 * unmatched x j
  joint : ∀ j, (-1,j) ∈ higherClasses → 2 ≤ j →
    higherMass n x (-1) j ≤ (9/64 + helperLimit j)*unmatched x j
  
  siblings : 2*countAt n x 0 1 2 ≤ frac x 0 1 + frac x 1 1 + 2/(pairs n : ℝ)
  
  triangle : x .tri ≤ singleMatch x 2
  isolated : 2*x .tri ≤ 3*(unmatched x 4-singleMatch x 4)
  last : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    2^(j+2)*properPart n x (-1) j ≤
      unmatched x j - singleMatch x j + (if j = 2 then x .tri else 0)
  
  domain : (∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0) ≤ (n:ℝ)/(pairs n : ℝ)
  five : I5 x ≤ (5:ℝ)*↑(n/5)/(pairs n : ℝ)
  six : I6 x ≤ (6:ℝ)*↑(n/6)/(pairs n : ℝ)
  together : n ≤ 13 → (pairs n : ℝ)*(I5 x/5 + I6 x/6) ≤ (↑(n/5):ℝ)
  
  small : n ≤ 7 → 3*(unmatched x 4-singleMatch x 4) - 2*x .tri + singleMatch x 3 ≤ 0
  noneSix : n ≤ 9 → I6 x ≤ 0
  oneSix : n ≤ 14 → H6 n x ≤ 1
  excludeFive : n ≤ 12 →
    (pairs n : ℝ)*I5 x/5 + ↑(n/5)*H6 n x ≤ (↑(n/5):ℝ)
  pathMin : 10 ≤ n → n ≤ 12 → (12-(n:ℝ))*H6 n x ≤ (pairs n : ℝ)*singleMatch x 4
  pathMax : 10 ≤ n → n ≤ 12 → (pairs n : ℝ)*singleMatch x 4 ≤ 2*H6 n x
  four : n = 10 → (pairs n : ℝ)*I4' x + 8*H6 n x ≤ 8
  three : n = 10 → (pairs n : ℝ)*unmatched x 2 + 27*H6 n x ≤ 30

end
end FormalLayers
end

-- Adapted from FormalExchange.Ranks.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma rank_membership {n t r : ℕ} :
    (t,r) ∈ ranks n ↔ t ≤ 2 ∧ 1 ≤ r ∧ 2*r+2 ≤ n+t := by
  simp only [ranks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t',ht,r',hr,rfl,rfl⟩
    rw [List.mem_range'_1] at hr
    omega
  · rintro ⟨ht,hr,k⟩
    refine ⟨t,by omega,r,?_,rfl,rfl⟩
    rw [List.mem_range'_1]
    omega

lemma higherRank_iff {n t r : ℕ} {m j : ℤ} :
    (t,r) ∈ higherRanks n m j ↔ (t,r) ∈ ranks n ∧ massAllowed m j t r := by
  rw [higherRanks,List.mem_toFinset,List.mem_filter,decide_eq_true_iff]

lemma higherClass_iff {m j : ℤ} :
    (m,j) ∈ higherClasses ↔ (m,j) ∈ classes ∧ m ≤ 0 := by
  rw [higherClasses,List.mem_filter,decide_eq_true_iff]

lemma proper_matching_forces_none (board : Board A)
    (h : ProperRow A b a P Q) (hi : 2 ≤ P.card) (m : matched A b a) :
    helpers A b a = ∅ ∧ helpers A a b = ∅ := by
  obtain ⟨u,v,k⟩ := m
  have hc : (P,Q) ∈ higher A b a := mem_higher.mpr ⟨proper_full h,hi⟩
  obtain ⟨uq,vp⟩ := singleton_reversed board.valid (proper_full k) hc
  constructor
  · apply eq_empty_of_forall_notMem
    intro x hx
    have e := mem_singleton.mp (helper_forced board.valid k hx)
    subst x
    exact disjoint_left.mp h.disj vp (helper_forced board.valid h hx)
  · apply eq_empty_of_forall_notMem
    intro x hx
    have e := mem_singleton.mp (helper_forced board.valid k.symm hx)
    subst x
    exact disjoint_left.mp h.disj (helper_forced board.valid h.symm hx) uq

lemma proper_tag_limit (hv : Research.Modulus.Valid A) (h : ProperRow A b a P Q) :
    (helpTag A b a).toNat ≤ P.card := by
  rw [tag_good hv h,Int.toNat_natCast,helpCount]
  rcases proper_one_sided hv h with e|e
  · rw [e,card_empty,zero_add]
    exact card_le_card (helper_forced hv h.symm)
  · rw [e,card_empty,add_zero,h.balanced]
    exact card_le_card (helper_forced hv h)

lemma support_higher (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    {i : Inventory M} (h : i ∈ higher A b a) :
    (rowType b a i.1 i.2, i.1.card) ∈ higherRanks A.card (matchType A b a) (helpTag A b a) := by
  obtain ⟨ab,ha'⟩ := mem_erase.mp ha
  obtain ⟨hr,hi⟩ := mem_higher.mp h
  refine higherRank_iff.mpr ⟨rank_membership.mpr
    ⟨rowType_le ..,by omega,hr.size (unique_of_valid board.valid) hb ha' ab⟩,hi,?_⟩
  by_cases t : rowType b a i.1 i.2 = 0
  · have g := type_zero board.valid hb ha' hr t
    have e := tag_good board.valid g
    refine .inr ⟨by omega,proper_tag_limit board.valid g,?_⟩
    rintro ⟨m,j⟩
    obtain ⟨k,l⟩ := proper_matching_forces_none board g hi (matchType_zero.mp m)
    simp [e,helpCount,k,l] at j
  · exact .inl t

lemma class_tag_eq {p : ZMod M × ZMod M} {m j : ℤ} (h : p ∈ classPairs A m j) :
    matchType A p.1 p.2 = m ∧ helpTag A p.1 p.2 = j := by
  simpa only [classTag,Prod.mk.injEq] using (mem_classPairs.mp h).2.2

lemma class_rank (board : Board A) {m j : ℤ} {p : ZMod M × ZMod M}
    (h : p ∈ classPairs A m j) {i : Inventory M} (hi : i ∈ higher A p.1 p.2) :
    (rowType p.1 p.2 i.1 i.2,i.1.card) ∈ higherRanks A.card m j := by
  obtain ⟨l,k⟩ := class_tag_eq h
  obtain ⟨hb,ha,_⟩ := mem_classPairs.mp h
  rw [← l,← k]
  exact support_higher board hb ha hi

lemma class_higher (board : Board A) (six : SixBound A)
    {m j : ℤ} {p : ZMod M × ZMod M} (h : p ∈ classPairs A m j)
    (hi : (higher A p.1 p.2).Nonempty) : (m,j) ∈ higherClasses := by
  obtain ⟨l,k⟩ := class_tag_eq h
  obtain ⟨hb,ha,tag⟩ := mem_classPairs.mp h
  exact higherClass_iff.mpr ⟨tag ▸ classes_cover board six hb ha,
    l ▸ higher_matchType board hb (mem_erase.mp ha).2 hi⟩

lemma highAt (b a : ZMod M) (A : Finset (ZMod M)) {t r : ℕ} (hr : 2 ≤ r) :
    (higher A b a).filter (fun i => (rowType b a i.1 i.2,i.1.card) = (t,r)) =
      fullAt A b a t r := by
  ext i
  rw [mem_filter,mem_higher,mem_fullAt, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

lemma rank_allowed {n t r : ℕ} {m j : ℤ} (h : (t,r) ∈ higherRanks n m j) : 2 ≤ r :=
  (higherRank_iff.mp h).2.1

end
end FormalExchange
end

-- Adapted from FormalExchange.Weights.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {m j : ℤ}

lemma ordered_card (A : Finset (ZMod M)) : (ordered A).card = 2 * pairs A.card := by
  calc
    _ = ∑ _i ∈ ordered A, 1 := by simp
    _ = overPairs A (fun _ _ => (1:ℕ)) := sum_ordered A (fun _ _ => (1:ℕ))
    _ = A.card * (A.card-1) := by
      unfold overPairs
      calc
        _ = ∑ _b ∈ A, (A.card-1) := by
          refine sum_congr rfl fun b hb => ?_
          simp [card_erase_of_mem hb]
        _ = _ := by simp
    _ = _ := by
      rw [pairs_eq]
      cases A.card with
      | zero => norm_num
      | succ n => simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n 1

lemma pairs_positive {n : ℕ} (size : 2 ≤ n) : 0 < (pairs n : ℝ) := by
  rw [pairs_eq]
  exact_mod_cast Nat.choose_pos size

def classAvg (A : Finset (ZMod M)) (m j : ℤ) (f : ZMod M → ZMod M → ℝ) : ℝ :=
  (∑ p ∈ classPairs A m j, f p.1 p.2) / (2 * (pairs A.card : ℝ))

def rowWeight (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) : ℝ :=
  ∑ i ∈ higher A b a, f (rowType b a i.1 i.2) i.1.card / 4^i.1.card

lemma avg_le {f g : ZMod M → ZMod M → ℝ}
    (h : ∀ b ∈ A, ∀ a ∈ A.erase b, classTag A b a = (m,j) → f b a ≤ g b a) :
    classAvg A m j f ≤ classAvg A m j g := by
  unfold classAvg
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro p hp
  obtain ⟨hb,ha,t⟩ := mem_classPairs.mp hp
  exact h _ hb _ ha t

lemma avg_const [NeZero M] (A : Finset (ZMod M)) (m j : ℤ) (c : ℝ) :
    classAvg A m j (fun _ _ => c) = c * frac (profile A) m j := by
  change _ = c * classP A m j
  rw [classAvg,sum_const,nsmul_eq_mul,classP]
  ring

lemma avg_add (A : Finset (ZMod M)) (m j : ℤ) (f g : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => f b a + g b a) = classAvg A m j f + classAvg A m j g := by
  simp only [classAvg,sum_add_distrib,add_div]

lemma avg_sub (A : Finset (ZMod M)) (m j : ℤ) (f g : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => f b a - g b a) = classAvg A m j f - classAvg A m j g := by
  simp only [classAvg,sum_sub_distrib,sub_div]

lemma avg_mul (A : Finset (ZMod M)) (m j : ℤ) (c : ℝ) (f : ZMod M → ZMod M → ℝ) :
    classAvg A m j (fun b a => c*f b a) = c * classAvg A m j f := by
  simp only [classAvg,← mul_sum, mul_div_assoc]

lemma row_weight_collapse (board : Board A) {p : ZMod M × ZMod M}
    (hp : p ∈ classPairs A m j) (f : ℕ → ℕ → ℝ) :
    rowWeight A f p.1 p.2 =
      ∑ z ∈ higherRanks A.card m j,
        (fullAt A p.1 p.2 z.1 z.2).card * (f z.1 z.2 / 4^z.2) := by
  let g (i : Inventory M) := (rowType p.1 p.2 i.1 i.2,i.1.card)
  have covers : ∀ i ∈ higher A p.1 p.2, g i ∈ higherRanks A.card m j :=
    fun _ hi => class_rank board hp hi
  unfold rowWeight
  rw [← sum_fiberwise_of_maps_to covers]
  refine sum_congr rfl ?_
  rintro ⟨t,r⟩ hz
  have he : (higher A p.1 p.2).filter (fun i => g i = (t,r)) = fullAt A p.1 p.2 t r :=
    highAt _ _ _ (rank_allowed hz)
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨_,et,er⟩ := mem_fullAt.mp hi
  simp only [et,er]

theorem weighted_identity [NeZero M] (board : Board A) (m j : ℤ) (f : ℕ → ℕ → ℝ) :
    weightedMass A.card (profile A) m j f = classAvg A m j (rowWeight A f) := by
  let X := classPairs A m j
  let R := higherRanks A.card m j
  let D := 2 * (pairs A.card : ℝ)
  let c (p : ZMod M × ZMod M) (z : ℕ × ℕ) := ((fullAt A p.1 p.2 z.1 z.2).card : ℝ)
  calc
    _ = (∑ z ∈ R, ∑ p ∈ X, c p z * (f z.1 z.2 / 4^z.2)) / D := by
      rw [sum_div]
      refine sum_congr rfl fun z hz => ?_
      change f z.1 z.2 * classMass A m j z.1 z.2 = _
      rw [classMass,if_pos (rank_allowed hz), ← sum_mul]
      change f z.1 z.2 * ((∑ p ∈ X, c p z) / (D * 4^z.2)) = _
      ring
    _ = _ := by
      rw [sum_comm]
      unfold classAvg
      exact congrArg (fun x => x/D) (sum_congr rfl fun _ hp => (row_weight_collapse board hp f).symm)

def rankRows (A : Finset (ZMod M)) (b a : ZMod M) (k : ℕ) :=
  (higher A b a).filter (fun i => i.1.card = k)

lemma rowWeight_count (A : Finset (ZMod M)) (k : ℕ) :
    rowWeight A (fun _ r => if r = k then 4^k else 0) =
      fun b a => ((rankRows A b a k).card : ℝ) := by
  funext b a
  calc
    _ = ∑ i ∈ higher A b a, if i.1.card = k then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.1.card = k
      · simp [h]
      · simp [h]
    _ = _ := by rw [← sum_filter,rankRows]; simp

lemma count_identity [NeZero M] (board : Board A) (m j : ℤ) (k : ℕ) :
    countAt A.card (profile A) m j k =
    classAvg A m j (fun b a => ((rankRows A b a k).card : ℝ)) := by
  rw [countAt, weighted_identity board, rowWeight_count]

def totalHigh (A : Finset (ZMod M)) := rowWeight A (fun _ _ => 1)
def properHigh (A : Finset (ZMod M)) := rowWeight A (fun t _ => if t = 0 then 1 else 0)

lemma mass_identity [NeZero M] (board : Board A) (m j : ℤ) :
    higherMass A.card (profile A) m j = classAvg A m j (totalHigh A) :=
  weighted_identity board m j _

lemma proper_identity [NeZero M] (board : Board A) (m j : ℤ) :
    properPart A.card (profile A) m j = classAvg A m j (properHigh A) :=
  weighted_identity board m j _

end
end FormalExchange
end

-- Adapted from FormalExchange.Separation.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {m j : ℤ}

lemma crossing_cost [NeZero M] {ι : Type*} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    (∑ i ∈ s, 1 / (((P i).card + (Q i).card).choose (P i).card : ℝ)) ≤ 1 := by
  have k := (Rat.cast_le (K:=ℝ)).mpr (bollobas hd h)
  simpa [Research.Modulus.SignedRows.cost] using k

lemma sep_number (p q f g r h t : ℕ) (hp : p + h + f = r) (hq : q + h + g = r)
    (lf : f ≤ 1) (lg : g ≤ 1) (ht : t = f+g) :
    Nat.choose (2*r-t-2*h) (r-h-(if t = 2 then 1 else 0)) = (p+q).choose p := by
  have he : 2*r-t-2*h = p+q := by omega
  have k : r-h-(if t = 2 then 1 else 0) = p ∨ r-h-(if t = 2 then 1 else 0) = q := by
    split_ifs <;> omega
  rw [he]
  rcases k with k|k
  · rw [k]
  · rw [k,Nat.choose_symm_add]

lemma card_strip {H : Finset (ZMod M)}
    (sub : H ⊆ P) (miss : b ∉ H) :
    ((P\H).erase b).card + H.card + (if b ∈ P then 1 else 0) = P.card := by
  have h := card_sdiff_add_card_eq_card sub
  split_ifs with k
  · have g := card_erase_add_one (mem_sdiff.mpr ⟨k,miss⟩)
    omega
  · rw [erase_eq_of_notMem (fun g => k (mem_sdiff.mp g).1),add_zero]
    exact h

lemma sep_cost (P Q H K : Finset (ZMod M)) (b a : ZMod M) (m : ℤ)
    (bal : P.card = Q.card) (pos : H ⊆ P) (neg : K ⊆ Q)
    (hb : b ∉ H) (ha : a ∉ K) (h : H.card = if m = 0 then 1 else 0) (k : K.card = H.card) :
    sepWeight m (rowType b a P Q) P.card / 4^P.card =
      1 / (((((P\H).erase b).card + ((Q\K).erase a).card).choose ((P\H).erase b).card) : ℝ) := by
  have hp := card_strip pos hb
  have hq := card_strip neg ha
  rw [k, ← bal] at hq
  have g := sep_number _ _ _ _ _ _ (rowType b a P Q) hp hq
    (by split_ifs <;> omega) (by split_ifs <;> omega) rfl
  rw [h] at g
  unfold sepWeight
  dsimp only
  rw [g]
  have nn : (4:ℝ)^P.card ≠ 0 := by positivity
  rw [div_right_comm,div_self nn]

lemma sep_stripped [NeZero M] (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (H K : Finset (ZMod M)) (m : ℤ)
    (out : b ∉ H) (out' : a ∉ K) (h : H.card = if m = 0 then 1 else 0) (k : K.card = H.card)
    (pos : ∀ i ∈ higher A b a, H ⊆ i.1) (neg : ∀ i ∈ higher A b a, K ⊆ i.2) :
    rowWeight A (sepWeight m) b a ≤ 1 := by
  let T := higher A b a
  let P (i : Inventory M) := (i.1\H).erase b
  let Q (i : Inventory M) := (i.2\K).erase a
  have hd : ∀ i ∈ T, Disjoint (P i) (Q i) := by
    intro i hi
    exact (mem_higher.mp hi).1.disj.mono ((erase_subset ..).trans sdiff_subset)
      ((erase_subset ..).trans sdiff_subset)
  have hc : Crossing T P Q := by
    intro i hi j hj ne
    obtain ⟨x,hx,hx'⟩ := higher_cross hv b a i hi j hj ne
    have g := (mem_higher.mp hi).1
    have f := (mem_higher.mp hj).1
    have xb : x ≠ b := fun e => f.out_b (unique_of_valid hv) hb ha (e ▸ hx')
    have xa : x ≠ a := fun e => g.out_a (unique_of_valid hv) hb ha (e ▸ hx)
    have h1 : x ∉ H := fun t => disjoint_left.mp f.disj (pos j hj t) hx'
    have h2 : x ∉ K := fun t => disjoint_left.mp g.disj hx (neg i hi t)
    exact ⟨x,mem_erase.mpr ⟨xb,mem_sdiff.mpr ⟨hx,h1⟩⟩,
      mem_erase.mpr ⟨xa,mem_sdiff.mpr ⟨hx',h2⟩⟩⟩
  apply le_trans (le_of_eq _) (crossing_cost hd hc)
  exact sum_congr rfl fun i hi => sep_cost i.1 i.2 H K b a m (mem_higher.mp hi).1.balanced
    (pos i hi) (neg i hi) out out' h k

lemma sep_at_pair [NeZero M] (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (tag : matchType A b a = m) : rowWeight A (sepWeight m) b a ≤ 1 := by
  by_cases z : m = 0
  · obtain ⟨x,y,g⟩ := matchType_zero.mp (tag.trans z)
    refine sep_stripped hv hb ha {y} {x} m g.neg.out_b g.pos.out_a (by simp [z])
      (by simp) ?_ ?_
    · exact fun _ hi => singleton_subset_iff.mpr (singleton_reversed hv (proper_full g) hi).2
    · exact fun _ hi => singleton_subset_iff.mpr (singleton_reversed hv (proper_full g) hi).1
  · exact sep_stripped hv hb ha ∅ ∅ m (notMem_empty _) (notMem_empty _) (by simp [z])
      rfl (fun _ _ => empty_subset _) (fun _ _ => empty_subset _)

theorem separation [NeZero M] (board : Board A) (m j : ℤ) :
    weightedMass A.card (profile A) m j (sepWeight m) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _),← avg_const]
  apply avg_le
  intro b hb a ha h
  exact sep_at_pair board.valid hb (mem_erase.mp ha).2 (congrArg Prod.fst h)

end
end FormalExchange
end

-- Adapted from FormalExchange.Totals.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {m j : ℤ}

omit [NeZero M] in
lemma sum_by_class {K : Type*} [AddCommMonoid K]
    (board : Board A) (six : SixBound A) (f : ZMod M → ZMod M → K) :
    (∑ z ∈ classes.toFinset, ∑ p ∈ classPairs A z.1 z.2, f p.1 p.2) = overPairs A f := by
  let g (p : ZMod M × ZMod M) := classTag A p.1 p.2
  have covers : ∀ p ∈ ordered A, g p ∈ classes.toFinset := by
    intro p hp
    obtain ⟨hb,ha⟩ := mem_ordered.mp hp
    exact List.mem_toFinset.mpr (classes_cover board six hb ha)
  exact (sum_fiberwise_of_maps_to covers (fun p => f p.1 p.2)).trans (sum_ordered A f)

lemma on_classes (board : Board A) (six : SixBound A) (f : ℤ → ℤ → ℝ) :
    (∑ z ∈ classes.toFinset, f z.1 z.2 * frac (profile A) z.1 z.2) =
      (overPairs A (fun b a => f (matchType A b a) (helpTag A b a))) / (2 * (pairs A.card : ℝ)) := by
  rw [← sum_by_class board six,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg_const,classAvg]
  refine congrArg (fun y => y / (2 * (pairs A.card : ℝ))) ?_
  exact sum_congr rfl fun p hp => by
    obtain ⟨e,g⟩ := class_tag_eq hp
    rw [e,g]

theorem fraction_total (board : Board A) (six : SixBound A) (size : 2 ≤ A.card) :
    (∑ z ∈ classes.toFinset, frac (profile A) z.1 z.2) = 1 := by
  have g := on_classes board six (fun _ _ => 1)
  simp only [one_mul] at g
  rw [g,← sum_ordered,sum_const,nsmul_eq_mul, mul_one,ordered_card,Nat.cast_mul,Nat.cast_ofNat]
  have h := pairs_positive size
  exact div_self (by positivity)

omit [NeZero M] in
lemma helper_total_real (board : Board A) :
    overPairs A (fun b a => ((helpTag A b a).natAbs:ℝ)) =
    2 * overPairs A (fun b a => if matchType A b a = 0 then (1:ℝ) else 0) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (helper_balance board)
  unfold overPairs matchWeight at h
  have hi (p : Prop) [Decidable p] : ((if p then (1:ℚ) else 0 : ℚ):ℝ) = if p then 1 else 0 := by
    split_ifs <;> norm_num
  push_cast at h
  simp only [hi] at h
  simpa only [overPairs,tag_abs board.valid,matchType_zero] using h

theorem fraction_helpers (board : Board A) (six : SixBound A) :
    (∑ z ∈ classes.toFinset, (z.2.natAbs:ℝ) * frac (profile A) z.1 z.2) =
    2 * (∑ z ∈ classes.toFinset, if z.1 = 0 then frac (profile A) z.1 z.2 else 0) := by
  have m := on_classes board six (fun i _ => if i = 0 then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at m
  rw [m,on_classes board six (fun _ j => (j.natAbs:ℝ)),helper_total_real board,mul_div_assoc]

lemma classP_unit (A : Finset (ZMod M)) (m j : ℤ) :
    inUnit (frac (profile A) m j) := by
  change inUnit (classP A m j)
  unfold classP inUnit
  have h := card_le_card (show classPairs A m j ⊆ ordered A from filter_subset ..)
  rw [ordered_card] at h
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast h

omit [NeZero M] in
lemma mass_balanced (p q : ℕ) (h : p = q) : mass p q = 1 / 4^p := by
  subst q
  rw [mass,pow_add, ← mul_pow]
  norm_num

lemma at_count (hv : Research.Modulus.Valid A) (b a : ZMod M) (t r : ℕ) :
    ((fullAt A b a t r).card : ℝ) ≤ 4^r := by
  let R := fullAt A b a t r
  have sub : R ⊆ full A b a := filter_subset ..
  have h : (∑ i ∈ R, mass i.1.card i.2.card) ≤ 1 := by
    refine mass_bound (fun _ hi => (mem_full.mp (sub hi)).disj)
      ((full_cross hv b a).mono sub) zero_le_one ?_
    intro i hi
    by_cases h : 1 ≤ i.1.card + i.2.card
    · exact (ratio_one h).trans (by norm_num)
    have e : i.1.card = 0 := by omega
    have d : i.2.card = 0 := by omega
    simp [e,d,ratio]
  have same (i : Inventory M) (hi : i ∈ R) : mass i.1.card i.2.card = 1 / 4^r := by
    obtain ⟨k,_,hr⟩ := mem_fullAt.mp hi
    rw [mass_balanced _ _ k.balanced,hr]
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

lemma sum_count {X : Finset (ZMod M × ZMod M)} (hv : Research.Modulus.Valid A)
    (sub : X ⊆ ordered A) (t r : ℕ) :
    (∑ p ∈ X, ((fullAt A p.1 p.2 t r).card : ℝ)) ≤ 2 * (pairs A.card : ℝ) * 4^r := by
  calc
    _ ≤ ∑ _p ∈ X, (4:ℝ)^r := sum_le_sum fun _ _ => at_count hv _ _ _ _
    _ = (X.card:ℝ) * 4^r := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := (card_le_card sub).trans_eq (ordered_card A)
      exact_mod_cast h

lemma classMass_unit (hv : Research.Modulus.Valid A) (m j : ℤ) (t r : ℕ) :
    inUnit (classMass A m j t r) := by
  unfold classMass inUnit
  split_ifs
  · exact ⟨by positivity,div_le_one_of_le₀ (sum_count hv (filter_subset ..) t r) (by positivity)⟩
  · norm_num

lemma exchangeMass_unit (hv : Research.Modulus.Valid A) (t r : ℕ) :
    inUnit (exchangeMass A t r) := by
  have h := sum_count hv (Subset.refl (ordered A)) t r
  rw [sum_ordered A (fun b a => ((fullAt A b a t r).card : ℝ))] at h
  unfold exchangeMass inUnit fullCount
  push_cast
  exact ⟨by positivity,div_le_one_of_le₀ h (by positivity)⟩

end
end FormalExchange
end

-- Adapted from FormalRows.Gain.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem mass_comm (p q : ℕ) : mass p q = mass q p := by
  unfold mass
  rw [Nat.add_comm]



theorem charge23 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (hp : ∀ i ∈ s, 2 ≤ (P i).card) (hq : ∀ i ∈ s, 3 ≤ (Q i).card)
    (hm : Fixed A t P Q z) (sub : t ⊆ s)
    (tp : ∀ i ∈ t, (P i).card = 2) (tq : ∀ i ∈ t, (Q i).card = 3)
    (d : ∀ j ∈ s, (P j).card = 2 → (Q j).card = 3 →
      disp (P j) (Q j) = z ∨ disp (P j) (Q j) = z') :
    (t.card : ℚ) * (if z' = z then 1/90 else 1/135) ≤ slack s P Q := by
  have upper := uncovered_bound (t:=t) (k:=3) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound23 board (fun i hi => tp i (hu hi))
      (fun i hi => tq i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := disp (block (P i) x y) (block (Q i) y x) = z'
  have lower (i : ι) (hi : i ∈ t) :
      3 * (if z' = z then 1/90 else 1/135) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (e : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have disj := hm.disj _ hi
      have pair := f.exact_of_size disj hx hy e ((tp _ hi).le.trans (hp _ hj))
        ((tq _ hi).le.trans (hq _ hj))
      have dj := d j hj (by rw [pair.1,block_card disj hx hy,tp _ hi])
        (by rw [pair.2,block_card disj.symm hy hx,tq _ hi])
      rw [pair.1,pair.2] at dj
      exact dj.resolve_left (fun u => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
        disj hx hy (u.trans (hm.shift i hi).symm))
    have ch := one_image_charge h.disj hc (sub hi) (bad i) (c:=2/3) (by norm_num)
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose])
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose]) exc
    rw [tp i hi,tq i hi] at ch
    norm_num [cost,Nat.choose] at ch
    split
    · next eq =>
      have no : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) = 0 := by
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        exact ind_false (fun a => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
          (hm.disj i hi) hx hy ((show disp _ _ = z' from a).trans (eq.trans (hm.shift i hi).symm)))
      rw [no] at ch
      linarith
    · have u : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) ≤ 2 :=
        board.swaps_at_most_two (hm.pos i hi) (hm.neg i hi) (hm.disj i hi) z'
      linarith
  have total := (sum_le_sum lower).trans upper
  rw [sum_const,nsmul_eq_mul] at total
  push_cast at total
  linarith

theorem Fixed.mass23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, 2 ≤ (P i).card) (g : ∀ i ∈ s, (Q i).card = (P i).card + 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by
  let T := s.filter (fun i => (P i).card = 2)
  have hc := (h.symm.crossing_of_gain board.valid g).symm
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by rw [g i (sub hi),tp i hi]
  have ch := charge23 h.toRows board hc hp (fun i hi => by rw [g i hi]; have := hp i hi; omega)
    (h.mono sub) sub tp tq (z':=z) (fun i hi _ _ => Or.inl (h.shift i hi))
  rw [if_pos rfl] at ch
  have bound : ∑ i ∈ s, mass (P i).card (Q i).card ≤
      9/32 * (1 - slack s P Q + T.card * (1/90)) := by
    unfold slack T
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases small : (P i).card = 2
    · rw [ind_true small,g i hi,small]
      norm_num [mass,cost,Nat.choose]
    · rw [ind_false small,zero_mul,add_zero,← ratio_mul_cost]
      have size := hp i hi
      have q := g i hi
      exact mul_le_mul_of_nonneg_right
        ((ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)).trans (by norm_num))
        (cost_pos _ _).le
  linarith

omit [NeZero N] in
theorem Fixed.two_small_force (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (one : (Q i).card = 1) (two : (Q j).card = 1) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  have hc := h.crossing_of_gain board.valid gain
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have xp (k : ι) (hk : k ∈ s) (hne : k ≠ i) : x ∈ P k := by
    obtain ⟨a,ha,ha'⟩ := hc k hk i hi hne
    exact (show a = x by simpa [hx] using ha') ▸ ha
  have yp (k : ι) (hk : k ∈ s) (hne : k ≠ j) : y ∈ P k := by
    obtain ⟨a,ha,ha'⟩ := hc k hk j hj hne
    exact (show a = y by simpa [hy] using ha') ▸ ha
  have yi := yp i hi ne
  have xj := xp j hj ne.symm
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) yi (by simp [hx,e])
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yi,gain i hi,one])
  obtain ⟨v,hv⟩ := card_eq_one.mp (show ((P j).erase x).card = 1 by
    rw [card_erase_of_mem xj,gain j hj,two])
  have yu : y ≠ u := fun eq => notMem_erase y (P i) (by rw [hu,eq]; simp)
  have xv : x ≠ v := fun eq => notMem_erase x (P j) (by rw [hv,eq]; simp)
  have up : P i = {y,u} := by rw [← hu,insert_erase yi]
  have vp : P j = {x,v} := by rw [← hv,insert_erase xj]
  have uv : u ≠ v := by
    intro same
    have eq := (h.shift i hi).trans (h.shift j hj).symm
    rw [up,vp,hx,hy] at eq
    simp [disp,yu,xv] at eq
    rw [same] at eq
    apply xy
    apply board.double _ (h.pos _ hj xj) _ (h.pos _ hi yi)
    linear_combination -eq
  refine ⟨{x,y},{u,v},card_pair xy,card_pair uv,?_⟩
  intro k hk ki kj
  have xk := xp k hk ki
  have yk := yp k hk kj
  have uk : u ∈ Q k := by
    obtain ⟨a,ha,hak⟩ := hc i hi k hk ki.symm
    rw [up,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) yk hak)
    · exact hak
  have vk : v ∈ Q k := by
    obtain ⟨a,ha,hak⟩ := hc j hj k hk kj.symm
    rw [vp,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) xk hak)
    · exact hak
  exact ⟨insert_subset xk (singleton_subset_iff.mpr yk),insert_subset uk (singleton_subset_iff.mpr vk)⟩

omit [NeZero N] in
theorem Fixed.gain_one_count (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1) :
    (s.filter (fun i => (Q i).card = 1)).card ≤ 2 := by
  by_contra no
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (lt_of_not_ge no)
  obtain ⟨hi,one⟩ := mem_filter.mp hi
  obtain ⟨hj,two⟩ := mem_filter.mp hj
  obtain ⟨hk,three⟩ := mem_filter.mp hk
  obtain ⟨_,Y,_,size,f⟩ := h.two_small_force board gain hi hj ij one two
  have := card_le_card (f k hk ik.symm jk.symm).2
  omega

theorem Fixed.gain_one (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    (pos : ∀ i ∈ s, 1 ≤ (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by
  classical
  by_cases first : ∃ i ∈ s, (Q i).card = 1
  · obtain ⟨i,hi,one⟩ := first
    have sub := erase_subset i s
    rw [← add_sum_erase s _ hi, gain i hi, one]
    by_cases second : ∃ j ∈ s.erase i, (Q j).card = 1
    · obtain ⟨j,hj,two⟩ := second
      obtain ⟨X,Y,x,y,pins⟩ := h.two_small_force board gain hi (sub hj)
        (mem_erase.mp hj).1.symm one two
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have force (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pins k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have p (k : ι) (hk : k ∈ (s.erase i).erase j) := (force k hk).1
      have q (k : ι) (hk : k ∈ (s.erase i).erase j) := (force k hk).2
      have rem := (h.mono ss).strip p q
      have diff (k : ι) (hk : k ∈ (s.erase i).erase j) :
          (P k \ X).card = (Q k \ Y).card + 1 := by
        have := card_le_card (q k hk)
        rw [card_sdiff_of_subset (p k hk), card_sdiff_of_subset (q k hk),gain k (ss hk)]
        omega
      have low := mass_bound rem.disj (rem.crossing_of_gain board.valid diff)
        (c:=1/2) (by norm_num) (fun k hk => ratio_one (by rw [diff k hk]; omega))
      rw [← add_sum_erase _ _ hj, gain j (sub hj),two,sum_mass_strip p q,x,y]
      norm_num [show mass (1+1) 1 = 1/8 by norm_num [mass],
        show mass 2 2 = 1/16 by norm_num [mass]]
      linarith
    · push Not at second
      obtain ⟨x,hx⟩ := card_eq_one.mp one
      have p (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ P j := by
        obtain ⟨a,ha,ha'⟩ := h.crossing_of_gain board.valid gain j (sub hj) i hi (mem_erase.mp hj).1
        exact singleton_subset_iff.mpr ((show a = x by simpa [hx] using ha') ▸ ha)
      have q (j : ι) (_ : j ∈ s.erase i) : (∅ : Finset (ZMod N)) ⊆ Q j := empty_subset _
      have rem := (h.mono sub).strip p q
      have bal (j : ι) (hj : j ∈ s.erase i) :
          (P j \ {x}).card = (Q j \ ∅).card := by
        rw [card_sdiff_of_subset (p j hj),card_singleton,gain j (sub hj)]
        simp
      have low := rem.balanced_medium board bal (by
        intro j hj
        have := second j hj
        have := pos j (sub hj)
        rw [bal j hj,sdiff_empty]
        omega)
      rw [sum_mass_strip p q,card_singleton,card_empty]
      rw [show mass (1+1) 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
  · push Not at first
    have rev := h.symm.mass23 board (by
      intro i hi
      have := first i hi
      have := pos i hi
      omega) gain
    exact le_trans (sum_le_sum fun i _ => (mass_comm _ _).le) rev

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalExchange.RowMass.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {s : Finset (Inventory M)}

def rMass (s : Finset (Inventory M)) := ∑ i ∈ s, 1 / (4:ℝ)^i.1.card

lemma rMass_mono {u : Finset (Inventory M)} (h : s ⊆ u) : rMass s ≤ rMass u :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma rMass_cast (h : s ⊆ higher A b a) :
    rMass s = ((∑ i ∈ s, mass i.1.card i.2.card : ℚ):ℝ) := by
  rw [rMass,Rat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mass_balanced _ _ (mem_higher.mp (h hi)).1.balanced]
  push_cast
  rfl

lemma totalHigh_mass (A : Finset (ZMod M)) (b a : ZMod M) :
    totalHigh A b a = rMass (higher A b a) := rfl

lemma rowWeight_filter (A : Finset (ZMod M)) (b a : ZMod M) (C : ℕ → ℕ → Prop)
    [DecidableRel C] (f : ℕ → ℕ → ℝ) :
    rowWeight A (fun t r => if C t r then f t r else 0) b a =
      ∑ i ∈ higher A b a with C (rowType b a i.1 i.2) i.1.card,
        f (rowType b a i.1 i.2) i.1.card / 4^i.1.card := by
  rw [sum_filter,rowWeight]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp

lemma rowWeight_ones (A : Finset (ZMod M)) (b a : ZMod M)
    (C : ℕ → ℕ → Prop) [DecidableRel C] :
    rowWeight A (fun t r => if C t r then 1 else 0) b a =
      rMass ((higher A b a).filter (fun i => C (rowType b a i.1 i.2) i.1.card)) :=
  rowWeight_filter A b a C (fun _ _ => 1)

lemma higher_swap {i : Inventory M} (hi : i ∈ higher A b a) : i.swap ∈ higher A a b := by
  obtain ⟨h,r⟩ := mem_higher.mp hi
  exact mem_higher.mpr ⟨h.symm,r.trans_eq h.balanced⟩

lemma rowWeight_swap (A : Finset (ZMod M)) (f : ℕ → ℕ → ℝ) (b a : ZMod M) :
    rowWeight A f b a = rowWeight A f a b := by
  refine sum_bij' (fun i _ => i.swap) (fun i _ => i.swap)
    (fun _ h => higher_swap h) (fun _ h => higher_swap h) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i hi
  simp only [Prod.fst_swap, Prod.snd_swap, (mem_higher.mp hi).1.balanced,
    rowType_symm b a]

lemma properHigh_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    properHigh A b a = properHigh A a b := rowWeight_swap _ _ _ _

lemma totalHigh_swap (A : Finset (ZMod M)) (b a : ZMod M) :
    totalHigh A b a = totalHigh A a b := rowWeight_swap _ _ _ _

lemma rankRows_swap (A : Finset (ZMod M)) (b a : ZMod M) (k : ℕ) :
    (rankRows A b a k).card = (rankRows A a b k).card := by
  have g := rowWeight_swap A (fun _ r => if r = k then 4^k else 0) b a
  rw [rowWeight_count] at g
  dsimp only at g
  exact_mod_cast g

lemma strip_Q_fixed (s : Finset (Inventory M)) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    Fixed A s Prod.fst (fun i => i.2\H) ((a+a)-(b+b) - disp ∅ H) := by
  simpa only [sdiff_empty] using ((higher_fixed A b a).mono sub).strip
    (X:=∅) (fun _ _ => empty_subset _) fixed

lemma card_Q_strip (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (fixed : ∀ i ∈ s, H ⊆ i.2) (i : Inventory M) (hi : i ∈ s) :
    i.1.card = (i.2\H).card + H.card :=
  (mem_higher.mp (sub hi)).1.balanced.trans (card_sdiff_add_card_eq_card (fixed i hi)).symm

lemma rank_two_after_strip [NeZero M] (board : Board A) (sub : s ⊆ higher A b a)
    (H : Finset (ZMod M)) (size : H.card = 1) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (s.filter (fun i => i.1.card = 2)).card ≤ 2 := by
  have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi =>
    by rw [card_Q_strip sub H fixed i hi,size]
  have h := (strip_Q_fixed s sub H fixed).gain_one_count board gain
  have sub2 : s.filter (fun i => i.1.card = 2) ⊆ s.filter (fun i => (i.2\H).card = 1) := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have := gain i hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  exact (card_le_card sub2).trans h

end
end FormalExchange
end

-- Adapted from FormalExchange.Common.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}

lemma common_Q_bound (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (pos : 1 ≤ j) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    rMass s ≤ helperLimit j := by
  have K := strip_Q_fixed s sub H fixed
  have len := card_Q_strip sub H fixed
  rw [rMass_cast sub, mass_strip_negative (P:=Prod.fst) (Q:=Prod.snd) H fixed,size]
  have zero : (0:ℚ) ≤ 1 / 2^j.toNat := by positivity
  by_cases e : j = 1
  · have gain : ∀ i ∈ s, i.1.card = (i.2\H).card + 1 := fun i hi => by
      rw [len i hi,size,e]; rfl
    have low : ∀ i ∈ s, 1 ≤ (i.2\H).card := by
      intro i hi
      have := gain i hi
      have := (mem_higher.mp (sub hi)).2
      omega
    have h := mul_le_mul_of_nonneg_left (K.gain_one board gain low) zero
    have w := (Rat.cast_le (K:=ℝ)).mpr h
    apply w.trans
    norm_num [helperLimit,e]
  · have g := higher_cross board.valid b a
    have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj) (g.mono sub) H fixed
    have bound := mass_bound K.disj cross (by norm_num : (0:ℚ) ≤ 1/4) (fun i hi =>
      ratio_imbalance (by have := len i hi; omega))
    have w := (Rat.cast_le (K:=ℝ)).mpr (mul_le_mul_of_nonneg_left bound zero)
    apply w.trans
    rw [helperLimit,if_neg e,pow_add]
    push_cast
    exact le_of_eq (by ring)

lemma common_Q_separation (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    (∑ i ∈ s, ((4:ℝ)^i.1.card / (Nat.choose (2*i.1.card-j.toNat) i.1.card : ℝ)) /
      4^i.1.card) ≤ 1 := by
  have K := strip_Q_fixed s sub H fixed
  have cross := strip_negative (fun _ hi => (mem_higher.mp (sub hi)).1.disj)
    ((higher_cross board.valid b a).mono sub) H fixed
  apply le_trans (le_of_eq _) (crossing_cost K.disj cross)
  refine sum_congr rfl fun i hi => ?_
  have h := card_Q_strip sub H fixed i hi
  have e : 2*i.1.card-j.toNat = i.1.card + (i.2\H).card := by omega
  rw [div_right_comm,div_self (by positivity),e]

def endpointRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∈ i.2)

def interiorRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => a ∉ i.2)

def properRows (A : Finset (ZMod M)) (b a : ZMod M) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 0)

def shortRows (A : Finset (ZMod M)) (b a : ZMod M) (j : ℤ) :=
  (higher A b a).filter (fun i => rowType b a i.1 i.2 = 2 ∨ i.1.card < j.toNat)

omit [NeZero M] in
lemma interior_helpers (hv : Research.Modulus.Valid A) (b a : ZMod M)
    (i : Inventory M) (hi : i ∈ interiorRows A b a) : helpers A b a ⊆ i.2 :=
  full_forces hv (mem_higher.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2

omit [NeZero M] in
lemma proper_interior (A : Finset (ZMod M)) (b a : ZMod M) :
    properRows A b a ⊆ interiorRows A b a := by
  intro i hi
  obtain ⟨hi,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun k => by simp [rowType,k] at t⟩

omit [NeZero M] in
lemma short_endpoint (hv : Research.Modulus.Valid A) (h : (helpers A b a).card = j.toNat) :
    shortRows A b a j ⊆ endpointRows A b a := by
  intro i hi
  obtain ⟨hi,g⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_contra miss
  rcases g with t|k
  · simp [rowType,miss] at t
    split_ifs at t; omega
  · have u := (mem_higher.mp hi).1
    have d := card_le_card (full_forces hv u miss)
    rw [h,← u.balanced] at d
    omega

lemma endpoint_bound (board : Board A) (b a : ZMod M) : rMass (endpointRows A b a) ≤ 9/64 := by
  apply le_trans _ (le_of_eq (show helperLimit 1 = 9/64 by norm_num [helperLimit]))
  exact common_Q_bound board (filter_subset _ (higher A b a)) {a} (card_singleton a) le_rfl
    (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)

lemma interior_bound (board : Board A) (h : (helpers A b a).card = j.toNat) (pos : 1 ≤ j) :
    rMass (interiorRows A b a) ≤ helperLimit j :=
  common_Q_bound board (filter_subset ..) (helpers A b a) h pos (interior_helpers board.valid b a)

lemma twos_oriented (board : Board A) (h : (helpers A b a).card = j.toNat) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  have t := rank_two_after_strip board
    (show endpointRows A b a ⊆ higher A b a from filter_subset ..) {a}
    (card_singleton a) (fun _ hi => singleton_subset_iff.mpr (mem_filter.mp hi).2)
  apply (card_le_card _).trans t
  intro i hi
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨short_endpoint board.valid h (mem_filter.mpr ⟨hi,.inr (by omega)⟩),e⟩

def sepProper (j : ℤ) (t r : ℕ) : ℝ :=
  if t = 0 then (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ) else 0

def shortWeight (j : ℤ) (t r : ℕ) : ℝ := if t = 2 ∨ r < j.toNat then 1 else 0

lemma pointwise_proper (board : Board A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  have sub := proper_interior A b a
  constructor
  · rw [properHigh, rowWeight_ones A b a (fun t _ => t = 0)]
    exact (rMass_mono sub).trans (interior_bound board h pos)
  · unfold sepProper
    rw [rowWeight_filter A b a (fun t _ => t = 0)
      (fun _ r => (4:ℝ)^r / (Nat.choose (2*r-j.toNat) r : ℝ))]
    exact common_Q_separation board
      (show properRows A b a ⊆ higher A b a from filter_subset ..) (helpers A b a) h
      (fun i hi => interior_helpers board.valid b a i (sub hi))

lemma pointwise_joint (board : Board A) (h : (helpers A b a).card = j.toNat)
    (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  have g := endpoint_bound board b a
  constructor
  · rw [show shortWeight j = (fun t r => if t = 2 ∨ r < j.toNat then 1 else 0) by rfl,
      rowWeight_ones A b a (fun t r => t = 2 ∨ r < j.toNat)]
    exact (rMass_mono (short_endpoint board.valid h)).trans g
  · rw [totalHigh_mass,rMass, ← sum_filter_add_sum_filter_not
      (higher A b a) (fun i => a ∈ i.2)]
    exact add_le_add g (interior_bound board h pos)

end
end FormalExchange
end

-- Adapted from FormalExchange.Limits.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {j m : ℤ}

lemma proper_and_separation (board : Board A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    properHigh A b a ≤ helperLimit j ∧ rowWeight A (sepProper j) b a ≤ 1 := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_proper board h pos
  · rw [properHigh_swap,rowWeight_swap]
    exact pointwise_proper board h pos

lemma joint_and_endpoints (board : Board A) (tag : helpTag A b a = j) (pos : 1 ≤ j) :
    rowWeight A (shortWeight j) b a ≤ 9/64 ∧ totalHigh A b a ≤ 9/64 + helperLimit j := by
  rcases tag_positive tag pos with ⟨h,_⟩|⟨h,_⟩
  · exact pointwise_joint board h pos
  · rw [rowWeight_swap,totalHigh_swap]
    exact pointwise_joint board h pos

lemma twos_large (board : Board A) (tag : helpTag A b a = j) (big : 3 ≤ j) :
    (rankRows A b a 2).card ≤ 2 := by
  rcases tag_positive tag (by omega) with ⟨h,_⟩|⟨h,_⟩
  · exact twos_oriented board h big
  · rw [rankRows_swap]
    exact twos_oriented board h big

theorem proper_limit (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    properPart A.card (profile A) m j ≤ helperLimit j * frac (profile A) m j := by
  rw [proper_identity board,← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board (congrArg Prod.snd e) pos).1

theorem proper_sep (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (sepProper j) ≤ frac (profile A) m j := by
  rw [weighted_identity board,← one_mul (frac _ _ _), ← avg_const]
  exact avg_le fun _ _ _ _ e => (proper_and_separation board (congrArg Prod.snd e) pos).2

theorem endpoints (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    weightedMass A.card (profile A) m j (shortWeight j) ≤ 9/64 * frac (profile A) m j := by
  rw [weighted_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board (congrArg Prod.snd e) pos).1

theorem joint (board : Board A) (m j : ℤ) (pos : 1 ≤ j) :
    higherMass A.card (profile A) m j ≤ (9/64 + helperLimit j) * frac (profile A) m j := by
  rw [mass_identity board, ← avg_const]
  exact avg_le fun _ _ _ _ e => (joint_and_endpoints board (congrArg Prod.snd e) pos).2

end
end FormalExchange
end

-- Adapted from FormalExchange.Balanced.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Side (M : ℕ) := Inventory M → Finset (ZMod M)

def atRank (s : Finset (Inventory M)) (P : Side M) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)


structure Sharp (A : Finset (ZMod M)) : Prop where
  twos : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) → (atRank s P 2).card ≤ 3
  bound : ∀ {s : Finset (Inventory M)} {P Q : Side M} {z : ZMod M},
    Fixed A s P Q z → (∀ i ∈ s, (P i).card = (Q i).card) →
    (∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3/512 →
    (∑ i ∈ s, mass (P i).card (Q i).card) ≤
      67/256 + e - e * (atRank s P 2).card

variable {s : Finset (Inventory M)} {U V : Side M} {z : ZMod M}

lemma atRank_mono (s : Finset (Inventory M)) (U : Side M) (k : ℕ) : atRank s U k ⊆ s :=
  filter_subset ..

lemma atRank_one (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) : (atRank s U 1).card ≤ 1 := by
  refine (h.mono (atRank_mono s U 1)).singleton_bound board (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi
  obtain ⟨hi,k⟩ := mem_filter.mp hi
  exact (bal i hi).symm.trans k

lemma atRank_next (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (one : (atRank s U 1).Nonempty) :
    (atRank s U 2).card ≤ 1 := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨hi,rank⟩ := mem_filter.mp hi
  obtain ⟨x,hx⟩ := card_eq_one.mp rank
  obtain ⟨y,hy⟩ := card_eq_one.mp ((bal i hi).symm.trans rank)
  have hc := h.crossing_of_balanced board.valid bal
  have neq (j : Inventory M) (hj : j ∈ atRank s U 2) : j ≠ i := by
    intro e
    have := (mem_filter.mp hj).2
    subst j; omega
  have hp (j : Inventory M) (hj : j ∈ atRank s U 2) : ({y} : Finset _) ⊆ U j := by
    obtain ⟨u,hu,hu'⟩ := hc j (mem_filter.mp hj).1 i hi (neq j hj)
    rw [hy] at hu'
    exact singleton_subset_iff.mpr (mem_singleton.mp hu' ▸ hu)
  have hq (j : Inventory M) (hj : j ∈ atRank s U 2) : ({x} : Finset _) ⊆ V j := by
    obtain ⟨u,hu,hu'⟩ := hc i hi j (mem_filter.mp hj).1 (neq j hj).symm
    rw [hx] at hu
    exact singleton_subset_iff.mpr (mem_singleton.mp hu ▸ hu')
  apply ((h.mono (atRank_mono s U 2)).strip hp hq).singleton_bound board
  · intro j hj
    rw [card_sdiff_of_subset (hp j hj),(mem_filter.mp hj).2,card_singleton]
  · intro j hj
    rw [card_sdiff_of_subset (hq j hj),← bal j (mem_filter.mp hj).1,(mem_filter.mp hj).2,
      card_singleton]

lemma atRank_pinned [NeZero M] (board : Board A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) (pin : ∀ i ∈ s, a ∈ V i) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 2 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have empty : atRank s U 2 = ∅ := by
      obtain ⟨i,hi⟩ := some
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      have vi : V i = {a} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (pin i hi))
        (by rw [card_singleton,← bal i hi,e]) |>.symm
      refine eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨hj,k⟩ := mem_filter.mp hj
      have ne : j ≠ i := by rintro rfl; omega
      obtain ⟨x,hx,hx'⟩ := h.crossing_of_balanced board.valid bal j hj i hi ne
      rw [vi] at hx'
      exact disjoint_left.mp (h.disj j hj) (mem_singleton.mp hx' ▸ hx) (pin j hj)
    rw [empty,card_empty]
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    have strip : ∀ i ∈ s, ({a} : Finset _) ⊆ V i := fun i hi => singleton_subset_iff.mpr (pin i hi)
    have g := h.strip (X:=∅) (fun _ _ => empty_subset _) strip
    have gain : ∀ i ∈ s, (U i \ ∅).card = (V i \ {a}).card + 1 := by
      intro i hi
      rw [sdiff_empty,bal i hi]
      simpa using (card_sdiff_add_card_eq_card (strip i hi)).symm
    apply (card_le_card _).trans (g.gain_one_count board gain)
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by simp [card_sdiff_of_subset (strip i hi),← bal i hi,e]⟩

lemma atRank_swap (bal : ∀ i ∈ s, (U i).card = (V i).card) (k : ℕ) :
    atRank s U k = atRank s V k :=
  filter_congr fun i hi => by rw [bal i hi]

lemma count_pair_bound (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card) :
    (atRank s U 2).card + 2*(atRank s U 1).card ≤ 3 := by
  have one := atRank_one board h bal
  by_cases some : (atRank s U 1).Nonempty
  · have := atRank_next board h bal some
    omega
  · rw [not_nonempty_iff_eq_empty.mp some,card_empty,mul_zero,add_zero]
    exact sharp.twos h bal

lemma shifted_mass_bound [NeZero M] (board : Board A) (sharp : Sharp A) (h : Fixed A s U V z)
    (bal : ∀ i ∈ s, (U i).card = (V i).card)
    (nonzero : z ≠ 0) (pos : ∀ i ∈ s, 1 ≤ (U i).card) (e : ℚ) (he : e = 0 ∨ e = 3/512) :
    (∑ i ∈ s, mass (U i).card (V i).card) ≤
      67/256 + e - e*(atRank s U 2).card + (1/3-67/256)*(atRank s U 1).card := by
  by_cases some : (atRank s U 1).Nonempty
  · have one : (atRank s U 1).card = 1 :=
      Nat.le_antisymm (atRank_one board h bal) (card_pos.mpr some)
    have two : ((atRank s U 2).card:ℚ) ≤ 1 := by exact_mod_cast atRank_next board h bal some
    have third := h.balanced_strict board bal nonzero
    rw [one,Nat.cast_one]
    rcases he with rfl|rfl <;> linarith
  · have big (i : Inventory M) (hi : i ∈ s) : 2 ≤ (U i).card := by
      have h := pos i hi
      by_contra! h'
      exact some ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
    rw [not_nonempty_iff_eq_empty.mp some,card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact sharp.bound h bal big e he

end
end FormalExchange
end

-- Adapted from AntipodalTransfer.lean
section
namespace Research.Modulus



end Research.Modulus
end

-- Adapted from FormalReduction.Projection.lean
section
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)



end FullFiber

section Cyclic

variable {N m : ℕ}


def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A


end Cyclic
end Research.Modulus
end

-- Adapted from FormalReduction.Affine.lean
section
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}


def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)


theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem AffineEquivalent.refl (A : Finset (ZMod N)) : AffineEquivalent A A :=
  ⟨1,0,isUnit_one, by simp⟩

theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

end Research.Modulus
end

-- Adapted from FormalCenters.Basic.lean
section
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def shift (A : Finset (ZMod M)) (c : ZMod M) := A.image fun x => x-c

lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩

lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩

@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm

@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp

lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

def starts (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def ends (A : Finset (ZMod M)) (c : ZMod M) :=
  (starts A c).image (step c)

def isolated (A : Finset (ZMod M)) (c : ZMod M) :=
  domain A c \ (starts A c ∪ ends A c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset .. 

lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2

lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

lemma occupancy (board : Board A) (c : ZMod M) :
    2*(domain A c).card ≤ A.card + (starts A c).card := by
  have sub := card_le_card (union_subset (domain_sub A c) (outputs_sub A c))
  have eq := card_union_add_card_inter (domain A c) (outputs A c)
  rw [← ends_eq,ends_card board,outputs_card board] at eq
  omega

def NoFour (A : Finset (ZMod M)) : Prop :=
  ∀ c b, b ∈ domain A c → step c b ∈ domain A c →
    step c (step c b) ∈ domain A c →
    ¬ [b,step c b,step c (step c b),step c (step c (step c b))].Nodup

def Short (A : Finset (ZMod M)) (c : ZMod M) : Prop :=
  ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c

lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2

end
end FormalCenters
end

-- Adapted from FormalCenters.Splits.lean
section
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {w v : Multiset (ZMod M)} {r s : ℕ}

def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)

lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩

lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c

lemma Capacity.weaken (h : Capacity A c w r) (le : s ≤ r) : Capacity A c w s :=
  fun _ hj => h _ (hj.trans le)

lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'

lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel

lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c

lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA

lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy

lemma cap_start (hx : x ∈ starts A c) : Capacity A c {step c (step c x)} 3 := by
  obtain ⟨xD,yD⟩ := mem_starts.mp hx
  obtain ⟨yA,zA⟩ := mem_domain.mp yD
  exact ((cap_step xD).add (cap_step xD)).before yA zA

lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k

lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))

lemma Capacity.more (h : Capacity A c v r) (hw : Supported A w) (cover : v ≤ w) :
    Capacity A c w r := by
  have g : Supported A (w-v) := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have f := (cap_zero g c).add h
  rwa [zero_add,tsub_add_cancel_of_le cover] at f

theorem split_outputs {F : Finset (ZMod M)} (hw : Supported A w)
    (sub : F ⊆ outputs A c) (cover : F.val ≤ w) :
    ∃ v, Supported A v ∧ v.card = w.card + F.card ∧ v.sum = w.sum + F.card • c ∧
      w - F.val ≤ v ∧ (F.Nonempty → ¬ v.Nodup) := by
  obtain ⟨u,hu,cu,su,du⟩ := cap_outputs sub F.card le_rfl
  let t := w-F.val
  have ht : Supported A t := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have hh : t + F.val = w := tsub_add_cancel_of_le cover
  refine ⟨t+u,ht.add hu,?_,?_,Multiset.le_add_right t u,?_⟩
  · rw [Multiset.card_add,cu,← add_assoc,← Multiset.card_add,hh]
  · rw [Multiset.sum_add,su,← add_assoc,← Multiset.sum_add,hh]
  · exact fun g h => du (card_pos.mpr g) (Multiset.nodup_add.mp h).2.1

end
end FormalCenters
end

-- Adapted from FormalCenters.Cycles.lean
section
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma impossible_cap {w : Multiset (ZMod M)} {r j : ℕ} (hv : Valid A)
    (h : Capacity A c w r) (pos : 0 < j) (le : j ≤ r)
    (len : w.card + j = A.card) (sum : w.sum + j • c = A.val.sum) : False := by
  obtain ⟨v,hv',kv,sv,dv⟩ := h j le
  have eq := word_eq_of_valid hv hv' (kv.trans len) (sv.trans sum)
  exact dv pos (eq.symm ▸ A.nodup)

lemma impossible_deletion (hv : Valid A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c)
    (can : Capacity A c (A\S).val S.card) : False := by
  refine impossible_cap hv can (card_pos.mpr some) le_rfl (card_sdiff_add_card_eq_card sub) ?_
  rw [← sum]
  exact congrArg Prod.fst (val_complement sub)

lemma zero_sum_bound (board : Board A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c) : (domain A c).card < 2*S.card := by
  by_contra! h
  have k := card_le_card (show outputs A c ∩ S ⊆ S from inter_subset_right)
  have f := card_sdiff_add_card_inter (outputs A c) S
  rw [outputs_card board] at f
  have hc := cap_outputs (show outputs A c \ S ⊆ outputs A c from sdiff_subset)
  have sub' : outputs A c \ S ⊆ A \ S := fun _ hx =>
    mem_sdiff.mpr ⟨outputs_sub A c (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  exact impossible_deletion board.valid sub some sum
    ((hc.weaken (s:=S.card) (by omega)).more
      (Supported.of_sub (show A\S ⊆ A from sdiff_subset)) (val_le_iff.mpr sub'))

lemma step_ne (out : c ∉ A) (h : b ∈ A) : step c b ≠ b := by
  intro e
  have f : b = c := by unfold step at e; linear_combination e
  exact out (f ▸ h)

lemma is_two_cycle (c b : ZMod M) : step c (step c b) = b ↔ step c b + b = 2*c := by
  unfold step
  constructor <;> intro e <;> linear_combination e

lemma three_sum (e : step c (step c (step c b)) = b) :
    b + (step c b + step c (step c b)) = 3*c := by
  unfold step at *
  linear_combination e

lemma no_two (board : Board A) (size : 4 ≤ (domain A c).card) (hb : b ∈ domain A c) :
    step c (step c b) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have ne := step_ne out hb
  let S := ({step c b,b} : Finset _)
  have sub : S ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have k : S.card = 2 := by simp [S,ne]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,sum_pair ne,nsmul_eq_mul]
    simpa using (is_two_cycle c b).mp e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega

lemma no_three (board : Board A) (size : 6 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c) :
    step c (step c (step c b)) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have bA := (mem_domain.mp hb).1
  obtain ⟨aA,dA⟩ := mem_domain.mp ha
  have ba := Ne.symm (step_ne out bA)
  have bd := Ne.symm (no_two board (by omega) hb)
  have ad := Ne.symm (step_ne out aA)
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ A := insert_subset bA (insert_subset aA (singleton_subset_iff.mpr dA))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega

lemma NoFour.return_third (h : NoFour A) (board : Board A)
    (size : 4 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c)
    (hd : step c (step c b) ∈ domain A c) :
    step c (step c (step c b)) = b := by
  by_contra ne
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have f := step_ne out (mem_domain.mp hb).1
  have g := step_ne out (mem_domain.mp ha).1
  have k := step_ne out (mem_domain.mp hd).1
  exact h c b hb ha hd (by simp [Ne.symm f,Ne.symm g,Ne.symm k,
    Ne.symm (no_two board size hb),Ne.symm (no_two board size ha),Ne.symm ne])

theorem short_at_six (board : Board A) (h : NoFour A) (size : 6 ≤ (domain A c).card) :
    Short A c := by
  intro b hb ha hd
  exact no_three board size hb ha (h.return_third board (by omega) hb ha hd)

end
end FormalCenters
end

-- Adapted from FormalExchange.Residual.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def remPos (v : ZMod M) (i : Inventory M) := i.1 \ {v}
def remNeg (u : ZMod M) (i : Inventory M) := i.2 \ {u}

structure Residual (A : Finset (ZMod M)) (b a u v : ZMod M) : Prop where
  fixed : Fixed A (higher A b a) (remPos v) (remNeg u) ((u+u)-(v+v))
  bal : ∀ i ∈ higher A b a, (remPos v i).card = (remNeg u i).card
  len : ∀ i ∈ higher A b a, (remPos v i).card + 1 = i.1.card
  shift : (u+u)-(v+v) ≠ 0
  wt : totalHigh A b a = (1/4:ℝ) *
    ((∑ i ∈ higher A b a, mass (remPos v i).card (remNeg u i).card : ℚ):ℝ)

lemma residual (board : Board A) (m : ProperRow A b a {u} {v}) : Residual A b a u v := by
  obtain ⟨hu,hv,_,_,_,_,uv⟩ := single_data m
  have hp (i : Inventory M) (hi : i ∈ higher A b a) : ({v} : Finset _) ⊆ i.1 :=
    singleton_subset_iff.mpr (singleton_reversed board.valid (proper_full m) hi).2
  have hq (i : Inventory M) (hi : i ∈ higher A b a) : ({u} : Finset _) ⊆ i.2 :=
    singleton_subset_iff.mpr (singleton_reversed board.valid (proper_full m) hi).1
  constructor
  · have e : (a+a)-(b+b)-disp {v} {u} = (u+u)-(v+v) := by
      simp only [disp]
      have g : ({v} : Finset _).val.sum = v := by simp
      have f : ({u} : Finset _).val.sum = u := by simp
      rw [g,f]
      linear_combination - single_eq m
    have hh := (higher_fixed A b a).strip hp hq
    rw [e] at hh
    exact hh
  · intro i hi
    rw [remPos,remNeg,card_sdiff_of_subset (hp i hi),card_sdiff_of_subset (hq i hi),
      (mem_higher.mp hi).1.balanced,card_singleton,card_singleton]
  · intro i hi
    simpa [remPos] using card_sdiff_add_card_eq_card (hp i hi)
  · exact sub_ne_zero.mpr fun e => uv (board.double _ hu _ hv e)
  · rw [totalHigh_mass,rMass_cast (Subset.refl (higher A b a)),
      sum_mass_strip (U:=Prod.fst) (V:=Prod.snd) hp hq, card_singleton,card_singleton,
      Rat.cast_mul]
    rw [show (mass 1 1 : ℝ) = 1/4 by norm_num [mass]]
    rfl

lemma Residual.rows (h : Residual A b a u v) (k : ℕ) :
    atRank (higher A b a) (remPos v) k = rankRows A b a (k+1) := by
  apply filter_congr
  intro i hi
  have := h.len i hi
  omega

lemma Residual.pos (h : Residual A b a u v) (i : Inventory M) (hi : i ∈ higher A b a) :
    1 ≤ (remPos v i).card := by
  have := h.len i hi
  have := (mem_higher.mp hi).2
  omega

lemma common_pin (hv : Research.Modulus.Valid A) (m : ProperRow A b a {u} {v})
    (tag : helpTag A b a = 1) :
    (∀ i ∈ higher A b a, a ∈ remNeg u i) ∨ (∀ i ∈ higher A b a, b ∈ remPos v i) := by
  rcases tag_positive tag le_rfl with ⟨f,_⟩|⟨f,_⟩
  · left
    intro i hi
    have hu := m.pos.out_a
    refine mem_sdiff.mpr ⟨?_, hu⟩
    by_contra miss
    have g := (mem_higher.mp hi).1
    have vp := (singleton_reversed hv (proper_full m) hi).2
    have ne : (helpers A b a).Nonempty := card_pos.mp (by rw [f]; decide)
    obtain ⟨x,hx⟩ := ne
    obtain rfl := mem_singleton.mp (helper_forced hv m hx)
    exact disjoint_left.mp g.disj vp (full_forces hv g miss hx)
  · right
    intro i hi
    refine mem_sdiff.mpr ⟨?_,m.neg.out_b⟩
    by_contra miss
    have g := (mem_higher.mp hi).1
    have uq := (singleton_reversed hv (proper_full m) hi).1
    have ne : (helpers A a b).Nonempty := card_pos.mp (by rw [f]; decide)
    obtain ⟨x,hx⟩ := ne
    obtain rfl := mem_singleton.mp (helper_forced hv m.symm hx)
    exact disjoint_left.mp g.disj (full_forces hv g.symm miss hx) uq

lemma matched_two (board : Board A) (m : matched A b a) : (rankRows A b a 2).card ≤ 1 := by
  obtain ⟨u,v,k⟩ := m
  have h := residual board k
  rw [← h.rows 1]
  exact atRank_one board h.fixed h.bal

lemma matched_counts [NeZero M] (board : Board A) (sharp : Sharp A) (m : matched A b a) :
    (rankRows A b a 3).card + 2*(rankRows A b a 2).card + helpTag A b a ≤ (3:ℤ) := by
  have bound := tag_matched board.valid m
  obtain ⟨u,v,k⟩ := m
  have h := residual board k
  rw [← h.rows 1, ← h.rows 2]
  by_cases e : helpTag A b a = 1
  · rcases common_pin board.valid k e with pin|pin
    · have := atRank_pinned board h.fixed h.bal pin
      omega
    · have g := atRank_pinned board h.fixed.symm (fun i hi => (h.bal i hi).symm) pin
      rw [atRank_swap h.bal 1, atRank_swap h.bal 2]
      omega
  · have := count_pair_bound board sharp h.fixed h.bal
    omega

lemma matched_weight [NeZero M] (board : Board A) (sharp : Sharp A) (m : matched A b a)
    (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    totalHigh A b a ≤ (67/256+e)/4 - (e/4)*(rankRows A b a 3).card +
      (1/12-67/1024)*(rankRows A b a 2).card := by
  obtain ⟨u,v,k⟩ := m
  have h := residual board k
  have low := shifted_mass_bound board sharp h.fixed h.bal h.shift h.pos
  rw [h.wt,← h.rows 1,← h.rows 2]
  rcases he with rfl|rfl
  · have eq := (Rat.cast_le (K:=ℝ)).mpr (low 0 (.inl rfl))
    push_cast at eq ⊢
    linarith
  · have eq := (Rat.cast_le (K:=ℝ)).mpr (low (3/512) (.inr rfl))
    push_cast at eq ⊢
    linarith

end
end FormalExchange
end

-- Adapted from FormalExchange.Slope.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {j : ℤ}

omit [NeZero M] in
lemma high_two (sharp : Sharp A) (b a : ZMod M) : (rankRows A b a 2).card ≤ 3 :=
  sharp.twos (higher_fixed A b a) (fun _ hi => (mem_higher.mp hi).1.balanced)

omit [NeZero M] in
lemma high_weight (sharp : Sharp A) (b a : ZMod M) (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    totalHigh A b a ≤ 67/256+e - e*(rankRows A b a 2).card := by
  have bound := sharp.bound (higher_fixed A b a) (fun _ hi => (mem_higher.mp hi).1.balanced)
    (fun _ hi => (mem_higher.mp hi).2)
  rw [totalHigh_mass,rMass_cast (Subset.refl (higher A b a))]
  change _ ≤ 67/256+e - e*(atRank (higher A b a) Prod.fst 2).card
  rcases he with rfl|rfl
  · have g := (Rat.cast_le (K:=ℝ)).mpr (bound 0 (.inl rfl))
    push_cast at g ⊢
    exact g
  · have g := (Rat.cast_le (K:=ℝ)).mpr (bound (3/512) (.inr rfl))
    push_cast at g ⊢
    exact g

theorem match_two (board : Board A) (j : ℤ) :
    countAt A.card (profile A) 0 j 2 ≤ frac (profile A) 0 j := by
  rw [count_identity board, ← one_mul (frac _ _ _), ← avg_const]
  apply avg_le
  intro b _ a _ h
  have hm : matchType A b a = 0 := congrArg Prod.fst h
  exact_mod_cast matched_two board (matchType_zero.mp hm)

theorem match_three (board : Board A) (sharp : Sharp A) (j : ℤ) :
    countAt A.card (profile A) 0 j 3 + 2*countAt A.card (profile A) 0 j 2 ≤
      (3-(j:ℝ))*frac (profile A) 0 j := by
  rw [count_identity board, count_identity board, ← avg_mul,← avg_add,← avg_const]
  apply avg_le
  intro b _ a _ h
  have hm : matchType A b a = 0 := congrArg Prod.fst h
  have hj : helpTag A b a = j := congrArg Prod.snd h
  have g := matched_counts board sharp (matchType_zero.mp hm)
  rw [hj] at g
  apply le_sub_iff_add_le.mpr
  exact_mod_cast g

theorem match_mass (board : Board A) (sharp : Sharp A) (j : ℤ)
    (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    higherMass A.card (profile A) 0 j ≤ (67/256+e)/4 * frac (profile A) 0 j -
      e*countAt A.card (profile A) 0 j 3/4 + (1/12-67/1024)*countAt A.card (profile A) 0 j 2 := by
  rw [mass_identity board, count_identity board, count_identity board, ← avg_const,
    mul_div_right_comm, ← avg_mul,← avg_mul,← avg_sub,← avg_add]
  apply avg_le
  intro b _ a _ h
  have hm : matchType A b a = 0 := congrArg Prod.fst h
  exact matched_weight board sharp (matchType_zero.mp hm) e he

theorem missing_two (board : Board A) (sharp : Sharp A) (j : ℤ) :
    countAt A.card (profile A) (-1) j 2 ≤
      (if 3 ≤ j then 2 else 3) * unmatched (profile A) j := by
  rw [count_identity board,unmatched,← avg_const]
  apply avg_le
  intro b _ a _ h
  have hj : helpTag A b a = j := congrArg Prod.snd h
  split_ifs with k
  · exact_mod_cast twos_large board hj k
  · exact_mod_cast high_two sharp b a

theorem missing_mass (board : Board A) (sharp : Sharp A) (j : ℤ)
    (e : ℝ) (he : e = 0 ∨ e = 3/512) :
    higherMass A.card (profile A) (-1) j ≤ (67/256+e) * unmatched (profile A) j -
      e*countAt A.card (profile A) (-1) j 2 := by
  rw [mass_identity board, count_identity board, unmatched,← avg_const,← avg_mul,← avg_sub]
  exact avg_le fun _ _ _ _ _ => high_weight sharp _ _ e he

end
end FormalExchange
end

-- Adapted from FormalExchange.Torsion.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M] {x y : ZMod M}

lemma triple_val (hx : x ≠ 0) (e : 3*x = 0) :
    3*x.val = M ∨ 3*x.val = 2*M := by
  have pos := NeZero.pos M
  have lt := ZMod.val_lt x
  have h0 : x.val ≠ 0 := fun h => hx (x.val_eq_zero.mp h)
  have dvd : M ∣ 3*x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa using e
  obtain ⟨k,hk⟩ := dvd
  have lk : M*k < M*3 := by omega
  have klt := Nat.lt_of_mul_lt_mul_left lk
  interval_cases k <;> omega

lemma triple_pm (hx : x ≠ 0) (hy : y ≠ 0) (e : 3*x = 0) (f : 3*y = 0) :
    x = y ∨ x = -y := by
  have p := triple_val hx e
  have q := triple_val hy f
  have g : x.val = y.val ∨ x.val+y.val = M := by omega
  rcases g with h|h
  · left
    exact ZMod.val_injective M h
  · right
    rw [eq_neg_iff_add_eq_zero]
    have h' := congrArg (fun n : ℕ => (n : ZMod M)) h
    simpa using h'

lemma equal_involutions (hx : x ≠ 0) (hy : y ≠ 0) (e : 2*x = 0) (f : 2*y = 0) :
    x = y := by
  have ex := ((ZMod.neg_eq_self_iff x).mp
    (by rwa [neg_eq_iff_add_eq_zero,← two_mul])).resolve_left hx
  have ey := ((ZMod.neg_eq_self_iff y).mp
    (by rwa [neg_eq_iff_add_eq_zero,← two_mul])).resolve_left hy
  exact ZMod.val_injective M (by omega)

lemma six_pm (hx : 2*x ≠ 0) (hy : 2*y ≠ 0) (gx : 3*x ≠ 0) (gy : 3*y ≠ 0)
    (e : 6*x = 0) (f : 6*y = 0) :
    x = y ∨ x = -y := by
  have h := equal_involutions gx gy (by linear_combination e) (by linear_combination f)
  rcases triple_pm hx hy (by linear_combination e) (by linear_combination f) with k|k
  · left; linear_combination h - k
  · right; linear_combination h + f - k

omit [NeZero M] in
lemma diff_pm (board : Board A) {p q : ZMod M × ZMod M}
    (hp : p ∈ ordered A) (hq : q ∈ ordered A)
    (he : p.1-p.2 = q.1-q.2 ∨ p.1-p.2 = -(q.1-q.2)) :
    p = q ∨ p = q.swap := by
  obtain ⟨hb,ha⟩ := mem_ordered.mp hp
  obtain ⟨ha',ha⟩ := mem_erase.mp ha
  obtain ⟨hc,hd⟩ := mem_ordered.mp hq
  obtain ⟨hd',hd⟩ := mem_erase.mp hd
  rcases he with h|h
  · obtain ⟨e,g⟩ := board.difference hb ha hc hd ha'.symm hd'.symm h
    exact .inl (Prod.ext e g)
  · rw [neg_sub] at h
    obtain ⟨e,g⟩ := board.difference hb ha hd hc ha'.symm hd' h
    exact .inr (Prod.ext e g)

omit [NeZero M] in
lemma card_two_of_swap {X : Finset (ZMod M × ZMod M)}
    (h : ∀ p ∈ X, ∀ q ∈ X, p = q ∨ p = q.swap) : X.card ≤ 2 := by
  by_cases hh : X.Nonempty
  · obtain ⟨q,hq⟩ := hh
    have sub : X ⊆ {q,q.swap} := fun p hp => mem_insert.mpr ((h p hp q hq).imp_right mem_singleton.mpr)
    exact (card_le_card sub).trans ((card_insert_le ..).trans_eq (by simp))
  · simp [not_nonempty_iff_eq_empty.mp hh]

lemma order_three_count (board : Board A) :
    (classPairs A 2 (-2)).card + (classPairs A 2 0).card ≤ 2 := by
  have dis : Disjoint (classPairs A 2 (-2)) (classPairs A 2 0) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have t := (class_tag_eq hp).2
    have u := (class_tag_eq hq).2
    omega
  let X := classPairs A 2 (-2) ∪ classPairs A 2 0
  have data (p : ZMod M × ZMod M) (hp : p ∈ X) :
      p ∈ ordered A ∧ p.1 - p.2 ≠ 0 ∧ 3*(p.1-p.2) = 0 := by
    have hm : p ∈ ordered A ∧ matchType A p.1 p.2 = 2 := by
      rcases mem_union.mp hp with g|g <;> exact ⟨(mem_filter.mp g).1,(class_tag_eq g).1⟩
    obtain ⟨hb,ha⟩ := mem_ordered.mp hm.1
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact ⟨hm.1,sub_ne_zero.mpr hne.symm, by linear_combination type_two_eq board.valid hb ha hm.2⟩
  rw [← card_union_of_disjoint dis]
  refine card_two_of_swap fun p hp q hq => ?_
  obtain ⟨pA,pne,e⟩ := data p hp
  obtain ⟨qA,qne,f⟩ := data q hq
  exact diff_pm board pA qA (triple_pm pne qne e f)

theorem order_three (board : Board A) :
    (pairs A.card:ℝ) * (frac (profile A) 2 (-2) + frac (profile A) 2 0) ≤ 1 := by
  change _ * (classP A 2 (-2) + classP A 2 0) ≤ 1
  unfold classP
  rw [← add_div, ← mul_div_assoc]
  by_cases e : pairs A.card = 0
  · simp [e]
  have h : 0 < (pairs A.card:ℝ) := by positivity
  have hk : ((classPairs A 2 (-2)).card:ℝ) + (classPairs A 2 0).card ≤ 2 := by
    exact_mod_cast order_three_count board
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end
end FormalExchange
end

-- Adapted from FormalExchange.Children.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Pair (M : ℕ) := ZMod M × ZMod M

def eligible (A : Finset (ZMod M)) : Finset (Pair M) :=
  classPairs A 0 1 ∪ classPairs A 1 1

def marked (A : Finset (ZMod M)) : Finset (Pair M) :=
  (classPairs A 0 1).filter (fun p => (rankRows A p.1 p.2 2).Nonempty)

def active (A : Finset (ZMod M)) (p : Pair M) : Prop :=
  (helpers A p.1 p.2).Nonempty

def children (A : Finset (ZMod M)) : Finset (Pair M) := (eligible A).filter (active A)
def contributing (A : Finset (ZMod M)) : Finset (Pair M) := (marked A).filter (active A)

structure Kin (A : Finset (ZMod M)) (p q : Pair M) : Prop where
  left : p ∈ ordered A
  right : q ∈ ordered A
  parent : ProperRow A p.1 q.1 {q.2} {p.2}

variable {p q r : Pair M}

lemma Kin.symm (h : Kin A p q) : Kin A q p := ⟨h.right,h.left,h.parent.symm⟩

lemma Kin.helper (h : Kin A p q) : q.2 ∈ helpers A p.1 p.2 := by
  obtain ⟨hb,ha⟩ := mem_ordered.mp h.left
  obtain ⟨hc,hu⟩ := mem_ordered.mp h.right
  have ne : q.1 ≠ p.1 := by
    intro e
    have g := single_eq h.parent
    rw [e] at g
    exact (single_data h.parent).2.2.2.2.2.2 (add_left_cancel g)
  exact helper_iff.mpr ⟨q.1,mem_erase.mpr ⟨ne,hc⟩,h.parent⟩

lemma Kin.input (h : Kin A p q) : q.1 ∈ A.erase p.1 := by
  have g := single_eq h.parent
  refine mem_erase.mpr ⟨?_,(mem_ordered.mp h.right).1⟩
  intro e
  rw [e] at g
  exact (single_data h.parent).2.2.2.2.2.2 (add_left_cancel g)

lemma eligible_iff :
    p ∈ eligible A ↔ p ∈ ordered A ∧ (matchType A p.1 p.2 = 0 ∨ matchType A p.1 p.2 = 1) ∧
      helpTag A p.1 p.2 = 1 := by
  simp only [eligible,mem_union,classPairs,mem_filter,classTag,Prod.mk.injEq]
  tauto

lemma contributing_iff :
    p ∈ contributing A ↔ p ∈ ordered A ∧ matched A p.1 p.2 ∧
      helpTag A p.1 p.2 = 1 ∧ (rankRows A p.1 p.2 2).Nonempty ∧ active A p := by
  simp only [contributing,marked,classPairs,mem_filter,classTag,Prod.mk.injEq,matchType_zero,and_assoc]

lemma contributing_sub : contributing A ⊆ children A := by
  intro p hp
  obtain ⟨hp,m,j,_,g⟩ := contributing_iff.mp hp
  exact mem_filter.mpr ⟨eligible_iff.mpr ⟨hp,.inl (matchType_zero.mpr m),j⟩,g⟩

lemma child_helpers (hp : p ∈ children A) : (helpers A p.1 p.2).card = 1 := by
  obtain ⟨h,a⟩ := mem_filter.mp hp
  have k := (eligible_iff.mp h).2.2
  rcases tag_positive k le_rfl with ⟨e,_⟩|⟨_,e⟩
  · exact e
  · exact (Finset.Nonempty.ne_empty a e).elim

lemma Kin.unique (board : Board A) (hp : p ∈ children A) (h : Kin A p q) (g : Kin A p r) : q = r := by
  have e : q.2 = r.2 := card_le_one.mp (child_helpers hp).le _ h.helper _ g.helper
  have hp' := h.parent
  rw [e] at hp'
  exact Prod.ext (helper_unique board (mem_ordered.mp h.right).1 (mem_ordered.mp g.right).1
    hp' g.parent) e

lemma Kin.get_match (h : Kin A p q) (hv : Research.Modulus.Valid A) (m : matched A p.1 p.2) :
    ∃ v, ProperRow A p.1 p.2 {v} {q.2} := by
  obtain ⟨v,u,g⟩ := m
  have e := mem_singleton.mp (helper_forced hv g h.helper)
  exact ⟨v,e.symm ▸ g⟩

lemma Kin.other_match (h : Kin A p q) (k : ProperRow A p.1 p.2 {v} {q.2}) :
    FullRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨hv,_,_,_,_,_,_⟩ := single_data k
  obtain ⟨_,ha,_,_,_,_,_⟩ := single_data h.parent
  have ne : v ≠ p.2 := (single_data k).2.2.2.1
  refine ⟨singleton_subset_iff.mpr hv,singleton_subset_iff.mpr ha,by simp [ne],
    dblStamp_iff.mpr ⟨by simp,?_⟩⟩
  simp only [singleton_val,Multiset.sum_singleton]
  linear_combination single_eq k - single_eq h.parent

lemma Kin.sibling (board : Board A) (six : SixBound A)
    (h : Kin A p q) (m : matched A p.1 p.2) : q ∈ children A := by
  obtain ⟨hc,hu⟩ := mem_ordered.mp h.right
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have g := h.other_match k
  have ua : q.2 ≠ p.2 := (single_data h.parent).2.2.2.2.2.2
  have t := single_type_match board hc (mem_erase.mp hu).2 g (card_singleton v)
  have mt : matchType A q.1 q.2 = 0 ∨ matchType A q.1 q.2 = 1 := by
    rw [t]
    simp [rowType,ua]
    tauto
  have nonneg : 0 ≤ helpTag A q.1 q.2 := by
    rcases mt with e|e
    · exact (tag_matched board.valid (matchType_zero.mp e)).1
    · exact (tag_type_one board six hc hu e).1
  have he : helpers A q.1 q.2 ⊆ {p.2} := full_forces board.valid g (by simp [ua])
  have he' : helpers A q.1 q.2 = {p.2} :=
    Subset.antisymm he (singleton_subset_iff.mpr h.symm.helper)
  have activeq : active A q := ⟨_,h.symm.helper⟩
  have ej : helpTag A q.1 q.2 = 1 := by
    have no : helpers A q.2 q.1 = ∅ := by
      by_contra! hne
      simp [helpTag,hne,show (helpers A q.1 q.2).Nonempty from activeq] at nonneg
    simp [helpTag,helpCount,no,he']
  exact mem_filter.mpr ⟨eligible_iff.mpr ⟨h.right,mt,ej⟩,activeq⟩

lemma has_sibling (board : Board A) (six : SixBound A) (hp : p ∈ contributing A) :
    ∃ q ∈ children A, Kin A p q := by
  obtain ⟨hp,m,_,_,u,hu⟩ := contributing_iff.mp hp
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  obtain ⟨huA,_,_,ne,_,_,_⟩ := single_data g
  have h : Kin A p (c,u) := ⟨hp,mem_ordered.mpr ⟨(mem_erase.mp hc).2,
    mem_erase.mpr ⟨ne,huA⟩⟩,g⟩
  exact ⟨(c,u),h.sibling board six m,h⟩

end
end FormalExchange
end

-- Adapted from FormalExchange.OrderSix.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {p q : Pair M} {x y : ZMod M}

lemma Kin.other_proper (board : Board A) (h : Kin A p q) (m : matched A q.1 q.2)
    (k : ProperRow A p.1 p.2 {v} {q.2}) : ProperRow A q.1 q.2 {v} {p.2} := by
  obtain ⟨x,g⟩ := h.symm.get_match board.valid m
  have hh := h.other_match k
  have e := board.singleton_unique hh.pos hh.neg g.pos.sub g.neg.sub hh.disj g.disj
    (card_singleton _) (card_singleton _) (card_singleton _) (card_singleton _) (by
      have h' := (full_fixed A q.1 q.2).shift ({v},{p.2}) (mem_full.mpr hh)
      have g' := (full_fixed A q.1 q.2).shift ({x},{p.2}) (mem_full.mpr (proper_full g))
      exact h'.trans g'.symm)
  obtain rfl := singleton_inj.mp e.1
  exact g

lemma extra_letter (hv : Research.Modulus.Valid A) (m : ProperRow A b a {v} {u})
    (helper : u ∈ helpers A b a) (hit : (rankRows A b a 2).Nonempty) :
    ∃ x ∈ A, x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ u+u+x = v+v+a := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨hi,hsize⟩ := mem_filter.mp hi
  have g := (mem_higher.mp hi).1
  obtain ⟨vq,up⟩ := singleton_reversed hv (proper_full m) hi
  have aq : a ∈ i.2 := by
    by_contra miss
    exact disjoint_left.mp g.disj up (full_forces hv g miss helper)
  have va := (single_data m).2.2.2.1
  have Q : i.2 = {v,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset vq (singleton_subset_iff.mpr aq))
    rw [← g.balanced,hsize]
    simp [va]
  have hes : (i.1.erase u).card = 1 := by rw [card_erase_of_mem up,hsize]
  obtain ⟨x,hx⟩ := card_eq_one.mp hes
  have hx' : x ∈ i.1.erase u := by rw [hx]; simp
  obtain ⟨xu,xp⟩ := mem_erase.mp hx'
  have xv : x ≠ v := fun e => disjoint_left.mp g.disj xp (e.symm ▸ vq)
  have xa : x ≠ a := fun e => disjoint_left.mp g.disj xp (e.symm ▸ aq)
  have P : i.1 = {u,x} := by rw [← hx,insert_erase up]
  refine ⟨x,g.pos xp,xu,xv,xa,?_⟩
  have eq := g.eq
  rw [P,Q,val_sum_id,val_sum_id, sum_pair (Ne.symm xu),sum_pair va] at eq
  linear_combination eq - single_eq m

lemma extras_equal (hv : Research.Modulus.Valid A) (ha : a ∈ A) (hu : u ∈ A) (hv' : v ∈ A)
    (ua : u ≠ a) (hx : x ∈ A) (xu : x ≠ u) (xa : x ≠ a) (ex : u+u+x = v+v+a)
    (hy : y ∈ A) (ya : y ≠ a) (yu : y ≠ u) (ey : a+a+y = v+v+u) :
    x = y := by
  by_contra xy
  have emp : Supported A 0 := by intro _ h; simp at h
  refine impossible_twice hv hv' ((((emp.cons ha).cons hu).cons hy).cons hx)
    ?_ ((emp.cons hv').cons hv') ?_ ?_
  · simp [xy,xu,xa,yu,ya,ua]
  · simp
  · simp only [Multiset.sum_cons, Multiset.sum_zero]
    linear_combination ex + ey

lemma parent_two (board : Board A) (h : Kin A p q) :
    2*(p.1-q.1) ≠ 0 := by
  intro z
  exact (mem_erase.mp h.input).1 (board.double _ (mem_ordered.mp h.right).1 _
    (mem_ordered.mp h.left).1 (by linear_combination -z))

lemma parent_three (board : Board A) (h : Kin A p q) :
    3*(p.1-q.1) ≠ 0 := by
  intro z
  have hb := (mem_ordered.mp h.left).1
  have hc := (mem_ordered.mp h.right).1
  have ne := (mem_erase.mp h.input).1
  have g : FullRow A p.1 q.1 {p.1} {q.1} := by
    refine ⟨singleton_subset_iff.mpr hb,singleton_subset_iff.mpr hc,by simp [Ne.symm ne],
      dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp only [singleton_val,Multiset.sum_singleton]
    linear_combination z
  have e := single_type_match board hb hc g (card_singleton _)
  have f := matchType_zero.mpr (show matched A p.1 q.1 from ⟨_,_,h.parent⟩)
  simp [rowType,f] at e

theorem sibling_order (board : Board A) (hp : p ∈ contributing A) (hq : q ∈ contributing A)
    (h : Kin A p q) : 6*(p.1-q.1) = 0 := by
  obtain ⟨_,m,_,hit,_⟩ := contributing_iff.mp hp
  obtain ⟨_,m',_,hit',_⟩ := contributing_iff.mp hq
  obtain ⟨v,k⟩ := h.get_match board.valid m
  have k' := h.other_proper board m' k
  obtain ⟨x,hx,xu,_,xa,ex⟩ := extra_letter board.valid k h.helper hit
  obtain ⟨y,hy,ya,_,yu,ey⟩ := extra_letter board.valid k' h.symm.helper hit'
  obtain ⟨hu,ha,_,_,_,_,ua⟩ := single_data h.parent
  obtain rfl := extras_equal board.valid ha hu (single_data k).1 ua hx xu xa ex hy ya yu ey
  linear_combination 3 * single_eq h.parent - ex + ey

lemma Kin.same_parent (board : Board A) {r s : Pair M}
    (h : Kin A p q) (g : Kin A r s) (one : p.1 = r.1) (two : q.1 = s.1) :
    p = r ∧ q = s := by
  have f := h.parent
  rw [one,two] at f
  obtain ⟨x,y⟩ := single_unique board f g.parent
  exact ⟨Prod.ext one y,Prod.ext two x⟩

lemma sibling_once [NeZero M] (board : Board A) {r s : Pair M}
    (hp : p ∈ contributing A) (hq : q ∈ contributing A) (h : Kin A p q)
    (hr : r ∈ contributing A) (hs : s ∈ contributing A) (g : Kin A r s) :
    p = r ∨ p = s := by
  have diff := six_pm (parent_two board h) (parent_two board g) (parent_three board h)
    (parent_three board g) (sibling_order board hp hq h) (sibling_order board hr hs g)
  have pA : (p.1,q.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp h.left).1,h.input⟩
  have rA : (r.1,s.1) ∈ ordered A := mem_ordered.mpr ⟨(mem_ordered.mp g.left).1,g.input⟩
  rcases diff_pm board pA rA diff with e|e
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inl (h.same_parent board g one two).1
  · have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    exact .inr (h.same_parent board g.symm one two).1

end
end FormalExchange
end

-- Adapted from FormalExchange.Siblings.lean
section
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable {p q : Pair M} {m j : ℤ}

lemma class_swap (h : p ∈ classPairs A m j) : p.swap ∈ classPairs A m j := by
  obtain ⟨hb,ha,t⟩ := mem_classPairs.mp h
  obtain ⟨e,ha⟩ := mem_erase.mp ha
  exact mem_classPairs.mpr ⟨ha,mem_erase.mpr ⟨e.symm,hb⟩,(classTag_swap.trans t)⟩

lemma active_xor (t : helpTag A p.1 p.2 = j) (pos : 1 ≤ j) :
    active A p.swap ↔ ¬ active A p := by
  rcases tag_positive t pos with ⟨h,no⟩|⟨h,no⟩
  · have g : (helpers A p.1 p.2).Nonempty := card_pos.mp (by omega)
    simp [active,no,g]
  · have g : (helpers A p.2 p.1).Nonempty := card_pos.mp (by omega)
    simp [active,no,g]

lemma orientation_card {R : Finset (Pair M)}
    (closed : ∀ p ∈ R, p.swap ∈ R)
    (exclusive : ∀ p ∈ R, active A p.swap ↔ ¬ active A p) :
    2*(R.filter (active A)).card = R.card := by
  have eq : (R.filter (active A)).card = (R.filter (fun p => ¬ active A p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨closed p hp,fun k => (exclusive p hp).mp k h⟩
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨closed p hp,(exclusive p hp).mpr h⟩
  have h := card_filter_add_card_filter_not (s:=R) (active A)
  omega

lemma children_count (A : Finset (ZMod M)) :
    2*(children A).card = (classPairs A 0 1).card + (classPairs A 1 1).card := by
  have dis : Disjoint (classPairs A 0 1) (classPairs A 1 1) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have t := (class_tag_eq hp).1
    have u := (class_tag_eq hq).1
    omega
  rw [← card_union_of_disjoint dis]
  refine orientation_card ?_ (fun _ hp => active_xor (eligible_iff.mp hp).2.2 le_rfl)
  intro p hp
  rcases mem_union.mp hp with g | g
  · exact mem_union_left _ (class_swap g)
  · exact mem_union_right _ (class_swap g)

lemma contributing_count (A : Finset (ZMod M)) :
    2*(contributing A).card = (marked A).card := by
  refine orientation_card ?_ (fun _ hp => active_xor (class_tag_eq (mem_filter.mp hp).1).2 le_rfl)
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨class_swap hp,card_pos.mp ?_⟩
  rw [rankRows_swap]
  exact card_pos.mpr h

def siblingsOf (A : Finset (ZMod M)) :=
  (children A).filter fun q => ∃ p ∈ contributing A, Kin A p q

lemma sibling_count (board : Board A) (six : SixBound A) :
    (contributing A).card = (siblingsOf A).card := by
  choose f hf hg using fun p => fun hp : p ∈ contributing A => has_sibling board six hp
  apply card_bij f
  · intro p hp
    exact mem_filter.mpr ⟨hf p hp,p,hp,hg p hp⟩
  · intro p hp q hq e
    have k := hg q hq
    rw [← e] at k
    exact (hg p hp).symm.unique board (hf p hp) k.symm
  · intro q hq
    obtain ⟨_,p,hp,k⟩ := mem_filter.mp hq
    exact ⟨p,hp,(hg p hp).unique board (contributing_sub hp) k⟩

lemma both_siblings_count [NeZero M] (board : Board A) :
    (contributing A ∩ siblingsOf A).card ≤ 2 := by
  by_cases some : (contributing A ∩ siblingsOf A).Nonempty
  · obtain ⟨r,hr⟩ := some
    obtain ⟨hr,hr'⟩ := mem_inter.mp hr
    obtain ⟨_,s,hs,g⟩ := mem_filter.mp hr'
    have sub : contributing A ∩ siblingsOf A ⊆ {r,s} := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_inter.mp hp
      obtain ⟨_,q,hq,h⟩ := mem_filter.mp hp'
      exact mem_insert.mpr ((sibling_once board hp hq h.symm hr hs g.symm).imp_right mem_singleton.mpr)
    exact (card_le_card sub).trans ((card_insert_le ..).trans_eq (by simp))
  · simp [not_nonempty_iff_eq_empty.mp some]

theorem parent_count [NeZero M] (board : Board A) (six : SixBound A) :
    2*(marked A).card ≤ (classPairs A 0 1).card + (classPairs A 1 1).card + 4 := by
  have sub : contributing A ∪ siblingsOf A ⊆ children A :=
    union_subset contributing_sub (filter_subset ..)
  have ss := card_le_card sub
  have e := card_union_add_card_inter (contributing A) (siblingsOf A)
  have first := contributing_count A
  have second := children_count A
  have h := sibling_count board six
  have k := both_siblings_count board
  omega

lemma marked_count [NeZero M] (board : Board A) :
    countAt A.card (profile A) 0 1 2 = (marked A).card / (2*(pairs A.card:ℝ)) := by
  rw [count_identity board,classAvg]
  refine congrArg (fun z => z/(2*(pairs A.card:ℝ))) ?_
  calc
    _ = ∑ p ∈ classPairs A 0 1, if (rankRows A p.1 p.2 2).Nonempty then (1:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have t := matched_two board (matchType_zero.mp (class_tag_eq hp).1)
      split_ifs with h
      · rw [show (rankRows A p.1 p.2 2).card = 1 from Nat.le_antisymm t (card_pos.mpr h)]
        simp
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := by rw [← sum_filter, marked]; simp

theorem siblings [NeZero M] (board : Board A) (six : SixBound A) :
    2*countAt A.card (profile A) 0 1 2 ≤
      frac (profile A) 0 1 + frac (profile A) 1 1 + 2/(pairs A.card:ℝ) := by
  rw [marked_count board]
  change _ ≤ classP A 0 1 + classP A 1 1 + _
  have g : 2*((marked A).card:ℝ) ≤
      (classPairs A 0 1).card + ((classPairs A 1 1).card:ℝ) + 4 := by
    exact_mod_cast parent_count board six
  unfold classP
  rw [← mul_div_assoc, show (2:ℝ)/(pairs A.card) = 4/(2*(pairs A.card:ℝ)) by ring,
    ← add_div,← add_div]
  exact div_le_div_of_nonneg_right g (by positivity)

end
end FormalExchange
end

-- Adapted from FormalSteps.Types.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

abbrev degree (A : Finset (ZMod M)) (c b : ZMod M) :=
  (helpers A b (step c b)).card

lemma degree_bound (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b + 1 ≤ (domain A c).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using helper_size board hb (mem_erase.mpr ⟨ab,ha⟩)

lemma degree_followed (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (ha : step c b ∈ domain A c) :
    degree A c b + 2 ≤ (domain A c).card := by
  obtain ⟨hb,ha'⟩ := mem_domain.mp hb
  simpa only [degree,center_step] using
    helper_followed board hb (mem_erase.mpr ⟨ab,ha'⟩) (by rwa [center_step])

lemma degree_not_two (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) : step c (step c b) ≠ b := by
  intro e
  have ha := mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact (mem_domain.mp hb).1⟩
  have t := degree_followed board hb ab ha
  exact no_two board (by omega) hb e

lemma high_tag (board : Board A) (high : 2 ≤ (helpers A b a).card) :
    helpTag A b a = ((helpers A b a).card : ℤ) := by
  have no : helpers A a b = ∅ := by
    by_contra e
    have := (both_helpers board.valid
      (card_pos.mp (by omega : 0 < (helpers A b a).card))
      (nonempty_iff_ne_empty.mpr e)).1
    omega
  simp [helpTag,helpCount,no]

lemma many_active {p : Pair M} (h : p ∈ classPairs A m j) (pos : 1 ≤ j)
    (act : active A p) : (helpers A p.1 p.2).card = j := by
  rcases tag_positive (class_tag_eq h).2 (by omega) with ⟨u,_⟩ | ⟨_,u⟩
  · simpa using u
  · exact (act.ne_empty u).elim

lemma following_match (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) (ha : step c b ∈ domain A c) :
    matchType A b (step c b) = 1 := by
  have out := center_outside board (show 2 ≤ (domain A c).card by
    have := degree_bound board hb ab; omega)
  have no := degree_not_two board hb ab big
  obtain ⟨hbA,haA⟩ := mem_domain.mp hb
  have h : FullRow A b (step c b) {step c (step c b)} {step c b} := by
    refine ⟨singleton_subset_iff.mpr (mem_domain.mp ha).2,singleton_subset_iff.mpr haA,
      by simp [step_ne out haA],dblStamp_iff.mpr ⟨by simp,?_⟩⟩
    simp [step]
    abel
  rw [single_type_match board hbA haA h (card_singleton _)]
  simp [rowType,Ne.symm no]

lemma has_following (board : Board A) (hb : b ∈ domain A c)
    (big : 2 ≤ degree A c b) (exists_match : matchType A b (step c b) ≠ -1) :
    step c b ∈ domain A c := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have hm : ∃ t : ℕ, matchType A b (step c b) = t := by
    rcases match_cases A b (step c b) with h | h | h | h
    · exact (exists_match h).elim
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨t,mt⟩ := hm
  obtain ⟨⟨P,Q⟩,hp⟩ := full_if_matchType board.valid hb ha mt
  obtain ⟨h,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b (step c b) P Q at h
  have one : P.card = 1 := r
  have one' := h.balanced.symm.trans one
  have qa : step c b ∈ Q := by
    by_contra e
    have bound := card_le_card (full_forces board.valid h e)
    unfold degree at big
    omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp one
  obtain ⟨a,rfl⟩ := card_eq_one.mp one'
  obtain rfl := mem_singleton.mp qa
  have u := type_one_follow h
  rw [center_step] at u
  exact mem_domain.mpr ⟨ha, u.symm ▸ h.pos (mem_singleton_self x)⟩

lemma type_by_start (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (big : 2 ≤ degree A c b) :
    matchType A b (step c b) = if b ∈ starts A c then 1 else -1 := by
  split_ifs with h
  · exact following_match board hb ab big (mem_starts.mp h).2
  · exact Classical.byContradiction fun e => h (mem_starts.mpr ⟨hb,has_following board hb big e⟩)

lemma endpoint_of_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) (row : FullRow A b (step c b) P Q) : step c b ∈ Q := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hz,hb⟩ := mem_starts.mp hz
  obtain ⟨bA,aA⟩ := mem_domain.mp hb
  have bq := row.out_b (unique_of_valid board.valid) bA aA
  by_contra e
  refine impossible_twice board.valid (mem_domain.mp hz).1
    (((Supported.of_sub row.neg).cons bA).cons aA) ?_ (Supported.of_sub row.pos) ?_ ?_
  · simp [Multiset.nodup_cons,ne,e,bq,Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def,row.balanced]
  · have eq := row.eq
    rw [Multiset.sum_cons,Multiset.sum_cons]
    unfold step at *
    linear_combination -eq

lemma no_proper_end (board : Board A) (ne : step c b ≠ b)
    (h : b ∈ ends A c) : properHigh A b (step c b) = 0 := by
  apply sum_eq_zero
  intro i hi
  have q := endpoint_of_end board ne h (mem_higher.mp hi).1
  have k : rowType b (step c b) i.1 i.2 ≠ 0 := by
    unfold rowType; rw [if_pos q]; omega
  simp [k]

end
end FormalSteps
end

-- Adapted from FormalSteps.Degree.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

def around (A : Finset (ZMod M)) (c b : ZMod M) :=
  ((domain A c).erase b).erase (step c b)

lemma mem_around : z ∈ around A c b ↔ z ≠ step c b ∧ z ≠ b ∧ z ∈ domain A c := by
  rw [around,mem_erase,mem_erase]

lemma degree_around (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b) :
    degree A c b = ((around A c b).filter (fun z => step c z ≠ b)).card := by
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  rw [degree,helper_card board hb (mem_erase.mpr ⟨ab,ha⟩),otherInputs,others,center_step]
  rfl

lemma degree_predecessor (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (no2 : step c (step c b) ≠ b) :
    degree A c b + (if b ∈ ends A c then 1 else 0) = (around A c b).card := by
  rw [degree_around board hb ab]
  split_ifs with pred
  · obtain ⟨z,hz,eq⟩ := mem_image.mp pred
    have zd := (mem_starts.mp hz).1
    have mem : z ∈ around A c b := mem_around.mpr
      ⟨fun h => no2 (h ▸ eq),fun h => ab (h ▸ eq),zd⟩
    have e : (around A c b).filter (fun z => step c z ≠ b) = (around A c b).erase z := by
      ext x
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun k => h.2 (k.symm ▸ eq),h.1⟩,fun h => ⟨h.2,fun k =>
        h.1 (step_inj board (domain_sub A c (mem_around.mp h.2).2.2)
          (domain_sub A c zd) (k.trans eq.symm))⟩⟩
    rw [e,card_erase_add_one mem]
  · rw [add_zero,filter_true_of_mem]
    intro x hx ex
    exact pred (mem_image.mpr ⟨x,mem_starts.mpr ⟨(mem_around.mp hx).2.2,ex.symm ▸ hb⟩,ex⟩)

def skipped (A : Finset (ZMod M)) (c b : ZMod M) :=
  1 + (if b ∈ starts A c then 1 else 0) + (if b ∈ ends A c then 1 else 0)

lemma degree_skipped (board : Board A) (hb : b ∈ domain A c) (ab : step c b ≠ b)
    (no2 : step c (step c b) ≠ b) :
    degree A c b + skipped A c b = (domain A c).card := by
  have p := degree_predecessor board hb ab no2
  have q := card_erase_add_one hb
  unfold around at p
  unfold skipped
  by_cases h : b ∈ starts A c
  · rw [if_pos h]
    have := card_erase_add_one (mem_erase.mpr ⟨ab,(mem_starts.mp h).2⟩)
    omega
  · rw [if_neg h]
    have ne : step c b ∉ (domain A c).erase b := fun u =>
      h (mem_starts.mpr ⟨hb,(mem_erase.mp u).2⟩)
    rw [erase_eq_of_notMem ne] at p
    omega

def sectionAt (A : Finset (ZMod M)) (c : ZMod M) (m : ℤ) (j : ℕ) :=
  (domain A c).filter fun b => step c b ≠ b ∧ matchType A b (step c b) = m ∧ degree A c b = j

lemma mem_section : b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧ step c b ≠ b ∧
    matchType A b (step c b) = m ∧ degree A c b = j := mem_filter

lemma degree_at (board : Board A) (big : 2 ≤ j) :
    b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧
      (if b ∈ starts A c then (1:ℤ) else -1) = m ∧ j + skipped A c b = (domain A c).card := by
  rw [mem_section]
  constructor
  · rintro ⟨hb,ab,mtype,rfl⟩
    exact ⟨hb,(type_by_start board hb ab big).symm.trans mtype,
      degree_skipped board hb ab (degree_not_two board hb ab big)⟩
  rintro ⟨hb,t,eq⟩
  have size : 3 ≤ (domain A c).card := by unfold skipped at eq; omega
  have ab := step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb)
  have no2 : step c (step c b) ≠ b := by
    intro e
    have hs : b ∈ starts A c := mem_starts.mpr
      ⟨hb,mem_domain.mpr ⟨(mem_domain.mp hb).2,by rw [e]; exact domain_sub A c hb⟩⟩
    rw [skipped,if_pos hs] at eq
    exact no_two board (by omega) hb e
  have k := degree_skipped board hb ab no2
  exact ⟨hb,ab,(type_by_start board hb ab (by omega)).trans t,by omega⟩

end
end FormalSteps
end

-- Adapted from FormalSteps.Shapes.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def initial (A : Finset (ZMod M)) (c : ZMod M) := starts A c \ ends A c
def finalStep (A : Finset (ZMod M)) (c : ZMod M) := ends A c \ starts A c
def middle (A : Finset (ZMod M)) (c : ZMod M) := starts A c ∩ ends A c

lemma initial_final (board : Board A) (c : ZMod M) :
    (initial A c).card = (finalStep A c).card := by
  have p := card_sdiff_add_card_inter (starts A c) (ends A c)
  have q := card_sdiff_add_card_inter (ends A c) (starts A c)
  rw [inter_comm,ends_card board] at q
  unfold initial finalStep
  omega

lemma initial_middle (A : Finset (ZMod M)) (c : ZMod M) :
    (initial A c).card + (middle A c).card = (starts A c).card :=
  card_sdiff_add_card_inter _ _

lemma decomposition (board : Board A) (c : ZMod M) :
    (isolated A c).card + 2*(initial A c).card + (middle A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  have h := card_sdiff_add_card_eq_card sub
  have u := card_union_add_card_inter (starts A c) (ends A c)
  rw [ends_card board] at u
  have k := initial_middle A c
  unfold initial middle at *
  unfold isolated
  omega

lemma mem_middle : b ∈ middle A c ↔ b ∈ starts A c ∧ b ∈ ends A c := mem_inter
lemma mem_initial : b ∈ initial A c ↔ b ∈ starts A c ∧ b ∉ ends A c := mem_sdiff
lemma mem_final : b ∈ finalStep A c ↔ b ∈ ends A c ∧ b ∉ starts A c := mem_sdiff
lemma mem_isolated : b ∈ isolated A c ↔ b ∈ domain A c ∧ b ∉ starts A c ∧ b ∉ ends A c := by
  rw [isolated,mem_sdiff,mem_union,not_or]

lemma mem_triangle : b ∈ triangles A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c ∧
    step c (step c b) ∈ domain A c ∧ step c (step c (step c b)) = b ∧ step c b ≠ b :=
  mem_filter

lemma middle_eq (board : Board A) (noFour : NoFour A) (size : 4 ≤ (domain A c).card) :
    middle A c = triangles A c := by
  ext b
  rw [mem_middle,mem_triangle]
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hb'⟩ := mem_starts.mp hx
    have ha := (mem_starts.mp hb).2
    have e := noFour.return_third board size hx hb' ha
    exact ⟨hb',ha,e.symm ▸ hx,congrArg (step c) e,
      step_ne (center_outside board (by omega : 2 ≤ (domain A c).card)) (domain_sub A c hb')⟩
  · rintro ⟨hb,ha,hx,e,_⟩
    exact ⟨mem_starts.mpr ⟨hb,ha⟩,mem_image.mpr
      ⟨_,mem_starts.mpr ⟨hx,by rw [e]; exact hb⟩,e⟩⟩

lemma middle_empty (board : Board A) (noFour : NoFour A) (size : 6 ≤ (domain A c).card) :
    middle A c = ∅ :=
  disjoint_iff_inter_eq_empty.mp (short_at_six board noFour size).disjoint

lemma starts_sub (A : Finset (ZMod M)) (c : ZMod M) : starts A c ⊆ domain A c := filter_subset ..
lemma ends_sub (A : Finset (ZMod M)) (c : ZMod M) : ends A c ⊆ domain A c := by
  rw [ends_eq]; exact inter_subset_left

def atSize (A : Finset (ZMod M)) (c : ZMod M) (r : ℕ) (S : Finset (ZMod M)) :=
  if (domain A c).card = r then S else ∅

lemma mem_atSize {r : ℕ} : b ∈ atSize A c r S ↔ (domain A c).card = r ∧ b ∈ S := by
  unfold atSize; split <;> simp_all

variable {j : ℕ}

lemma section_unmatched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) ∪ atSize A c (j+2) (finalStep A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_isolated,mem_final]
  have e : b ∈ ends A c → b ∈ domain A c := fun h => ends_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto

lemma section_matched (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    sectionAt A c 1 j = atSize A c (j+2) (initial A c) ∪ atSize A c (j+3) (middle A c) := by
  ext b
  rw [degree_at board big,mem_union,mem_atSize,mem_atSize,mem_initial,mem_middle]
  have e : b ∈ starts A c → b ∈ domain A c := fun h => starts_sub A c h
  by_cases p : b ∈ starts A c <;> by_cases q : b ∈ ends A c <;>
    simp [skipped,p,q] <;> tauto

end
end FormalSteps
end

-- Adapted from FormalSteps.Reindex.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

lemma active_weight (A : Finset (ZMod M)) (m : ℤ) (pos : 1 ≤ j)
    (F : ZMod M → ZMod M → ℝ) (sym : ∀ b a, F b a = F a b) :
    (∑ p ∈ classPairs A m j, F p.1 p.2) =
      2 * ∑ p ∈ (classPairs A m j).filter (active A), F p.1 p.2 := by
  rw [← sum_filter_add_sum_filter_not (classPairs A m j) (active A),two_mul]
  congr 1
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => sym _ _)
  · intro p hp
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨class_swap hp,(active_xor (class_tag_eq hp).2 (by omega)).mpr u⟩
  · intro p hp
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨class_swap hp,fun h => (active_xor (class_tag_eq hp).2 (by omega)).mp h u⟩

lemma section_fiber (board : Board A) (c : ZMod M) (m : ℤ) (big : 2 ≤ j)
    (F : ZMod M → ZMod M → ℝ) :
    (∑ p ∈ ((classPairs A m j).filter (active A)).filter
        (fun p => center p.1 p.2 = c), F p.1 p.2) =
      ∑ b ∈ sectionAt A c m j, F b (step c b) := by
  refine sum_bij' (fun p _ => p.1) (fun b _ => (b,step c b)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    obtain ⟨hf,rfl⟩ := mem_filter.mp hp
    obtain ⟨hc,act⟩ := mem_filter.mp hf
    obtain ⟨hb,ha,_⟩ := mem_classPairs.mp hc
    obtain ⟨ab,ha⟩ := mem_erase.mp ha
    rw [mem_section,degree,step_center]
    exact ⟨domain_input hb ha,ab,(class_tag_eq hc).1,many_active hc (by omega) act⟩
  · intro b hb
    obtain ⟨hb,ne,mtype,d⟩ := mem_section.mp hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    have act : active A (b,step c b) := card_pos.mp (show 0 < degree A c b by omega)
    have tag : classTag A b (step c b) = (m,(j:ℤ)) := by
      unfold degree at d
      rw [classTag,mtype,high_tag board (by omega),d]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_classPairs.mpr
      ⟨hb,mem_erase.mpr ⟨ne,ha⟩,tag⟩,act⟩,center_step ..⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2,step_center]
  · intro p hp
    rw [← (mem_filter.mp hp).2,step_center]

variable [NeZero M]

lemma by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j)
    (F : ZMod M → ZMod M → ℝ) (sym : ∀ b a, F b a = F a b) :
    (pairs A.card : ℝ) * classAvg A m j F =
      ∑ c : ZMod M, ∑ b ∈ sectionAt A c m j, F b (step c b) := by
  rw [classAvg,active_weight A m (by omega : 1 ≤ j) F sym]
  have pos := pairs_positive size
  have g : (∑ p ∈ (classPairs A m j).filter (active A), F p.1 p.2) =
      ∑ c : ZMod M, ∑ b ∈ sectionAt A c m j, F b (step c b) := by
    rw [← Finset.sum_fiberwise _ (fun p : Pair M => center p.1 p.2)]
    exact sum_congr rfl fun c _ => section_fiber board c m big F
  rw [g]
  field_simp

lemma count_by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j) :
    (pairs A.card : ℝ) * frac (profile A) m j =
      ∑ c : ZMod M, ((sectionAt A c m j).card : ℝ) := by
  have g := by_center board size m big (fun _ _ => 1) (fun _ _ => rfl)
  rw [avg_const] at g
  simpa using g

end
end FormalSteps
end

-- Adapted from FormalSteps.Triangle.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

lemma closed_starts (board : Board A) (sub : S ⊆ domain A c) (size : S.card = 3)
    (sum : S.val.sum = S.card • c) (closed : S.image (step c) = S) :
    starts A c = S ∧ ends A c = S := by
  have within : ∀ y ∈ S, step c y ∈ S := by
    intro y hy
    rw [← closed]
    exact mem_image_of_mem _ hy
  have rev (y : ZMod M) (hy : y ∈ A) (f : step c y ∈ S) : y ∈ S := by
    rw [← closed] at f
    obtain ⟨x,hx,e⟩ := mem_image.mp f
    exact step_inj board (domain_sub A c (sub hx)) hy e ▸ hx
  have same : starts A c = S := by
    refine Subset.antisymm ?_ (fun y hy => mem_starts.mpr ⟨sub hy,sub (within y hy)⟩)
    intro x hx
    by_contra miss
    obtain ⟨xd,yd⟩ := mem_starts.mp hx
    have out : step c (step c x) ∈ A\S :=
      mem_sdiff.mpr ⟨(mem_domain.mp yd).2,fun e => miss (rev _ (domain_sub A c xd)
        (rev _ (domain_sub A c yd) e))⟩
    have h := (cap_start hx).more (Supported.of_sub (show A\S ⊆ A from sdiff_subset))
      (Multiset.singleton_le.mpr out)
    exact impossible_deletion board.valid (sub.trans (domain_sub A c))
      (card_pos.mp (by omega)) sum (by rwa [size])
  exact ⟨same,by rw [ends,same,closed]⟩

lemma triangle_closed (board : Board A) (size : 4 ≤ (domain A c).card)
    (tri : (triangles A c).Nonempty) :
    (starts A c).card = 3 ∧ ends A c = starts A c := by
  obtain ⟨b,hb⟩ := tri
  obtain ⟨hb,ha,hd,e,ab⟩ := mem_triangle.mp hb
  have out := center_outside board (by omega : 2 ≤ (domain A c).card)
  have ba := Ne.symm ab
  have bd := Ne.symm (no_two board size hb)
  have ad := Ne.symm (step_ne out (domain_sub A c ha))
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ domain A c := insert_subset hb (insert_subset ha (singleton_subset_iff.mpr hd))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have closed : S.image (step c) = S := by
    ext x; simp [S,e]; tauto
  obtain ⟨eq,eq'⟩ := closed_starts board sub k sum closed
  exact ⟨eq ▸ k,eq'.trans eq.symm⟩

lemma middle_structure (board : Board A) (noFour : NoFour A)
    (size : 4 ≤ (domain A c).card) (some : (middle A c).Nonempty) :
    (middle A c).card = 3 ∧ starts A c = triangles A c ∧ (initial A c).card = 0 := by
  have ht := middle_eq board noFour size
  obtain ⟨len,eq⟩ := triangle_closed board size (ht ▸ some)
  have e : middle A c = starts A c := by simp [middle,eq]
  exact ⟨e.symm ▸ len,e.symm.trans ht,by simp [initial,eq]⟩

lemma triangle_estimate (board : Board A) (noFour : NoFour A)
    (size : (domain A c).card = 5) :
    2 * (middle A c).card ≤ 3 * (isolated A c).card := by
  by_cases some : (middle A c).Nonempty
  · obtain ⟨p,_,q⟩ := middle_structure board noFour (by omega) some
    have := decomposition board c
    omega
  · simp [not_nonempty_iff_eq_empty.mp some]

lemma triangle_necessary (board : Board A) (noFour : NoFour A)
    (size : (domain A c).card = 5) (small : A.card ≤ 7) :
    (middle A c).card = 3 ∧ (initial A c).card = 0 ∧ (isolated A c).card = 2 := by
  have a := occupancy board c
  have b := decomposition board c
  have d := initial_middle A c
  have some := card_pos.mp (by omega : 0 < (middle A c).card)
  obtain ⟨p,_,q⟩ := middle_structure board noFour (by omega) some
  omega

end
end FormalSteps
end

-- Adapted from FormalSteps.Frequencies.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {r j : ℕ}

def amount (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) : ℝ :=
  ∑ c : ZMod M, ((atSize A c r (F c)).card:ℝ)

abbrev isolatedCount (A : Finset (ZMod M)) := amount A (isolated A)
abbrev pathCount (A : Finset (ZMod M)) := amount A (initial A)
abbrev middleCount (A : Finset (ZMod M)) := amount A (middle A)

lemma amount_nonnegative (A : Finset (ZMod M)) (F : ZMod M → Finset (ZMod M)) (r : ℕ) :
    0 ≤ amount A F r := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma amount_above (six : SixBound A) (F : ZMod M → Finset (ZMod M)) (hi : 6 < r) :
    amount A F r = 0 := by
  apply sum_eq_zero
  intro c _
  have := six c
  simp [atSize,show (domain A c).card ≠ r by omega]

lemma no_middle (board : Board A) (noFour : NoFour A) (big : 6 ≤ r) :
    middleCount A r = 0 := by
  apply sum_eq_zero
  intro c _
  unfold atSize
  split_ifs with h
  · rw [middle_empty board noFour (by omega),card_empty,Nat.cast_zero]
  · simp

lemma unmatched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * unmatched (profile A) j =
      isolatedCount A (j+1) + pathCount A (j+2) := by
  rw [unmatched,count_by_center board size _ big,isolatedCount,pathCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_unmatched board c big]
  by_cases e : (domain A c).card = j+2
  · simp [atSize,e,initial_final board]
  · simp [atSize,e]

lemma matched_count (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + middleCount A (j+3) := by
  rw [singleMatch,count_by_center board size _ big,pathCount,middleCount,amount,amount,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [section_matched board c big]
  by_cases e : (domain A c).card = j+3
  · simp [atSize,e]
  · simp [atSize,e]

lemma triangle_count (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * profile A .tri = middleCount A 5 := by
  have pos := pairs_positive size
  change _ * triFreq A = _
  rw [triFreq,mul_div_cancel₀ _ pos.ne']
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,if_pos h,if_pos h,middle_eq board noFour (by omega)]
  · simp [h,atSize]

lemma matched_count' (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j =
      pathCount A (j+2) + (pairs A.card:ℝ) * (if j = 2 then profile A .tri else 0) := by
  rw [matched_count board size big]
  by_cases eq : j = 2
  · rw [if_pos eq,eq,triangle_count board noFour size]
  · rw [if_neg eq,mul_zero,no_middle board noFour (by omega)]

lemma total_triangles (board : Board A) (noFour : NoFour A) :
    2 * middleCount A 5 ≤ 3 * isolatedCount A 5 := by
  rw [middleCount,isolatedCount,amount,amount,mul_sum,mul_sum]
  apply sum_le_sum
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,atSize,if_pos h,if_pos h]
    exact_mod_cast triangle_estimate board noFour h
  · simp [h,atSize]

end
end FormalSteps
end

-- Adapted from FormalSteps.Proper.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {j : ℕ}

lemma isolated_weight (board : Board A) (c : ZMod M) (big : 2 ≤ j) :
    (2:ℝ)^(j+2) * (∑ b ∈ sectionAt A c (-1) j, properHigh A b (step c b)) ≤
      ((atSize A c (j+1) (isolated A c)).card:ℝ) := by
  by_cases e : (domain A c).card = j+1
  · have eq : sectionAt A c (-1) j = atSize A c (j+1) (isolated A c) := by
      rw [section_unmatched board c big]; simp [atSize,e]
    rw [← eq,mul_sum]
    calc
      _ ≤ ∑ _b ∈ sectionAt A c (-1) j, (1:ℝ) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨_,_,_,d⟩ := mem_section.mp hb
        have k := (pointwise_proper board (b:=b) (a:=step c b) (j:=(j:ℤ))
          (by simpa using d) (by omega)).1
        rw [helperLimit,if_neg (by omega),Int.toNat_natCast] at k
        exact (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by field_simp)
      _ = _ := by simp
  · have zero (b : ZMod M) (hb : b ∈ sectionAt A c (-1) j) : properHigh A b (step c b) = 0 := by
      have q := (mem_section.mp hb).2.1
      rw [section_unmatched board c big,mem_union,mem_atSize,mem_atSize] at hb
      exact no_proper_end board q (mem_final.mp (hb.resolve_left (fun u => e u.1)).2).1
    rw [sum_eq_zero zero,mul_zero]
    positivity

lemma scaled_proper (board : Board A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    (2:ℝ)^(j+2) * ((pairs A.card:ℝ) * properPart A.card (profile A) (-1) j) ≤
      isolatedCount A (j+1) := by
  rw [proper_identity board,by_center board size (-1) big _ (properHigh_swap A),mul_sum]
  exact sum_le_sum fun c _ => isolated_weight board c big

theorem last (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    2^(j+2)*properPart A.card (profile A) (-1) j ≤
      unmatched (profile A) j - singleMatch (profile A) j + (if j = 2 then profile A .tri else 0) := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  rw [mul_add,mul_sub,unmatched_count board size big,matched_count' board noFour size big]
  linarith only [scaled_proper board size big]

theorem triangle (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    profile A .tri ≤ singleMatch (profile A) 2 := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  have e := matched_count' board noFour size (show 2 ≤ 2 from le_rfl)
  norm_num at e
  rw [e]
  exact le_add_of_nonneg_left (amount_nonnegative ..)

theorem tri_unit (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    inUnit (profile A .tri) := by
  refine ⟨?_,(triangle board noFour size).trans (classP_unit A 1 2).2⟩
  apply nonneg_of_mul_nonneg_right _ (pairs_positive size)
  rw [triangle_count board noFour size]
  exact amount_nonnegative ..

lemma isolated_at (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 3 ≤ j) :
    (pairs A.card:ℝ) * (unmatched (profile A) j - singleMatch (profile A) j) =
      isolatedCount A (j+1) := by
  have two : 2 ≤ j := by omega
  rw [mul_sub,unmatched_count board size two,matched_count' board noFour size two,if_neg (by omega)]
  ring

theorem isolated_estimate (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    2*profile A .tri ≤ 3*(unmatched (profile A) 4-singleMatch (profile A) 4) := by
  apply le_of_mul_le_mul_left _ (pairs_positive size)
  have e := isolated_at board noFour size (by decide : 3 ≤ 4)
  norm_num at e
  rw [mul_left_comm,mul_left_comm _ 3,triangle_count board noFour size,e]
  exact total_triangles board noFour

end
end FormalSteps
end

-- Adapted from FormalSteps.Equations.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {j r : ℕ}

abbrev inputs (A : Finset (ZMod M)) := amount A (domain A)

lemma input_count (board : Board A) (r : ℕ) :
    inputs A r = isolatedCount A r + 2 * pathCount A r + middleCount A r := by
  unfold inputs isolatedCount pathCount middleCount amount
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases e : (domain A c).card = r
  · simp only [atSize,if_pos e]
    exact_mod_cast (decomposition board c).symm
  · simp [atSize,e]

lemma count_paths (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card)
    (big : 3 ≤ j) :
    (pairs A.card:ℝ) * singleMatch (profile A) j = pathCount A (j+2) := by
  rw [matched_count' board noFour size (by omega : 2 ≤ j),if_neg (by omega),mul_zero,add_zero]

lemma exact_five (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I5 (profile A) = inputs A 5 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 4)
  have p := count_paths board noFour size (by decide : 3 ≤ 3)
  norm_num at i p
  rw [I5,input_count board,mul_add,mul_add,mul_left_comm _ 2,i,p,triangle_count board noFour size]

lemma exact_six (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I6 (profile A) = inputs A 6 := by
  have i := unmatched_count board size (by decide : 2 ≤ 5)
  have p := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at i p
  rw [pathCount,amount_above six _ (by decide),add_zero] at i
  rw [I6,input_count board,mul_add,mul_left_comm _ 2,i,p,no_middle board noFour le_rfl,add_zero]

lemma partial_four (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I4' (profile A) = isolatedCount A 4 + 2 * pathCount A 4 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 3)
  have p := matched_count' board noFour size (by decide : 2 ≤ 2)
  norm_num at i p
  rw [I4',mul_add,mul_left_comm _ 2,i,mul_sub,p,add_sub_cancel_right]

lemma four_le (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * I4' (profile A) ≤ inputs A 4 := by
  rw [partial_four board noFour size,input_count board]
  exact le_add_of_nonneg_right (amount_nonnegative ..)

lemma small_path (board : Board A) (noFour : NoFour A) (small : A.card ≤ 7) :
    pathCount A 5 = 0 := by
  apply sum_eq_zero
  intro c _
  by_cases h : (domain A c).card = 5
  · rw [atSize,if_pos h,(triangle_necessary board noFour h small).2.1,Nat.cast_zero]
  · simp [h,atSize]

lemma small_triangle (board : Board A) (noFour : NoFour A) (small : A.card ≤ 7) :
    3 * isolatedCount A 5 = 2 * middleCount A 5 := by
  rw [isolatedCount,middleCount,amount,amount,mul_sum,mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases h : (domain A c).card = 5
  · obtain ⟨p,_,q⟩ := triangle_necessary board noFour h small
    rw [atSize,atSize,if_pos h,if_pos h,p,q]
    norm_num
  · simp [h,atSize]

theorem small_equality (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (small : A.card ≤ 7) :
    3*(unmatched (profile A) 4-singleMatch (profile A) 4) - 2*profile A .tri +
      singleMatch (profile A) 3 = 0 := by
  have i := isolated_at board noFour size (by decide : 3 ≤ 4)
  have p := count_paths board noFour size (by decide : 3 ≤ 3)
  norm_num at i p
  apply mul_left_cancel₀ (pairs_positive size).ne'
  rw [mul_add,mul_sub,mul_left_comm _ 3,mul_left_comm _ 2,i,p,triangle_count board noFour size,
    small_path board noFour small,small_triangle board noFour small]
  ring

end
end FormalSteps
end

-- Adapted from FormalSteps.Weight.lean
section
namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

def paid (x : Var → ℝ) :=
  ∑ c ∈ classes.toFinset, if 3 ≤ c.2 then frac x c.1 c.2
    else if c.2 = 2 then frac x c.1 c.2 / 3 else 0

lemma paid_expansion (x : Var → ℝ) :
    paid x = (unmatched x 2 + singleMatch x 2)/3 +
      unmatched x 3 + singleMatch x 3 + unmatched x 4 + singleMatch x 4 + unmatched x 5 := by
  rw [paid,List.sum_toFinset _ (show classes.Nodup by decide)]
  norm_num [classes,unmatched,singleMatch]
  ring

variable [NeZero M]

lemma match_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * singleMatch (profile A) 2 = pathCount A 4 + middleCount A 5 := by
  have p := matched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p

lemma unmatch_two_counts (board : Board A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 = isolatedCount A 3 + pathCount A 4 := by
  have p := unmatched_count board size (show 2 ≤ 2 from le_rfl)
  norm_num at p
  exact p

lemma paid_bound (board : Board A) (noFour : NoFour A) (six : SixBound A) (size : 2 ≤ A.card) :
    (pairs A.card:ℝ) * paid (profile A) ≤ inputs A 3/3 + inputs A 4 + inputs A 5 + inputs A 6 := by
  have v3 := unmatched_count board size (by decide : 2 ≤ 3)
  have v4 := unmatched_count board size (by decide : 2 ≤ 4)
  have v5 := unmatched_count board size (by decide : 2 ≤ 5)
  have b3 := count_paths board noFour size (by decide : 3 ≤ 3)
  have b4 := count_paths board noFour size (by decide : 3 ≤ 4)
  norm_num at v3 v4 v5 b3 b4
  rw [pathCount,amount_above six _ (by decide),add_zero] at v5
  rw [paid_expansion,input_count board 3,input_count board 4,input_count board 5,input_count board 6]
  have np (r : ℕ) : 0 ≤ pathCount A r := amount_nonnegative ..
  have nm (r : ℕ) : 0 ≤ middleCount A r := amount_nonnegative ..
  linarith only [v3,v4,v5,b3,b4,match_two_counts board size,unmatch_two_counts board size,
    np 3,np 4,nm 3,nm 4,nm 5,nm 6]

lemma paid_single (x : Var → ℝ) (nn : ∀ m j, 0 ≤ frac x m j) : unmatched x 2 ≤ 3*paid x := by
  rw [paid_expansion,unmatched]
  unfold unmatched singleMatch
  linarith only [nn 1 2, nn (-1) 3,nn (-1) 4,nn (-1) 5,nn 1 3,nn 1 4]

end
end FormalSteps
end

-- Adapted from FormalSteps.Packing.lean
section
namespace FormalSteps
open Finset FormalExchange
open Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M} {r : ℕ}

def heads (A : Finset (ZMod M)) (r : ℕ) :=
  Finset.univ.filter fun c => (domain A c).card = r

structure Packing (A : Finset (ZMod M)) : Prop where
  incidence : ∀ b, (Finset.univ.filter (fun c =>
    b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3
  separation : ∀ {c d}, c ≠ d → 4 ≤ (domain A c).card → 3 ≤ (domain A d).card →
    Disjoint (domain A c) (domain A d)

lemma mem_heads : c ∈ heads A r ↔ (domain A c).card = r := by simp [heads]

lemma sum_heads (A : Finset (ZMod M)) (r : ℕ) :
    ∑ c ∈ heads A r, (domain A c).card = r * (heads A r).card := by
  rw [sum_congr rfl (fun _ hc => mem_heads.mp hc),sum_const,smul_eq_mul,Nat.mul_comm]

lemma disjoint_heads (A : Finset (ZMod M)) {r t : ℕ} (diff : r ≠ t) :
    Disjoint (heads A r) (heads A t) :=
  disjoint_left.mpr fun _ hr ht => diff ((mem_heads.mp hr).symm.trans (mem_heads.mp ht))

lemma Packing.occupied (p : Packing A) {S : Finset (ZMod M)}
    (big : ∀ c ∈ S, 4 ≤ (domain A c).card) :
    (S.biUnion (domain A)).card = ∑ c ∈ S, (domain A c).card := by
  apply card_biUnion
  intro c hc d hd ne
  exact p.separation ne (big c hc) (le_trans (by decide : 3 ≤ 4) (big d hd))

omit [NeZero M] in
lemma domains_subset (A S : Finset (ZMod M)) : S.biUnion (domain A) ⊆ A := by
  intro x hx
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
  exact (mem_domain.mp hx).1

lemma Packing.budget (p : Packing A) {S : Finset (ZMod M)}
    (big : ∀ c ∈ S, 4 ≤ (domain A c).card) : ∑ c ∈ S, (domain A c).card ≤ A.card := by
  rw [← p.occupied big]
  exact card_le_card (domains_subset A S)

theorem Packing.limit (p : Packing A) {r : ℕ} (big : 4 ≤ r) : (heads A r).card ≤ A.card/r := by
  have bound := p.budget (S:=heads A r) (fun _ hc => big.trans_eq (mem_heads.mp hc).symm)
  rw [sum_heads,Nat.mul_comm] at bound
  exact (Nat.le_div_iff_mul_le (by omega)).mpr bound

theorem Packing.joint (p : Packing A) : (heads A 5).card + (heads A 6).card ≤ A.card/5 := by
  have bound := p.budget (S:=heads A 5 ∪ heads A 6) (by
    intro c hc
    rw [mem_union,mem_heads,mem_heads] at hc
    omega)
  rw [sum_union (disjoint_heads A (by decide)),sum_heads,sum_heads] at bound
  omega

lemma Packing.threes (p : Packing A) {S : Finset (ZMod M)}
    (sub : ∀ c ∈ heads A 3, domain A c ⊆ S) : (heads A 3).card ≤ S.card := by
  have count (c : ZMod M) (hc : c ∈ heads A 3) :
      ∑ b ∈ S, (if b ∈ domain A c then 1 else 0 : ℕ) = (domain A c).card := by
    have e : S.filter (fun b => b ∈ domain A c) = domain A c := by
      ext b
      rw [mem_filter]
      exact ⟨And.right,fun hb => ⟨sub c hc hb,hb⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  have atMost (b : ZMod M) (_ : b ∈ S) :
      ∑ c ∈ heads A 3, (if b ∈ domain A c then 1 else 0 : ℕ) ≤ 3 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply le_trans _ (p.incidence b)
    apply card_le_card
    intro c hc
    obtain ⟨hc,bc⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _,bc,(mem_heads.mp hc).ge⟩
  have bound := sum_le_sum atMost
  rw [sum_comm,sum_congr rfl count,sum_heads,sum_const,smul_eq_mul] at bound
  omega

theorem Packing.weight (p : Packing A) (six : SixBound A) :
    (heads A 3).card + 4*(heads A 4).card + 5*(heads A 5).card + 6*(heads A 6).card ≤ A.card := by
  let S := (Finset.univ : Finset (ZMod M)).filter fun c => 4 ≤ (domain A c).card
  have big (c : ZMod M) (hc : c ∈ S) := (mem_filter.mp hc).2
  have rest : (heads A 3).card ≤ (A \ S.biUnion (domain A)).card := by
    apply p.threes
    intro c hc b hb
    refine mem_sdiff.mpr ⟨(mem_domain.mp hb).1,?_⟩
    intro used
    obtain ⟨d,hd,bd⟩ := mem_biUnion.mp used
    have three := mem_heads.mp hc
    have four := big d hd
    have ne : d ≠ c := by rintro rfl; omega
    exact disjoint_left.mp (p.separation ne four three.ge) bd hb
  have parts : S = heads A 4 ∪ (heads A 5 ∪ heads A 6) := by
    ext c
    simp only [S,mem_filter,mem_univ,true_and,mem_union,mem_heads]
    have := six c
    omega
  have dj : Disjoint (heads A 4) (heads A 5 ∪ heads A 6) :=
    disjoint_union_right.mpr ⟨disjoint_heads _ (by decide),disjoint_heads _ (by decide)⟩
  have split := card_sdiff_add_card_eq_card (domains_subset A S)
  rw [p.occupied big] at split
  have total : ∑ c ∈ S, (domain A c).card =
      4*(heads A 4).card + (5*(heads A 5).card + 6*(heads A 6).card) := by
    rw [parts,sum_union dj,sum_union (disjoint_heads A (by decide)),sum_heads,sum_heads,sum_heads]
  omega

omit [NeZero M] in
lemma shared_inputs (board : Board A) (ne : c ≠ d) :
    (domain A c ∩ domain A d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xc,xd⟩ := mem_inter.mp hx
  obtain ⟨yc,yd⟩ := mem_inter.mp hy
  obtain ⟨xa,xca⟩ := mem_domain.mp xc
  obtain ⟨ya,yca⟩ := mem_domain.mp yc
  have diff (b : ZMod M) : step c b ≠ step d b := by
    unfold step
    exact fun eq => ne (sub_right_inj.mp eq)
  have eq : step c x - step d x = step c y - step d y := by unfold step; abel
  have e := board.difference xca (mem_domain.mp xd).2 yca (mem_domain.mp yd).2
    (diff x) (diff y) eq
  exact step_inj board xa ya e.1

theorem Packing.remaining (p : Packing A) (board : Board A) (ten : A.card = 10)
    (some : (heads A 6).Nonempty) : (heads A 3).card ≤ 1 := by
  obtain ⟨c,hc⟩ := some
  have six := mem_heads.mp hc
  have sub (d : ZMod M) (hd : d ∈ heads A 3) : domain A d ⊆ A \ domain A c := by
    have three := mem_heads.mp hd
    have ne : c ≠ d := by rintro rfl; omega
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_domain.mp hx).1,
      disjoint_right.mp (p.separation ne (by omega) three.ge) hx⟩
  apply card_le_one.mpr
  intro d hd e he
  by_contra ne
  have overlap := shared_inputs board ne
  have bound := card_le_card (union_subset (sub d hd) (sub e he))
  rw [card_sdiff_of_subset (show domain A c ⊆ A from filter_subset _ _)] at bound
  have := card_union_add_card_inter (domain A d) (domain A e)
  have := mem_heads.mp hd
  have := mem_heads.mp he
  omega

end
end FormalSteps
end

-- Adapted from FormalRows.Nested.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}



end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.NestedCharge.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def Internal (P Q : Finset α) (x y : α) (L R : Finset α) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ Fits P Q x y L R ∧
  (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0

variable [Fintype α] {P Q L R : Finset α} {x y : α}

variable {s t : Finset ι} {U V : ι → Finset α}

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.NestedTotal.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {U V : ι → Finset α}

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Internal.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α ι : Type*} [DecidableEq α]

theorem Internal.reverse {P Q L R : Finset α} {x y : α}
    (h : Internal P Q x y L R) :
    block L y x ⊆ P ∧ block R x y ⊆ Q := by
  obtain ⟨hx,hy,f,e⟩ := h
  obtain ⟨left,right⟩ := f.internal e
  constructor
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hx
    · exact ((mem_block_iff.mp (left h)).resolve_left neq).2
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hy
    · exact ((mem_block_iff.mp (right h)).resolve_left neq).2

end

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Large.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Cube.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def trim (C : Finset α) (P : ι → Finset α) (i : ι) := P i \ C

abbrev Matches (C T P Q : Finset α) : Prop := P ∩ C ⊆ T ∧ Disjoint Q T

def total (s : Finset ι) (P Q : ι → Finset α) : ℚ := ∑ i ∈ s, mass (P i).card (Q i).card

variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}

theorem Matches.negative {L R : Finset α} (h : Matches C T L R) : R ∩ C ⊆ C \ T := by
  intro x hx
  obtain ⟨hr,hc⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨hc,disjoint_left.mp h.2 hr⟩

theorem Matches.symm {L R : Finset α} (h : Matches C T L R) :
    Matches C (C \ T) R L := by
  refine ⟨h.negative,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hy
  exact hn (h.1 (mem_inter.mpr ⟨hx,hc⟩))

theorem trim_disjoint {i : ι} (h : Disjoint (P i) (Q i)) (C : Finset α) :
    Disjoint (trim C P i) (trim C Q i) := h.mono sdiff_subset sdiff_subset

theorem match_count {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (C.powerset.filter (fun T => Matches C T L R)).card = 2^(C \ (L ∪ R)).card := by
  rw [← card_powerset]
  apply card_bij' (fun T _ => T \ L) (fun W _ => W ∪ (L ∩ C))
  · intro T ht
    obtain ⟨sub,_,dis⟩ := mem_filter.mp ht
    rw [mem_powerset]
    intro x h
    obtain ⟨mem,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_powerset.mp sub mem,fun e =>
      disjoint_right.mp dis mem ((mem_union.mp e).resolve_left no)⟩
  · intro W hw
    have ws := mem_powerset.mp hw
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ws.trans sdiff_subset) inter_subset_right),
      subset_union_right,disjoint_left.mpr ?_⟩
    intro x hr hx
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp (ws h)).2 (mem_union_right _ hr)
    · exact disjoint_right.mp d hr (mem_inter.mp h).1
  · intro T ht
    obtain ⟨sub,pos,_⟩ := mem_filter.mp ht
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).1
      · exact pos h
    · intro h
      by_cases hl : x ∈ L
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,mem_powerset.mp sub h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hl⟩)
  · intro W hw
    ext x
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_sdiff.mp h
      exact (mem_union.mp hu).resolve_right (fun a => hl (mem_inter.mp a).1)
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,fun a =>
        (mem_sdiff.mp (mem_powerset.mp hw h)).2 (mem_union_left _ a)⟩

theorem match_mass {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (2:ℚ)^(C \ (L ∪ R)).card * mass (L \ C).card (R \ C).card =
      2^C.card * mass L.card R.card := by
  have eq : (C \ (L ∪ R)).card + (L.card + R.card) =
      C.card + ((L \ C).card + (R \ C).card) := by
    have e := card_sdiff_add_card_inter C (L ∪ R)
    rw [inter_union_distrib_left,card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right),inter_comm C L,inter_comm C R] at e
    have := card_sdiff_add_card_inter L C
    have := card_sdiff_add_card_inter R C
    omega
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,eq]

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.trim_of_common (h : Fixed A s U V z) {X Y C : Finset (ZMod N)}
    (hx : ∀ i ∈ s, U i ∩ C = X) (hy : ∀ i ∈ s, V i ∩ C = Y) :
    Fixed A s (trim C U) (trim C V) (z - disp X Y) := by
  have strip := h.strip (X:=X) (Y:=Y)
    (fun i hi => by rw [← hx i hi]; exact inter_subset_left)
    (fun i hi => by rw [← hy i hi]; exact inter_subset_left)
  have a (i : ι) (hi : i ∈ s) : trim C U i = U i \ X := by
    rw [trim,← hx i hi,sdiff_inter_self_left]
  have b (i : ι) (hi : i ∈ s) : trim C V i = V i \ Y := by
    rw [trim,← hy i hi,sdiff_inter_self_left]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [a i hi]; exact strip.pos i hi
  · intro i hi
    rw [b i hi]; exact strip.neg i hi
  · intro i hi
    rw [a i hi,b i hi]; exact strip.disj i hi
  · intro i hi j hj p q
    rw [a i hi,a j hj] at p
    rw [b i hi,b j hj] at q
    exact strip.inj i hi j hj p q
  · intro i hi
    rw [a i hi,b i hi]; exact strip.shift i hi

theorem Rows.trim_of_crossing (h : Rows A s U V) {C : Finset (ZMod N)}
    (hc : Crossing s (trim C U) (trim C V)) :
    Rows A s (trim C U) (trim C V) where
  pos i hi := sdiff_subset.trans (h.pos _ hi)
  neg i hi := sdiff_subset.trans (h.neg _ hi)
  disj i hi := trim_disjoint (h.disj _ hi) _
  inj i hi j hj p _ := by
    by_contra no
    obtain ⟨x,hx,hy⟩ := hc i hi j hj no
    rw [p] at hx
    exact disjoint_left.mp (trim_disjoint (h.disj _ hj) _) hx hy

end
end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows.Support.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} {s : Finset ι} {P Q : ι → Finset α} {i j : ι}

theorem Crossing.singleton (h : Crossing s P Q) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) {x : α} (eq : Q j = {x}) : x ∈ P i := by
  obtain ⟨y,hy,hx⟩ := h i hi j hj ne
  exact (show y = x by simpa [eq] using hx) ▸ hy

theorem Crossing.pin [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Crossing s (fun i => P i \ X) (fun i => Q i \ Y) := by
  intro i hi j hj ne
  obtain ⟨x,a,b⟩ := h i hi j hj ne
  exact ⟨x,mem_sdiff.mpr ⟨a,fun e => disjoint_right.mp (hd j hj) b (hx j hj e)⟩,
    mem_sdiff.mpr ⟨b,fun e => disjoint_left.mp (hd i hi) a (hy i hi e)⟩⟩

theorem Crossing.pin_pos (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) [DecidableEq α] :
    Crossing s (fun i => P i \ X) Q := by
  simpa using h.pin hd hx (Y:=∅) (fun _ _ => empty_subset _)

theorem Crossing.forced (h : Crossing s P Q)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (one : (Q j).card = 1) : Q j ⊆ P i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  rw [hx,singleton_subset_iff]
  exact h.singleton hi hj ne hx

theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))

theorem Crossing.support_three [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 3 ≤ (P i).card + (Q i).card) : total s P Q ≤ 3/8 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_three (big i hi))

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalDomains.Mixed.lean
section
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A : Finset (ZMod M)} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)} {v z : ZMod M} {i j k : ι}

def Shape (p q : ℕ) : Prop := (p = q+1 ∧ 1 ≤ q) ∨ p = q+2

def Small (P Q : ι → Finset (ZMod M)) (i : ι) : Prop :=
  (P i).card = 2 ∧ (Q i).card = 1

structure Mixed (A : Finset (ZMod M)) (s : Finset ι)
    (P Q : ι → Finset (ZMod M)) (v z : ZMod M) : Prop extends Rows A s P Q where
  cross : Crossing s P Q
  shape : ∀ i ∈ s, Shape (P i).card (Q i).card
  shifts : ∀ i ∈ s, Small P Q i → disp (P i) (Q i) = v ∨ disp (P i) (Q i) = z

theorem Mixed.negative_ne (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) {x y : ZMod M} (qi : Q i = {x}) (qj : Q j = {y}) : x ≠ y := by
  intro e
  have pos := h.cross.singleton hi hj ij qj
  exact disjoint_left.mp (h.disj i hi) pos (by simp [qi,e])


theorem Mixed.small_distinct (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  obtain ⟨u,qk⟩ := card_eq_one.mp sk.2
  have xy := h.negative_ne hi hj ij qi qj
  have xu := h.negative_ne hi hk ik qi qk
  have yu := h.negative_ne hj hk jk qj qk
  have xi := h.cross.singleton hj hi ij.symm qi
  have yj := h.cross.singleton hi hj ij qj
  have pi : P i = {y,u} := (eq_of_subset_of_card_le
    (insert_subset yj (singleton_subset_iff.mpr (h.cross.singleton hi hk ik qk)))
    (by rw [card_pair yu,si.1])).symm
  have pj : P j = {x,u} := (eq_of_subset_of_card_le
    (insert_subset xi (singleton_subset_iff.mpr (h.cross.singleton hj hk jk qk)))
    (by rw [card_pair xu,sj.1])).symm
  intro e
  rw [pi,pj,qi,qj] at e
  simp [disp,xu,yu] at e
  apply xy
  apply board.double _ (h.pos _ hj xi) _ (h.pos _ hi yj)
  linear_combination -e

theorem Mixed.no_third (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) : False := by
  have e₁ := h.small_distinct board hi hj hk ij ik jk si sj sk
  have e₂ := h.small_distinct board hi hk hj ik ij jk.symm si sk sj
  have e₃ := h.small_distinct board hj hk hi jk ij.symm ik.symm sj sk si
  have a := h.shifts i hi si
  have b := h.shifts j hj sj
  have c := h.shifts k hk sk
  grind

theorem Mixed.pins (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) (si : Small P Q i) (sj : Small P Q j) :
    ∃ X Y : Finset (ZMod M), X.card = 2 ∧ Y.card = 1 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  have xy := h.negative_ne hi hj ij qi qj
  have yj := h.cross.singleton hi hj ij qj
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yj,si.1])
  have pi : P i = {y,u} := by rw [← hu,insert_erase yj]
  refine ⟨{x,y},{u},card_pair xy,card_singleton _,?_⟩
  intro k hk ki kj
  have yp := h.cross.singleton hk hj kj qj
  refine ⟨insert_subset (h.cross.singleton hk hi ki qi) (singleton_subset_iff.mpr yp),
    singleton_subset_iff.mpr ?_⟩
  obtain ⟨a,ha,neg⟩ := h.cross i hi k hk ki.symm
  rw [pi,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (disjoint_left.mp (h.disj k hk) yp neg).elim
  · exact neg

theorem mixed_ratio {p q : ℕ} (h : Shape p q) (large : ¬ (p = 2 ∧ q = 1)) :
    ratio p q ≤ 5/16 := by
  unfold Shape at h
  by_cases b : 4 ≤ p+q
  · exact ratio_four_except b (by omega)
  have ep : p = 2 := by omega
  have eq : q = 0 := by omega
  norm_num [ep,eq,ratio,Nat.choose]

theorem Mixed.bound [NeZero M] (h : Mixed A s P Q v z) (board : Board A) :
    total s P Q ≤ 5/16 := by
  classical
  by_cases first : ∃ i ∈ s, Small P Q i
  · obtain ⟨i,hi,si⟩ := first
    have sub := erase_subset i s
    unfold total
    rw [← add_sum_erase s _ hi,si.1,si.2]
    by_cases second : ∃ j ∈ s.erase i, Small P Q j
    · obtain ⟨j,hj,sj⟩ := second
      have ne := (mem_erase.mp hj).1.symm
      obtain ⟨X,Y,x,y,pin⟩ := h.pins hi (sub hj) ne si sj
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have pins (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pin k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have hp (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).1
      have hq (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).2
      have d (k) (hk : k ∈ (s.erase i).erase j) := h.disj k (ss hk)
      have bound := ((h.cross.mono ss).pin d hp hq).support_one
        (fun k hk => (d k hk).mono sdiff_subset sdiff_subset) (by
          intro k hk
          have no := h.no_third board hi (sub hj) (ss hk) ne
            (mem_erase.mp (rest hk)).1.symm (mem_erase.mp hk).1.symm si sj
          unfold Small at no
          have p := card_le_card (hp k hk)
          have q := card_le_card (hq k hk)
          rw [card_sdiff_of_subset (hp k hk),card_sdiff_of_subset (hq k hk)]
          by_contra! low
          exact no ⟨by omega,by omega⟩)
      rw [← add_sum_erase _ _ hj,sj.1,sj.2,sum_mass_strip hp hq,x,y]
      unfold total at bound
      rw [show mass 2 1 = 1/8 by norm_num [mass]]
      linarith
    have pin (j) (hj : j ∈ s.erase i) :=
      h.cross.forced (sub hj) hi (mem_erase.mp hj).1 si.2
    have d (j) (hj : j ∈ s.erase i) := h.disj j (sub hj)
    have bound := ((h.cross.mono sub).pin_pos d pin).support_three
      (fun j hj => (d j hj).mono_left sdiff_subset) (by
        intro j hj
        have no : ¬ Small P Q j := fun sm => second ⟨j,hj,sm⟩
        have shape := h.shape j (sub hj)
        have pos : 0 < (Q j).card := card_pos.mpr (by
          obtain ⟨x,_,hx⟩ := h.cross i hi j (sub hj) (mem_erase.mp hj).1.symm
          exact ⟨x,hx⟩)
        unfold Small at no
        unfold Shape at shape
        rw [card_sdiff_of_subset (pin j hj),si.2]
        omega)
    rw [sum_mass_strip pin (Y := ∅) (fun _ _ => empty_subset _),si.2,card_empty]
    simp only [sdiff_empty]
    unfold total at bound
    rw [show mass 2 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
    linarith
  exact mass_bound h.disj h.cross (by norm_num)
    (fun i hi => mixed_ratio (h.shape i hi) (fun small => first ⟨i,hi,small⟩))

end
end FormalDomains
end

-- Adapted from FormalDomains.Masks.lean
section
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A B : Finset (ZMod M)} {X : Finset ι} {z : ZMod M}

def density (A : Finset (ZMod M)) (X : Finset ι) : ℚ := X.card / (2:ℚ)^A.card

abbrev Rule (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def pos (B : Finset (ZMod M)) (r : Rule M) := r.1 \ B
def neg (B : Finset (ZMod M)) (r : Rule M) := r.2 \ B

structure Masks (A : Finset (ZMod M)) (X : Finset ι) (z : ZMod M) where
  left : ι → Finset (ZMod M)
  right : ι → Finset (ZMod M)
  first : ∀ i ∈ X, left i ⊆ A
  second : ∀ i ∈ X, right i ⊆ A
  length : ∀ i ∈ X, (left i).card = (right i).card
  sum : ∀ i ∈ X, disp (left i) (right i) = z
  unique : Set.InjOn left ↑X

namespace Masks

def signs (h : Masks A X z) (i : ι) : Rule M :=
  (h.left i \ h.right i,h.right i \ h.left i)

def rows (h : Masks A X z) := X.image h.signs

def Frozen (h : Masks A X z) (B : Finset (ZMod M)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ x ∈ B,
    (x ∈ h.left i ↔ x ∈ h.left j) ∨ (x ∈ h.right i ↔ x ∈ h.right j)

theorem signs_mem (h : Masks A X z) {i : ι} (hi : i ∈ X) :
    h.signs i ∈ h.rows := mem_image_of_mem _ hi

theorem fixed (h : Masks A X z) : Fixed A h.rows Prod.fst Prod.snd z := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.first i hi)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.second i hi)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  · exact fun _ _ _ _ e f => Prod.ext e f
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    apply Eq.trans _ (h.sum i hi)
    simp only [signs,disp,val_sum_id]
    exact sum_sdiff_sub_sum_sdiff

theorem balanced (h : Masks A X z) (r) (hr : r ∈ h.rows) : r.1.card = r.2.card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  have a := card_sdiff_add_card_inter (h.left i) (h.right i)
  have b := card_sdiff_add_card_inter (h.right i) (h.left i)
  rw [inter_comm,h.length i hi] at a
  unfold signs
  dsimp only
  omega

theorem crossing (h : Masks A X z) (board : Board A) :
    Crossing h.rows Prod.fst Prod.snd :=
  h.fixed.crossing_of_balanced board.valid h.balanced

theorem residual_cross (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Crossing h.rows (pos B) (neg B) := by
  apply (h.crossing board).strip
  intro r hr t ht x hp hn xb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨li,ri⟩ := mem_sdiff.mp hp
  obtain ⟨rj,lj⟩ := mem_sdiff.mp hn
  rcases freeze i hi j hj x xb with a | b
  · exact lj (a.mp li)
  · exact ri (b.mpr rj)

theorem residual_rows (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Rows A h.rows (pos B) (neg B) :=
  h.fixed.toRows.trim_of_crossing (C := B) (h.residual_cross board freeze)

theorem residual_disj (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    Disjoint (pos B r) (neg B r) := (h.fixed.disj r hr).mono sdiff_subset sdiff_subset

theorem recover (h : Masks A X z) (freeze : h.Frozen B) {i j : ι}
    (hi : i ∈ X) (hj : j ∈ X) (same : h.signs i = h.signs j)
    (free : h.left i \ B = h.left j \ B) : i = j := by
  apply h.unique hi hj
  ext x
  by_cases xb : x ∈ B
  · rcases freeze i hi j hj x xb with eq | eq
    · exact eq
    have e : x ∈ h.left i \ h.right i ↔ x ∈ h.left j \ h.right j :=
      Finset.ext_iff.mp (congrArg Prod.fst same) x
    have d : x ∈ h.right i \ h.left i ↔ x ∈ h.right j \ h.left j :=
      Finset.ext_iff.mp (congrArg Prod.snd same) x
    rw [mem_sdiff,mem_sdiff] at e d
    tauto
  have e := Finset.ext_iff.mp free x
  simpa [xb] using e

def fibers (_h : Masks A X z) (B : Finset (ZMod M)) (r : Rule M) :=
  (A \ B).powerset.filter fun T => Matches (A \ B) T (pos B r) (neg B r)

theorem tags (h : Masks A X z) (freeze : h.Frozen B) :
    X.card ≤ (h.rows.sigma (h.fibers B)).card := by
  apply card_le_card_of_injOn (fun i => ⟨h.signs i,h.left i \ B⟩)
  · intro i hi
    refine mem_sigma.mpr ⟨h.signs_mem hi,mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff (h.first i hi) (Subset.refl _)),?_,?_⟩⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp (mem_inter.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,b⟩
    · apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx').1
  · intro i hi j hj e
    have a : h.signs i = h.signs j := congrArg Sigma.fst e
    have b : h.left i \ B = h.left j \ B :=
      congrArg (fun p : Σ _ : Rule M, Finset (ZMod M) => p.2) e
    exact h.recover freeze hi hj a b

theorem fiber_card (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    ((h.fibers B r).card : ℚ) = 2^(A \ B).card * mass (pos B r).card (neg B r).card := by
  have dis := h.residual_disj B r hr
  have fp : pos B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.pos r hr) (Subset.refl _)
  have fq : neg B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.neg r hr) (Subset.refl _)
  have eq := match_mass dis (A \ B)
  rw [sdiff_eq_empty_iff_subset.mpr fp,sdiff_eq_empty_iff_subset.mpr fq,
    card_empty,show mass 0 0 = 1 by norm_num [mass],mul_one] at eq
  rw [fibers,match_count dis,Nat.cast_pow,Nat.cast_ofNat]
  exact eq



theorem count (h : Masks A X z) (sub : B ⊆ A) (freeze : h.Frozen B) :
    2^B.card * density A X ≤ total h.rows (pos B) (neg B) := by
  have bound : (X.card : ℚ) ≤ (h.rows.sigma (h.fibers B)).card := by
    exact_mod_cast h.tags freeze
  rw [card_sigma,Nat.cast_sum] at bound
  have all : (X.card : ℚ) ≤ 2^(A \ B).card * total h.rows (pos B) (neg B) := by
    rw [total,mul_sum]
    exact bound.trans (sum_le_sum (fun r hr => (h.fiber_card B r hr).le))
  rw [density,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left all (show (0:ℚ) ≤ 2^B.card by positivity)
  rw [← mul_assoc,← pow_add,add_comm B.card,card_sdiff_add_card_eq_card sub,mul_comm (2^A.card : ℚ)] at scaled
  exact scaled

end Masks
end
end FormalDomains
end

-- Adapted from FormalDomains.Parity.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

abbrev Grid (M : ℕ) := ZMod M × ZMod 2

variable {M : ℕ} {A S T : Finset (ZMod M)} {w : Multiset (ZMod M)}
  {x : Grid M} {m n : ℕ}

def sig (S : Finset (ZMod M)) : Grid M := (S.val.sum,S.card)
def unitTag (a : ZMod M) : Grid M := (a,1)
def point (a : ZMod M) (S : Finset (ZMod M)) : Grid M := sig S - unitTag a
def reflect (A : Finset (ZMod M)) (x : Grid M) : Grid M := sig A - x
def reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) := X.image (reflect A)
def cube (A : Finset (ZMod M)) := A.powerset.image sig

theorem sig_complement (sub : S ⊆ A) : sig (A \ S) = sig A - sig S := by
  apply eq_sub_iff_add_eq.mpr
  apply Prod.ext
  · simp only [Prod.fst_add,sig,sum_val]
    exact sum_sdiff sub
  · simp only [Prod.snd_add,sig,← Nat.cast_add,card_sdiff_add_card_eq_card sub]

theorem sig_insert {a : ZMod M} (h : a ∉ S) : sig (insert a S) = unitTag a + sig S := by
  simp [sig,unitTag,insert_val_of_notMem h,card_insert_of_notMem h,add_comm]

@[simp] theorem reflect_reflect (A : Finset (ZMod M)) (x : Grid M) :
    reflect A (reflect A x) = x := sub_sub_cancel .. 

theorem mem_reflSet {X : Finset (Grid M)} : x ∈ reflSet A X ↔ reflect A x ∈ X := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [reflect_reflect]
  · intro hx
    exact mem_image.mpr ⟨_,hx,reflect_reflect ..⟩

@[simp] theorem density_reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) :
    density A (reflSet A X) = density A X := by
  rw [density,density,reflSet,card_image_of_injective]
  exact Function.LeftInverse.injective (reflect_reflect A)

theorem padded (valid : Valid A) (zero : 0 ∈ A) (sub : S ⊆ A)
    (hw : Supported A w) (le : w.card ≤ S.card) (e : w.sum = S.val.sum) :
    w.Nodup ∧ S.card ≤ w.card + 1 := by
  let k := S.card - w.card
  have rep : Supported A (Multiset.replicate k 0) := by
    intro x hx
    rwa [Multiset.eq_of_mem_replicate hx]
  have eq := subword_eq_of_valid valid (val_le_iff.mpr sub) (hw.add rep)
    (by rw [Multiset.card_add,Multiset.card_replicate,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,e])
  have nd := S.nodup
  rw [← eq,Multiset.nodup_add] at nd
  refine ⟨nd.1,?_⟩
  have sk := nd.2.1
  have : k ≤ 1 := by
    match k with
    | 0 | 1 => omega
    | l+2 => simp [Multiset.replicate_succ] at sk
  unfold k at this
  omega

theorem sig_injective (valid : Valid A) (zero : 0 ∈ A)
    (hs : S ⊆ A) (ht : T ⊆ A) (e : sig S = sig T) : S = T := by
  have se : S.val.sum = T.val.sum := congrArg Prod.fst e
  have par := (ZMod.natCast_eq_natCast_iff' S.card T.card 2).mp (congrArg Prod.snd e)
  have length : S.card = T.card := by
    rcases le_total S.card T.card with le | le
    · have h := (padded valid zero ht (Supported.of_sub hs) le se).2
      rw [card_val] at h; omega
    · have h := (padded valid zero hs (Supported.of_sub ht) le se.symm).2
      rw [card_val] at h; omega
  exact same_subset (unique_of_valid valid) hs ht (Prod.ext se length)

theorem cube_card (valid : Valid A) (zero : 0 ∈ A) : (cube A).card = 2^A.card := by
  rw [cube,card_image_of_injOn,card_powerset]
  exact fun _ hs _ ht => sig_injective valid zero (mem_powerset.mp hs) (mem_powerset.mp ht)

section
variable [NeZero M]
def exterior (A : Finset (ZMod M)) := (univ : Finset (Grid M)) \ cube A

theorem exterior_small (valid : Valid A) (zero : 0 ∈ A) (short : M < 2^A.card) :
    density A (exterior A) < 1 := by
  have card : (exterior A).card < 2^A.card := by
    rw [exterior,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_prod,ZMod.card,ZMod.card,cube_card valid zero]
    omega
  rw [density,div_lt_one (by positivity)]
  exact_mod_cast card
end

def Repeated (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = x.1 ∧ w.card = m ∧ (m : ZMod 2) = x.2 ∧ ¬ w.Nodup

structure Frame (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop where
  at_point : Repeated A x m
  partner : ∃ k, m+k = A.card+2 ∧ Repeated A (reflect A x) k

namespace Frame

theorem other (h : Frame A x m) (e : m+n = A.card+2) :
    Frame A (reflect A x) n := by
  obtain ⟨k,ek,hk⟩ := h.partner
  have : k = n := by omega
  subst k
  exact ⟨hk,m,by omega,by rw [reflect_reflect]; exact h.at_point⟩

theorem shortest (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A)
    (hw : Supported A w) (e : w.sum = x.1) (p : (w.card : ZMod 2) = x.2) :
    m ≤ w.card := by
  obtain ⟨_,_,_,_,par,_⟩ := h.at_point
  obtain ⟨k,hk,v,hv,sv,cv,_,dup⟩ := h.partner
  have hp := (ZMod.natCast_eq_natCast_iff' w.card m 2).mp (p.trans par.symm)
  by_contra! less
  have l : (w+v).card ≤ A.card := by rw [Multiset.card_add]; omega
  have sum : (w+v).sum = A.val.sum := by
    rw [Multiset.sum_add,e,sv]
    change x.1 + (A.val.sum - x.1) = _
    abel
  have nd := (padded valid zero (Subset.refl _) (hw.add hv) l sum).1
  exact dup (Multiset.nodup_add.mp nd).2.1

theorem unique (h : Frame A x m) (g : Frame A x n) (valid : Valid A) (zero : 0 ∈ A) : m = n := by
  obtain ⟨w,hw,sw,rfl,pw,_⟩ := h.at_point
  obtain ⟨v,hv,sv,rfl,pv,_⟩ := g.at_point
  exact le_antisymm (h.shortest valid zero hv sv pv) (g.shortest valid zero hw sw pw)

theorem outside [NeZero M] (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A) :
    x ∈ exterior A := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  have sub := mem_powerset.mp hs
  have l := h.shortest valid zero (Supported.of_sub sub) rfl rfl
  obtain ⟨w,hw,sw,rfl,_,dup⟩ := h.at_point
  exact dup (padded valid zero sub hw l sw).1

end Frame
end
end FormalDomains
end

-- Adapted from FormalDomains.Source.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A C D : Finset (ZMod M)} {w : ZMod M} {x : Grid M}

structure Active (A : Finset (ZMod M)) (w : ZMod M) : Prop where
  board : Board A
  shared : 0 ∈ domain A (-w)
  degree : 3 ≤ (domain A (-w)).card

def triple (w : ZMod M) := w+w+w
def extra (A : Finset (ZMod M)) (w : ZMod M) := (outputs A (-w)).erase w
def source (A : Finset (ZMod M)) (w : ZMod M) :=
  (A.erase w).powerset \ (A.erase w \ extra A w).powerset
def H (A : Finset (ZMod M)) (w : ZMod M) := (source A w).image (point w)
def Hstar (A : Finset (ZMod M)) (w : ZMod M) := reflSet A (H A w)

theorem mem_source : C ∈ source A w ↔ C ⊆ A ∧ w ∉ C ∧ ∃ x ∈ C, x ∈ extra A w := by
  rw [source,mem_sdiff,mem_powerset,mem_powerset,subset_erase]
  constructor
  · rintro ⟨⟨sub,miss⟩,ne⟩
    refine ⟨sub,miss,?_⟩
    by_contra! h
    exact ne fun x hx => mem_sdiff.mpr ⟨subset_erase.mpr ⟨sub,miss⟩ hx,h x hx⟩
  · rintro ⟨sub,miss,x,hx,he⟩
    exact ⟨⟨sub,miss⟩,fun h => (mem_sdiff.mp (h hx)).2 he⟩

theorem mem_H : x ∈ H A w ↔ ∃ C ∈ source A w, point w C = x := mem_image
theorem mem_Hstar : x ∈ Hstar A w ↔ reflect A x ∈ H A w := mem_reflSet

theorem reflected_point (sub : C ⊆ A) (w : ZMod M) :
    reflect A (point w C) = sig (A \ C) + unitTag w := by
  rw [reflect,point,sig_complement sub]; abel

namespace Active

theorem zero (h : Active A w) : 0 ∈ A := (mem_domain.mp h.shared).1

theorem output (h : Active A w) : w ∈ outputs A (-w) :=
  mem_image.mpr ⟨_,h.shared,by simp [step]⟩

theorem label (h : Active A w) : w ∈ A := outputs_sub A _ h.output

theorem ne_zero (h : Active A w) : w ≠ 0 := by
  intro e
  have neq := center_outside h.board ((by decide : 2 ≤ 3).trans h.degree)
  exact neq (by rw [e,neg_zero]; exact h.zero)

theorem triple_ne (h : Active A w) : triple w ≠ w := by
  intro e
  apply h.ne_zero
  apply h.board.double _ h.label _ h.zero
  unfold triple at e
  linear_combination e

theorem extra_triple (h : Active A w) (t : triple w ∈ A) : triple w ∈ extra A w := by
  have eq : step (-w) w = triple w := by simp [step,triple]
  exact mem_erase.mpr ⟨h.triple_ne,mem_image.mpr
    ⟨w,mem_domain.mpr ⟨h.label,eq.symm ▸ t⟩,eq⟩⟩

theorem frame (h : Active A w) (hc : C ∈ source A w) :
    Frame A (point w C) (C.card+1) := by
  obtain ⟨sub,miss,u,hu,ho⟩ := mem_source.mp hc
  obtain ⟨v,hv,len,sum,_,dup⟩ := split_outputs (Supported.of_sub sub)
    (singleton_subset_iff.mpr (mem_erase.mp ho).2) (val_le_iff.mpr (singleton_subset_iff.mpr hu))
  have hl := card_sdiff_add_card_eq_card sub
  constructor
  · refine ⟨v,hv,?_,?_,?_,dup (singleton_nonempty _)⟩
    · simpa [point,sig,unitTag,sub_eq_add_neg] using sum
    · simpa using len
    · change ((C.card+1 : ℕ) : ZMod 2) = (C.card : ZMod 2) - 1
      rw [Nat.cast_add,Nat.cast_one,sub_eq_add_neg,show -(1:ZMod 2) = 1 by decide]
  · refine ⟨(A\C).card+1,by omega,w ::ₘ (A\C).val,
      (Supported.of_sub (sdiff_subset (s:=A) (t:=C))).cons h.label,?_,
      by rw [Multiset.card_cons,card_val],?_,?_⟩
    · rw [reflected_point sub]
      simp [sig,unitTag,add_comm]
    · rw [reflected_point sub]
      simp [sig,unitTag]
    · intro nd
      exact (Multiset.nodup_cons.mp nd).1 (mem_sdiff.mpr ⟨h.label,miss⟩)

theorem point_inj (h : Active A w) (hc : C ∈ source A w) (hd : D ∈ source A w)
    (eq : point w C = point w D) : C = D :=
  sig_injective h.board.valid h.zero (mem_source.mp hc).1 (mem_source.mp hd).1
    (sub_left_inj.mp eq)

theorem mass_lower (h : Active A w) {k : ℕ} (big : k+1 ≤ (domain A (-w)).card) :
    2^(k+1) * density A (H A w) + 1 ≥ (2:ℚ)^k := by
  have sub : extra A w ⊆ A.erase w := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne,outputs_sub _ _ mem⟩
  have gg : (extra A w).card + 1 = (domain A (-w)).card := by
    rw [← outputs_card h.board]
    exact card_erase_add_one h.output
  have n := card_erase_add_one h.label
  have size := card_sdiff_add_card_eq_card sub
  have formula : (H A w).card + 2^(A.erase w \ extra A w).card = 2^(A.erase w).card := by
    have e := card_sdiff_add_card_eq_card
      (powerset_mono.mpr (sdiff_subset (s:=A.erase w) (t:=extra A w)))
    rw [card_powerset,card_powerset] at e
    rw [H,card_image_of_injOn]
    · exact e
    · exact fun _ hc _ hd => h.point_inj hc hd
  have small : 2^(k+1) * 2^(A.erase w \ extra A w).card ≤ 2^A.card := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have scales : 2^(k+1) * 2^(A.erase w).card = 2^k * 2^A.card := by
    rw [← pow_add,← pow_add,show k+1+(A.erase w).card = k+A.card by omega]
  rw [← formula,mul_add] at scales
  rw [density,← mul_div_assoc,ge_iff_le,← sub_le_iff_le_add,le_div_iff₀ (by positivity),
    sub_mul,one_mul,sub_le_iff_le_add]
  exact_mod_cast (show 2^k * 2^A.card ≤ 2^(k+1) * (H A w).card + 2^A.card by omega)

theorem three (h : Active A w) : 3/8 ≤ density A (H A w) := by
  have e := h.mass_lower (k:=2) h.degree
  norm_num at e
  linarith

theorem four (h : Active A w) (big : 4 ≤ (domain A (-w)).card) :
    7/16 ≤ density A (H A w) := by
  have e := h.mass_lower (k:=3) big
  norm_num at e
  linarith

theorem exterior_H [NeZero M] (h : Active A w) : H A w ⊆ exterior A := by
  intro x hx
  obtain ⟨C,hc,rfl⟩ := mem_H.mp hx
  exact (h.frame hc).outside h.board.valid h.zero

theorem exterior_Hstar [NeZero M] (h : Active A w) : Hstar A w ⊆ exterior A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨C,hc,rfl⟩ := mem_H.mp hy
  have cp := card_sdiff_add_card_eq_card (mem_source.mp hc).1
  exact ((h.frame hc).other (n:=(A\C).card+1) (by omega)).outside h.board.valid h.zero

theorem triple_star (h : Active A w) (hc : C ∈ source A w) (hit : triple w ∈ C) :
    point w C ∈ Hstar A w := by
  obtain ⟨sub,miss,_⟩ := mem_source.mp hc
  let D := insert w (C.erase (triple w))
  have ds : D ⊆ A := insert_subset h.label ((erase_subset _ _).trans sub)
  have td : triple w ∉ D := by simp [D,h.triple_ne]
  have decent : A \ D ∈ source A w := mem_source.mpr
    ⟨sdiff_subset,fun e => (mem_sdiff.mp e).2 (mem_insert_self ..),
      triple w,mem_sdiff.mpr ⟨sub hit,td⟩,h.extra_triple (sub hit)⟩
  refine mem_Hstar.mpr (mem_H.mpr ⟨_,decent,?_⟩)
  have eq : sig C = unitTag (triple w) + sig (C.erase (triple w)) := by
    rw [← sig_insert (notMem_erase _ _),insert_erase hit]
  have eq' : sig D = unitTag w + sig (C.erase (triple w)) :=
    sig_insert (fun e => miss (mem_erase.mp e).2)
  have scale : unitTag (triple w) = unitTag w + unitTag w + unitTag w := by
    apply Prod.ext
    · rfl
    · exact (show (1:ZMod 2) = 1+1+1 by decide)
  rw [reflect,point,point,sig_complement ds,eq,eq',scale]
  abel

end Active
end
end FormalDomains
end

-- Adapted from FormalDomains.Pair.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C : Finset (ZMod M)} {v z w : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem distinct_repeat {u t : Multiset (ZMod M)} (valid : Valid A)
    (hu : Supported A u) (ht : Supported A t) (len : u.card = t.card)
    (sum : u.sum = t.sum) (ne : u ≠ t) : ¬u.Nodup ∧ ¬t.Nodup := by
  constructor
  · intro nd
    exact ne (subword_eq_of_valid valid ((Multiset.le_iff_subset nd).mpr hu)
      ht len.symm sum.symm).symm
  · intro nd
    exact ne (subword_eq_of_valid valid ((Multiset.le_iff_subset nd).mpr ht) hu len sum)

theorem displaced_positive {P Q : Finset (ZMod M)}
    (h : disp P Q = z) (ne : z ≠ 0) : 1 ≤ P.card + Q.card := by
  by_contra! e
  have p := card_eq_zero.mp (show P.card = 0 by omega)
  have q := card_eq_zero.mp (show Q.card = 0 by omega)
  exact ne (by rw [← h,p,q]; simp [disp])

theorem gain_negative {P Q : Finset (ZMod M)} (sub : P ⊆ A)
    (h : disp P Q = z) (miss : z ∉ A) (gain : P.card = Q.card+1) : 1 ≤ Q.card := by
  by_contra! e
  have q := card_eq_zero.mp (show Q.card = 0 by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show P.card = 1 by omega)
  apply miss
  rw [← h,hx,q]
  simpa [disp] using (sub (show x ∈ P by simp [hx]))

theorem Masks.half [NeZero M] (h : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : h.Frozen B)
    (big : ∀ r ∈ h.rows, 1 ≤ (pos B r).card + (neg B r).card) :
    2^B.card * density A X ≤ 1/2 :=
  (h.count sub freeze).trans ((h.residual_cross board freeze).support_one
    (h.residual_disj B) big)

def read (A : Finset (ZMod M)) (w : ZMod M) (x : Grid M) :=
  if hx : x ∈ H A w then (mem_H.mp hx).choose else ∅

def dualRead (A : Finset (ZMod M)) (w : ZMod M) (x : Grid M) :=
  A \ read A w (reflect A x)

theorem read_spec (hx : x ∈ H A w) :
    read A w x ∈ source A w ∧ point w (read A w x) = x := by
  rw [read,dif_pos hx]
  exact (mem_H.mp hx).choose_spec

theorem read_sub (hx : x ∈ H A w) : read A w x ⊆ A :=
  (mem_source.mp (read_spec hx).1).1

theorem read_miss (hx : x ∈ H A w) : w ∉ read A w x :=
  (mem_source.mp (read_spec hx).1).2.1

theorem dual_hit (hx : x ∈ Hstar A w) (h : Active A w) : w ∈ dualRead A w x :=
  mem_sdiff.mpr ⟨h.label,read_miss (mem_Hstar.mp hx)⟩

theorem read_frame (hx : x ∈ H A w) (h : Active A w) :
    Frame A x ((read A w x).card+1) := by
  have f := h.frame (read_spec hx).1
  rwa [(read_spec hx).2] at f

theorem read_sig (hx : x ∈ H A w) : sig (read A w x) = x + unitTag w :=
  sub_eq_iff_eq_add.mp (read_spec hx).2

theorem dual_sig (hx : x ∈ Hstar A w) : sig (dualRead A w x) = x - unitTag w := by
  have hr := mem_Hstar.mp hx
  rw [dualRead,sig_complement (read_sub hr),read_sig hr,reflect]
  abel

theorem dual_frame (hx : x ∈ Hstar A w) (h : Active A w) :
    Frame A x ((dualRead A w x).card+1) := by
  have hr := mem_Hstar.mp hx
  have l := card_sdiff_add_card_eq_card (read_sub hr)
  have f := (read_frame hr h).other (n:=(dualRead A w x).card+1)
    (by unfold dualRead; omega)
  rwa [reflect_reflect] at f

theorem read_unique (sub : X ⊆ H A w) : Set.InjOn (read A w) ↑X := by
  intro i hi j hj e
  exact (read_spec (sub hi)).2.symm.trans
    ((congrArg (point w) e).trans (read_spec (sub hj)).2)

theorem next_miss (h : Active A w) (hx : x ∈ H A w) (miss : x ∉ Hstar A w) :
    triple w ∉ read A w x := by
  intro hit
  have t := h.triple_star (read_spec hx).1 hit
  exact miss ((read_spec hx).2 ▸ t)


def J (A : Finset (ZMod M)) (v z : ZMod M) := H A v ∩ H A z
def K (A : Finset (ZMod M)) (v z : ZMod M) := H A v ∩ Hstar A z
def L (A : Finset (ZMod M)) (v : ZMod M) := K A v v

def direct (a : Active A v) (b : Active A z) (sub : X ⊆ J A v z) :
    Masks A X (v-z) where
  left := read A v
  right := read A z
  first _ hx := read_sub (mem_inter.mp (sub hx)).1
  second _ hx := read_sub (mem_inter.mp (sub hx)).2
  length _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    exact Nat.add_right_cancel ((read_frame i a).unique (read_frame j b) a.board.valid a.zero)
  sum _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    have hv := congrArg Prod.fst (read_sig i)
    have hz := congrArg Prod.fst (read_sig j)
    simp only [sig,Prod.fst_add,unitTag] at hv hz
    rw [disp,hv,hz]; abel
  unique := read_unique (sub.trans inter_subset_left)

def reverse (a : Active A v) (b : Active A z) (sub : X ⊆ K A v z) :
    Masks A X (v+z) where
  left := read A v
  right := dualRead A z
  first _ hx := read_sub (mem_inter.mp (sub hx)).1
  second _ _ := sdiff_subset
  length _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    exact Nat.add_right_cancel ((read_frame i a).unique (dual_frame j b) a.board.valid a.zero)
  sum _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    have hv := congrArg Prod.fst (read_sig i)
    have hz := congrArg Prod.fst (dual_sig j)
    simp only [sig,Prod.fst_add,Prod.fst_sub,unitTag] at hv hz
    rw [disp,hv,hz]; abel
  unique := read_unique (sub.trans inter_subset_left)

structure Pair (A : Finset (ZMod M)) (v z : ZMod M) : Prop where
  a : Active A v
  b : Active A z
  ne : v ≠ z

namespace Pair

theorem swap (h : Pair A v z) : Pair A z v := ⟨h.b,h.a,h.ne.symm⟩

theorem both (h : Pair A v z) : ({v,z} : Finset (ZMod M)) ⊆ A :=
  insert_subset h.a.label (singleton_subset_iff.mpr h.b.label)

theorem sum_ne (h : Pair A v z) : v + z ≠ 0 := by
  intro e
  have d : v - 0 = 0 - z := by linear_combination e
  exact h.a.ne_zero
    (h.a.board.difference h.a.label h.a.zero h.a.zero h.b.label
      h.a.ne_zero h.b.ne_zero.symm d).1

theorem double_ne (h : Pair A v z) : v+v-(z+z) ≠ 0 :=
  fun eq => h.ne (h.a.board.double _ h.a.label _ h.b.label (sub_eq_zero.mp eq))

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.Direct.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B P Q : Finset (ZMod M)} {v z t : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem Masks.trim_rule (m : Masks A X v) {r : Rule M} (hr : r ∈ m.rows)
    (hp : r.1 ∩ B = P) (hq : r.2 ∩ B = Q) :
    (pos B r).card + P.card = (neg B r).card + Q.card ∧
    disp (pos B r) (neg B r) = v - disp P Q := by
  subst P Q
  constructor
  · rw [pos,neg,card_sdiff_add_card_inter,card_sdiff_add_card_inter]
    exact m.balanced r hr
  · have eq := disp_strip (inter_subset_left (s₁:=r.1) (s₂:=B))
      (inter_subset_left (s₁:=r.2) (s₂:=B))
    rw [sdiff_inter_self_left,sdiff_inter_self_left,m.fixed.shift r hr] at eq
    exact eq

theorem Masks.half_extra [NeZero M] (m : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : m.Frozen B) (ha : t ∈ A) (hb : t ∉ B)
    (miss : ∀ i ∈ X, t ∉ m.left i) (big : ∀ r ∈ m.rows, 1 ≤ (pos B r).card) :
    2^(B.card+1) * density A X ≤ 1/2 := by
  rw [← card_insert_of_notMem hb]
  apply m.half board (insert_subset ha sub)
  · intro i hi j hj u hu
    rcases mem_insert.mp hu with rfl | e
    · exact Or.inl (iff_of_false (miss i hi) (miss j hj))
    · exact freeze i hi j hj u e
  · intro r hr
    have l := big r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have eq : pos (insert t B) (m.signs i) = pos B (m.signs i) := by
      ext u
      rw [pos,pos,mem_sdiff,mem_sdiff,mem_insert]
      constructor
      · exact fun ⟨p,q⟩ => ⟨p,fun e => q (Or.inr e)⟩
      · rintro ⟨p,q⟩
        refine ⟨p,?_⟩
        rintro (rfl | e)
        · exact miss i hi (mem_sdiff.mp p).1
        · exact q e
    rw [eq]
    omega

namespace Pair

theorem direct_hits (h : Pair A v z) (hx : x ∈ J A v z) :
    z ∈ read A v x ∧ v ∈ read A z x := by
  obtain ⟨i,j⟩ := mem_inter.mp hx
  have len := (direct h.a h.b (Subset.refl (J A v z))).length x hx
  have sum := (direct h.a h.b (Subset.refl (J A v z))).sum x hx
  change (read A v x).card = (read A z x).card at len
  change (read A v x).val.sum - (read A z x).val.sum = v-z at sum
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (read_sub i)).cons h.b.label)
    ((Supported.of_sub (read_sub j)).cons h.a.label)
    (by rw [Multiset.card_cons,Multiset.card_cons,card_val,card_val,len])
    (by rw [Multiset.sum_cons,Multiset.sum_cons]; linear_combination sum)
    (by
      intro eq
      have mem : v ∈ z ::ₘ (read A v x).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact read_miss i ((Multiset.mem_cons.mp mem).resolve_left h.ne))
  exact ⟨of_not_not fun miss => dup.1 (Multiset.nodup_cons.mpr ⟨miss,(read A v x).nodup⟩),
    of_not_not fun miss => dup.2 (Multiset.nodup_cons.mpr ⟨miss,(read A z x).nodup⟩)⟩

theorem direct_frozen (h : Pair A v z) (sub : X ⊆ J A v z) :
    (direct h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · have : u = z := mem_singleton.mp e
    subst u
    exact Or.inl (iff_of_true (h.direct_hits (sub hi)).1 (h.direct_hits (sub hj)).1)

theorem direct_pins (h : Pair A v z) (sub : X ⊆ J A v z)
    (r : Rule M) (hr : r ∈ (direct h.a h.b sub).rows) :
    r.1 ∩ {v,z} = {z} ∧ r.2 ∩ {v,z} = {v} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  obtain ⟨p,q⟩ := h.direct_hits (sub hi)
  change (read A v i \ read A z i) ∩ {v,z} = {z} ∧
    (read A z i \ read A v i) ∩ {v,z} = {v}
  constructor
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,rfl | e⟩
      · exact (read_miss s a).elim
      · exact e
    · rintro rfl
      exact ⟨⟨p,read_miss t⟩,Or.inr rfl⟩
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,e | rfl⟩
      · exact e
      · exact (read_miss t a).elim
    · rintro rfl
      exact ⟨⟨q,read_miss s⟩,Or.inl rfl⟩

theorem direct_fixed (h : Pair A v z) (sub : X ⊆ J A v z) :
    Fixed A (direct h.a h.b sub).rows (pos {v,z}) (neg {v,z}) (v+v-(z+z)) := by
  have f := (direct h.a h.b sub).fixed.trim_of_common
    (X:={z}) (Y:={v}) (C:={v,z})
    (fun r hr => (h.direct_pins sub r hr).1)
    (fun r hr => (h.direct_pins sub r hr).2)
  rw [show v-z-disp {z} {v} = v+v-(z+z) by simp [disp]; abel] at f
  exact f

theorem direct_bal (h : Pair A v z) (sub : X ⊆ J A v z) :
    ∀ r ∈ (direct h.a h.b sub).rows, (pos {v,z} r).card = (neg {v,z} r).card := by
  intro r hr
  obtain ⟨p,q⟩ := h.direct_pins sub r hr
  exact Nat.add_right_cancel (by simpa only [card_singleton] using
    ((direct h.a h.b sub).trim_rule hr p q).1 : (pos {v,z} r).card+1 = (neg {v,z} r).card+1)

theorem direct_bound [NeZero M] (h : Pair A v z) : density A (J A v z) < 1/12 := by
  have sub := Subset.refl (J A v z)
  have f := h.direct_fixed sub
  have est : total _ _ _ < 1/3 :=
    f.balanced_strict h.a.board (h.direct_bal sub) h.double_ne
  have c := (direct h.a h.b sub).count h.both (h.direct_frozen sub)
  rw [card_pair h.ne] at c
  linarith

theorem direct_zero (h : Pair A v z) (e : triple v = z) :
    density A (J A v z \ Hstar A v) = 0 := by
  have empty : J A v z \ Hstar A v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    exact next_miss h.a (mem_inter.mp hx).1 miss (e ▸ (h.direct_hits hx).1)
  simp [empty,density]

theorem direct_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A) :
    density A (J A v z \ Hstar A v) ≤ 1/16 := by
  by_cases eq : triple v = z
  · rw [h.direct_zero eq]; norm_num
  have sub : J A v z \ Hstar A v ⊆ J A v z := sdiff_subset
  have c := (direct h.a h.b sub).half_extra h.a.board h.both (h.direct_frozen sub) next
    (by simp [eq,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun r hr => by
      have pos := displaced_positive ((h.direct_fixed sub).shift r hr) h.double_ne
      rw [h.direct_bal sub r hr] at pos ⊢
      omega)
  rw [card_pair h.ne] at c
  linarith

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.Self.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B : Finset (ZMod M)} {v z w y : ZMod M}
  {R : Finset (Rule M)} {r : Rule M}

def massSum (B : Finset (ZMod M)) (R : Finset (Rule M)) := total R (pos B) (neg B)

theorem pos_miss (hb : w ∈ B) (r : Rule M) : w ∉ pos B r := fun e => (mem_sdiff.mp e).2 hb
theorem neg_miss (hb : w ∈ B) (r : Rule M) : w ∉ neg B r := fun e => (mem_sdiff.mp e).2 hb

structure Gain (A B : Finset (ZMod M)) (R : Finset (Rule M)) (w : ZMod M) : Prop
    extends Fixed A R (pos B) (neg B) w where
  gain : ∀ r ∈ R, (FormalDomains.pos B r).card = (FormalDomains.neg B r).card + 1

namespace Gain

theorem cross (g : Gain A B R w) (board : Board A) : Crossing R (pos B) (neg B) :=
  g.toFixed.crossing_of_gain board.valid g.gain

theorem nonsing (g : Gain A B R w) (miss : w ∉ A) : ∀ r ∈ R, 1 ≤ (neg B r).card :=
  fun i hi => gain_negative (g.pos i hi) (g.shift i hi) miss (g.gain i hi)

theorem basic [NeZero M] (g : Gain A B R w) (board : Board A) : massSum B R ≤ 1/2 :=
  (g.cross board).support_one g.disj (fun i hi => by rw [g.gain i hi]; omega)

theorem absent [NeZero M] (g : Gain A B R w) (board : Board A) (miss : w ∉ A) :
    massSum B R ≤ 9/32 :=
  g.toFixed.gain_one board g.gain (g.nonsing miss)

theorem two_pins [NeZero M] (g : Gain A B R w) (board : Board A)
    (pins : ∀ r ∈ R, v ∈ pos B r ∧ y ∈ neg B r) : massSum B R ≤ 1/8 := by
  have hp : ∀ r ∈ R, ({v} : Finset _) ⊆ pos B r :=
    fun r hr => singleton_subset_iff.mpr (pins r hr).1
  have hq : ∀ r ∈ R, ({y} : Finset _) ⊆ neg B r :=
    fun r hr => singleton_subset_iff.mpr (pins r hr).2
  have f := g.toFixed.strip hp hq
  have gain : ∀ r ∈ R, (pos B r \ {v}).card = (neg B r \ {y}).card + 1 := by
    intro i hi
    have cp := card_sdiff_add_card_eq_card (hp i hi)
    have cq := card_sdiff_add_card_eq_card (hq i hi)
    rw [card_singleton] at cp cq
    have e := g.gain i hi
    omega
  have half := (f.crossing_of_gain board.valid gain).support_one f.disj
    (fun r hr => by rw [gain r hr]; omega)
  rw [massSum,total,sum_mass_strip hp hq,card_singleton,card_singleton,
    show mass 1 1 = 1/4 by norm_num [mass]]
  unfold total at half
  linarith

end Gain

namespace Active

def selfRows (h : Active A w) := (reverse h h (Subset.refl (L A w))).rows

theorem self_count (h : Active A w) : 2 * density A (L A w) ≤ massSum {w} h.selfRows := by
  have sub := Subset.refl (L A w)
  have f : (reverse h h sub).Frozen {w} := by
    intro i hi j hj u hu
    rw [mem_singleton.mp hu]
    exact Or.inl (iff_of_false (read_miss (mem_inter.mp hi).1) (read_miss (mem_inter.mp hj).1))
  have c := (reverse h h sub).count (singleton_subset_iff.mpr h.label) f
  rw [card_singleton,pow_one] at c
  exact c

theorem self_pins (h : Active A w) (hr : r ∈ h.selfRows) :
    r.1 ∩ {w} = ∅ ∧ r.2 ∩ {w} = {w} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨a,b⟩ := mem_inter.mp hi
  change (read A w i \ dualRead A w i) ∩ {w} = ∅ ∧
    (dualRead A w i \ read A w i) ∩ {w} = {w}
  have miss := read_miss a
  have hit := dual_hit b h
  constructor
  · exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr
      fun e => miss (mem_sdiff.mp e).1)
  · exact inter_eq_right.mpr (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hit,miss⟩))

theorem self_gain (h : Active A w) : Gain A {w} h.selfRows (triple w) := by
  let m := reverse h h (Subset.refl (L A w))
  constructor
  · have f := m.fixed.trim_of_common (X:=∅) (Y:={w}) (C:={w})
      (fun r hr => (h.self_pins hr).1) (fun r hr => (h.self_pins hr).2)
    rw [show w+w - disp ∅ {w} = triple w by simp [disp,triple]] at f
    exact f
  · intro r hr
    obtain ⟨p,q⟩ := h.self_pins hr
    simpa using (m.trim_rule hr p q).1

theorem self_basic [NeZero M] (h : Active A w) : density A (L A w) ≤ 1/4 := by
  linarith [h.self_count,h.self_gain.basic h.board]

theorem self_absent [NeZero M] (h : Active A w) (miss : triple w ∉ A) :
    density A (L A w) ≤ 9/64 := by
  linarith [h.self_count,h.self_gain.absent h.board miss]

end Active

def tail (v z : ZMod M) := v+z+z

namespace Pair

theorem tail_ne (h : Pair A v z) : tail v z ≠ z := by
  intro e
  apply h.sum_ne
  unfold tail at e
  linear_combination e

theorem self_pins (h : Pair A v z) (present : tail v z ∈ A)
    (hr : r ∈ h.b.selfRows) : v ∈ pos {z} r ∧ tail v z ∈ neg {z} r := by
  have g := h.b.self_gain
  have len := g.gain r hr
  have sum := g.shift r hr
  have missp := pos_miss (mem_singleton_self z) r
  have missq := neg_miss (mem_singleton_self z) r
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (g.pos r hr)).cons h.a.label)
    (((Supported.of_sub (g.neg r hr)).cons present).cons h.b.label)
    (by simp only [Multiset.card_cons,card_val,len])
    (by
      simp only [Multiset.sum_cons]
      unfold disp triple at sum
      unfold tail
      linear_combination sum)
    (by
      intro eq
      have mem : z ∈ v ::ₘ (pos {z} r).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact missp ((Multiset.mem_cons.mp mem).resolve_left h.ne.symm))
  constructor
  · by_contra miss
    exact dup.1 (Multiset.nodup_cons.mpr ⟨miss,(pos {z} r).nodup⟩)
  · by_contra miss
    exact dup.2 (Multiset.nodup_cons.mpr ⟨fun e => (Multiset.mem_cons.mp e).elim
      h.tail_ne.symm missq,Multiset.nodup_cons.mpr ⟨miss,(neg {z} r).nodup⟩⟩)

theorem self_present [NeZero M] (h : Pair A v z) (present : tail v z ∈ A) :
    density A (L A z) ≤ 1/16 := by
  have f := h.b.self_gain.two_pins h.a.board (fun _ hr => h.self_pins present hr)
  linarith [h.b.self_count]

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.Cross.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A P Q : Finset (ZMod M)} {v z : ZMod M}
  {X : Finset (Grid M)} {r : Rule M}

namespace Pair

theorem has_negative (h : Pair A v z) (hp : P ⊆ A) (hq : Q ⊆ A)
    (len : P.card = Q.card) (sum : disp P Q = v+z) : v ∈ Q ∨ z ∈ Q := by
  by_contra! e
  have dup := distinct_repeat h.a.board.valid
    (((Supported.of_sub hp).cons h.a.zero).cons h.a.zero)
    (((Supported.of_sub hq).cons h.b.label).cons h.a.label)
    (by simp only [Multiset.card_cons,card_val,len])
    (by simp only [Multiset.sum_cons]; unfold disp at sum; linear_combination sum)
    (by
      intro eq
      have nd : (v ::ₘ z ::ₘ Q.val).Nodup := Multiset.nodup_cons.mpr
        ⟨fun f => (Multiset.mem_cons.mp f).elim h.ne e.1,
          Multiset.nodup_cons.mpr ⟨e.2,Q.nodup⟩⟩
      rw [← eq,Multiset.nodup_cons] at nd
      exact nd.1 (Multiset.mem_cons_self ..))
  exact dup.2 (Multiset.nodup_cons.mpr
    ⟨fun f => (Multiset.mem_cons.mp f).elim h.ne e.1,Multiset.nodup_cons.mpr ⟨e.2,Q.nodup⟩⟩)

theorem stops (h : Pair A v z) (hp : P ⊆ A) (hq : Q ⊆ A)
    (len : P.card = Q.card) (sum : disp P Q = v+z)
    (pv : v ∉ P) (pz : z ∉ P) (hit : v ∈ Q) : triple v ∉ A := by
  intro next
  have less := card_erase_add_one hit
  have sub : Q.erase v ⊆ A := (erase_subset _ _).trans hq
  have ins : v + (Q.erase v).val.sum = Q.val.sum := by
    rw [← Multiset.sum_cons,← insert_val_of_notMem (notMem_erase _ _),insert_erase hit]
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub hp).cons h.a.label)
    (((Supported.of_sub sub).cons next).cons h.b.label)
    (by simp only [Multiset.card_cons,card_val]; omega)
    (by
      simp only [Multiset.sum_cons]
      unfold disp at sum
      unfold triple
      linear_combination sum - ins)
    (by
      intro eq
      have mem : z ∈ v ::ₘ P.val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact pz ((Multiset.mem_cons.mp mem).resolve_left h.ne.symm))
  exact dup.1 (Multiset.nodup_cons.mpr ⟨pv,P.nodup⟩)

theorem cross_frozen (h : Pair A v z) (sub : X ⊆ K A v z) :
    (reverse h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · rw [mem_singleton.mp e]
    exact Or.inr (iff_of_true (dual_hit (mem_inter.mp (sub hi)).2 h.b)
      (dual_hit (mem_inter.mp (sub hj)).2 h.b))

theorem cross_avoid (h : Pair A v z) (sub : X ⊆ K A v z)
    (hr : r ∈ (reverse h.a h.b sub).rows) : v ∉ r.1 ∧ z ∉ r.1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  exact ⟨fun e => read_miss s (mem_sdiff.mp e).1,fun e => (mem_sdiff.mp e).2 (dual_hit t h.b)⟩

theorem cross_cases (h : Pair A v z) (sub : X ⊆ K A v z)
    (hr : r ∈ (reverse h.a h.b sub).rows) :
    ((pos {v,z} r).card = (neg {v,z} r).card+1 ∧
      disp (pos {v,z} r) (neg {v,z} r) = tail v z ∧ triple z ∉ A) ∨
    ((pos {v,z} r).card = (neg {v,z} r).card+1 ∧
      disp (pos {v,z} r) (neg {v,z} r) = tail z v ∧ triple v ∉ A) ∨
    ((pos {v,z} r).card = (neg {v,z} r).card+2 ∧ triple v ∉ A ∧ triple z ∉ A) := by
  let m := reverse h.a h.b sub
  have p := m.fixed.pos _ hr
  have q := m.fixed.neg _ hr
  have l := m.balanced r hr
  have s := m.fixed.shift _ hr
  obtain ⟨pv,pz⟩ := h.cross_avoid sub hr
  have a := h.stops p q l s pv pz
  have b := h.swap.stops p q l (s.trans (add_comm _ _)) pz pv
  have hp : r.1 ∩ {v,z} = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_left.mpr fun _ e f => (mem_insert.mp f).elim (fun k => pv (k ▸ e))
      (fun k => pz ((mem_singleton.mp k) ▸ e))
  by_cases u : v ∈ r.2
  · by_cases w : z ∈ r.2
    · have hq : r.2 ∩ {v,z} = {v,z} :=
        inter_eq_right.mpr (insert_subset u (singleton_subset_iff.mpr w))
      have c := (m.trim_rule hr hp hq).1
      rw [card_empty,add_zero,card_pair h.ne] at c
      exact Or.inr (Or.inr ⟨c,a u,b w⟩)
    · have hq : r.2 ∩ {v,z} = {v} := by
        ext x
        rw [mem_inter,mem_insert,mem_singleton,mem_singleton]
        constructor
        · rintro ⟨e,k | rfl⟩
          · exact k
          · exact (w e).elim
        · rintro rfl
          exact ⟨u,Or.inl rfl⟩
      obtain ⟨c,d⟩ := m.trim_rule hr hp hq
      rw [card_empty,add_zero,card_singleton] at c
      refine Or.inr (Or.inl ⟨c,?_,a u⟩)
      rw [d]; simp [disp,tail]; abel
  · have w := (h.has_negative p q l s).resolve_left u
    have hq : r.2 ∩ {v,z} = {z} := by
      ext x
      rw [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨e,rfl | k⟩
        · exact (u e).elim
        · exact k
      · rintro rfl
        exact ⟨w,Or.inr rfl⟩
    obtain ⟨c,d⟩ := m.trim_rule hr hp hq
    rw [card_empty,add_zero,card_singleton] at c
    refine Or.inl ⟨c,?_,b w⟩
    rw [d]; simp [disp,tail]

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.CrossBounds.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {v z : ZMod M}
  {X : Finset (Grid M)} {r : Rule M}

namespace Pair

def crossRows (h : Pair A v z) := (reverse h.a h.b (Subset.refl (K A v z))).rows

theorem cross_count (h : Pair A v z) : 4 * density A (K A v z) ≤ massSum {v,z} h.crossRows := by
  have sub := Subset.refl (K A v z)
  have c := (reverse h.a h.b sub).count h.both (h.cross_frozen sub)
  rw [card_pair h.ne,show (2:ℚ)^2 = 4 by norm_num] at c
  exact c

theorem cross_rows (h : Pair A v z) : Rows A h.crossRows (pos {v,z}) (neg {v,z}) :=
  (reverse h.a h.b (Subset.refl (K A v z))).residual_rows h.a.board
    (h.cross_frozen (Subset.refl _))

theorem cross_cross (h : Pair A v z) : Crossing h.crossRows (pos {v,z}) (neg {v,z}) :=
  (reverse h.a h.b (Subset.refl (K A v z))).residual_cross h.a.board
    (h.cross_frozen (Subset.refl _))

theorem cross_big (h : Pair A v z) (sub : X ⊆ K A v z) (hr : r ∈ (reverse h.a h.b sub).rows) :
    1 ≤ (pos {v,z} r).card := by
  rcases h.cross_cases sub hr with ⟨len,_⟩ | ⟨len,_⟩ | ⟨len,_⟩ <;> omega

theorem cross_basic [NeZero M] (h : Pair A v z) : density A (K A v z) ≤ 1/8 := by
  have f : massSum {v,z} h.crossRows ≤ 1/2 :=
    h.cross_cross.support_one h.cross_rows.disj (fun _ hr =>
      (h.cross_big (Subset.refl _) hr).trans (Nat.le_add_right ..))
  linarith [h.cross_count]

theorem cross_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A)
    (diff : triple v ≠ z) : density A (K A v z \ Hstar A v) ≤ 1/16 := by
  have sub : K A v z \ Hstar A v ⊆ K A v z := sdiff_subset
  have c := (reverse h.a h.b sub).half_extra h.a.board h.both (h.cross_frozen sub) next
    (by simp [diff,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun _ hr => h.cross_big sub hr)
  rw [card_pair h.ne] at c
  linarith

theorem cross_zero (h : Pair A v z) (next : triple v ∈ A) (other : triple z ∈ A) :
    density A (K A v z) = 0 := by
  have empty : K A v z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have sub := Subset.refl (K A v z)
    have hr := (reverse h.a h.b sub).signs_mem hx
    rcases h.cross_cases sub hr with ⟨_,_,a⟩ | ⟨_,_,b⟩ | ⟨_,b,_⟩
    · exact a other
    · exact b next
    · exact b next
  simp [empty,density]

theorem cross_mixed (h : Pair A v z) (miss : tail v z ∉ A) (other : tail z v ∉ A) :
    Mixed A h.crossRows (pos {v,z}) (neg {v,z}) (tail v z) (tail z v) := by
  refine ⟨h.cross_rows,h.cross_cross,?_,?_⟩
  · intro r hr
    rcases h.cross_cases (Subset.refl _) hr with ⟨c,d,_⟩ | ⟨c,d,_⟩ | ⟨c,_⟩
    · exact Or.inl ⟨c,gain_negative (h.cross_rows.pos r hr) d miss c⟩
    · exact Or.inl ⟨c,gain_negative (h.cross_rows.pos r hr) d other c⟩
    · exact Or.inr c
  · intro r hr sm
    rcases h.cross_cases (Subset.refl _) hr with ⟨_,d,_⟩ | ⟨_,d,_⟩ | ⟨c,_⟩
    · exact Or.inl d
    · exact Or.inr d
    · unfold Small at sm; omega

theorem cross_absent [NeZero M] (h : Pair A v z) (miss : tail v z ∉ A)
    (other : tail z v ∉ A) : density A (K A v z) ≤ 5/64 := by
  have f : massSum {v,z} h.crossRows ≤ 5/16 := (h.cross_mixed miss other).bound h.a.board
  linarith [h.cross_count]

theorem cross_gain (h : Pair A v z) (next : triple v ∈ A) :
    Gain A {v,z} h.crossRows (tail v z) := by
  have f (r) (hr : r ∈ h.crossRows) :
      (pos {v,z} r).card = (neg {v,z} r).card+1 ∧
        disp (pos {v,z} r) (neg {v,z} r) = tail v z := by
    rcases h.cross_cases (Subset.refl _) hr with ⟨c,d,_⟩ | ⟨_,_,b⟩ | ⟨_,b,_⟩
    · exact ⟨c,d⟩
    · exact (b next).elim
    · exact (b next).elim
  exact ⟨⟨h.cross_rows,fun r hr => (f r hr).2⟩,fun r hr => (f r hr).1⟩

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.Merge.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C P Q : Finset (ZMod M)} {v z w : ZMod M}
  {R S : Finset (Rule M)} {r : Rule M}

theorem duplicate_overlap (miss : v ∉ P) (absent : v ∉ Q)
    (dup : ¬ (v ::ₘ (P.val + Q.val)).Nodup) : ∃ x ∈ P, x ∈ Q := by
  apply not_disjoint_iff.mp
  intro disj
  exact dup (Multiset.nodup_cons.mpr
    ⟨fun e => (Multiset.mem_add.mp e).elim miss absent,
      Multiset.nodup_add.mpr ⟨P.nodup,Q.nodup,disjoint_val.mpr disj⟩⟩)

namespace Gain

theorem mono (g : Gain A B R w) (sub : S ⊆ R) : Gain A B S w :=
  ⟨g.toFixed.mono sub,fun _ hr => g.gain _ (sub hr)⟩

theorem combine [NeZero M] (a : Gain A B R v) (b : Gain A C S z) (board : Board A)
    (ma : v ∉ A) (mb : z ∉ A)
    (both : ∀ i ∈ R, ∀ j ∈ S, (∃ x ∈ pos B i, x ∈ neg C j) ∧ (∃ x ∈ pos C j, x ∈ neg B i)) :
    massSum B R + massSum C S ≤ 5/16 := by
  let U := R.disjSum S
  let P := Sum.elim (pos B) (pos C)
  let Q := Sum.elim (neg B) (neg C)
  have f : Crossing U P Q := by
    intro i h₁ j h₂ ne
    rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_disjSum.mp h₂ with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact a.cross board i hi j hj (fun e => ne (by rw [e]))
    · exact (both i hi j hj).1
    · exact (both j hj i hi).2
    · exact b.cross board i hi j hj (fun e => ne (by rw [e]))
  have d : ∀ i ∈ U, Disjoint (P i) (Q i) := by
    intro i h₁
    rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact a.disj i hi
    · exact b.disj i hi
  have g : Mixed A U P Q v z := by
    refine ⟨⟨?_,?_,d,?_⟩,f,?_,?_⟩
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact a.pos i hi
      · exact b.pos i hi
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact a.neg i hi
      · exact b.neg i hi
    · intro i hi j hj e _
      by_contra ne
      obtain ⟨x,p,q⟩ := f i hi j hj ne
      exact disjoint_left.mp (d j hj) (e ▸ p) q
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl ⟨a.gain i hi,a.nonsing ma i hi⟩
      · exact Or.inl ⟨b.gain i hi,b.nonsing mb i hi⟩
    · intro i h₁ _
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl (a.shift i hi)
      · exact Or.inr (b.shift i hi)
  have bound := g.bound board
  rw [total,show U = R.disjSum S from rfl,sum_disjSum] at bound
  exact bound

theorem pinned [NeZero M] (g : Gain A B R w) (board : Board A) (ne : w ≠ v)
    (pin : ∀ r ∈ R, v ∈ pos B r) : massSum B R ≤ 1/6 := by
  have hp : ∀ r ∈ R, ({v} : Finset _) ⊆ pos B r :=
    fun r hr => singleton_subset_iff.mpr (pin r hr)
  have hq : ∀ r ∈ R, (∅ : Finset _) ⊆ neg B r := fun _ _ => empty_subset _
  have f := g.toFixed.strip hp hq
  have bal : ∀ r ∈ R, (pos B r \ {v}).card = (neg B r \ ∅).card := by
    intro i hi
    have cp := card_sdiff_add_card_eq_card (hp i hi)
    rw [card_singleton,g.gain i hi] at cp
    rw [sdiff_empty]
    exact Nat.add_right_cancel cp
  have neq : w - disp {v} ∅ ≠ 0 := by simpa [disp,sub_eq_zero] using ne
  have bound := f.balanced_strict board bal neq
  rw [massSum,total,sum_mass_strip hp hq,card_singleton,card_empty,
    show mass 1 0 = 1/2 by norm_num [mass]]
  linarith

end Gain

namespace Pair

theorem crossed (h : Pair A v z) (next : triple v ∈ A)
    (i) (hi : i ∈ h.crossRows) (j) (hj : j ∈ h.b.selfRows) (no : v ∉ pos {z} j) :
    (∃ x ∈ pos {v,z} i, x ∈ neg {z} j) ∧ (∃ x ∈ pos {z} j, x ∈ neg {v,z} i) := by
  have a := h.cross_gain next
  have b := h.b.self_gain
  have pa := a.pos i hi
  have qa := a.neg i hi
  have pb := b.pos j hj
  have qb := b.neg j hj
  have ga := a.gain i hi
  have gb := b.gain j hj
  have sa := a.shift i hi
  have sb := b.shift j hj
  have zpair : z ∈ ({v,z} : Finset _) := by simp
  have vpair : v ∈ ({v,z} : Finset _) := by simp
  have zs := mem_singleton_self z
  have dup := distinct_repeat h.a.board.valid
    (((Supported.of_sub pa).add (Supported.of_sub qb)).cons h.b.label)
    (((Supported.of_sub pb).add (Supported.of_sub qa)).cons h.a.label)
    (by simp only [Multiset.card_cons,Multiset.card_add,card_val]; omega)
    (by
      simp only [Multiset.sum_cons,Multiset.sum_add]
      unfold disp tail at sa
      unfold disp triple at sb
      linear_combination sa - sb)
    (by
      intro e
      have mem : z ∈ v ::ₘ ((pos {z} j).val + (neg {v,z} i).val) :=
        e ▸ Multiset.mem_cons_self _ _
      have mm := (Multiset.mem_cons.mp mem).resolve_left h.ne.symm
      exact (Multiset.mem_add.mp mm).elim (pos_miss zs j) (neg_miss zpair i))
  exact ⟨duplicate_overlap (pos_miss zpair i) (neg_miss zs j) dup.1,
    duplicate_overlap no (neg_miss vpair i) dup.2⟩

theorem joint_bound [NeZero M] (h : Pair A v z) (next : triple v ∈ A)
    (stop : triple z ∉ A) (miss : tail v z ∉ A) :
    2 * density A (K A v z) + density A (L A z) ≤ 23/96 := by
  let P := fun i : Rule M => v ∈ pos {z} i
  let R := h.b.selfRows.filter P
  let S := h.b.selfRows.filter fun i => ¬P i
  have split : massSum {z} R + massSum {z} S = massSum {z} h.b.selfRows :=
    sum_filter_add_sum_filter_not h.b.selfRows P _
  have ne : triple z ≠ v := fun e => stop (e ▸ h.a.label)
  have left := (h.b.self_gain.mono (show R ⊆ h.b.selfRows from filter_subset ..)).pinned
    h.a.board ne (fun _ hi => (mem_filter.mp hi).2)
  have right := (h.cross_gain next).combine
    (h.b.self_gain.mono (show S ⊆ h.b.selfRows from filter_subset ..)) h.a.board miss stop
    (fun i hi j hj => h.crossed next i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  linarith [h.cross_count,h.b.self_count]

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.Packing.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {v z : ZMod M}

section
variable {ι : Type*} [DecidableEq ι] {X Y : Finset ι}

omit [DecidableEq ι] in
theorem density_mono (A : Finset (ZMod M)) (h : X ⊆ Y) : density A X ≤ density A Y := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem density_union (A : Finset (ZMod M)) (X Y : Finset ι) :
    density A (X ∪ Y) + density A (X ∩ Y) = density A X + density A Y := by
  unfold density
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,card_union_add_card_inter]

theorem density_subadd (A : Finset (ZMod M)) (X Y : Finset ι) :
    density A (X ∪ Y) ≤ density A X + density A Y := by
  unfold density
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le X Y) (by positivity)

theorem density_cover (A : Finset (ZMod M)) {V W X Y Z : Finset ι} (h : V ⊆ (W ∪ X) ∪ (Y ∪ Z)) :
    density A V ≤ density A W + density A X + (density A Y + density A Z) :=
  (density_mono A h).trans ((density_subadd A _ _).trans
    (add_le_add (density_subadd A _ _) (density_subadd A _ _)))
end

def bothSides (A : Finset (ZMod M)) (v : ZMod M) := H A v ∪ Hstar A v

theorem sides_mass (A : Finset (ZMod M)) (v : ZMod M) :
    density A (bothSides A v) + density A (L A v) = 2 * density A (H A v) := by
  have eq := density_union A (H A v) (Hstar A v)
  rw [show density A (Hstar A v) = density A (H A v) from density_reflSet A _] at eq
  rw [two_mul]
  exact eq

theorem sides_sub [NeZero M] (a : Active A v) : bothSides A v ⊆ exterior A :=
  union_subset a.exterior_H a.exterior_Hstar

def Covers (A : Finset (ZMod M)) (v z : ZMod M) (X Y : Finset (Grid M)) : Prop :=
  bothSides A v ∩ bothSides A z ⊆ (X ∪ Y) ∪ (reflSet A X ∪ reflSet A Y)

theorem cover_all (A : Finset (ZMod M)) (v z : ZMod M) : Covers A v z (J A v z) (K A v z) := by
  intro x
  simp only [bothSides,mem_inter,mem_union,mem_Hstar,J,K,mem_reflSet,reflect_reflect]
  tauto

theorem cover_direct (A : Finset (ZMod M)) (v z : ZMod M) :
    Covers A v z (J A v z \ Hstar A v) (K A v z) := by
  intro x
  simp only [bothSides,mem_inter,mem_union,mem_Hstar,J,K,mem_sdiff,mem_reflSet,reflect_reflect]
  tauto

theorem cover_cross (A : Finset (ZMod M)) (v z : ZMod M) :
    Covers A v z (J A v z) (K A v z \ Hstar A v) := by
  intro x
  simp only [bothSides,mem_inter,mem_union,mem_Hstar,J,K,mem_sdiff,mem_reflSet,reflect_reflect]
  tauto

namespace Pair

variable [NeZero M]

theorem packing (h : Pair A v z) (short : M < 2^A.card)
    (large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)))
    {X Y : Finset (Grid M)} (cover : Covers A v z X Y) :
    13/8 < 1 + 2*density A X + density A (L A v) + density A (L A z) + 2*density A Y := by
  have ext := (density_mono A (union_subset (sides_sub h.a) (sides_sub h.b))).trans_lt
    (exterior_small h.a.board.valid h.a.zero short)
  have pay := density_cover A cover
  rw [density_reflSet,density_reflSet] at pay
  linarith [density_union A (bothSides A v) (bothSides A z),sides_mass A v,sides_mass A z]

theorem neither (h : Pair A v z) (short : M < 2^A.card)
    (large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)))
    (vno : triple v ∉ A) (zno : triple z ∉ A) : False := by
  have est := h.packing short large (cover_all A v z)
  have left := h.a.self_absent vno
  have right := h.b.self_absent zno
  have direct := h.direct_bound
  by_cases a : tail v z ∈ A
  · linarith [h.self_present a,h.cross_basic]
  by_cases b : tail z v ∈ A
  · linarith [h.swap.self_present b,h.cross_basic]
  linarith [h.cross_absent a b]

theorem one (h : Pair A v z) (short : M < 2^A.card)
    (large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)))
    (next : triple v ∈ A) (stop : triple z ∉ A) : False := by
  have left := h.a.self_basic
  by_cases a : tail v z ∈ A
  · have right := h.self_present a
    by_cases e : triple v = z
    · have est := h.packing short large (cover_direct A v z)
      linarith [h.direct_zero e,h.cross_basic]
    · have est := h.packing short large (cover_cross A v z)
      linarith [h.direct_bound,h.cross_extra next e]
  have est := h.packing short large (cover_direct A v z)
  linarith [h.direct_extra next,h.joint_bound next stop a]

theorem impossible (h : Pair A v z) (short : M < 2^A.card)
    (big : 4 ≤ (domain A (-v)).card) : False := by
  have large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)) := by
    linarith [h.a.four big,h.b.three]
  by_cases a : triple v ∈ A <;> by_cases b : triple z ∈ A
  · have est := h.packing short large (cover_direct A v z)
    linarith [h.direct_extra a,h.cross_zero a b,h.a.self_basic,h.b.self_basic]
  · exact h.one short large a b
  · exact h.swap.one short (by rw [add_comm]; exact large) b a
  · exact h.neither short large a b

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains.Domains.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d b : ZMod M}

theorem four_impossible {p q r s : ZMod M}
    (a : Active A p) (e : Active A q) (f : Active A r) (g : Active A s)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (short : M < 2^A.card) : False := by
  have ab := (show Pair A p q from ⟨a,e,pq⟩).direct_bound
  have ac := (show Pair A p r from ⟨a,f,pr⟩).direct_bound
  have ad := (show Pair A p s from ⟨a,g,ps⟩).direct_bound
  have bc := (show Pair A q r from ⟨e,f,qr⟩).direct_bound
  have bd := (show Pair A q s from ⟨e,g,qs⟩).direct_bound
  have cd := (show Pair A r s from ⟨f,g,rs⟩).direct_bound
  have cap := (density_mono A (union_subset (union_subset a.exterior_H e.exterior_H)
    (union_subset f.exterior_H g.exterior_H))).trans_lt (exterior_small a.board.valid a.zero short)
  have pay : (H A p ∪ H A q) ∩ (H A r ∪ H A s) ⊆
      (J A p r ∪ J A p s) ∪ (J A q r ∪ J A q s) := by
    rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left]
    exact Subset.refl _
  have estimate := density_cover A pay
  unfold J at *
  linarith [density_union A (H A p) (H A q),density_union A (H A r) (H A s),
    density_union A (H A p ∪ H A q) (H A r ∪ H A s),a.three,e.three,f.three,g.three]

omit [NeZero M] in
theorem shifted_active (board : Board A) (mem : b ∈ domain A c) (big : 3 ≤ (domain A c).card) :
    Active (shift A b) (b-c) := by
  refine ⟨shift_board board _,?_,?_⟩
  · rw [neg_sub,shift_domain,mem_shift,zero_add]; exact mem
  · rw [neg_sub,shift_domain,shift_size]; exact big

theorem incidence_three (board : Board A) (short : M < 2^A.card) (b : ZMod M) :
    (univ.filter (fun c => b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3 := by
  by_contra! h
  obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,pr,ps,qr,qs,rs⟩ := three_lt_card_iff.mp h
  have a := shifted_active board (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have e := shifted_active board (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
  have f := shifted_active board (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2
  have g := shifted_active board (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2
  exact four_impossible a e f g (mt sub_right_inj.mp pq) (mt sub_right_inj.mp pr)
    (mt sub_right_inj.mp ps) (mt sub_right_inj.mp qr) (mt sub_right_inj.mp qs)
    (mt sub_right_inj.mp rs) (by rwa [shift_size])

theorem disjoint_domains (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : 4 ≤ (domain A c).card) (hd : 3 ≤ (domain A d).card) :
    Disjoint (domain A c) (domain A d) := by
  apply disjoint_left.mpr
  intro b bc bd
  have a := shifted_active board bc ((by decide : 3 ≤ 4).trans hc)
  have e := shifted_active board bd hd
  have h : Pair (shift A b) (b-c) (b-d) := ⟨a,e,mt sub_right_inj.mp hne⟩
  exact h.impossible (by rwa [shift_size]) (by rwa [neg_sub,shift_domain,shift_size])

end
end FormalDomains
end


open Finset Arxiv.«2607.08366»
open Research.Modulus Research.Modulus.SignedRows

private theorem oddBoard {N : ℕ} {A : Finset (ZMod N)}
    (odd : N % 2 = 1) (valid : IsValidMod A) : Board A := by
  constructor
  · intro m hm hs
    exact valid m hm (by simpa only [nsmul_eq_mul] using hs)
  · intro x _ y _ equal
    by_contra ne
    have e : -(x-y) = x-y := by
      rw [neg_eq_iff_add_eq_zero]
      linear_combination equal
    have h := ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr ne)
    omega

theorem packed : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H3_R1.H1 := by
  intro N inst A odd short valid
  have board := oddBoard odd valid
  exact ⟨FormalDomains.incidence_three board short,
    fun _ _ ne four three => FormalDomains.disjoint_domains board short ne four three⟩

end SmallOddPacking

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H3_R1.H1 :=
  SmallOddPacking.packed

