import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Mirror billiards: exact long-time predictions and a return bound

Source: https://mathoverflow.net/questions/415015
Credit: bobuhito (question), @siddsg7 (orbit, bound and proof).

For the mirror case take the symmetry axis vertical. The center of
the right ball stays at x ≥ 1/8, x²+y² ≤ (3/8)². Contact with its
mirror reverses the horizontal component. At the arc use the usual
specular law. The other ball follows by reflection. Uniform measure
on a semicircle (half disk) is impossible even as a weak limit since
a whole open strip is excluded. Without an ensemble or a loss function
there is no distinguished best probabilistic predictor.

Use h = 3√2/16. Start at (1/8,h), go right to (h,h), down to (h,-h),
left to (1/8,-h), then retrace. These are mirror-symmetric motions
outside the inversion-symmetric case. The six flights include all
contact checks and exclude intermediate contacts. Each half-period
takes L = 2(h-1/8)+2h. At times (2k+1)L two initial phases strictly
inside flights give opposite answers to the 0.1 m question. The
vertical midpoint comes back, while the horizontal midpoint is sent
to its reflection across the horizontal axis. Mixtures realize every
probability. Only reduction modulo the period is needed.

For a distribution-free estimate take 80 equally spaced observations
with ANY spacing, however large. Choose two distinct indices uniformly
and use their absolute difference times the spacing as the prediction
time. For every stationary ensemble, the probability of being within
0.1 m of the starting point then is at least 1/79. Only stationarity
of the return probabilities is needed. In fact the underlying count
holds on each path. This gives a constant-cost bound independently
of any mixing assumption or simulation of the intervening collisions.
-/

namespace OMA.S_mo_415015
open MeasureTheory
noncomputable section
abbrev Pt := ℝ × ℝ
def dot (p v : Pt) : ℝ := p.1 * v.1 + p.2 * v.2
def cap (p : Pt) : Prop := 1/8 ≤ p.1 ∧ dot p p ≤ 9/64
def free (p : Pt) : Prop := 1/8 < p.1 ∧ dot p p < 9/64
def move (p v : Pt) (t : ℝ) : Pt := (p.1 + t*v.1, p.2 + t*v.2)
def turn (q v w : Pt) : Prop :=
  (q.1 = 1/8 ∧ dot q q < 9/64 ∧ v.1 < 0 ∧ w = (-v.1, v.2)) ∨
  (1/8 < q.1 ∧ dot q q = 9/64 ∧ 0 < dot q v ∧
    w = (v.1 - 128/9 * dot q v * q.1, v.2 - 128/9 * dot q v * q.2))
def flight (p v : Pt) (d : ℝ) (q w : Pt) : Prop :=
  0 < d ∧ dot v v = 1 ∧ move p v d = q ∧ turn q v w ∧
  ∀ t : ℝ, 0 < t → t < d → free (move p v t)
def atTime (h : ℝ) (t : ℝ) (pos : Pt) : Prop :=
  let a := h-1/8
  let L := 2*a+2*h
  ∃ k : ℕ, ∃ s : ℝ, 0 < s ∧
    ((s < a ∧ t = 2*(k:ℝ)*L+s ∧ pos = move (1/8,h) (1,0) s) ∨
    (s < 2*h ∧ t = 2*(k:ℝ)*L+a+s ∧ pos = move (h,h) (0,-1) s) ∨
    (s < a ∧ t = 2*(k:ℝ)*L+L+s ∧ pos = move (1/8,-h) (1,0) s) ∨
    (s < 2*h ∧ t = 2*(k:ℝ)*L+L+a+s ∧ pos = move (h,-h) (0,1) s))
def hit (x y : Pt) : ℝ :=
  if (x.1-y.1)^2 + (x.2-y.2)^2 < 1/100 then 1 else 0
abbrev Obs := Fin 80
def gap (i j : Obs) := (i.val - j.val) + (j.val - i.val)

def Claim : Prop :=
  (∃ h : ℝ, 1/8 < h ∧ 2*h^2 = 9/64 ∧
    let a := h-1/8
    let L := 2*a+2*h
    flight (1/8,h) (1,0) a (h,h) (0,-1) ∧
    flight (h,h) (0,-1) (2*h) (h,-h) (-1,0) ∧
    flight (h,-h) (-1,0) a (1/8,-h) (1,0) ∧
    flight (1/8,-h) (1,0) a (h,-h) (0,1) ∧
    flight (h,-h) (0,1) (2*h) (h,h) (-1,0) ∧
    flight (h,h) (-1,0) a (1/8,h) (1,0) ∧
    ∀ k : ℕ, let T := (2*(k:ℝ)+1)*L; ∃ s t : ℝ, ∃ x y z : Pt,
        atTime h s x ∧ atTime h (s+T) x ∧ hit x x = 1 ∧
        atTime h t y ∧ atTime h (t+T) z ∧ hit y z = 0) ∧
  (∀ x : Obs → Pt, (∀ i, cap (x i)) →
    160 ≤ ∑ i, ∑ j, hit (x i) (x j)) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Obs → Pt) (P : ℕ → ℝ), (∀ ω i, cap (X ω i)) →
    (∀ i j, Integrable (fun ω => hit (X ω i) (X ω j)) μ) →
    (∀ i j, ∫ ω, hit (X ω i) (X ω j) ∂μ = P (gap i j)) →
      1/79 ≤ ((∑ i : Obs, ∑ j : Obs, P (gap i j)) - 80)/6320

theorem main : Claim := by
  sorry
end
end OMA.S_mo_415015
