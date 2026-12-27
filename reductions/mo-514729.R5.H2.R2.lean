import OMAReductions.R_mo_514729_R5

-- Reduction mo-514729.R5.H2.R2 of step mo-514729.R5.H2
-- Credit: @minimumnz

/-!
Remove all final steps with disjoint supports or a single shared endpoint.
In the latter case the increment is binary entropy minus the loss from
merging two extreme paths. The estimate in R5 applies to this increment
even when the previous distribution has arbitrarily large fibres.

Only overlaps of at least two bins remain. H1 treats the first appearance
of a large fibre. H2 is the inductive step after one has appeared.
-/

namespace OMA.R_mo_514729_R5_H2_R2
open OMA.S_mo_514729 Finset
open Set (Ioo)
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3db5d88230150ab43a3a371d2b4f11ea939875f/reductions/mo-514729.R1.lean (via LTS Wiki)
-- Credit: @manolosake
private lemma pad_sum (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (a+d), (if i < a then f i else 0) = ∑ i ∈ Finset.range a, f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range a, if i < a then f i else 0) = ∑ i ∈ Finset.range a,f i :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  simp [front]

private lemma slide_sum (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (d+a), (if d ≤ i ∧ i < d + a then f (i-d) else 0) = ∑ i ∈ Finset.range a,f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range d, if d ≤ i ∧ i < d + a then f (i-d) else 0)=0 :=
    Finset.sum_eq_zero fun i hi => if_neg fun h => (Nat.not_le_of_gt (Finset.mem_range.mp hi)) h.1
  rw [front,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [h]

private lemma total (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (a n), mass a p n i = 1 := by
  induction n with
  | zero => simp [start,Finset.sum_range_succ,mass]
  | succ n ih =>
    let d := a (n+1)-a n
    have len : a n+d=a (n+1) := Nat.add_sub_of_le (inc.monotone (Nat.le_succ n))
    have L := pad_sum (a n) d (mass a p n)
    have R := slide_sum (a n) d (mass a p n)
    rw [len] at L
    rw [Nat.add_comm d (a n),len] at R
    simp only [mass,Finset.sum_add_distrib,← Finset.mul_sum]
    change p*(∑ i ∈ Finset.range (a (n+1)), if i < a n then mass a p n i else 0) +
      (1-p)*(∑ i ∈ Finset.range (a (n+1)), if d ≤ i ∧ i < a (n+1) then mass a p n (i-d) else 0)=1
    rw [L,R,ih]
    ring


private lemma endpoints (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) (p : ℝ) :
    mass a p n 0 = p^(n+1) ∧ mass a p n (a n - 1) = (1-p)^(n+1) := by
  induction n with
  | zero => simp [mass, start]
  | succ n ih =>
    have size : 2 ≤ a n := by simpa [start] using inc.monotone (Nat.zero_le n)
    have grow : a n < a (n+1) := inc (Nat.lt_succ_self n)
    have eq : a (n+1) - 1 - (a (n+1) - a n) = a n - 1 := by omega
    constructor
    · rw [mass]
      simp only [if_pos (show 0 < a n by omega), if_neg (show ¬ (a (n+1) - a n ≤ 0 ∧
        0 < a (n+1)) by omega), ih.1, mul_zero, add_zero, pow_succ' p (n+1)]
    · rw [mass]
      simp only [if_neg (show ¬ a (n+1) - 1 < a n by omega),
        if_pos (show a (n+1) - a n ≤ a (n+1) - 1 ∧ a (n+1) - 1 < a (n+1) by omega),
        eq, ih.2, mul_zero, zero_add, pow_succ' (1-p) (n+1)]

private lemma log_scale (c x : ℝ) :
    (c*x) * Real.log (c*x) = c * (x * Real.log x) + (c * Real.log c) * x := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_mul hc hx]
  ring

private lemma split_cost (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) (p c : ℝ) :
    ∑ i ∈ range (a n), (c * mass a p n i) * Real.log (c * mass a p n i) =
      -c * entropy a n p + c * Real.log c := by
  simp only [log_scale, sum_add_distrib, ← mul_sum, total a inc start n p, entropy]
  ring

/-- Only the first bin of the right translate can have both components. -/
private lemma increment (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) (wide : a n - 1 ≤ a (n+1) - a n) (p : ℝ) :
    let L (x : ℝ) := x * Real.log x
    let x := p^(n+1) * (1-p)
    let y := p * (1-p)^(n+1)
    entropy a (n+1) p - entropy a n p =
      Real.binEntropy p - if a (n+1) - a n < a n then L (x+y) - L x - L y else 0 := by
  intro L x y
  let d := a (n+1) - a n
  let f := mass a p n
  let loss := if d < a n then L (x+y) - L x - L y else 0
  have size : 2 ≤ a n := by simpa [start] using inc.monotone (Nat.zero_le n)
  have grow : a n < a (n+1) := inc (Nat.lt_succ_self n)
  have len : a n + d = a (n+1) := Nat.add_sub_of_le grow.le
  have inside : d ∈ range (a (n+1)) := mem_range.mpr (by omega)
  have zero : L 0 = 0 := by simp [L]
  have cell (i : ℕ) (hi : i ∈ range (a (n+1))) :
      L (mass a p (n+1) i) =
      (if i < a n then L (p * f i) else 0) +
      (if d ≤ i ∧ i < a (n+1) then L ((1-p) * f (i-d)) else 0) +
      (if i = d then loss else 0) := by
    have lt := mem_range.mp hi
    rw [mass]
    change L (p * (if i < a n then f i else 0) +
      (1-p) * (if d ≤ i ∧ i < a (n+1) then f (i-d) else 0)) = _
    by_cases eq : i = d
    · subst i
      by_cases hd : d < a n
      · have last : d = a n - 1 := by omega
        have z : f 0 = p^(n+1) := (endpoints a inc start n p).1
        have t : f d = (1-p)^(n+1) := by rw [last]; exact (endpoints a inc start n p).2
        simp only [hd, lt, le_refl, and_self, if_true, Nat.sub_self, t, z, loss]
        rw [mul_comm (1-p), add_comm (p * _)]
        change L (x + y) = L y + L x + (L (x+y) - L x - L y)
        ring
      · simp [loss, hd, lt]
    · by_cases ht : i < a n
      · have small : ¬ d ≤ i := by omega
        simp [ht, small, eq]
      · by_cases big : d ≤ i <;> simp [ht, big, lt, eq, zero]
  have left := pad_sum (a n) d (fun i => L (p * f i))
  have right := slide_sum (a n) d (fun i => L ((1-p) * f i))
  rw [len] at left
  rw [Nat.add_comm d (a n), len] at right
  have all := Finset.sum_congr rfl cell
  rw [sum_add_distrib, sum_add_distrib, left, right, Finset.sum_ite_eq' _ d, if_pos inside] at all
  change -(∑ i ∈ range (a (n+1)), L (mass a p (n+1) i)) - entropy a n p =
    Real.binEntropy p - loss
  rw [all]
  change -((∑ i ∈ range (a n), (p * mass a p n i) * Real.log (p * mass a p n i)) +
      (∑ i ∈ range (a n), ((1-p) * mass a p n i) * Real.log ((1-p) * mass a p n i)) +
      loss) - entropy a n p = _
  rw [split_cost a inc start, split_cost a inc start, Real.binEntropy, Real.log_inv, Real.log_inv]
  ring

private lemma budgets (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) + 2 < 2^(n+1) ∧ (n:ℝ)^2 ≤ 2^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ _ (n+1), Nat.cast_succ]
    constructor
    · linarith [ih.1]
    · by_cases h : n ≤ 2
      · interval_cases n <;> norm_num
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      nlinarith [ih.2]

/-- The increment has strictly negative curvature independently of all earlier collisions. -/
theorem wide_increment_strict (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) (hn : 0 < n) (wide : a n - 1 ≤ a (n+1) - a n)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (fun x => entropy a (n+1) x - entropy a n x)) p < 0 := by
  by_cases h : a (n+1) - a n < a n
  · let L (x : ℝ) := x * Real.log x
    let loss (x : ℝ) :=
      L (x^(n+1)*(1-x) + x*(1-x)^(n+1)) - L (x^(n+1)*(1-x)) - L (x*(1-x)^(n+1))
    have eq : (fun x => entropy a (n+1) x - entropy a n x) =
        (fun x => Real.binEntropy x - loss x) := by
      funext x
      simpa only [h, if_true] using increment a inc start n wide x
    rw [eq]
    have size : ∑ _i ∈ ({()} : Finset Unit), (2/(2:ℝ)^(n+1+1))*((n+1+1:ℕ):ℝ) < 1 := by
      rw [sum_singleton, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), pow_succ _ (n+1)]
      push_cast
      linarith [(budgets n hn).1]
    have imb : ∑ _i ∈ ({()} : Finset Unit), (2/(2:ℝ)^(n+1+1))*(((n+1:ℕ):ℝ)-((1:ℕ):ℝ))^2 ≤ 1 := by
      rw [sum_singleton, div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ _ (n+1)]
      push_cast
      nlinarith [(budgets n hn).2]
    have step := SolverBPair.family_strict (m:=1) ({()} : Finset Unit)
      (fun _ => n+1) (fun _ => 1) (fun _ _ => by omega) size imb hp
    simpa only [sum_singleton, one_mul, pow_one, loss, L] using step
  · have eq : (fun x => entropy a (n+1) x - entropy a n x) = Real.binEntropy := by
      funext x
      simpa only [h, if_false, sub_zero] using increment a inc start n wide x
    rw [eq, show deriv (deriv Real.binEntropy) p = -1 / (p*(1-p)) from Real.deriv2_binEntropy]
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hp.1 (sub_pos.mpr hp.2))

private lemma curvature_difference (a : ℕ → ℕ) (n : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (fun x => entropy a (n+1) x - entropy a n x)) p =
      deriv (deriv (entropy a (n+1))) p - deriv (deriv (entropy a n)) p := by
  have d1 : deriv (fun x => entropy a (n+1) x - entropy a n x) =ᶠ[𝓝 p]
      (fun x => deriv (entropy a (n+1)) x - deriv (entropy a n) x) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    have differentiable (k : ℕ) := (EntropyRegular.smooth_entropy_at a k 1 hx).differentiableAt_one
    exact ((differentiable (n+1)).hasDerivAt.sub (differentiable n).hasDerivAt).deriv
  rw [d1.deriv_eq]
  have d2 (k : ℕ) :=
    ((EntropyRegular.smooth_entropy_at a k 2 hp).derivWithin (m:=1) (by norm_num)).differentiableAt_one
  exact ((d2 (n+1)).hasDerivAt.sub (d2 n).hasDerivAt).deriv

/-- A wide step never creates the first fibre with three paths. At a
shared endpoint the two extreme paths have multiplicity one each. -/
private lemma pull_back (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0 = 2)
    (n : ℕ) (wide : a n - 1 ≤ a (n+1) - a n)
    (large : ∃ i < a (n+1), 2 < (2:ℝ)^(n+1+1) * mass a (1/2) (n+1) i) :
    ∃ i < a n, 2 < (2:ℝ)^(n+1) * mass a (1/2) n i := by
  obtain ⟨i, hi, h⟩ := large
  let d := a (n+1) - a n
  have grow : a n < a (n+1) := inc (Nat.lt_succ_self n)
  rw [mass, pow_succ _ (n+1)] at h
  change 2 < (2:ℝ)^(n+1)*2 * ((1/2)*(if i < a n then mass a (1/2) n i else 0) +
    (1-1/2)*(if d ≤ i ∧ i < a (n+1) then mass a (1/2) n (i-d) else 0)) at h
  by_cases small : i < a n
  · rw [if_pos small] at h
    by_cases shift : d ≤ i
    · have last : i = a n - 1 := by omega
      have eq : i-d = 0 := by omega
      have e := endpoints a inc start n (1/2)
      rw [if_pos ⟨shift,hi⟩, eq, e.1, last, e.2, show (1:ℝ)-1/2 = 1/2 by norm_num] at h
      have one : (2:ℝ)^(n+1) * (1/2:ℝ)^(n+1) = 1 := by rw [← mul_pow]; norm_num
      exfalso
      linarith
    · rw [if_neg (by simp [shift])] at h
      exact ⟨i, small, by linarith⟩
  · rw [if_neg small] at h
    by_cases shift : d ≤ i
    · rw [if_pos ⟨shift,hi⟩] at h
      exact ⟨i-d, by omega, by linarith⟩
    · rw [if_neg (by simp [shift])] at h
      norm_num at h

private lemma initial (a : ℕ → ℕ) (start : a 0 = 2) :
    ¬ ∃ i < a 0, 2 < (2:ℝ)^(0+1) * mass a (1/2) 0 i := by
  rintro ⟨i, hi, h⟩
  rw [start] at hi
  interval_cases i <;> norm_num [mass] at h

/-- Narrow shifts which create a fibre of size at least three for the first time. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,
    a (n+1) - a n < a n - 1 →
    (∀ i < a n, (2:ℝ)^(n+1) * mass a (1/2) n i ≤ 2) →
    (∃ i < a (n+1), 2 < (2:ℝ)^(n+1+1) * mass a (1/2) (n+1) i) →
    ∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv (entropy a (n+1))) p ≤ 0

/-- Narrow shifts applied to a law already having a large fibre.
The previous curvature bound is available on the entire open interval. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,
    a (n+1) - a n < a n - 1 →
    (∃ i < a n, 2 < (2:ℝ)^(n+1) * mass a (1/2) n i) →
    (∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv (entropy a n)) p ≤ 0) →
    ∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv (entropy a (n+1))) p ≤ 0

theorem main : H1 → H2 → OMA.R_mo_514729_R5.H2 := by
  intro first later a inc start n
  induction n with
  | zero => exact fun large => (initial a start large).elim
  | succ n ih =>
    intro large
    by_cases narrow : a (n+1) - a n < a n - 1
    · by_cases old : ∃ i < a n, 2 < (2:ℝ)^(n+1) * mass a (1/2) n i
      · exact later a inc start n narrow old (ih old)
      · push Not at old
        exact first a inc start n narrow old large
    · have wide := le_of_not_gt narrow
      have old := pull_back a inc start n wide large
      have hn : 0 < n := Nat.pos_of_ne_zero (by
        rintro rfl
        exact initial a start old)
      intro p hp
      have decrease := wide_increment_strict a inc start n hn wide hp
      rw [curvature_difference a n hp] at decrease
      exact (sub_neg.mp decrease).le.trans (ih old p hp)

end OMA.R_mo_514729_R5_H2_R2
