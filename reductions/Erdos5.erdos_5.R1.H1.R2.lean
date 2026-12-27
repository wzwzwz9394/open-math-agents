import OMAReductions.R_Erdos5_erdos_5_R1
import Mathlib

/-!
# Finite anchored moments for Erdős 5

Count all primes in the open-left, closed-right window after the nth prime.
Its emptiness is exactly a strict lower bound on the next normalized gap.
Compare the binomial moments with a periodic sieve conditioned on the
initial point being a unit. The model and the prime data are separate
hypotheses. Only finitely many one-sided comparisons at two thresholds
are needed at a time, on arbitrarily late common blocks of indices.

The method is inspired by Gallagher's Poisson argument and the project's
Gallagher reduction by kumagi. Here the base point is itself prime,
the window is scaled by log n at each individual index, and the two
Bonferroni truncations have different orders.
-/

namespace OMA.R_Erdos5_erdos_5_R1_H1_R2
open Finset Filter
open scoped Topology

/-- Detect the next consecutive prime using a count of unrestricted shifts. -/
theorem emptyWindow {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ((Icc 1 ⌊t * Real.log n⌋₊).filter (fun h => (Nat.nth Nat.Prime n + h).Prime)).card = 0 ↔
      t < Erdos5.normalizedGap n := by
  have lp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have inc : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  rw [Erdos5.normalizedGap, lt_div_iff₀ lp, ← Nat.floor_lt (mul_nonneg ht lp.le)]
  unfold primeGap
  rw [card_eq_zero]
  constructor
  · intro h
    by_contra! small
    have member : Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n ∈
        (Icc 1 ⌊t * Real.log n⌋₊).filter (fun i => (Nat.nth Nat.Prime n + i).Prime) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,small⟩,?_⟩
      rw [Nat.add_sub_of_le inc.le]
      exact Nat.prime_nth_prime _
    rw [h] at member
    exact notMem_empty _ member
  · intro bound
    apply eq_empty_of_forall_notMem
    intro h mem
    obtain ⟨range,prime⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Icc.mp range
    have le := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := n)
      (by omega : Nat.nth Nat.Prime n+h < Nat.nth Nat.Prime (n+1)) prime
    omega

private theorem alternating (n m : ℕ) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j * ((n+1).choose j : ℝ)) =
    (-1:ℝ)^m * (n.choose m : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))

private theorem atZero (m : ℕ) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j * ((0:ℕ).choose j : ℝ)) = 1 := by
  simp [sum_range_succ']

/-- Pointwise odd and even truncations bound an interval indicator from below. -/
theorem sandwich (A B m : ℕ) :
    (∑ j ∈ range (2*m+2), (-1:ℝ)^j * (A.choose j : ℝ)) -
    (∑ j ∈ range (2*m+1), (-1:ℝ)^j * (B.choose j : ℝ)) ≤
      if A = 0 ∧ B ≠ 0 then (1:ℝ) else 0 := by
  have left : (∑ j ∈ range (2*m+2), (-1:ℝ)^j * (A.choose j : ℝ)) ≤
      if A = 0 then 1 else 0 := by
    cases A with
    | zero => exact le_of_eq (atZero (2*m+1))
    | succ a =>
      rw [alternating a (2*m+1),pow_succ,pow_mul]
      simp
  have right : (if B = 0 then (1:ℝ) else 0) ≤
      ∑ j ∈ range (2*m+1), (-1:ℝ)^j * (B.choose j : ℝ) := by
    cases B with
    | zero => exact le_of_eq (atZero (2*m)).symm
    | succ b =>
      rw [alternating b (2*m),pow_mul]
      simp
  refine (sub_le_sub left right).trans ?_
  by_cases ha : A = 0 <;> by_cases hb : B = 0 <;> simp [ha,hb]

private theorem series (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ j ∈ range n, (-1:ℝ)^j * (t^j / j.factorial))
      atTop (𝓝 (Real.exp (-t))) := by
  have h := (Real.summable_pow_div_factorial (-t)).hasSum.tendsto_sum_nat
  rw [← show Real.exp (-t) = ∑' j : ℕ, (-t)^j / j.factorial by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at h
  refine h.congr (fun n => ?_)
  apply sum_congr rfl
  intro j _
  rw [show (-t)^j = (-1:ℝ)^j * t^j by rw [← mul_pow,neg_one_mul], mul_div_assoc]

private theorem late (d : ℕ) : Tendsto (fun m : ℕ => 2*m+d) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun m => by simp; omega) tendsto_id

/-- Simultaneous finite comparison on two windows forces a positive
proportion of gaps in that interval along arbitrarily late blocks. -/
theorem blockMass (count : ℝ → ℕ → ℕ) (model : ℝ → ℕ → ℕ → ℝ)
    (mean : ∀ t : ℝ, 0 < t → ∀ j : ℕ,
      Tendsto (model t j) atTop (𝓝 (t^j / j.factorial)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (compare :
      let obs := fun (t : ℝ) (j N : ℕ) =>
        (∑ n ∈ Ico N (2*N), ((count t n).choose j : ℝ)) / N
      ∀ J : ℕ, ∀ δ : ℝ, 0 < δ → ∃ᶠ N : ℕ in atTop, ∀ j ≤ J,
        (-1:ℝ)^j * (model a j N - obs a j N) ≤ δ ∧
        (-1:ℝ)^j * (obs b j N - model b j N) ≤ δ)
    (η : ℝ) (hη : η < Real.exp (-a) - Real.exp (-b)) :
    ∃ᶠ N : ℕ in atTop, η <
      (((Ico N (2*N)).filter fun n => count a n = 0 ∧ count b n ≠ 0).card : ℝ) / N := by
  let poly := fun (t : ℝ) (r : ℕ) =>
    ∑ j ∈ range r, (-1:ℝ)^j * (t^j / j.factorial)
  obtain ⟨m,hm⟩ := (((series a).comp (late 2)).sub
    ((series b).comp (late 1))).eventually (lt_mem_nhds hη) |>.exists
  change η < poly a (2*m+2) - poly b (2*m+1) at hm
  let δ := (poly a (2*m+2) - poly b (2*m+1) - η) / (4*m+4)
  have δpos : 0 < δ := div_pos (by linarith) (by positivity)
  have room : η + ((4:ℝ)*m+3)*δ < poly a (2*m+2) - poly b (2*m+1) := by
    have e : ((4:ℝ)*m+4)*δ = poly a (2*m+2) - poly b (2*m+1) - η :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  let pred := fun (t : ℝ) (r N : ℕ) => ∑ j ∈ range r, (-1:ℝ)^j * model t j N
  have limit (t : ℝ) (ht : 0 < t) (r : ℕ) : Tendsto (pred t r) atTop (𝓝 (poly t r)) := by
    exact tendsto_finsetSum _ fun j _ => (mean t ht j).const_mul _
  have good := ((limit a ha (2*m+2)).sub (limit b (ha.trans hab) (2*m+1))).eventually
    (lt_mem_nhds room)
  let obs := fun (t : ℝ) (j N : ℕ) =>
    (∑ n ∈ Ico N (2*N), ((count t n).choose j : ℝ)) / N
  let actual := fun (t : ℝ) (r N : ℕ) => ∑ j ∈ range r, (-1:ℝ)^j * obs t j N
  apply ((compare (2*m+1) δ δpos).and_eventually good).mono
  rintro N ⟨bounds,lateBound⟩
  change η + ((4:ℝ)*m+3)*δ < pred a (2*m+2) N - pred b (2*m+1) N at lateBound
  have lower : pred a (2*m+2) N - actual a (2*m+2) N ≤ (2*(m:ℝ)+2)*δ := by
    unfold pred actual
    rw [← sum_sub_distrib]
    have h := sum_le_sum (s := range (2*m+2))
      (fun j hj => (bounds j (by have := mem_range.mp hj; omega)).1)
    simpa only [mul_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, obs] using h
  have upper : actual b (2*m+1) N - pred b (2*m+1) N ≤ (2*(m:ℝ)+1)*δ := by
    unfold pred actual
    rw [← sum_sub_distrib]
    have h := sum_le_sum (s := range (2*m+1))
      (fun j hj => (bounds j (mem_range.mp hj).le).2)
    simpa only [mul_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, obs] using h
  have swap (t : ℝ) (r : ℕ) : actual t r N =
      (∑ n ∈ Ico N (2*N), ∑ j ∈ range r, (-1:ℝ)^j * ((count t n).choose j : ℝ)) / N := by
    unfold actual obs
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
  have est : η < actual a (2*m+2) N - actual b (2*m+1) N := by
    linarith only [lower,upper,lateBound]
  rw [swap,swap,← sub_div,← sum_sub_distrib] at est
  refine est.trans_le (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
  simpa only [sum_boole] using
    (sum_le_sum (s := Ico N (2*N)) fun n _ => sandwich (count a n) (count b n) m)

/-- Anchored local mean. In a complete period modulo H!, condition on
a reduced residue, then count unordered sets of j surviving offsets.
The normalizing factor removes the density of units once per offset. -/
def H1 : Prop :=
  let model := fun (t : ℝ) (j N : ℕ) =>
    let H := ⌊t * Real.log N⌋₊
    let Q := H.factorial
    let units := (range Q).filter fun r => r.Coprime Q
    let scale := (Q : ℝ) / (units.card * Real.log N)
    (∑ r ∈ units, ((((Icc 1 H).filter fun h => (r+h).Coprime Q).card.choose j : ℝ))) /
      units.card * scale^j
  ∀ t : ℝ, 0 < t → ∀ j : ℕ, Tendsto (model t j) atTop (𝓝 (t^j / j.factorial))

/-- Prime input. For any two endpoints and finite order, require the
favorable side of each signed moment comparison on arbitrarily late
common blocks. The blocks may depend on both endpoints, order and error. -/
def H2 : Prop :=
  let model := fun (t : ℝ) (j N : ℕ) =>
    let H := ⌊t * Real.log N⌋₊
    let Q := H.factorial
    let units := (range Q).filter fun r => r.Coprime Q
    let scale := (Q : ℝ) / (units.card * Real.log N)
    (∑ r ∈ units, ((((Icc 1 H).filter fun h => (r+h).Coprime Q).card.choose j : ℝ))) /
      units.card * scale^j
  let count := fun (t : ℝ) (n : ℕ) =>
    ((Icc 1 ⌊t * Real.log n⌋₊).filter fun h => (Nat.nth Nat.Prime n + h).Prime).card
  let obs := fun (t : ℝ) (j N : ℕ) =>
    (∑ n ∈ Ico N (2*N), ((count t n).choose j : ℝ)) / N
  ∀ a b : ℝ, 0 < a → a < b → ∀ J : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ᶠ N : ℕ in atTop, ∀ j ≤ J,
      (-1:ℝ)^j * (model a j N - obs a j N) ≤ δ ∧
      (-1:ℝ)^j * (obs b j N - model b j N) ≤ δ

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_R1.H1 := by
  intro mean comparison C nonneg
  let model := fun (t : ℝ) (j N : ℕ) =>
    let H := ⌊t * Real.log N⌋₊
    let Q := H.factorial
    let units := (range Q).filter fun r => r.Coprime Q
    let scale := (Q : ℝ) / (units.card * Real.log N)
    (∑ r ∈ units, ((((Icc 1 H).filter fun h => (r+h).Coprime Q).card.choose j : ℝ))) /
      units.card * scale^j
  let count := fun (t : ℝ) (n : ℕ) =>
    ((Icc 1 ⌊t * Real.log n⌋₊).filter fun h => (Nat.nth Nat.Prime n + h).Prime).card
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε,positive,inside⟩ := Metric.mem_nhds_iff.mp hs
  let a := C + ε/3
  let b := C + 2*ε/3
  have ha : 0 < a := by unfold a; linarith
  have hab : a < b := by unfold a b; linarith
  have hgap : 0 < Real.exp (-a) - Real.exp (-b) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have mass := blockMass count model mean a b ha hab (comparison a b ha hab) 0 hgap
  apply frequently_atTop.mpr
  intro L
  obtain ⟨N,hN,hit⟩ := frequently_atTop.mp mass (max L 2)
  have pos : 0 < (((Ico N (2*N)).filter fun n => count a n = 0 ∧ count b n ≠ 0).card : ℝ) :=
    by simpa using (lt_div_iff₀ (by exact_mod_cast (show 0 < N by omega) : 0 < (N : ℝ))).mp hit
  obtain ⟨n,mem⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  obtain ⟨range,empty,occupied⟩ := mem_filter.mp mem
  have start := (mem_Ico.mp range).1
  have hn : 2 ≤ n := by omega
  have lo := (emptyWindow hn ha.le).mp empty
  have hi : Erdos5.normalizedGap n ≤ b :=
    le_of_not_gt fun h => occupied ((emptyWindow hn (ha.trans hab).le).mpr h)
  refine ⟨n,by omega,inside ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  unfold a at lo
  unfold b at hi
  constructor <;> linarith

end OMA.R_Erdos5_erdos_5_R1_H1_R2
