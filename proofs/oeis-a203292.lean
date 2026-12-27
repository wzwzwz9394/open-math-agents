import OMAStatements.S_oeis_a203292
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace A203292Proof

open Finset

open OMA.S_oeis_a203292

set_option maxHeartbeats 2800000 in
private lemma mem {n : ℕ} {x y z t : ℤ} :
    (x,y,z,t) ∈ arrays n ↔
    (x = -t ∧ y = 0 ∧ z = 0 ∧ 0 ≤ t ∧ t ≤ n) ∨
    (-(n : ℤ) ≤ x ∧ x ≤ y ∧ y < 0 ∧ 0 < z ∧ z ≤ t ∧ t ≤ n ∧ x+y+z+t=0) := by
  simp only [arrays,mem_filter,mem_product,mem_Icc,good,positiveCount,negativeCount]
  split_ifs <;> omega

private def pairChoices (n s : ℕ) : Finset ℕ := Icc (max 1 (s - n)) (s / 2)

private abbrev Params := ℕ ⊕ (Σ _ : ℕ, ℕ × ℕ)

private def build : Params → Quad
  | .inl u => (-(u : ℤ),0,0,u)
  | .inr ⟨s,x,y⟩ => ((x : ℤ)-s,-(x : ℤ),y,(s : ℤ)-y)

private def params (n : ℕ) := (range (n+1)).disjSum
  ((Icc 2 (2*n)).sigma fun s => pairChoices n s ×ˢ pairChoices n s)

set_option maxHeartbeats 1500000 in
private theorem cardinal (n : ℕ) :
    a n = 1 + n + ∑ s ∈ Icc 2 (2*n), (pairChoices n s).card ^ 2 := by
  have h : (params n).card = (arrays n).card := by
    apply card_bij (fun p _ => build p)
    · rintro (u|⟨s,x,y⟩) h <;> simp [params,pairChoices,build,mem] at h ⊢ <;> omega
    · rintro (u|⟨s,x,y⟩) h (v|⟨r,a,b⟩) g e <;>
        simp [params,pairChoices,build] at h g e ⊢ <;> omega
    · rintro ⟨x,y,z,t⟩ h
      rcases mem.mp h with h|h
      · refine ⟨.inl t.toNat,?_,?_⟩ <;> simp [params,build] <;> omega
      · refine ⟨.inr ⟨(z+t).toNat,(-y).toNat,z.toNat⟩,?_,?_⟩ <;>
          simp [params,pairChoices,build] <;> omega
  rw [a,← h]
  simp [params,card_sigma,pow_two,add_comm]

private theorem low_card {n s : ℕ} (hs : s ≤ n + 1) : (pairChoices n s).card = s / 2 := by
  rw [pairChoices, Nat.card_Icc, max_eq_left (by omega : s - n ≤ 1)]
  omega

private theorem high_card {n s : ℕ} (hs : n + 2 ≤ s) (ht : s ≤ 2 * n) :
    (pairChoices n s).card = (2 * n + 2 - s) / 2 := by
  rw [pairChoices, Nat.card_Icc, max_eq_right (by omega : 1 ≤ s - n)]
  omega

private theorem reflection (n : ℕ) :
    (∑ s ∈ Icc (n + 2) (2*n), (pairChoices n s).card ^ 2) =
      ∑ s ∈ Icc 2 n, (s / 2) ^ 2 := by
  apply sum_bij (fun s _ => 2*n+2-s)
  · intro s hs
    simp only [mem_Icc] at hs ⊢
    omega
  · intro s hs t ht he
    simp only [mem_Icc] at hs ht
    omega
  · intro s hs
    simp only [mem_Icc] at hs
    refine ⟨2*n+2-s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
    rw [high_card hs₁ hs₂]

private def squares (n : ℕ) : ℕ := ∑ s ∈ range (n+1), (s/2)^2

private theorem squares_eq_interval (n : ℕ) : ∑ s ∈ Icc 2 n, (s/2)^2 = squares n := by
  unfold squares
  apply sum_subset
  · intro s hs
    simp only [mem_Icc, mem_range] at hs ⊢
    omega
  · intro s hs hnot
    simp only [mem_Icc, mem_range] at hs hnot
    have h : s < 2 := by omega
    interval_cases s <;> decide

private theorem count_formula (n : ℕ) (hn : 1 ≤ n) :
    a n = 1 + n + ((n+1)/2)^2 + 2 * squares n := by
  have hpartition : Icc 2 (2*n) = (Icc 2 n ∪ {n+1}) ∪ Icc (n+2) (2*n) := by
    ext s
    simp only [mem_union, mem_Icc, mem_singleton]
    omega
  have hdis₁ : Disjoint (Icc 2 n) {n+1} := by
    rw [Finset.disjoint_left]
    simp only [mem_Icc, mem_singleton]
    omega
  have hdis₂ : Disjoint (Icc 2 n ∪ {n+1}) (Icc (n+2) (2*n)) := by
    rw [Finset.disjoint_left]
    simp only [mem_union, mem_Icc, mem_singleton]
    omega
  have hl : (∑ s ∈ Icc 2 n, (pairChoices n s).card^2) = squares n := by
    rw [← squares_eq_interval]
    apply sum_congr rfl
    intro s hs
    rw [low_card (by have := (mem_Icc.mp hs).2; omega)]
  rw [cardinal, hpartition, sum_union hdis₂, sum_union hdis₁, sum_singleton, hl,
    reflection, squares_eq_interval, low_card (le_refl _)]
  omega

private theorem squares_succ (n : ℕ) : squares (n+1) = squares n + ((n+1)/2)^2 := by
  exact sum_range_succ _ (n+1)

private theorem squares_parity (m : ℕ) :
    3 * squares (2*m) = 2*m^3+m ∧ 3 * squares (2*m+1) = 2*m^3+3*m^2+m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have he : squares (2*(m+1)) = squares (2*m+1) + (m+1)^2 := by
      have h := squares_succ (2*m+1)
      rw [show (2*m+1+1)/2 = m+1 by omega, show 2*m+1+1 = 2*(m+1) by omega] at h
      exact h
    have ho : squares (2*(m+1)+1) = squares (2*(m+1)) + (m+1)^2 := by
      rw [squares_succ, show (2*(m+1)+1)/2 = m+1 by omega]
    constructor
    · rw [he, Nat.mul_add, ih.2]
      ring
    · rw [ho, he, Nat.mul_add, Nat.mul_add, ih.2]
      ring

theorem closed_even (n : ℕ) (hn : 1 ≤ n) (h : n % 2 = 0) :
    24 * a n = 24 + 32*n + 6*n^2 + 4*n^3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
  rw [count_formula _ hn, show (2*m+1)/2 = m by omega]
  calc
    _ = 24 + 48*m + 24*m^2 + 16*(3*squares (2*m)) := by ring
    _ = _ := by rw [(squares_parity m).1]; ring

theorem closed_odd (n : ℕ) (hn : 1 ≤ n) (h : n % 2 = 1) :
    24 * a n = 30 + 32*n + 6*n^2 + 4*n^3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
  rw [count_formula _ hn, show (2*m+1+1)/2 = m+1 by omega]
  calc
    _ = 24*(1+(2*m+1)+(m+1)^2) + 16*(3*squares (2*m+1)) := by ring
    _ = _ := by rw [(squares_parity m).2]; ring

private theorem closed_scaled (n : ℕ) (hn : 1 ≤ n) :
    (24 : ℤ) * a n = (if n % 2 = 0 then 24 else 30) + 32*(n : ℤ) +
      6*(n : ℤ)^2 + 4*(n : ℤ)^3 := by
  by_cases he : n % 2 = 0
  · rw [if_pos he]
    exact_mod_cast closed_even n hn he
  · rw [if_neg he]
    exact_mod_cast closed_odd n hn (by omega)

theorem linear_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (a (n+5) : ℤ) - 3*a (n+4) + 2*a (n+3) + 2*a (n+2) - 3*a (n+1) + a n = 0 := by
  have h : (24 : ℤ)*a (n+5) - 3*(24*a (n+4)) + 2*(24*a (n+3)) + 2*(24*a (n+2)) -
      3*(24*a (n+1)) + 24*a n = 0 := by
    by_cases he : n%2=0 <;>
      simp (disch := omega) only [closed_scaled,if_pos,if_neg] <;> push_cast <;> ring
  omega

private theorem initial_values : a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 12 ∧ a 4 = 21 ∧ a 5 = 35 := by
  have h1 := closed_odd 1 (by decide) (by decide)
  have h2 := closed_even 2 (by decide) (by decide)
  have h3 := closed_odd 3 (by decide) (by decide)
  have h4 := closed_even 4 (by decide) (by decide)
  have h5 := closed_odd 5 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5
  omega

open PowerSeries in
theorem generating_function :
    ((1 - X) ^ 4 * (1 + X) : ℤ⟦X⟧) * mk seriesCoeff =
      X * (3 - 3 * X + 3 * X ^ 3 - X ^ 4) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := initial_values
  rw [mul_comm _ (mk seriesCoeff)]
  ext (_|_|_|_|_|_|m) <;>
    simp [seriesCoeff,h1,h2,h3,h4,h5,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_X,coeff_mul_C,-eq_intCast,← map_ofNat C]
  try norm_num
  have h := linear_recurrence (m+1) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h ⊢
  omega

open PowerSeries in
theorem main :
    (∀ n : ℕ, 1 ≤ n → n % 2 = 0 → 24 * a n = 24 + 32*n + 6*n^2 + 4*n^3) ∧
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → 24 * a n = 30 + 32*n + 6*n^2 + 4*n^3) ∧
    (((1 - X)^4 * (1 + X) : ℤ⟦X⟧) * mk seriesCoeff =
      X * (3 - 3*X + 3*X^3 - X^4)) :=
  ⟨closed_even, closed_odd, generating_function⟩

end A203292Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a203292.main := A203292Proof.main
