import OMAReductions.R_oeis_a382091_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a382091_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a382091
open scoped Classical
noncomputable section


-- Discrete variant of the positive Mellin argument in @TheBeems's
-- notes for R1.H2. The recurrence below uses an integer dilation.
/-- Uniform bound on truncated differences of Mellin sums at the
critical exponent, with no auxiliary omission-count function. -/
def H1 : Prop :=
  let B : ℕ → ℝ := fun n =>
    ∑ r ∈ Finset.range (n + 1),
      if Nat.Prime r ∧ r % 4 = 1 then (1 : ℝ)
      else if Nat.Prime r ∧ r % 4 = 3 then -1 else 0
  let w := fun (n k : ℕ) =>
    (k : ℝ) ^ ((-3:ℝ)/2 - 1 / Real.log n) - (k : ℝ) ^ ((-3:ℝ)/2 - 2 / Real.log n)
  ∀ C : ℝ, 0 < C → ∀ T : ℕ, 100 ≤ T → ∀ V : ℕ → ℝ,
    (∀ n, 0 ≤ V n) →
    (∀ n, V n = if n < T then (n : ℝ) else
      C * Real.sqrt n / Real.log n - B n + V (57*n/100) / 4) →
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ K : ℕ,
      (∑ k ∈ Icc 1 K, V k * w n k) ≤ D

/-- Kernel estimate independent of primes. -/
def H2 : Prop :=
  let w := fun (n k : ℕ) =>
    (k : ℝ) ^ ((-3:ℝ)/2 - 1 / Real.log n) - (k : ℝ) ^ ((-3:ℝ)/2 - 2 / Real.log n)
  ∃ N : ℕ, ∀ n ≥ N, (∀ k : ℕ, 1 ≤ k → 0 ≤ w n k) ∧
    1 ≤ 1000 * Real.sqrt n * ∑ k ∈ Icc ((56*n+99)/100) (59*n/100), w n k

theorem main : H1 → H2 → OMA.R_oeis_a382091_R1_H2_R1.H2 := by
  let B : ℕ → ℝ := fun n =>
    ∑ r ∈ Finset.range (n + 1),
      if Nat.Prime r ∧ r % 4 = 1 then (1 : ℝ)
      else if Nat.Prime r ∧ r % 4 = 3 then -1 else 0
  let w := fun (n k : ℕ) =>
    (k : ℝ) ^ ((-3:ℝ)/2 - 1 / Real.log n) - (k : ℝ) ^ ((-3:ℝ)/2 - 2 / Real.log n)
  intro mellin kernel M hM step
  obtain ⟨C,hC,N,hN⟩ := step
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (Filter.eventually_ge_atTop (4*C)))
  let T := max 100 (max N L)
  have high : 100 ≤ T := le_max_left _ _
  have tn : N ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have tl : L ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  let F := fun (n : ℕ) (recVal : ∀ j : ℕ, j < n → ℝ) =>
    if lt : n < T then (n : ℝ) else
      C * Real.sqrt n / Real.log n - B n + recVal (57*n/100) (by omega) / 4
  let V : ℕ → ℝ := Nat.strongRec (motive:=fun _ => ℝ) F
  have eq (n : ℕ) : V n = if n < T then (n : ℝ) else
      C * Real.sqrt n / Real.log n - B n + V (57*n/100) / 4 := by
    change Nat.strongRec (motive:=fun _ => ℝ) F n = _
    rw [Nat.strongRec_eq]
    dsimp only [F]
    by_cases hn : n < T
    · rw [dif_pos hn,if_pos hn]
    · rw [dif_neg hn,if_neg hn]
  have maj (n : ℕ) : M n ≤ V n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [eq]
      split
      · exact (hM n).2
      · have log : 4*C ≤ Real.log n := hL n (by omega)
        have pos : 0 < Real.log n := by linarith
        let k := 57*n/100
        have h := hN n (by omega) k (by dsimp [k]; omega) (by dsimp [k]; omega)
        have le := ih k (by dsimp [k]; omega)
        have mul := mul_le_mul_of_nonneg_right log (hM k).1
        have hh : B n + M n ≤ C * (Real.sqrt n + M k) / Real.log n :=
          (le_div_iff₀ pos).mpr h
        have aux : C * M k / Real.log n ≤ M k / 4 :=
          (div_le_iff₀ pos).mpr (by linarith)
        rw [mul_add,add_div] at hh
        change M n ≤ C * Real.sqrt n / Real.log n - B n + V k / 4
        linarith
  have pos (k : ℕ) := (hM k).1.trans (maj k)
  obtain ⟨D,hD,P,hP⟩ := mellin C hC T high V pos eq
  obtain ⟨Q,hQ⟩ := kernel
  refine ⟨C * (1+1000*D), max T (max P Q), ?_⟩
  intro n hn
  have late : T ≤ n := by omega
  have log : 4*C ≤ Real.log n := hL n (by omega)
  have logpos : 0 ≤ Real.log n := by linarith
  let S := Icc ((56*n+99)/100) (59*n/100)
  have sub : S ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨nonneg,mass⟩ := hQ n (by omega)
  have upper : ∑ k ∈ S, V k * w n k ≤ D :=
    (sum_le_sum_of_subset_of_nonneg sub (fun k hk _ =>
      mul_nonneg (pos k) (nonneg k (mem_Icc.mp hk).1))).trans (hP n (by omega) n)
  have pick : ∃ k ∈ S, V k ≤ D * (1000 * Real.sqrt n) := by
    by_contra! bad
    have lower : D < ∑ k ∈ S, V k * w n k := by
      have wp : 0 < ∑ k ∈ S, w n k := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ 1000 * Real.sqrt n by positivity) h)) (lt_of_lt_of_le zero_lt_one mass)
      have somePos : ∃ k ∈ S, 0 < w n k := by
        by_contra! neg
        exact wp.not_ge (sum_nonpos neg)
      obtain ⟨k,hk,hpos⟩ := somePos
      calc
        D ≤ D * (1000 * Real.sqrt n * ∑ k ∈ S, w n k) :=
          le_mul_of_one_le_right hD.le mass
        _ = ∑ k ∈ S, D * (1000 * Real.sqrt n) * w n k := by rw [← mul_assoc,mul_sum]
        _ < _ := sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_right
          (bad i hi).le (nonneg i (mem_Icc.mp (sub hi)).1))
          ⟨k,hk,mul_lt_mul_of_pos_right (bad k hk) hpos⟩
    exact lower.not_ge upper
  obtain ⟨k,hk,le⟩ := pick
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  have hs := hN n (by omega) k (by omega) (by omega)
  calc
    B n * Real.log n ≤ (B n + M n) * Real.log n :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hM n).1) logpos
    _ ≤ _ := hs
    _ ≤ C * (Real.sqrt n + D * (1000 * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl ((maj k).trans le)) hC.le
    _ = _ := by ring

end
end OMA.R_oeis_a382091_R1_H2_R1_H2_R1
