import OMAReductions.R_oeis_a392329_R1_H1_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a392329_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a392329
open scoped Classical
noncomputable section


/-- Frequency criterion on a path without repetitions: cofactors at least
seven occupy half of arbitrarily long prefixes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 1 → Function.Injective (fun k : ℕ => g^[k] p) →
    ∀ N : ℕ, ∃ n ≥ N, n ≤ 2 * ((range n).filter fun k =>
      7 ≤ (6 * g^[k] p + 1) / g^[k+1] p).card

/-- Size criterion restricted to the large cofactors. No frequency bound
is imposed here. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 1 → Function.Injective (fun k : ℕ => g^[k] p) →
    ∃ N : ℕ, ∀ n ≥ N,
      let c := fun k : ℕ => (6 * g^[k] p + 1) / g^[k+1] p
      let S := (range n).filter fun k => 7 ≤ c k
      49^S.card ≤ ∏ k ∈ S, c k

theorem main : H1 → H2 → OMA.R_oeis_a392329_R1_H1_R1.H1 := by
  intro freq size p hp hmod
  let x := fun k : ℕ => g^[k] p
  let c := fun k : ℕ => (6*x k+1)/x (k+1)
  by_cases inj : Function.Injective x
  · have pos : ∀ n, 0 < x n := by
      intro n
      induction n with
      | zero => exact hp.pos
      | succ n ih =>
        change 0 < g^[n+1] p
        rw [Function.iterate_succ_apply']
        exact (OMA.R_oeis_a392329_R1.gpf_spec (6*x n+1) (by omega)).1.pos
    have step (n : ℕ) : c n * x (n+1) = 6*x n+1 := by
      have := pos n
      apply Nat.div_mul_cancel
      change g^[n+1] p ∣ _
      rw [Function.iterate_succ_apply']
      exact (OMA.R_oeis_a392329_R1.gpf_spec (6*x n+1) (by omega)).2
    have bound (n : ℕ) : (∏ k ∈ range n, c k) * x n ≤ 7^n * p := by
      induction n with
      | zero => simp [x]
      | succ n ih =>
        rw [prod_range_succ,mul_assoc,step,pow_succ]
        calc
          _ ≤ (∏ k ∈ range n, c k) * (7*x n) :=
            Nat.mul_le_mul_left _ (by have := pos n; omega)
          _ = 7 * ((∏ k ∈ range n, c k)*x n) := by ring
          _ ≤ 7 * (7^n*p) := Nat.mul_le_mul_left _ ih
          _ = _ := by ring
    obtain ⟨N,hN⟩ := size p hp hmod inj
    obtain ⟨M,hM⟩ := ((Set.finite_Iic p).preimage inj.injOn).bddAbove
    obtain ⟨n,hn,hn'⟩ := freq p hp hmod inj (max N (M+1))
    let S := (range n).filter fun k => 7 ≤ c k
    have count : n ≤ 2*S.card := hn'
    have low : 7^n ≤ ∏ k ∈ range n, c k := by
      calc
        _ ≤ 7^(2*S.card) := Nat.pow_le_pow_right (by decide) count
        _ = 49^S.card := by rw [pow_mul]; rfl
        _ ≤ ∏ k ∈ S, c k := hN n (by omega)
        _ ≤ _ := prod_le_prod_of_subset_of_one_le (filter_subset _ _)
          (fun _ _ => Nat.zero_le _) (fun k _ _ => by
            by_contra! bad
            have zero : c k = 0 := by omega
            have := step k
            rw [zero,zero_mul] at this
            omega)
    have back : x n ≤ p := by
      exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right (x n) low).trans (bound n))
        (show (0 : ℕ) < 7^n by positivity)
    have : n ≤ M := hM (show n ∈ x ⁻¹' Set.Iic p from back)
    omega
  · have rep : ∃ i j : ℕ, i < j ∧ x i = x j := by
      unfold Function.Injective at inj
      push Not at inj
      obtain ⟨a,b,eq,ne⟩ := inj
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨a,b,lt,eq⟩
      · exact ⟨b,a,gt,eq.symm⟩
    obtain ⟨i,j,lt,eq⟩ := rep
    refine ⟨∑ k ∈ range j, x k, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < j
      · exact single_le_sum (f:=x) (fun k _ => Nat.zero_le _) (mem_range.mpr small)
      have same : x n = x (n-j+i) := by
        calc
          x n = x (n-j+j) := by rw [Nat.sub_add_cancel (by omega)]
          _ = g^[n-j] (x j) := Function.iterate_add_apply _ _ _ _
          _ = g^[n-j] (x i) := by rw [eq]
          _ = _ := (Function.iterate_add_apply _ _ _ _).symm
      exact same.le.trans (ih _ (by omega))

end
end OMA.R_oeis_a392329_R1_H1_R1_H1_R1
