import OMAReductions.R_oeis_a078466_R1_H1_R1_H2_R1
import Mathlib

/-!
# A scalar recurrence criterion from a bounded observable
Source: https://oeis.org/A078466 (formalization by @trador01).
Credit: @Zihanbubu. Branch formulation due to @zukhriddingit.

The observable floor(30/(x+2)) is at most 15, and at most 2
outside [0,8]. A triple scoring above 19 therefore contains two
small terms. Even if these are at distance two, the rule bounds
the intervening term. H1 is the finite pigeonhole step. H2 asks
only for a high prefix average of the scalar observable on each
tail. The conjectured cycles score 35/3 and 27/4 per term,
respectively, both strictly above 19/3. H2 is open.
-/

namespace OMA.R_oeis_a078466_R1_H1_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a078466
open scoped Topology

def H1 : Prop :=
  ∀ f : ℕ → ℕ × ℕ, (∀ N : ℕ, ∃ i ≥ N, (f i).1 ≤ 25 ∧ (f i).2 ≤ 25) →
    ∃ i j : ℕ, i < j ∧ f i = f j

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∀ N : ℕ, ∃ M : ℕ,
    19*M < ∑ j ∈ range M, (30 / (x n (N+3*j+1)+2) +
       30 / (x n (N+3*j+2)+2) + 30 / (x n (N+3*j+3)+2))

lemma score (a : ℕ) :
    30/(a+2) ≤ 15 ∧ (8 < a → 30/(a+2) ≤ 2) := by
  constructor
  · exact Nat.lt_succ_iff.mp <| (Nat.div_lt_iff_lt_mul (by omega : 0 < a+2)).mpr (by omega : 30 < 16*(a+2))
  · intro ha
    exact Nat.lt_succ_iff.mp <| (Nat.div_lt_iff_lt_mul (by omega : 0 < a+2)).mpr (by omega : 30 < 3*(a+2))

lemma close_pair (a b : ℕ) (h : 19 < 30/(a+2) + 30/(b+2) + 30/(step a b+2)) :
    a ≤ 25 ∧ b ≤ 25 ∨ b ≤ 25 ∧ step a b ≤ 25 := by
  have f := score a
  have g := score b
  have k := score (step a b)
  have bound : a ≤ 8 → step a b ≤ 8 → b ≤ 25 := by
    unfold step
    split <;> omega
  omega

theorem main : H1 → H2 → OMA.R_oeis_a078466_R1_H1_R1_H2_R1.H2 := by
  intro h g n hn
  let f := fun i => (x n (i+1), x n (i+2))
  have visits : ∀ N : ℕ, ∃ i ≥ N, (f i).1 ≤ 25 ∧ (f i).2 ≤ 25 := by
    intro N
    obtain ⟨M,hM⟩ := g n hn N
    by_contra! missing
    apply (not_le.mpr hM)
    calc
      _ ≤ ∑ _j ∈ range M, (19:ℕ) := by
        apply sum_le_sum
        intro j _
        by_contra! large
        let i := N+3*j
        have hc := close_pair (x n (i+1)) (x n (i+2)) large
        rcases hc with u|u
        · exact (not_lt_of_ge u.2) (missing i (by unfold i; omega) u.1)
        · exact (not_lt_of_ge u.2) (missing (i+1) (by unfold i; omega) u.1)
      _ = _ := by simp [mul_comm]
  obtain ⟨i,j,hij,he⟩ := h f visits
  have prop (t : ℕ) : f (i+t) = f (j+t) := by
    induction t with
    | zero => exact he
    | succ t ih =>
      have stepf (k : ℕ) : f (k+1) = ((f k).2, step (f k).1 (f k).2) := rfl
      rw [← Nat.add_assoc, ← Nat.add_assoc, stepf, stepf, ih]
  refine ⟨i,j-i,by omega,?_⟩
  intro k hk
  have eq := prop (k-i)
  rw [show i+(k-i) = k by omega, show j+(k-i) = k+(j-i) by omega] at eq
  have l : x n (k+1) = x n (k+(j-i)+1) := congrArg Prod.fst eq
  have r : x n (k+2) = x n (k+(j-i)+2) := congrArg Prod.snd eq
  rw [l,r]

end OMA.R_oeis_a078466_R1_H1_R1_H2_R1_H2_R1
