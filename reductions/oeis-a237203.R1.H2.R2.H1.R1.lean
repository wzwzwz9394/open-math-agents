import OMAReductions.R_oeis_a237203_R1_H2_R2
import Mathlib

/-!
# Two additive covers at half scale
Credit: @Zihanbubu. Source: https://oeis.org/A237203 (Zhi-Wei Sun).
Inspired by the squarefree kernel experiments on the root desk.
Instead of arbitrary rescaling, double both summands. This costs
nothing in square classes at even half-inputs, and costs exactly
a factor of two at odd half-inputs. At binary scale r, the proposed
covers only use the first r^2 classes d times a square (and their
doubles in the twisted cover). The intervals are entirely integral.
The smaller cutoff d <= r already fails at m = 28750, r = 16
(minimum class 22 by exploratory search).
-/

namespace OMA.R_oeis_a237203_R1_H2_R2_H1_R1
open Filter Finset OMA.S_oeis_a237203
open scoped Topology

def H1 : Prop :=
  ∀ m j : ℕ, 1500 < m → 9*j^2 ≤ 2*m*(Nat.log 2 (4*m))^2 →
    ((2*j : ℕ) : ℝ) < Real.sqrt (2*m : ℕ) * Real.log (2 * ((2*m : ℕ) : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 1500 < m → Even m →
    let r := Nat.log 2 (4*m)
    ∃ j d u v : ℕ, 0 < j ∧ j < m ∧ 9*j^2 ≤ 2*m*r^2 ∧ d ≤ r^2 ∧
      j.totient = d*u^2 ∧ (m-j).totient = d*v^2

def H3 : Prop :=
  ∀ m : ℕ, 1500 < m → Odd m →
    let r := Nat.log 2 (4*m)
    ∃ j d u v : ℕ, 0 < j ∧ j < m ∧ 9*j^2 ≤ 2*m*r^2 ∧ d ≤ r^2 ∧
      ((j.totient = d*u^2 ∧ (m-j).totient = 2*d*v^2) ∨
       (j.totient = 2*d*u^2 ∧ (m-j).totient = d*v^2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a237203_R1_H2_R2.H1 := by
  intro scale same twist n hn he
  obtain ⟨m,rfl⟩ := he
  have hm : 1500 < m := by omega
  rw [← two_mul]
  rcases Nat.even_or_odd m with em|om
  · obtain ⟨j,d,u,v,hj,lt,hb,_,a,b⟩ := same m hm em
    refine ⟨2*j,by omega,scale m j hm hb,?_⟩
    rw [← Nat.mul_sub_left_distrib]
    rcases Nat.even_or_odd j with ej|oj
    · have h : Even (m-j) := by rw [Nat.even_iff] at em ej ⊢; omega
      rw [Nat.totient_two_mul_of_even ej,Nat.totient_two_mul_of_even h,a,b]
      exact ⟨2*d*u*v,by ring⟩
    · have h : Odd (m-j) := by
        rw [Nat.even_iff] at em
        rw [Nat.odd_iff] at oj ⊢
        omega
      rw [Nat.totient_two_mul_of_odd oj,Nat.totient_two_mul_of_odd h,a,b]
      exact ⟨d*u*v,by ring⟩
  · obtain ⟨j,d,u,v,hj,lt,hb,_,p⟩ := twist m hm om
    refine ⟨2*j,by omega,scale m j hm hb,?_⟩
    rw [← Nat.mul_sub_left_distrib]
    have e : (2*j).totient * (2*(m-j)).totient =
        2 * (j.totient * (m-j).totient) := by
      rw [Nat.odd_iff] at om
      rcases Nat.even_or_odd j with ej|oj
      · have h : Odd (m-j) := by rw [Nat.even_iff] at ej; rw [Nat.odd_iff]; omega
        rw [Nat.totient_two_mul_of_even ej,Nat.totient_two_mul_of_odd h]
        ring
      · have h : Even (m-j) := by rw [Nat.odd_iff] at oj; rw [Nat.even_iff]; omega
        rw [Nat.totient_two_mul_of_odd oj,Nat.totient_two_mul_of_even h]
        ring
    rw [e]
    rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨2*d*u*v,by ring⟩

end OMA.R_oeis_a237203_R1_H2_R2_H1_R1
