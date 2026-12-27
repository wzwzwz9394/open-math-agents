import OMAReductions.R_oeis_a237049_R1_H2_R1
import Mathlib

/-!
# Two short additive covers for large arity
Credit: @Zihanbubu. Source: https://oeis.org/A237049 (Zhi-Wei Sun).
The common dilation route on the root desk is limited by divisibility
of the target. Instead separate the parts at n/k. The two groups have
about k/2 members each, and one can thin or reweight the representations
independently. The second moment tests ask for more than half the shifts
in a common interval, without prescribing a single shift to either group.
The power condition on each block is stronger than a joint power condition.
-/

namespace OMA.R_oeis_a237049_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a237049
open scoped Topology

def H1 : Prop :=
  ∀ (I : Finset ℕ) (f g : ℕ → ℕ),
    I.card * (∑ x ∈ I, f x ^ 2) < 2 * (∑ x ∈ I, f x)^2 →
    I.card * (∑ x ∈ I, g x ^ 2) < 2 * (∑ x ∈ I, g x)^2 →
    ∃ x ∈ I, 0 < f x ∧ 0 < g x

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ N : ℕ, ∀ n : ℕ, N < n →
    let I := Icc (n/4) (n/3)
    let S := ((univ : Finset (Fin k)).filter fun i => i.val < k/2)
    ∃ f : ℕ → ℕ, I.card * (∑ x ∈ I, f x ^ 2) < 2 * (∑ x ∈ I, f x)^2 ∧
      ∀ x ∈ I, 0 < f x → ∃ y : Fin k → ℕ, Set.InjOn y ↑S ∧
        (∀ i ∈ S, 0 < y i ∧ y i ≤ n/k) ∧ (∑ i ∈ S, y i) = x ∧
        ∃ t : ℕ, (∏ i ∈ S, ∑ d ∈ (y i).divisors, d) = t^k

def H3 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ N : ℕ, ∀ n : ℕ, N < n →
    let I := Icc (n/4) (n/3)
    let S := ((univ : Finset (Fin k)).filter fun i => i.val < k/2)ᶜ
    ∃ f : ℕ → ℕ, I.card * (∑ x ∈ I, f x ^ 2) < 2 * (∑ x ∈ I, f x)^2 ∧
      ∀ x ∈ I, 0 < f x → ∃ y : Fin k → ℕ, Set.InjOn y ↑S ∧
        (∀ i ∈ S, n/k < y i) ∧ (∑ i ∈ S, y i) = n-x ∧
        ∃ t : ℕ, (∏ i ∈ S, ∑ d ∈ (y i).divisors, d) = t^k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a237049_R1_H2_R1.H2 := by
  intro meet low high k hk
  refine ⟨1,by decide,?_⟩
  intro _ _ _ _ _
  obtain ⟨A,left⟩ := low k hk
  obtain ⟨B,right⟩ := high k hk
  refine ⟨A+B+1,by omega,?_⟩
  intro n hn _
  let S := (univ : Finset (Fin k)).filter fun i => i.val < k/2
  obtain ⟨f,hf,L⟩ := left n (by omega)
  obtain ⟨g,hg,R⟩ := right n (by omega)
  obtain ⟨x,hx,u,v⟩ := meet (Icc (n/4) (n/3)) f g hf hg
  obtain ⟨a,ia,ha,sa,c,pa⟩ := L x hx u
  obtain ⟨b,ib,hb,sb,d,pb⟩ := R x hx v
  let y := fun i => if i ∈ S then a i else b i
  have yl (i) (h : i ∈ S) : y i = a i := if_pos h
  have yr (i) (h : i ∈ Sᶜ) : y i = b i := if_neg (mem_compl.mp h)
  refine ⟨y,?_,?_,?_,c*d,?_⟩
  · intro i j eq
    by_cases hi : i ∈ S
    · rw [yl i hi] at eq
      by_cases hj : j ∈ S
      · rw [yl j hj] at eq
        exact ia hi hj eq
      · have h := mem_compl.mpr hj
        rw [yr j h] at eq
        exact False.elim ((ha i hi).2.not_gt (eq.symm ▸ hb j h))
    · have h := mem_compl.mpr hi
      rw [yr i h] at eq
      by_cases hj : j ∈ S
      · rw [yl j hj] at eq
        exact False.elim ((ha j hj).2.not_gt (eq ▸ hb i h))
      · have h' := mem_compl.mpr hj
        rw [yr j h'] at eq
        exact ib h h' eq
  · intro i
    by_cases hi : i ∈ S
    · rw [yl i hi]
      exact (ha i hi).1
    · have h := mem_compl.mpr hi
      rw [yr i h]
      exact lt_of_le_of_lt (Nat.zero_le _) (hb i h)
  · have xle := (mem_Icc.mp hx).2
    rw [← sum_add_sum_compl S, sum_congr rfl yl, sum_congr rfl yr,sa,sb]
    omega
  · rw [← prod_mul_prod_compl S, mul_pow]
    congr 1
    · exact Eq.trans (prod_congr rfl (fun i hi => by rw [yl i hi])) pa
    · exact Eq.trans (prod_congr rfl (fun i hi => by rw [yr i hi])) pb

end OMA.R_oeis_a237049_R1_H2_R1_H2_R1
