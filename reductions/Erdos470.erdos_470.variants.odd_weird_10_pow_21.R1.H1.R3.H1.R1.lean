import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3

/-!
For odd primitive abundant multiples of three without a factor five, reduce
pseudoperfectness to interval coverage and small subset sums. We use the
central interval starting at 249. Near the endpoint, the remaining check
involves only divisors up to 248 and is separated by the exponent of three
(1, 2 or 3, at least 4) to keep the numerical certificates manageable.

This is a formalization of one case of the bound of Wenjie Fang (2022),
arXiv:2207.12906. The central interval assertion strengthens the conclusion
by prescribing a range of representable sums.
-/

open Finset

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → ¬ 5 ∣ n →
    9009 ≤ n ∧ ∀ t : ℕ, 249 ≤ t → t + 249 ≤ ∑ d ∈ n.properDivisors, d →
      ∃ s ⊆ n.properDivisors, (∑ d ∈ s, d) = t

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → ¬ 5 ∣ n → ¬ 9 ∣ n →
    let E := (∑ d ∈ n.properDivisors, d) - n
    E < 249 → ∃ s ⊆ n.properDivisors.filter (· ≤ 248), (∑ d ∈ s, d) = E

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → ¬ 5 ∣ n → 9 ∣ n → ¬ 81 ∣ n →
    let E := (∑ d ∈ n.properDivisors, d) - n
    E < 249 → ∃ s ⊆ n.properDivisors.filter (· ≤ 248), (∑ d ∈ s, d) = E

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → ¬ 5 ∣ n → 81 ∣ n →
    let E := (∑ d ∈ n.properDivisors, d) - n
    E < 249 → ∃ s ⊆ n.properDivisors.filter (· ≤ 248), (∑ d ∈ s, d) = E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3.H1 := by
  intro h1 h2 h3 h4 n cap odd ab prim three five
  have pos := ab.pos
  have big : n < ∑ d ∈ n.properDivisors, d := ab
  by_cases small : (∑ d ∈ n.properDivisors, d) - n < 249
  · have ex : ∃ s ⊆ n.properDivisors.filter (· ≤ 248),
        (∑ d ∈ s, d) = (∑ d ∈ n.properDivisors, d) - n := by
      by_cases nine : 9 ∣ n
      · by_cases high : 81 ∣ n
        · exact h4 n cap odd ab prim three five high small
        · exact h3 n cap odd ab prim three five nine high small
      · exact h2 n cap odd ab prim three five nine small
    obtain ⟨s, hs, he⟩ := ex
    have sub := hs.trans (filter_subset _ _)
    refine ⟨pos, n.properDivisors \ s, sdiff_subset, ?_⟩
    have eq := sum_sdiff sub (f := fun i => i)
    omega
  obtain ⟨lo, interval⟩ := h1 n cap odd ab prim three five
  exact ⟨pos, interval n (by omega) (by omega)⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H1_R1

