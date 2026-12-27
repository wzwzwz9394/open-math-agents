import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3

/-!
Primitive odd abundant multiples of 15 with no factor of 7 below 10^21.

For the bound of Fang (2022, arXiv:2207.12906), an interval of subset sums
handles all excesses at least 249. For the shorter sums, it suffices to use
divisors up to 248. The product of the 3-part and the 5-part of n is 15
in H2. H3 covers exact exponent two of 5 with exponent one of 3, or
exponent two or three of 3 with arbitrary positive exponent of 5.
H4 covers the two remaining ranges of higher powers. The groups balance
the cost of the finite checks.
-/

open Finset

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    15 ∣ n → ¬ 7 ∣ n →
    6435 ≤ n ∧ ∀ t : ℕ, 249 ≤ t → t + 249 ≤ ∑ d ∈ n.properDivisors, d →
      ∃ s ⊆ n.properDivisors, (∑ d ∈ s, d) = t

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    15 ∣ n → ¬ 7 ∣ n → (¬ 9 ∣ n ∧ ¬ 25 ∣ n) →
    let E := (∑ d ∈ n.properDivisors, d) - n
    E < 249 → ∃ s ⊆ n.properDivisors.filter (· ≤ 248), (∑ d ∈ s, d) = E

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    15 ∣ n → ¬ 7 ∣ n → ((¬ 9 ∣ n ∧ 25 ∣ n ∧ ¬ 125 ∣ n) ∨ (9 ∣ n ∧ ¬ 81 ∣ n)) →
    let E := (∑ d ∈ n.properDivisors, d) - n
    E < 249 → ∃ s ⊆ n.properDivisors.filter (· ≤ 248), (∑ d ∈ s, d) = E

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    15 ∣ n → ¬ 7 ∣ n → ((¬ 9 ∣ n ∧ 125 ∣ n) ∨ 81 ∣ n) →
    let E := (∑ d ∈ n.properDivisors, d) - n
    E < 249 → ∃ s ⊆ n.properDivisors.filter (· ≤ 248), (∑ d ∈ s, d) = E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4 n cap odd ab prim three five
  have pos := ab.pos
  have big : n < ∑ d ∈ n.properDivisors, d := ab
  by_cases small : (∑ d ∈ n.properDivisors, d) - n < 249
  · have ex : ∃ s ⊆ n.properDivisors.filter (· ≤ 248),
        (∑ d ∈ s, d) = (∑ d ∈ n.properDivisors, d) - n := by
      by_cases nine : 9 ∣ n
      · by_cases high : 81 ∣ n
        · exact h4 n cap odd ab prim three five (Or.inr high) small
        · exact h3 n cap odd ab prim three five (Or.inr ⟨nine,high⟩) small
      by_cases high : 125 ∣ n
      · exact h4 n cap odd ab prim three five (Or.inl ⟨nine,high⟩) small
      by_cases sq : 25 ∣ n
      · exact h3 n cap odd ab prim three five (Or.inl ⟨nine,sq,high⟩) small
      exact h2 n cap odd ab prim three five ⟨nine,sq⟩ small
    obtain ⟨s, hs, he⟩ := ex
    have sub := hs.trans (filter_subset _ _)
    refine ⟨pos, n.properDivisors \ s, sdiff_subset, ?_⟩
    have eq := sum_sdiff sub (f := fun i => i)
    omega
  obtain ⟨lo, interval⟩ := h1 n cap odd ab prim three five
  exact ⟨pos, interval n (by omega) (by omega)⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H2_R1

