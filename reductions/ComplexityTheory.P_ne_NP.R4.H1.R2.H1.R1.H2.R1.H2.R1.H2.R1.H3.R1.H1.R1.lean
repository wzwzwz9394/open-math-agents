import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @aasper03

/-
Reduction of `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1`
(low/middle product-window off-diagonal correlation bound `r ≤ j`) by centering
the fiber sums around `S / K` and splitting into the upper and lower tails:

Using `Q = A + C` and `∑ k ∈ keys, (K * d k - S)^2 = K * (K * A + K * C - S^2)`:
- `H1`: upper centered tail `∑ k ∈ keys with S ≤ K * d k, (K * d k - S)^2 ≤ K^2 * A`.
- `H2`: lower centered tail `∑ k ∈ keys with K * d k < S, (K * d k - S)^2 ≤ K^2 * A`.

Adding the two tails yields `K * (K * C) ≤ K * (K * A + S^2)`, and canceling `K`
gives `K * C ≤ K * A + S^2 ≤ K * A + 2 * S^2` (with `K = 0` handled trivially).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators

private lemma sum_sq_eq_diag_add_offDiag {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x) ^ 2 =
      (∑ x ∈ s, f x ^ 2) + ∑ u ∈ s.offDiag, f u.1 * f u.2 := by
  have hsq : (∑ x ∈ s, f x) ^ 2 = ∑ u ∈ s ×ˢ s, f u.1 * f u.2 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  rw [hsq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s ×ˢ s)
    (fun u : α × α => u.1 ≠ u.2) (fun u => f u.1 * f u.2)
  have hoff : (s ×ˢ s).filter (fun u : α × α => u.1 ≠ u.2) = s.offDiag := by
    ext u; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]; tauto
  have hdg : (∑ u ∈ (s ×ˢ s).filter (fun u : α × α => ¬ u.1 ≠ u.2), f u.1 * f u.2) =
      ∑ x ∈ s, f x ^ 2 := by
    have hset : (s ×ˢ s).filter (fun u : α × α => ¬ u.1 ≠ u.2) = s.image (fun a => (a, a)) := by
      ext u; rcases u with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩,
        fun ⟨c, hc, hca, hcb⟩ => by subst hca; subst hcb; exact ⟨⟨hc, hc⟩, rfl⟩⟩
    rw [hset, Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hoff, hdg] at hsplit
  linarith

private lemma sigma_sq_eq_abs (i : ℕ) (z : ℕ × ℕ) :
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0) ^ 2 =
      |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0| := by
  cases z.1.testBit i <;> cases z.2.testBit i <;> simp

private lemma sum_centered_sq_eq (keys : Finset ℕ) (d : ℕ → ℤ) (S : ℤ)
    (hS : S = ∑ k ∈ keys, d k) :
    (∑ k ∈ keys, ((keys.card : ℤ) * d k - S) ^ 2) =
      (keys.card : ℤ) * ((keys.card : ℤ) * (∑ k ∈ keys, d k ^ 2) - S ^ 2) := by
  set K : ℤ := (keys.card : ℤ)
  have hexp : ∀ k ∈ keys, (K * d k - S) ^ 2 = K ^ 2 * d k ^ 2 - 2 * K * S * d k + S ^ 2 := by
    intro k _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hS]
  ring

/-- Upper centered fiber-sum tail bound for low and middle product windows (`r ≤ j`). -/
def H1 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  let keys := fun j r w => (pairs j).image (fun z => z.1*z.2 / 2^r % 2^w)
  let d := fun j i r w k => ∑ z ∈ pairs j with z.1*z.2 / 2^r % 2^w = k, sigma i z
  ∃ J : ℕ, ∀ j ≥ J, ∀ r w : ℕ, r ≤ j → r+w ≤ 2*j+2 → 1 ≤ w → w ≤ j/2 →
    (∑ k ∈ keys j r w with S j (j/2) ≤ ((keys j r w).card : ℤ) * d j (j/2) r w k,
      (((keys j r w).card : ℤ) * d j (j/2) r w k - S j (j/2)) ^ 2) ≤
      ((keys j r w).card : ℤ) ^ 2 * A j (j/2)

/-- Lower centered fiber-sum tail bound for low and middle product windows (`r ≤ j`). -/
def H2 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  let keys := fun j r w => (pairs j).image (fun z => z.1*z.2 / 2^r % 2^w)
  let d := fun j i r w k => ∑ z ∈ pairs j with z.1*z.2 / 2^r % 2^w = k, sigma i z
  ∃ J : ℕ, ∀ j ≥ J, ∀ r w : ℕ, r ≤ j → r+w ≤ 2*j+2 → 1 ≤ w → w ≤ j/2 →
    (∑ k ∈ keys j r w with ((keys j r w).card : ℤ) * d j (j/2) r w k < S j (j/2),
      (((keys j r w).card : ℤ) * d j (j/2) r w k - S j (j/2)) ^ 2) ≤
      ((keys j r w).card : ℤ) ^ 2 * A j (j/2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h1 with ⟨J1, hJ1⟩
  rcases h2 with ⟨J2, hJ2⟩
  refine ⟨max J1 J2, ?_⟩
  intro j hj r w hr hrw hw1 hw
  set P := ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  set i := j / 2
  set key : ℕ × ℕ → ℕ := fun z => z.1 * z.2 / 2 ^ r % 2 ^ w
  set sigma : ℕ × ℕ → ℤ := fun z =>
    if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0
  set keys := P.image key
  set K : ℤ := (keys.card : ℤ)
  set A : ℤ := ∑ z ∈ P, |sigma z|
  set S : ℤ := ∑ z ∈ P, sigma z
  set d : ℕ → ℤ := fun k => ∑ z ∈ P with key z = k, sigma z
  set Q : ℤ := ∑ k ∈ keys, (d k) ^ 2
  set C : ℤ := ∑ k ∈ keys, ∑ u ∈ (P.filter (fun z => key z = k)).offDiag, sigma u.1 * sigma u.2
  by_cases hK0 : K = 0
  · show K * C ≤ K * A + 2 * S ^ 2
    rw [hK0]
    nlinarith [sq_nonneg S]
  · have hKpos : 0 < K := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hK0)
    have hmaps : ∀ z ∈ P, key z ∈ keys := fun z hz => Finset.mem_image_of_mem key hz
    have hS_sum : S = ∑ k ∈ keys, d k := (Finset.sum_fiberwise_of_maps_to hmaps sigma).symm
    have hQAC : Q = A + C := by
      have hterm : ∀ k ∈ keys,
          (d k) ^ 2 = (∑ z ∈ P with key z = k, |sigma z|) +
            ∑ u ∈ (P.filter (fun z => key z = k)).offDiag, sigma u.1 * sigma u.2 := by
        intro k _
        rw [show d k = ∑ z ∈ P with key z = k, sigma z from rfl, sum_sq_eq_diag_add_offDiag]
        congr 1
        apply Finset.sum_congr rfl
        intro z _
        exact sigma_sq_eq_abs i z
      rw [show Q = ∑ k ∈ keys, (d k) ^ 2 from rfl, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_fiberwise_of_maps_to hmaps (fun z => |sigma z|)
    have hup := hJ1 j (by omega) r w hr hrw hw1 hw
    have hlo := hJ2 j (by omega) r w hr hrw hw1 hw
    have hsplit : (∑ k ∈ keys, (K * d k - S) ^ 2) =
        (∑ k ∈ keys with S ≤ K * d k, (K * d k - S) ^ 2) +
        (∑ k ∈ keys with K * d k < S, (K * d k - S) ^ 2) := by
      have h := Finset.sum_filter_add_sum_filter_not keys (fun k => S ≤ K * d k)
        (fun k => (K * d k - S) ^ 2)
      have hnot : keys.filter (fun k => ¬ S ≤ K * d k) = keys.filter (fun k => K * d k < S) := by
        ext k; simp [not_le]
      rw [hnot] at h
      exact h.symm
    have hvar_le : K * (K * Q - S ^ 2) ≤ 2 * K ^ 2 * A := by
      have hvar := sum_centered_sq_eq keys d S hS_sum
      have hup' : (∑ k ∈ keys with S ≤ K * d k, (K * d k - S) ^ 2) ≤ K ^ 2 * A := by
        simpa [P, i, key, sigma, keys, K, A, S, d] using hup
      have hlo' : (∑ k ∈ keys with K * d k < S, (K * d k - S) ^ 2) ≤ K ^ 2 * A := by
        simpa [P, i, key, sigma, keys, K, A, S, d] using hlo
      linarith
    have hKQ : K * Q - S ^ 2 ≤ 2 * K * A := by
      have : K * (K * Q - S ^ 2) ≤ K * (2 * K * A) := by linarith
      exact le_of_mul_le_mul_left this hKpos
    show K * C ≤ K * A + 2 * S ^ 2
    rw [hQAC] at hKQ
    nlinarith [sq_nonneg S]

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
