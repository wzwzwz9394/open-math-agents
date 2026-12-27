import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @aasper03

/-
Reduction of `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3`
(`K * Q ≤ 2 * (K * A + S^2)`) to the pure off-diagonal same-fiber correlation
`C = ∑ k ∈ keys, ∑ u ∈ (fiber k).offDiag, sigma u.1 * sigma u.2`.

Since `sigma z ∈ {-1, 0, 1}`, we have `sigma z ^ 2 = |sigma z|`, so summing
`(∑ z ∈ fiber k, sigma z)^2 = ∑ z ∈ fiber k, sigma z ^ 2 + ∑ u ∈ (fiber k).offDiag, sigma u.1 * sigma u.2`
over all keys gives the exact identity `Q = A + C`. Hence `K * Q ≤ 2 * (K * A + S^2)`
is equivalent to `K * C ≤ K * A + 2 * S^2`.

The trivial case `w = 0` (where `keys ⊆ {0}` and `Q = S^2`) is discharged unconditionally.
For `1 ≤ w ≤ j / 2`, the bound is split cleanly into two window regimes:
- `H1`: low/middle product windows (`r ≤ j`).
- `H2`: high product windows (`j < r`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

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

private lemma Q_eq_A_add_C (P : Finset (ℕ × ℕ)) (i r w : ℕ) :
    let key : ℕ × ℕ → ℕ := fun z => z.1 * z.2 / 2 ^ r % 2 ^ w
    let sigma : ℕ × ℕ → ℤ := fun z =>
      if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0
    let keys := P.image key
    (∑ k ∈ keys, (∑ z ∈ P with key z = k, sigma z) ^ 2) =
      (∑ z ∈ P, |sigma z|) +
      ∑ k ∈ keys, ∑ u ∈ (P.filter (fun z => key z = k)).offDiag, sigma u.1 * sigma u.2 := by
  intro key sigma keys
  have hmaps : ∀ z ∈ P, key z ∈ keys := fun z hz => Finset.mem_image_of_mem key hz
  have hterm : ∀ k ∈ keys,
      (∑ z ∈ P with key z = k, sigma z) ^ 2 =
        (∑ z ∈ P with key z = k, |sigma z|) +
        ∑ u ∈ (P.filter (fun z => key z = k)).offDiag, sigma u.1 * sigma u.2 := by
    intro k _
    rw [sum_sq_eq_diag_add_offDiag]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    exact sigma_sq_eq_abs i z
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to hmaps (fun z => |sigma z|)

/-- Off-diagonal same-fiber correlation bound for low and middle product windows (`r ≤ j`). -/
def H1 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  let keys := fun j r w => (pairs j).image (fun z => z.1*z.2 / 2^r % 2^w)
  let C := fun j i r w => ∑ k ∈ keys j r w,
    ∑ u ∈ ((pairs j).filter (fun z => z.1*z.2 / 2^r % 2^w = k)).offDiag,
      sigma i u.1 * sigma i u.2
  ∃ J : ℕ, ∀ j ≥ J, ∀ r w : ℕ, r ≤ j → r+w ≤ 2*j+2 → 1 ≤ w → w ≤ j/2 →
    ((keys j r w).card : ℤ) * C j (j/2) r w ≤
      ((keys j r w).card : ℤ) * A j (j/2) + 2 * S j (j/2)^2

/-- Off-diagonal same-fiber correlation bound for high product windows (`j < r`). -/
def H2 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  let keys := fun j r w => (pairs j).image (fun z => z.1*z.2 / 2^r % 2^w)
  let C := fun j i r w => ∑ k ∈ keys j r w,
    ∑ u ∈ ((pairs j).filter (fun z => z.1*z.2 / 2^r % 2^w = k)).offDiag,
      sigma i u.1 * sigma i u.2
  ∃ J : ℕ, ∀ j ≥ J, ∀ r w : ℕ, j < r → r+w ≤ 2*j+2 → 1 ≤ w → w ≤ j/2 →
    ((keys j r w).card : ℤ) * C j (j/2) r w ≤
      ((keys j r w).card : ℤ) * A j (j/2) + 2 * S j (j/2)^2

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h1 with ⟨J1, hJ1⟩
  rcases h2 with ⟨J2, hJ2⟩
  refine ⟨max J1 J2, ?_⟩
  intro j hj r w hrw hw
  set P := ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  set i := j / 2
  set key : ℕ × ℕ → ℕ := fun z => z.1 * z.2 / 2 ^ r % 2 ^ w
  set sigma : ℕ × ℕ → ℤ := fun z =>
    if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0
  set keys := P.image key
  set A : ℤ := ∑ z ∈ P, |sigma z|
  set S : ℤ := ∑ z ∈ P, sigma z
  set Q : ℤ := ∑ k ∈ keys, (∑ z ∈ P with key z = k, sigma z) ^ 2
  set C : ℤ := ∑ k ∈ keys, ∑ u ∈ (P.filter (fun z => key z = k)).offDiag, sigma u.1 * sigma u.2
  by_cases hw0 : w = 0
  · subst hw0
    have hsub : keys ⊆ ({0} : Finset ℕ) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨z, _, rfl⟩
      simp [key, Nat.mod_one]
    have hcard_le : keys.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_sq_nonneg : 0 ≤ S ^ 2 := sq_nonneg S
    by_cases hke : keys.card = 0
    · have hk0 : (keys.card : ℤ) = 0 := by exact_mod_cast hke
      show (keys.card : ℤ) * Q ≤ 2 * ((keys.card : ℤ) * A + S ^ 2)
      rw [hk0]
      linarith
    · have hk1 : keys.card = 1 := by omega
      have hkeys_eq : keys = {0} := Finset.eq_of_subset_of_card_le hsub (by simp [hk1])
      have hQ_eq : Q = S ^ 2 := by
        show (∑ k ∈ keys, (∑ z ∈ P with key z = k, sigma z) ^ 2) = (∑ z ∈ P, sigma z) ^ 2
        rw [hkeys_eq, Finset.sum_singleton]
        have hf : P.filter (fun z => key z = 0) = P := by
          ext z; simp [key, Nat.mod_one]
        rw [hf]
      have hk1z : (keys.card : ℤ) = 1 := by exact_mod_cast hk1
      show (keys.card : ℤ) * Q ≤ 2 * ((keys.card : ℤ) * A + S ^ 2)
      rw [hk1z, hQ_eq]
      linarith
  · have hw1 : 1 ≤ w := by omega
    have hQAC : Q = A + C := Q_eq_A_add_C P i r w
    have hC : (keys.card : ℤ) * C ≤ (keys.card : ℤ) * A + 2 * S ^ 2 := by
      by_cases hr : r ≤ j
      · simpa [P, i, key, sigma, keys, A, S, C] using hJ1 j (by omega) r w hr hrw hw1 hw
      · simpa [P, i, key, sigma, keys, A, S, C] using hJ2 j (by omega) r w (by omega) hrw hw1 hw
    show (keys.card : ℤ) * Q ≤ 2 * ((keys.card : ℤ) * A + S ^ 2)
    rw [hQAC]
    linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
