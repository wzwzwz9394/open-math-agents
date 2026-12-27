import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from Robert Renneson, with proofs developed by GPT-6.3 Astra.
-- https://doi.org/10.5281/zenodo.25136977
-- SPDX-License-Identifier: Apache-2.0

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H3_R1

open Finset Arxiv.«2607.08366»
open scoped Classical

-- Bounds on the input domains of affine doubling.
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)), N % 2 = 1 →
    N < 2 ^ A.card → IsValidMod A →
    let D := fun c : ZMod N => A.filter fun b => b + b - c ∈ A
    (∀ b : ZMod N, ((Finset.univ : Finset (ZMod N)).filter
      (fun c => b ∈ D c ∧ 3 ≤ (D c).card)).card ≤ 3) ∧
    (∀ c d : ZMod N, c ≠ d → 4 ≤ (D c).card → 3 ≤ (D d).card →
      Disjoint (D c) (D d))

-- The finite profile contradiction under the domain bounds.
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)), (∀ x ∈ A, ∀ y ∈ A, x + x = y + y → x = y) → 6 ≤ A.card → A.card ≤ 14 →
    N + 1 < 2 ^ A.card → IsValidMod A →
    (∀ c g : ZMod N, [g, 2 * g, 4 * g, 8 * g].Nodup →
      (∀ x ∈ [g, 2 * g, 4 * g, 8 * g], x + c ∈ A) → False) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card ≤ 6) →
    (∀ c : ZMod N, (A.filter fun b => b + b - c ∈ A).card = 6 →
      (A.filter fun b => b + b - c ∈ A ∧
        (b + b - c) + (b + b - c) - c ∈ A).card ≤ 2) →
    (∀ (s : Finset (Finset (ZMod N) × Finset (ZMod N)))
        (P Q : (Finset (ZMod N) × Finset (ZMod N)) → Finset (ZMod N)) (z : ZMod N),
        (∀ i ∈ s, P i ⊆ A) →
        (∀ i ∈ s, Q i ⊆ A) →
        (∀ i ∈ s, Disjoint (P i) (Q i)) →
        (∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j) →
        (∀ i ∈ s, (P i).val.sum - (Q i).val.sum = z) →
        (∀ i ∈ s, (P i).card = (Q i).card) →
        let rankTwo := (s.filter fun i => (P i).card = 2).card
        rankTwo ≤ 3 ∧
          ((∀ i ∈ s, 2 ≤ (P i).card) → ∀ e : ℚ, e = 0 ∨ e = 3 / 512 →
            (∑ i ∈ s, (1 : ℚ) / 2 ^ ((P i).card + (Q i).card)) ≤
              67 / 256 + e - e * rankTwo)) →
    (let D := fun c : ZMod N => A.filter fun b => b + b - c ∈ A
    (∀ b : ZMod N, ((Finset.univ : Finset (ZMod N)).filter
      (fun c => b ∈ D c ∧ 3 ≤ (D c).card)).card ≤ 3) ∧
    (∀ c d : ZMod N, c ≠ d → 4 ≤ (D c).card → 3 ≤ (D d).card →
      Disjoint (D c) (D d))) →
    ∃ c d : ZMod N, c ≠ d ∧
      (A.filter fun b => b + b - c ∈ A).card = 6 ∧
      (let t := (A.filter fun b => b + b - d ∈ A).card
       (t = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
         (t = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨ (t = 4 ∧ A.card = 10))

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1.H3 := by
  intro pack profile N A odd lower upper short valid noChain cap paths sharp
  letI : NeZero N := ⟨by omega⟩
  have doubling (x : ZMod N) (_ : x ∈ A) (y : ZMod N) (_ : y ∈ A)
      (equal : x + x = y + y) : x = y := by
    by_contra ne
    have e : -(x - y) = x - y := by
      rw [neg_eq_iff_add_eq_zero]
      linear_combination equal
    have h := ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr ne)
    omega
  exact profile N A doubling lower upper short valid noChain cap paths sharp
    (pack N A odd (by omega) valid)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H3_R1

