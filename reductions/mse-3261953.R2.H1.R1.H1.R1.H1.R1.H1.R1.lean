import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1

-- PROVENANCE by Marcellus
-- Reduction mse-3261953.R2.H1.R1.H1.R1.H1.R1.H1.R1 of step mse-3261953.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split H1 of mse-3261953.R2.H1.R1.H1.R1.H1.R1 (the first-moment prime-count upper
bound with constant 3000 over even `t.2`, i.e. odd anchors `n = 3^k * (6j + 1)`)
by the residue class of the counted primes modulo 6.

For `N ≥ 1` and `t.1 ∈ Ico (12*N) (13*N)` we have `t.1 ≥ 12`, so
`n = 3^t.1 * (3*t.2 + 1) ≥ 3^12 > 3`. Every prime `p` in `(n, n + ⌊659k/200⌋)`
therefore satisfies `p > 3`, hence `p % 6 = 1 ∨ p % 6 = 5`. So the primes in each
interval split into the two classes `p ≡ 1 (mod 6)` and `p ≡ 5 (mod 6)`.

- `H1`: the `p ≡ 1 (mod 6)` count, with constant `1500`.
- `H2`: the `p ≡ 5 (mod 6)` count, with constant `1500`.

Adding the two hypotheses gives `1000 * (S1 + S5) ≤ 2 * 1500 * ... = 3000 * ...`,
which is the parent bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter
open scoped Classical

/-- Upper bound for the primes `≡ 1 (mod 6)` in the intervals over even `t.2`. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).card) ≤
      1500 * N * ((range N).filter Even).card

/-- Upper bound for the primes `≡ 5 (mod 6)` in the intervals over even `t.2`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card) ≤
      1500 * N * ((range N).filter Even).card

/-- A prime larger than 3 is congruent to 1 or 5 modulo 6. -/
lemma prime_mod_six {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3' : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3'
  omega

/-- For `N ≥ 1`, every index `t` in the even rectangle has anchor `n > 3`. -/
lemma anchor_gt_three {N : ℕ} (hN : 1 ≤ N) {t : ℕ × ℕ}
    (ht : t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even) :
    3 < 3^t.1 * (3*t.2+1) := by
  rw [Finset.mem_product, Finset.mem_Ico] at ht
  have hN' : 1 ≤ N := hN
  have hk : 12 ≤ t.1 := by omega
  have hpow : 3^12 ≤ 3^t.1 := Nat.pow_le_pow_right (by norm_num) hk
  have hle : 3^t.1 ≤ 3^t.1 * (3*t.2+1) := Nat.le_mul_of_pos_right _ (by omega)
  have : (3:ℕ)^12 = 531441 := by norm_num
  omega

/-- The primes in an interval whose left endpoint exceeds 3 split into the
classes `≡ 1 (mod 6)` and `≡ 5 (mod 6)`. -/
lemma card_prime_split {a b : ℕ} (ha : 3 < a) :
    ((Ioo a b).filter Nat.Prime).card =
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).card +
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card := by
  have hdisj : Disjoint
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 1))
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 5)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h5
    omega
  have hunion :
      (Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 1) ∪
      (Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 5) =
      (Ioo a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro (⟨hp, hpr, _⟩ | ⟨hp, hpr, _⟩) <;> exact ⟨hp, hpr⟩
    · rintro ⟨⟨hap, hpb⟩, hpr⟩
      have hgt : 3 < p := by omega
      rcases prime_mod_six hpr hgt with h1 | h5
      · exact Or.inl ⟨⟨hap, hpb⟩, hpr, h1⟩
      · exact Or.inr ⟨⟨hap, hpb⟩, hpr, h5⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN
  have hsplit : ∀ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
      ((Ioo (3^t.1 * (3*t.2+1)) (3^t.1 * (3*t.2+1) + 659*t.1/200)).filter Nat.Prime).card =
      ((Ioo (3^t.1 * (3*t.2+1)) (3^t.1 * (3*t.2+1) + 659*t.1/200)).filter
          (fun p => Nat.Prime p ∧ p % 6 = 1)).card +
      ((Ioo (3^t.1 * (3*t.2+1)) (3^t.1 * (3*t.2+1) + 659*t.1/200)).filter
          (fun p => Nat.Prime p ∧ p % 6 = 5)).card := by
    intro t ht
    exact card_prime_split (anchor_gt_three hN ht)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Abstract arithmetic: `1000 * b ≤ R` and `1000 * c ≤ R` give `1000 * (b + c) ≤ 2 * R`.
  have key : ∀ a b c R : ℕ, a = b + c → 1000 * b ≤ R → 1000 * c ≤ R → 1000 * a ≤ R + R := by
    intro a b c R hab hb hc
    rw [hab, Nat.mul_add]
    exact Nat.add_le_add hb hc
  have hk := key _ _ _ _ rfl hN1 hN2
  have hdouble :
      1500 * N * ((range N).filter Even).card + 1500 * N * ((range N).filter Even).card =
        3000 * N * ((range N).filter Even).card := by ring
  rw [hdouble] at hk
  exact hk

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H1_R1
