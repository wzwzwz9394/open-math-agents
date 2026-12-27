import OMAReductions.R_oeis_a064224_R2_H2_R1_H1_R1

-- Reduction oeis-a064224.R2.H2.R1.H1.R1.H2.R1 of step oeis-a064224.R2.H2.R1.H1.R1.H2
-- Credit: @sbkoth
-- Strengthens H2 by proving unconditionally:
-- (1) 40 ≤ k (ruling out k = 32 since 35 = 5*7 and k = 36 since 39 = 3*13);
-- (2) k % 12 = 4 ∨ k % 12 = 8 (since 3 ∣ k forces 3 ∣ k + 3, contradicting (k+3).Prime);
-- (3) k.factorial ∣ x * (x + 1) (since ∏ i ∈ range k, (y + i) = k! * (y + k - 1).choose k);
-- (4) when (k + 1).Prime, necessarily k % 12 = 4 (hence (k+1) % 3 = 2), y % (k+1) ≠ 1,
--     and (k + 1) ∣ x ∨ (k + 1) ∣ x + 1 (so both primes of the twin-prime pair (k+1, k+3)
--     divide x * (x + 1)).
-- Splits cleanly into the twin-prime case (H1) and the composite-(k+1) case (H2).

namespace OMA.R_oeis_a064224_R2_H2_R1_H1_R1_H2_R1

section

private lemma k_ge_40 {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (old : k ∉ ({4, 6, 8, 12, 16, 20} : Finset ℕ))
    (old' : k ∉ ({10, 14, 24, 28} : Finset ℕ))
    (hp3 : (k + 3).Prime) : 40 ≤ k := by
  by_contra! hlt
  have hcases : k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 20 ∨ k = 24 ∨ k = 28 ∨ k = 32 ∨ k = 36 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact old (by decide)
  · exact old (by decide)
  · exact old (by decide)
  · exact old (by decide)
  · exact old (by decide)
  · exact old' (by decide)
  · exact old' (by decide)
  · exact absurd hp3 (by decide)
  · exact absurd hp3 (by decide)

private lemma k_mod_12 {k : ℕ} (hk : 40 ≤ k) (hk4 : k % 4 = 0) (hp3 : (k + 3).Prime) :
    k % 12 = 4 ∨ k % 12 = 8 := by
  have h3 : k % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ k + 3 := by omega
    have := ((Nat.dvd_prime hp3).mp hd).resolve_left (by decide)
    omega
  omega

private lemma factorial_dvd_prod (k y : ℕ) (hy : 1 < y) :
    k.factorial ∣ ∏ i ∈ Finset.range k, (y + i) := by
  have h : (∏ i ∈ Finset.range k, (y + i)) = ((y - 1) + 1).ascFactorial k := by
    rw [show (y - 1) + 1 = y by omega, Nat.ascFactorial_eq_prod_range]
  rw [h, Nat.ascFactorial_eq_factorial_mul_choose]
  exact dvd_mul_right _ _

private lemma wraps_k_add_1 {k x y : ℕ} (hk : 40 ≤ k) (hp1 : (k + 1).Prime) (hny1 : y % (k + 1) ≠ 1)
    (heq : x * (x + 1) = ∏ i ∈ Finset.range k, (y + i)) :
    (k + 1) ∣ x ∨ (k + 1) ∣ x + 1 := by
  have hlt : y % (k + 1) < k + 1 := Nat.mod_lt y hp1.pos
  have hwit : ∃ i < k, (k + 1) ∣ y + i := by
    by_cases h0 : y % (k + 1) = 0
    · exact ⟨0, by omega, Nat.dvd_of_mod_eq_zero h0⟩
    · refine ⟨(k + 1) - y % (k + 1), by omega, y / (k + 1) + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div y (k + 1)
      omega
  obtain ⟨i, hi, hd⟩ := hwit
  apply hp1.dvd_mul.mp
  rw [heq]
  exact hd.trans (Finset.dvd_prod_of_mem (fun j => y + j) (Finset.mem_range.mpr hi))

end

/-- Twin-prime case: both k + 1 and k + 3 are prime, 40 ≤ k, k % 12 = 4,
k! ∣ x * (x + 1), and both k + 1 and k + 3 divide x * (x + 1). -/
def H1 : Prop := ∀ k : ℕ, 40 ≤ k → k % 12 = 4 → ∀ x y : ℕ, 1 < x → 1 < y →
    (k + 1).Prime → y % (k + 1) ≠ 1 → ((k + 1) ∣ x ∨ (k + 1) ∣ x + 1) →
    (k + 3).Prime → (y % (k + 3) = 0 ∨ 4 ≤ y % (k + 3)) →
    ((k + 3) ∣ x ∨ (k + 3) ∣ x + 1) →
    k.factorial ∣ x * (x + 1) →
    (∀ p a b : ℕ, p.Prime → p ≤ 2 * k → p = k + a + b + 1 → y ≡ a + 1 [MOD p] →
      let c := (-1 : ZMod p) ^ b * a.factorial * b.factorial
      IsSquare (c * (c - 4))) →
    x * (x + 1) ≠ ∏ i ∈ Finset.range k, (y + i)

/-- Composite-(k + 1) case: 40 ≤ k, k % 12 = 4 ∨ k % 12 = 8, ¬ (k + 1).Prime,
(k + 3).Prime, (k + 3) ∣ x ∨ (k + 3) ∣ x + 1, and k! ∣ x * (x + 1). -/
def H2 : Prop := ∀ k : ℕ, 40 ≤ k → (k % 12 = 4 ∨ k % 12 = 8) → ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ (k + 1).Prime →
    (k + 3).Prime → (y % (k + 3) = 0 ∨ 4 ≤ y % (k + 3)) →
    ((k + 3) ∣ x ∨ (k + 3) ∣ x + 1) →
    k.factorial ∣ x * (x + 1) →
    (∀ p a b : ℕ, p.Prime → p ≤ 2 * k → p = k + a + b + 1 → y ≡ a + 1 [MOD p] →
      let c := (-1 : ZMod p) ^ b * a.factorial * b.factorial
      IsSquare (c * (c - 4))) →
    x * (x + 1) ≠ ∏ i ∈ Finset.range k, (y + i)

theorem main : H1 → H2 → OMA.R_oeis_a064224_R2_H2_R1_H1_R1.H2 := by
  intro htwin hcomp k hk hk4 old old' x y hx hy base hp3 hy3 hdv3 sieve heq
  have hk40 : 40 ≤ k := k_ge_40 hk hk4 old old' hp3
  have hk12 : k % 12 = 4 ∨ k % 12 = 8 := k_mod_12 hk40 hk4 hp3
  have hfac : k.factorial ∣ x * (x + 1) := by
    rw [heq]; exact factorial_dvd_prod k y hy
  by_cases hp1 : (k + 1).Prime
  · have hmod12 : k % 12 = 4 := by
      rcases hk12 with h4 | h8
      · exact h4
      · exfalso
        have hd : 3 ∣ k + 1 := by omega
        have := ((Nat.dvd_prime hp1).mp hd).resolve_left (by decide)
        omega
    have hny1 : y % (k + 1) ≠ 1 := by
      intro h1
      apply base
      refine ⟨hp1, by omega, ?_⟩
      change y % (k + 1) = 1 % (k + 1)
      rw [h1, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
    have hdv1 := wraps_k_add_1 hk40 hp1 hny1 heq
    exact htwin k hk40 hmod12 x y hx hy hp1 hny1 hdv1 hp3 hy3 hdv3 hfac sieve heq
  · exact hcomp k hk40 hk12 x y hx hy hp1 hp3 hy3 hdv3 hfac sieve heq

end OMA.R_oeis_a064224_R2_H2_R1_H1_R1_H2_R1
