import OMAReductions.R_OeisA229969_conjecture_3b_R1
import Mathlib

-- Reduction OeisA229969.conjecture_3b.R1.H2.R3 of step OeisA229969.conjecture_3b.R1.H2
-- Credit: @MonMothma1ABY

/-!
For OEIS A229969, comment (i), second part, use all three choices of x and
take y ≤ z. Sift the three variable forms m by m² < minFac(m)⁵. This keeps
every prime, and every composite survivor is a product of exactly two primes,
possibly equal. The sign of the Liouville function therefore detects primality
on this set. A quadratic polynomial in the signs bounds the number of solutions
from below using only first and second moments. Both moment estimates remain open.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R1_H2_R3

open ArithmeticFunction

private lemma prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

/-- A surviving nonprime must have exactly two prime factors, with multiplicity. -/
lemma sifted_sign {m : ℕ} (hm : 1 < m) (cut : m ^ 2 < m.minFac ^ 5) :
    (m.Prime ∧ liouville m = -1) ∨ (¬m.Prime ∧ liouville m = 1) := by
  by_cases h : m.Prime
  · exact Or.inl ⟨h, prime_sign h⟩
  right
  refine ⟨h, ?_⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have small : m < p ^ 3 := by
    by_contra! big
    have hle := Nat.pow_le_pow_left big 2
    rw [← pow_mul] at hle
    exact cut.not_ge ((Nat.pow_le_pow_right hp.pos (by decide : 5 ≤ 3 * 2)).trans hle)
  obtain ⟨r, er⟩ : p ∣ m := Nat.minFac_dvd m
  have hr : r ≠ 1 := by
    rintro rfl
    rw [mul_one] at er
    exact h (show m.Prime by rw [er]; exact hp)
  have rp : r.Prime := by
    by_contra hc
    have rr : 0 < r := Nat.pos_of_dvd_of_pos (show r ∣ m from ⟨p, er.trans (mul_comm _ _)⟩)
      (by omega)
    have hpr : p ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hr).two_le
      (dvd_trans (Nat.minFac_dvd r) ⟨p, er.trans (mul_comm _ _)⟩)
    have hsq := (Nat.pow_le_pow_left hpr 2).trans (Nat.minFac_sq_le_self rr hc)
    exact small.not_ge (calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * r := Nat.mul_le_mul_left p hsq
      _ = m := er.symm)
  rw [er, liouville_apply_mul, prime_sign hp, prime_sign rp]
  norm_num

/-- A pointwise quadratic minorant. Three primes give 6. With one, two
or three composite entries, the score is 0, -2 or 0, respectively. -/
lemma pair_minorant {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (sa : a ^ 2 < a.minFac ^ 5) (sb : b ^ 2 < b.minFac ^ 5) (sc : c ^ 2 < c.minFac ^ 5) :
    liouville (a * b) + liouville (b * c) + liouville (c * a) -
      (liouville a + liouville b + liouville c) ≤
        6 * (if a.Prime ∧ b.Prime ∧ c.Prime then (1 : ℤ) else 0) := by
  rw [liouville_apply_mul, liouville_apply_mul, liouville_apply_mul]
  rcases sifted_sign ha sa with ⟨p, e⟩ | ⟨p, e⟩ <;>
    rcases sifted_sign hb sb with ⟨q, f⟩ | ⟨q, f⟩ <;>
    rcases sifted_sign hc sc with ⟨r, g⟩ | ⟨r, g⟩ <;>
    norm_num [p, q, r, e, f, g]

/-- Lower bound on the number of simultaneous hits. No estimate of the
threefold Liouville correlation is required. -/
lemma count_bound {ι : Type} (S : Finset ι) (A B C : ι → ℕ)
    (h : ∀ t ∈ S, 1 < A t ∧ 1 < B t ∧ 1 < C t ∧
      A t ^ 2 < (A t).minFac ^ 5 ∧ B t ^ 2 < (B t).minFac ^ 5 ∧
        C t ^ 2 < (C t).minFac ^ 5) :
    (∑ t ∈ S, (liouville (A t * B t) + liouville (B t * C t) + liouville (C t * A t))) -
      (∑ t ∈ S, (liouville (A t) + liouville (B t) + liouville (C t))) ≤
      6 * ((S.filter fun t => (A t).Prime ∧ (B t).Prime ∧ (C t).Prime).card : ℤ) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨a, b, c, sa, sb, sc⟩ := h t ht
  exact pair_minorant a b c sa sb sc

/-- The linear sign sum must fall strictly below minus half the sifted count. -/
def H1 : Prop := ∀ n : ℕ, 1002 < n →
  let A := fun t : ℕ × ℕ => 2 * t.2 + 1
  let B := fun t : ℕ × ℕ => 2 * (n - t.1 - t.2) + 1
  let C := fun t : ℕ × ℕ => 2 * t.1 * t.2 * (n - t.1 - t.2) + 1
  let S := (({1, 2, 3} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun t =>
    t.1 + 2 * t.2 ≤ n ∧
      A t ^ 2 < (A t).minFac ^ 5 ∧ B t ^ 2 < (B t).minFac ^ 5 ∧ C t ^ 2 < (C t).minFac ^ 5
  2 * (∑ t ∈ S, (ArithmeticFunction.liouville (A t) + ArithmeticFunction.liouville (B t) + ArithmeticFunction.liouville (C t))) < -(S.card : ℤ)

/-- The corresponding sum on pair products need only reach the same threshold. -/
def H2 : Prop := ∀ n : ℕ, 1002 < n →
  let A := fun t : ℕ × ℕ => 2 * t.2 + 1
  let B := fun t : ℕ × ℕ => 2 * (n - t.1 - t.2) + 1
  let C := fun t : ℕ × ℕ => 2 * t.1 * t.2 * (n - t.1 - t.2) + 1
  let S := (({1, 2, 3} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun t =>
    t.1 + 2 * t.2 ≤ n ∧
      A t ^ 2 < (A t).minFac ^ 5 ∧ B t ^ 2 < (B t).minFac ^ 5 ∧ C t ^ 2 < (C t).minFac ^ 5
  (-(S.card : ℤ)) ≤ 2 * (∑ t ∈ S,
    (ArithmeticFunction.liouville (A t * B t) + ArithmeticFunction.liouville (B t * C t) + ArithmeticFunction.liouville (C t * A t)))

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R1.H2 := by
  intro low high n _ hn
  let A := fun t : ℕ × ℕ => 2 * t.2 + 1
  let B := fun t : ℕ × ℕ => 2 * (n - t.1 - t.2) + 1
  let C := fun t : ℕ × ℕ => 2 * t.1 * t.2 * (n - t.1 - t.2) + 1
  let S := (({1, 2, 3} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun t =>
    t.1 + 2 * t.2 ≤ n ∧
      A t ^ 2 < (A t).minFac ^ 5 ∧ B t ^ 2 < (B t).minFac ^ 5 ∧ C t ^ 2 < (C t).minFac ^ 5
  have basic (t : ℕ × ℕ) (ht : t ∈ S) :
      t.1 ∈ ({1, 2, 3} : Finset ℕ) ∧ 0 < t.1 ∧ 0 < t.2 ∧ 0 < n - t.1 - t.2 := by
    obtain ⟨hp, hth, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have h1 := (Finset.mem_Icc.mp hy).1
    refine ⟨hx, ?_, h1, by omega⟩
    simp at hx
    omega
  have hb := count_bound S A B C (by
    intro t ht
    obtain ⟨_, hx, hy, hz⟩ := basic t ht
    refine ⟨?_, ?_, ?_, (Finset.mem_filter.mp ht).2.2⟩
    · unfold A; omega
    · unfold B; omega
    · unfold C
      exact Nat.lt_add_of_pos_left (by positivity))
  let hits := S.filter fun t => (A t).Prime ∧ (B t).Prime ∧ (C t).Prime
  have hl : 2 * (∑ t ∈ S, (liouville (A t) + liouville (B t) + liouville (C t))) <
      -(S.card : ℤ) := low n hn
  have hh : -(S.card : ℤ) ≤ 2 * (∑ t ∈ S,
      (liouville (A t * B t) + liouville (B t * C t) + liouville (C t * A t))) := high n hn
  have hp : 0 < (hits.card : ℤ) := by unfold hits; linarith
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by exact_mod_cast hp : 0 < hits.card)
  obtain ⟨hs, pa, pb, pc⟩ := Finset.mem_filter.mp ht
  obtain ⟨hx, px, py, pz⟩ := basic t hs
  refine ⟨t.1, t.2, n - t.1 - t.2, px, py, pz, by omega, hx, ?_, pa, pb, pc⟩
  simp at hx
  rcases hx with e | e | e <;> rw [e] <;> decide

end OMA.R_OeisA229969_conjecture_3b_R1_H2_R3
