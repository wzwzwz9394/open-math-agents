import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Four-prime norms: size bounds and a cofactor split.

Let b be a squarefree product of four primes, all 1 modulo 8, with b / p at
least 1520416 for every prime p of b. Take p the largest prime of b. Then
b / p is a product of three primes at most p, so p ^ 3 is at least 1520416,
thus p is at least 115. The only numbers 1 modulo 8 from 115 to 136 are
121 and 129, both composite, so p is at least 137 and b is at least
137 * 1520416 = 208296992. The cut then gives k at most 584564. Also every
prime p of b satisfies 1520416 * p at most b, so p is at most 5451.

We split on the cofactor k:
- H1: 2329 to 3216, b at most 8288160935, primes of b at most 5451.
- H2: 3217 to 584564, b at most 6682471684, primes of b at most 4395.
-/

namespace OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-- Cofactors 2329 through 3216 for four-prime norms with large 3-prime divisors. -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 208296992 ≤ b → b ≤ 8288160935 → b.primeFactors.card = 4 →
    (∀ p ∈ b.primeFactors, 1520416 ≤ b / p) → (∀ p ∈ b.primeFactors, p ≤ 5451) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 2329 ≤ k → k ≤ 3216 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 3217 through 584564 for four-prime norms with large 3-prime divisors. -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 208296992 ≤ b → b ≤ 6682471684 → b.primeFactors.card = 4 →
    (∀ p ∈ b.primeFactors, 1520416 ≤ b / p) → (∀ p ∈ b.primeFactors, p ≤ 4395) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 3217 ≤ k → k ≤ 584564 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- The largest prime of such a norm is at least 137, so the norm is at least 208296992. -/
theorem four_prime_lower {b : ℕ} (sq : Squarefree b) (card : b.primeFactors.card = 4)
    (bpr : ∀ p ∈ b.primeFactors, p % 8 = 1) (big : ∀ p ∈ b.primeFactors, 1520416 ≤ b / p) :
    208296992 ≤ b := by
  have hne : b.primeFactors.Nonempty := by
    rw [← Finset.card_pos, card]; norm_num
  have pmem : b.primeFactors.max' hne ∈ b.primeFactors := Finset.max'_mem _ _
  generalize hp : b.primeFactors.max' hne = p at pmem
  have hmax : ∀ q ∈ b.primeFactors, q ≤ p := fun q hq => hp ▸ Finset.le_max' _ q hq
  have pr : p.Prime := Nat.prime_of_mem_primeFactors pmem
  have hprod : ∏ q ∈ b.primeFactors, q = b := Nat.prod_primeFactors_of_squarefree sq
  have hsplit : p * ∏ q ∈ b.primeFactors.erase p, q = b :=
    (Finset.mul_prod_erase b.primeFactors (fun q => q) pmem).trans hprod
  have hdiv : b / p = ∏ q ∈ b.primeFactors.erase p, q :=
    Nat.div_eq_of_eq_mul_left pr.pos (hsplit.symm.trans (mul_comm _ _))
  have hle : ∏ q ∈ b.primeFactors.erase p, q ≤ p ^ 3 := by
    have hc : (b.primeFactors.erase p).card = 3 := by
      rw [Finset.card_erase_of_mem pmem, card]
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ (fun q hq => hmax q (Finset.mem_of_mem_erase hq))
  have h1 := big p pmem
  have p3 : 1520416 ≤ p ^ 3 := le_trans h1 (hdiv ▸ hle)
  have p115 : 115 ≤ p := by
    by_contra h
    push Not at h
    have c : p ^ 3 ≤ 114 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at c
    omega
  have p137 : 137 ≤ p := by
    have m := bpr p pmem
    by_contra h
    push Not at h
    have : p = 121 ∨ p = 129 := by omega
    rcases this with rfl | rfl <;> norm_num at pr
  calc 208296992 = 137 * 1520416 := by norm_num
    _ ≤ p * (b / p) := Nat.mul_le_mul p137 h1
    _ = b := by rw [hdiv, hsplit]

/-- Each prime p of b satisfies 1520416 * p at most b. -/
theorem prime_cap {b B : ℕ} (hb : b ≤ B) (big : ∀ p ∈ b.primeFactors, 1520416 ≤ b / p) :
    ∀ p ∈ b.primeFactors, p * 1520416 ≤ B := by
  intro p hp
  have hd : p ∣ b := Nat.dvd_of_mem_primeFactors hp
  have e : p * (b / p) = b := Nat.mul_div_cancel' hd
  have := Nat.mul_le_mul_left p (big p hp)
  omega

/-- A norm at least 208296992 forces the cofactor to be at most 584564. -/
theorem cofactor_cap {b k : ℕ} (small : b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217)
    (hb : 208296992 ≤ b) : k ≤ 584564 := by
  by_contra! h
  have lower := Nat.mul_le_mul (Nat.pow_le_pow_left hb 3) (Nat.pow_le_pow_left (show 584565 ≤ k by omega) 2)
  have c : 3088257489493360278725196965477359217 ≤ 208296992 ^ 3 * 584565 ^ 2 := by norm_num
  exact absurd (lt_of_le_of_lt (c.trans lower) small) (lt_irrefl _)

theorem main : H1 → H2 → OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 b k x y _ bhi card big sq bpr k2329 kpr filters tri hx hxy hy hc he cut
  have blo := four_prime_lower sq card bpr big
  have kle := cofactor_cap cut blo
  by_cases hk : k ≤ 3216
  · have pc := prime_cap bhi big
    exact h1 b k x y blo bhi card big (fun p hp => by have := pc p hp; omega) sq bpr k2329 hk kpr
      filters tri hx hxy hy hc he cut
  · have bhi' : b ≤ 6682471684 :=
      OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 3217 ≤ k by omega) (by decide)
    have pc := prime_cap bhi' big
    exact h2 b k x y blo bhi' card big (fun p hp => by have := pc p hp; omega) sq bpr (by omega) kle kpr
      filters tri hx hxy hy hc he cut

end OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
