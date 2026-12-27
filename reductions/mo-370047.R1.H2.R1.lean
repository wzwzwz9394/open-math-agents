import OMAReductions.R_mo_370047_R1

/-!
If both `x` and `sigma 1 (x ^ 2)` are squarefree, the equation is impossible.
The prime factors of each `p²+p+1` are 3 or 1 modulo 3. The right side of
the equation then forces every prime factor of `x` to be 1 modulo 3. Two
such factors would force 9 into `sigma 1 (x ^ 2)`, so `x` must be prime.
A prime `x` cannot divide any `q+1` for `q` dividing `x²+x+1`: the two
complementary factors would both be odd and congruent to -1 modulo `x`.
-/

namespace OMA.R_mo_370047_R1_H2_R1

open ArithmeticFunction Finset

private theorem sigma_squarefree {n : ℕ} (hn : Squarefree n) :
    sigma 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
  rw [sigma_one_apply, Nat.sum_divisors hn.ne_zero]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  norm_num [sum_range_succ, Nat.add_comm]

private theorem sigma_square_squarefree {n : ℕ} (hn : Squarefree n) :
    sigma 1 (n ^ 2) = ∏ p ∈ n.primeFactors, (p ^ 2 + p + 1) := by
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero _ hn.ne_zero), Nat.primeFactors_pow n (by decide)]
  apply prod_congr rfl
  intro p hp
  simp [Nat.factorization_pow, Nat.factorization_eq_one_of_squarefree hn
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), sum_range_succ, Nat.add_comm]
  ring

private theorem cyclotomic_prime {p q : ℕ} (hq : q.Prime) (hd : q ∣ p ^ 2 + p + 1) :
    q = 3 ∨ q % 3 = 1 := by
  by_cases h3 : q = 3
  · exact Or.inl h3
  right
  let : Fact q.Prime := ⟨hq⟩
  let z := (p : ZMod q)
  have h : z ^ 2 + z + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at h
    exact h
  have hc : z ^ 3 = 1 := by linear_combination (z - 1) * h
  have hz1 : z ≠ 1 := by
    intro hz1
    rw [hz1] at h
    have ht : (3 : ZMod q) = 0 := by linear_combination h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using ht)))
  have ho : orderOf z = 3 := orderOf_eq_prime hc hz1
  have hz0 : z ≠ 0 := fun hz => by rw [hz, zero_pow (by decide : 3 ≠ 0)] at hc; exact zero_ne_one hc
  have hd := ZMod.orderOf_dvd_card_sub_one hz0
  rw [ho] at hd
  have := Nat.mod_eq_zero_of_dvd hd
  have := hq.two_le
  omega

private theorem not_three_dvd_sigma {x : ℕ} (hx : Squarefree x)
    (hy : Squarefree (sigma 1 (x ^ 2))) : ¬ 3 ∣ sigma 1 (sigma 1 (x ^ 2)) := by
  rw [sigma_squarefree hy]
  intro h
  obtain ⟨q, hq, hqd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
  have qp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  rw [sigma_square_squarefree hx] at hd
  obtain ⟨p, _, hp⟩ := (qp.prime.dvd_finsetProd_iff _).mp hd
  have := cyclotomic_prime qp hp
  have := Nat.mod_eq_zero_of_dvd hqd
  omega

private theorem all_one_mod_three {x : ℕ} (hx : Squarefree x)
    (hy : Squarefree (sigma 1 (x ^ 2)))
    (he : sigma 1 (sigma 1 (x ^ 2)) = 2 * x * sigma 1 x) :
    ∀ p ∈ x.primeFactors, p % 3 = 1 := by
  have hn := not_three_dvd_sigma hx hy
  rw [he] at hn
  intro p hp
  have hnotx : ¬ 3 ∣ x := fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) _)
  have hnotp := fun (h : 3 ∣ p) => hnotx (h.trans (Nat.dvd_of_mem_primeFactors hp))
  have hp0 : p % 3 ≠ 0 := fun h => hnotp (Nat.dvd_of_mod_eq_zero h)
  have hp1 : ¬ 3 ∣ p + 1 := by
    intro h
    apply hn
    apply dvd_mul_of_dvd_right _ (2 * x)
    rw [sigma_squarefree hx]
    exact h.trans (dvd_prod_of_mem _ hp)
  have hmod : (p + 1) % 3 ≠ 0 := fun h => hp1 (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem prime_input {x : ℕ} (hx : Squarefree x) (hx1 : 1 < x)
    (hy : Squarefree (sigma 1 (x ^ 2))) (hres : ∀ p ∈ x.primeFactors, p % 3 = 1) : x.Prime := by
  have hnonempty := Nat.nonempty_primeFactors.mpr hx1
  obtain ⟨p, hp⟩ := hnonempty
  have hsingle : x.primeFactors = {p} := by
    ext q
    simp only [mem_singleton]
    constructor
    · intro hq
      by_contra hqp
      have dq : q ∈ x.primeFactors.erase p := mem_erase.mpr ⟨hqp, hq⟩
      have geom_dvd (a : ℕ) (ha : a % 3 = 1) : 3 ∣ a ^ 2 + a + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        simp only [Nat.add_mod, Nat.pow_mod a, ha, Nat.reducePow, Nat.reduceMod,
          Nat.reduceAdd]
      apply (Nat.squarefree_iff_prime_squarefree.mp hy 3 Nat.prime_three)
      rw [sigma_square_squarefree hx, ← mul_prod_erase _ _ hp]
      exact Nat.mul_dvd_mul (geom_dvd p (hres p hp))
        ((geom_dvd q (hres q hq)).trans (dvd_prod_of_mem _ dq))
    · rintro rfl
      exact hp
  have hpx : p = x := by simpa only [hsingle, prod_singleton] using Nat.prod_primeFactors_of_squarefree hx
  exact hpx ▸ Nat.prime_of_mem_primeFactors hp

private theorem two_factors_too_large {p q t : ℕ} (hp : p.Prime) (hpo : Odd p) (hp5 : 5 ≤ p)
    (hqt : p ^ 2 + p + 1 = q * t) (hq : p ∣ q + 1) : False := by
  have hodd : Odd (q * t) := hqt ▸ ((hpo.pow.add_odd hpo).add_odd odd_one)
  obtain ⟨hqo, hto⟩ := Nat.odd_mul.mp hodd
  let : Fact p.Prime := ⟨hp⟩
  have hqz : (q : ZMod p) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hq
    push_cast at h
    linear_combination h
  have ht : p ∣ t + 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hqt
    push_cast at h
    rw [ZMod.natCast_self, hqz] at h
    have hz : ((t + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have lower {w : ℕ} (ho : Odd w) (hd : p ∣ w + 1) : 2 * p - 1 ≤ w := by
    obtain ⟨k, hk⟩ := hd
    have hke : Even k := by
      have hEven : Even (p * k) := hk ▸ ho.add_odd odd_one
      by_contra h
      exact (Nat.not_even_iff_odd.mpr (hpo.mul (Nat.not_even_iff_odd.mp h))) hEven
    have hk2 : 2 ≤ k := by have := Nat.even_iff.mp hke; by_contra! h; interval_cases k <;> simp_all
    have := Nat.mul_le_mul_left p hk2
    omega
  have hb : (2*p-1)*(2*p-1) ≤ q*t := Nat.mul_le_mul (lower hqo hq) (lower hto ht)
  have hbig := Nat.mul_le_mul_left p hp5
  zify [show 1 ≤ 2*p by omega] at hb hqt hbig
  nlinarith

private theorem no_two_squarefree {x : ℕ} (hx : Odd x) (hx1 : 1 < x) (hs : Squarefree x)
    (hy : Squarefree (sigma 1 (x ^ 2))) : sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x := by
  intro he
  have hres := all_one_mod_three hs hy he
  have hp := prime_input hs hx1 hy hres
  have hx3 := hres x (Nat.mem_primeFactors.mpr ⟨hp, dvd_refl _, hs.ne_zero⟩)
  have hx5 : 5 ≤ x := by have := Nat.odd_iff.mp hx; omega
  have hdiv : x ∣ sigma 1 (sigma 1 (x ^ 2)) := he ▸
    dvd_mul_of_dvd_left (dvd_mul_left x 2) _
  rw [sigma_squarefree hy] at hdiv
  obtain ⟨q, hq, hqd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have hqy := Nat.dvd_of_mem_primeFactors hq
  rw [sigma_one_apply_prime_pow hp] at hqy
  have hpoly : x ^ 2 + x + 1 = ∑ i ∈ range (2 + 1), x ^ i := by
    simp [sum_range_succ, Nat.add_comm]
    ring
  rw [← hpoly] at hqy
  obtain ⟨t, ht⟩ := hqy
  exact two_factors_too_large hp hx hx5 ht hqd

/-- The nonsquare input itself has a repeated prime factor. -/
def H1 : Prop := ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ Squarefree x →
  ¬ IsSquare (sigma 1 (x ^ 2)) → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
  sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

/-- The input is squarefree and its inner divisor sum has a repeated prime factor. -/
def H2 : Prop := ∀ x : ℕ, Odd x → 1 < x → Squarefree x → ¬ Squarefree (sigma 1 (x ^ 2)) →
  ¬ IsSquare (sigma 1 (x ^ 2)) → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
  sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

theorem main : H1 → H2 → OMA.R_mo_370047_R1.H2 := by
  intro repeated inner x hx hx1 hnonsquare hy hdef
  by_cases hs : Squarefree x
  · by_cases hys : Squarefree (sigma 1 (x ^ 2))
    · exact no_two_squarefree hx hx1 hs hys
    · exact inner x hx hx1 hs hys hy hdef
  · exact repeated x hx hx1 hnonsquare hs hy hdef

end OMA.R_mo_370047_R1_H2_R1
