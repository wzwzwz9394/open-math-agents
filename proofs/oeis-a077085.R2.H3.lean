import OMAReductions.R_oeis_a077085_R2

-- Step oeis-a077085.R2.H3: hypothesis H3 of reduction oeis-a077085.R2
-- Credit: @bdolan02
-- Labos Elemer, https://oeis.org/A077085. Statement by @gaudinfrederic.
-- Reduction by @Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/381418.
-- This concerns doubled odd integers, not whether an orbit reaches a fixed point.
-- For a fixed point, the odd part of the totient input must be a prime power.
-- Bound the sum of proper divisors to rule out all higher powers.

open ArithmeticFunction OMA.S_oeis_a077085

private lemma sigma_of_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = 1 + p := by
  rw [sigma_one_apply, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]

private lemma sigma_plus_phi (u : ℕ) (hu : 1 < u) :
    2 * u ≤ sigma 1 u + u.totient := by
  have hm : (∑ i ∈ u.properDivisors, i.totient) ≤ ∑ i ∈ u.properDivisors, i :=
    Finset.sum_le_sum fun i _ => i.totient_le
  have hs := Nat.sum_totient u
  rw [← Nat.cons_self_properDivisors (show u ≠ 0 by omega), Finset.sum_cons] at hs
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma odd_half_tot {u n : ℕ} (hu : Odd u) (hn : 4 < n)
    (e : n.totient = 2 * u) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ p ^ k * (p - 1) = 2 * u ∧
      (n = p ^ k * p ∨ n = 2 * (p ^ k * p)) := by
  obtain h | ⟨p,hp,hd,ho⟩ := Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt (show 2 < n by omega)
  · obtain ⟨a, ha⟩ := h
    rw [show n = 2 * (2 * a) by omega, Nat.totient_two_mul_of_even (even_two_mul a)] at e
    obtain ⟨b,hb⟩ := Nat.totient_even (show 2 < 2 * a by omega)
    obtain ⟨c,hc⟩ := hu
    omega
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
  cases k with
  | zero => simp only [pow_zero, one_mul] at hkm; exact (hm (hkm ▸ hd)).elim
  | succ k =>
    have hpp : 2 < p := by have := hp.two_le; obtain ⟨a,ha⟩ := ho; omega
    have hcp : Nat.Coprime (p ^ (k + 1)) m :=
      (hp.coprime_iff_not_dvd.mpr hm).pow_left _
    rw [hkm, Nat.totient_mul hcp] at e
    have hsmall : m ≤ 2 := by
      by_contra! h
      obtain ⟨a,ha⟩ := Nat.totient_even h
      obtain ⟨b,hb⟩ := Nat.totient_even (show 2 < p^(k+1) from
        hpp.trans_le (Nat.le_self_pow (by omega) p))
      obtain ⟨c,hc⟩ := hu
      rw [ha,hb] at e
      have eq : 4 * (a*b) = 2 * (2*c+1) := by nlinarith
      omega
    have hm0 : m ≠ 0 := by intro he; simp [he] at hm
    rw [Nat.totient_eq_one_iff.mpr (show m = 1 ∨ m = 2 by omega), mul_one,
        Nat.totient_prime_pow_succ hp] at e
    refine ⟨p,k,hp,ho,e,?_⟩
    rw [pow_succ] at hkm
    rcases (show m = 1 ∨ m = 2 by omega) with h|h
    · left; simpa [h] using hkm
    · right; rw [hkm, h, mul_comm _ 2]

private lemma trigeom (k : ℕ) : 2 * sigma 1 (3 ^ k) < 3 * 3 ^ k := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem OMA.solution : OMA.R_oeis_a077085_R2.H3 := by
  intro u hu ho
  unfold f
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.mpr ho),
    Nat.totient_two_mul_of_odd ho, sigma_of_prime Nat.prime_two]
  change (3 * sigma 1 u + u.totient).totient = 2 * u ↔ _
  constructor
  · intro h
    have hl := sigma_plus_phi u hu
    have ht := Nat.totient_lt u hu
    obtain ⟨p,k,hp,hop,he,hn⟩ := odd_half_tot ho (by omega) h
    obtain ⟨r, hr⟩ := hop
    have hp2 := hp.two_le
    have ee : u = p^k * r := by
      rw [show p - 1 = r + r by omega, mul_add] at he
      omega
    have ep : p ^ k * p = 2 * u + p ^ k := by
      conv_lhs => arg 2; rw [hr]
      rw [mul_add, mul_one, mul_left_comm (p^k) 2, ← ee]
    have d : p ^ k ∣ u := ⟨r, ee⟩
    have le := Nat.le_of_dvd (show 0 < u by omega) d
    have en : 3 * sigma 1 u + u.totient = 2 * (p ^ k * p) := by omega
    have lt : p ^ k < u := by
      by_contra! hge
      have eu : u = p ^ k := by omega
      have hp3 : p = 3 := Nat.eq_of_mul_eq_mul_left (show 0 < p ^ k by omega) (by omega)
      have g := trigeom k
      rw [hp3] at eu
      rw [← eu] at g
      omega
    have hsum : (∑ i ∈ u.properDivisors, i) ≤ p^k := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at en hl
      omega
    have one : p^k = 1 := by
      by_contra neq
      have hsub : ({1, p^k} : Finset ℕ) ⊆ u.properDivisors := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Nat.one_mem_properDivisors_iff_one_lt.mpr hu, Nat.mem_properDivisors.mpr ⟨d,lt⟩⟩
      have hlower := Finset.sum_le_sum_of_subset hsub (f := fun i => i)
      rw [Finset.sum_pair (Ne.symm neq)] at hlower
      omega
    rw [one, one_mul] at ep
    rw [one] at hsum
    have low : 1 ≤ ∑ i ∈ u.properDivisors, i :=
      Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i)
        (Nat.one_mem_properDivisors_iff_one_lt.mpr hu)
    exact ⟨Nat.sum_properDivisors_eq_one_iff_prime.mp (by omega), ep ▸ hp⟩
  · rintro ⟨hp,hq⟩
    rw [sigma_of_prime hp, Nat.totient_prime hp,
        show 3 * (1 + u) + (u - 1) = 2 * (2 * u + 1) by omega,
        Nat.totient_two_mul_of_odd (by exact ⟨u,by omega⟩), Nat.totient_prime hq]
    omega
