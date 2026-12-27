import OMAReductions.R_oeis_a064591_R1_H1_R2_H3_R1
import Mathlib

-- Reduction oeis-a064591.R1.H1.R2.H3.R1.H1.R1
-- Credit: @justinehler

/-
# Reduction `oeis-a064591.R1.H1.R2.H3.R1.H1.R1`

Substantive odd-perfect-number reduction for `p ≤ 300`, `p ≡ 1 (mod 4)`, `a ≡ 1 (mod 4)`, `a ≥ 5`:

1. **Unconditional factor & abundancy constraints** (for all `p ≡ 1 (4)`, `a ≡ 1 (4)`, `a ≥ 5`):
   * `(p + 1) / 2 ∣ s ^ 2` (from `(p + 1) ∣ ∑ i ∈ range (a + 1), p ^ i` and `Coprime ((p + 1) / 2) (2 * p ^ a)`);
   * `2 * (p - 1) * s ^ 2 < p * σ(s ^ 2)` (from `σ(p ^ a) / p ^ a < p / (p - 1)`);
   * `2 ≤ s.primeFactors.card` (since `s = q ^ k` gives `σ(s ^ 2) / s ^ 2 < q / (q - 1) ≤ 3 / 2`,
     and `(5 / 4) * (3 / 2) = 15 / 8 < 2`).
2. **Exact elimination of 8 primes for `a = 5`**: for each
   `p ∈ {5, 29, 89, 101, 109, 149, 229, 269}`, every odd prime divisor `q ∣ σ(p ^ 5)` must
   divide `s`, forcing `σ(p ^ 5) * ∏ (q ^ 2 + q + 1) ≤ 2 * p ^ 5 * ∏ q ^ 2`, which fails
   strictly by direct arithmetic (abundancy > 2).
3. **Structural split**:
   * `H1` (`a = 5`, remaining 21 primes `p ≤ 300`, `p ∉ {5, 29, 89, 101, 109, 149, 229, 269}`),
     carrying `(p + 1) / 2 ∣ s ^ 2`, `2 * (p - 1) * s ^ 2 < p * σ(s ^ 2)`, and `2 ≤ ω(s)`.
   * `H2` (`a ≥ 9`, `a ≡ 1 (mod 4)`, `p ≤ 300`), carrying the same strengthened constraints.
-/

namespace OMA.R_oeis_a064591_R1_H1_R2_H3_R1_H1_R1

open scoped BigOperators

-- ============================================================================
-- Section 1: Basic divisor-sum helpers
-- ============================================================================

private lemma sigma_prime_pow_eq (q k : ℕ) (hq : q.Prime) :
    (Nat.divisors (q ^ k)).sum id = ∑ i ∈ Finset.range (k + 1), q ^ i := by
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  simp

private lemma sigma_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    (Nat.divisors (m * n)).sum id = (Nat.divisors m).sum id * (Nat.divisors n).sum id := by
  have heq : ∀ x, (Nat.divisors x).sum id = ArithmeticFunction.sigma 1 x := fun x => by
    simp [ArithmeticFunction.sigma_apply]
  rw [heq, heq, heq]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_geom_lt {p a : ℕ} (hp : 2 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range (a + 1), p ^ i) < p * p ^ a := by
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (a + 1), p ^ i) + 1 = p ^ (a + 1) := by
    induction a with
    | zero => simp; omega
    | succ a ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
      have hstep : p ^ (a + 1) + (p - 1) * p ^ (a + 1) = p * p ^ (a + 1) := by
        calc p ^ (a + 1) + (p - 1) * p ^ (a + 1)
            = (1 + (p - 1)) * p ^ (a + 1) := by ring
          _ = p * p ^ (a + 1) := by rw [show 1 + (p - 1) = p by omega]
      rw [hstep, ← pow_succ']
  rw [pow_succ'] at hgeom
  omega

-- Multi-prime abundancy product lower bound:
-- for any finset S of distinct primes dividing s,
-- (∏ q ∈ S, (q^2 + q + 1)) * s^2 ≤ (∏ q ∈ S, q^2) * σ(s^2)
private lemma abundancy_prod_bound {s : ℕ} (hs : 0 < s) (S : Finset ℕ)
    (hprime : ∀ q ∈ S, q.Prime) (hdvd : ∀ q ∈ S, q ∣ s) :
    (∏ q ∈ S, (q ^ 2 + q + 1)) * s ^ 2 ≤ (∏ q ∈ S, q ^ 2) * (Nat.divisors (s ^ 2)).sum id := by
  have hdecomp : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → (∀ q ∈ T, q ∣ s) →
      ∃ t : ℕ, 0 < t ∧ (∀ q ∈ T, ¬ q ∣ t) ∧
        (∏ q ∈ T, (q ^ (2 * s.factorization q))) * t ^ 2 = s ^ 2 := by
    intro T
    induction T using Finset.cons_induction with
    | empty => intro _ _; exact ⟨s, hs, by simp, by simp⟩
    | cons p T hp_not ih =>
      intro hpr hd
      obtain ⟨t, ht_pos, ht_not, ht_eq⟩ := ih (fun q hq => hpr q (by simp [hq]))
        (fun q hq => hd q (by simp [hq]))
      have hp_pr := hpr p (by simp)
      have hp_dvd_s := hd p (by simp)
      have hp_not_T : ∀ q ∈ T, Nat.Coprime p q := fun q hq =>
        (Nat.coprime_primes hp_pr (hpr q (by simp [hq]))).mpr (fun heq => hp_not (heq ▸ hq))
      have hcop_prod : Nat.Coprime (p ^ (2 * s.factorization p))
          (∏ q ∈ T, q ^ (2 * s.factorization q)) :=
        Nat.Coprime.prod_right fun q hq => ((hp_not_T q hq).pow_left _).pow_right _
      have hp_dvd_t2 : p ^ (2 * s.factorization p) ∣ t ^ 2 := by
        have h1 : p ^ (2 * s.factorization p) ∣ s ^ 2 := by
          have := pow_dvd_pow_of_dvd (Nat.ordProj_dvd s p) 2
          rwa [← pow_mul, mul_comm (s.factorization p) 2] at this
        rw [← ht_eq] at h1
        exact hcop_prod.dvd_of_dvd_mul_left h1
      have hp_dvd_t : p ^ s.factorization p ∣ t := by
        have h1 : (p ^ s.factorization p) ^ 2 ∣ t ^ 2 := by
          rwa [← pow_mul, mul_comm (s.factorization p) 2]
        exact Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0) |>.mp h1
      let t' := t / p ^ s.factorization p
      have ht_split : t = p ^ s.factorization p * t' := (Nat.mul_div_cancel' hp_dvd_t).symm
      have ht'_pos : 0 < t' := by
        by_contra h0
        have ht'0 : t' = 0 := Nat.eq_zero_of_not_pos h0
        have ht0 : t = 0 := by
          change t = p ^ s.factorization p * t' at ht_split
          rw [ht'0, mul_zero] at ht_split
          exact ht_split
        exact ht_pos.ne' ht0
      have hnot_p_t' : ¬ p ∣ t' := by
        intro hpt'
        have h1 : p ^ (s.factorization p + 1) ∣ s := by
          have h2 : p ^ (s.factorization p + 1) ∣ t := by
            obtain ⟨w, hw⟩ := hpt'
            exact ⟨w, by rw [ht_split, hw, pow_succ]; ring⟩
          have h3 : (p ^ (s.factorization p + 1)) ^ 2 ∣ s ^ 2 := by
            rw [← ht_eq]
            exact (pow_dvd_pow_of_dvd h2 2).trans (dvd_mul_left _ _)
          exact Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0) |>.mp h3
        have hle := (hp_pr.pow_dvd_iff_le_factorization hs.ne').mp h1
        omega
      refine ⟨t', ht'_pos, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_cons.mp hq with rfl | hqT
        · exact hnot_p_t'
        · intro hqt'; exact ht_not q hqT (hqt'.trans ⟨p ^ s.factorization p, by rw [ht_split]; ring⟩)
      · rw [Finset.prod_cons, ← ht_eq, ht_split, mul_pow, ← pow_mul, mul_comm (s.factorization p) 2]
        ring
  obtain ⟨t, ht_pos, ht_not, hprod_eq⟩ := hdecomp S hprime hdvd
  have hsig_t : t ^ 2 ≤ (Nat.divisors (t ^ 2)).sum id :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos ht_pos 2).ne'⟩)
  have hsig_split : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → (∀ q ∈ T, ¬ q ∣ t) →
      (Nat.divisors ((∏ q ∈ T, q ^ (2 * s.factorization q)) * t ^ 2)).sum id =
        (∏ q ∈ T, (Nat.divisors (q ^ (2 * s.factorization q))).sum id) *
          (Nat.divisors (t ^ 2)).sum id := by
    intro T
    induction T using Finset.cons_induction with
    | empty => intro _ _; simp
    | cons p T hp_not ih =>
      intro hpr hnt
      have hp_pr := hpr p (by simp)
      have hcop1 : Nat.Coprime (p ^ (2 * s.factorization p))
          ((∏ q ∈ T, q ^ (2 * s.factorization q)) * t ^ 2) := by
        refine Nat.Coprime.mul_right ?_ (((hp_pr.coprime_iff_not_dvd.mpr (hnt p (by simp))).pow_left _).pow_right _)
        exact Nat.Coprime.prod_right fun q hq =>
          (((Nat.coprime_primes hp_pr (hpr q (by simp [hq]))).mpr
            (fun heq => hp_not (heq ▸ hq))).pow_left _).pow_right _
      rw [Finset.prod_cons, mul_assoc, sigma_mul_coprime hcop1,
        ih (fun q hq => hpr q (by simp [hq])) (fun q hq => hnt q (by simp [hq])),
        Finset.prod_cons, mul_assoc]
  rw [← hprod_eq, hsig_split S hprime ht_not]
  have hprod_le : (∏ q ∈ S, (q ^ 2 + q + 1) * q ^ (2 * s.factorization q)) ≤
      ∏ q ∈ S, q ^ 2 * (Nat.divisors (q ^ (2 * s.factorization q))).sum id := by
    refine Finset.prod_le_prod' fun q hq => ?_
    have hqp := hprime q hq
    have hqd := hdvd q hq
    have he : 1 ≤ s.factorization q := Nat.Prime.factorization_pos_of_dvd hqp hs.ne' hqd
    rw [sigma_prime_pow_eq q (2 * s.factorization q) hqp]
    have hsum : q ^ (2 * s.factorization q) + q ^ (2 * s.factorization q - 1) +
        q ^ (2 * s.factorization q - 2) ≤ ∑ i ∈ Finset.range (2 * s.factorization q + 1), q ^ i := by
      have hsub : {2 * s.factorization q, 2 * s.factorization q - 1, 2 * s.factorization q - 2} ⊆
          Finset.range (2 * s.factorization q + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; omega
      have h := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
      rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at h
      linarith
    have hp1 : q * q ^ (2 * s.factorization q - 1) = q ^ (2 * s.factorization q) := by
      conv_rhs => rw [show 2 * s.factorization q = (2 * s.factorization q - 1) + 1 by omega, pow_succ']
    have hp2 : q ^ 2 * q ^ (2 * s.factorization q - 2) = q ^ (2 * s.factorization q) := by
      conv_rhs => rw [show 2 * s.factorization q = (2 * s.factorization q - 2) + 2 by omega, pow_add]
      ring
    calc (q ^ 2 + q + 1) * q ^ (2 * s.factorization q)
        = q ^ 2 * q ^ (2 * s.factorization q) + q * (q * q ^ (2 * s.factorization q - 1)) +
            q ^ 2 * q ^ (2 * s.factorization q - 2) := by rw [hp1, hp2]; ring
      _ = q ^ 2 * (q ^ (2 * s.factorization q) + q ^ (2 * s.factorization q - 1) +
            q ^ (2 * s.factorization q - 2)) := by ring
      _ ≤ q ^ 2 * ∑ i ∈ Finset.range (2 * s.factorization q + 1), q ^ i := Nat.mul_le_mul_left _ hsum
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
  calc (∏ q ∈ S, (q ^ 2 + q + 1)) * ((∏ q ∈ S, q ^ (2 * s.factorization q)) * t ^ 2)
      = ((∏ q ∈ S, (q ^ 2 + q + 1)) * (∏ q ∈ S, q ^ (2 * s.factorization q))) * t ^ 2 := by ring
    _ ≤ ((∏ q ∈ S, q ^ 2) * (∏ q ∈ S, (Nat.divisors (q ^ (2 * s.factorization q))).sum id)) *
          (Nat.divisors (t ^ 2)).sum id := Nat.mul_le_mul hprod_le hsig_t
    _ = (∏ q ∈ S, q ^ 2) * ((∏ q ∈ S, (Nat.divisors (q ^ (2 * s.factorization q))).sum id) *
          (Nat.divisors (t ^ 2)).sum id) := by ring

-- ============================================================================
-- Section 2: Unconditional constraints (p+1)/2 ∣ s^2, abundancy, ω(s) ≥ 2
-- ============================================================================

private lemma half_succ_dvd_sq {p a s : ℕ} (_hp : p.Prime) (hpmod : p % 4 = 1) (hamod : a % 4 = 1)
    (heq : (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id =
      2 * (p ^ a * s ^ 2)) :
    (p + 1) / 2 ∣ s ^ 2 := by
  have heven : Even (a + 1) := by rw [Nat.even_iff]; omega
  obtain ⟨m, hm⟩ := heven
  have hfac : (p + 1) ∣ (Finset.range (a + 1)).sum (fun i => p ^ i) := by
    have hsum_eq : ∀ k : ℕ, (Finset.range (2 * k)).sum (fun i => p ^ i) =
        (1 + p) * (Finset.range k).sum (fun j => p ^ (2 * j)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, mul_add]
        have : p ^ (2 * k + 1) = p ^ (2 * k) * p := by rw [pow_succ]
        rw [this]; ring
    rw [show a + 1 = 2 * m by omega, hsum_eq m]
    exact ⟨(Finset.range m).sum (fun j => p ^ (2 * j)), by ring⟩
  have h2dvd : 2 ∣ p + 1 := by omega
  have hhalf_eq : 2 * ((p + 1) / 2) = p + 1 := Nat.mul_div_cancel' h2dvd
  have hodd_half : Odd ((p + 1) / 2) := Nat.odd_iff.mpr (by omega)
  have hhalf_dvd_rhs : (p + 1) / 2 ∣ p ^ a * s ^ 2 := by
    have h1 : p + 1 ∣ 2 * (p ^ a * s ^ 2) := hfac.trans ⟨(Nat.divisors (s ^ 2)).sum id, heq.symm⟩
    rw [← hhalf_eq] at h1
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h1
  have _ := hodd_half
  have hcop_p : Nat.Coprime ((p + 1) / 2) p := by
    have h1 : Nat.Coprime (p + 1) p := by simp [Nat.coprime_self_add_left]
    exact h1.coprime_dvd_left ⟨2, by linarith⟩
  exact (hcop_p.pow_right a).dvd_of_dvd_mul_left hhalf_dvd_rhs

private lemma omega_s_ge_two {p a s : ℕ} (hp : p.Prime) (hpmod : p % 4 = 1) (hs_odd : Odd s)
    (heq : (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id =
      2 * (p ^ a * s ^ 2)) :
    2 ≤ s.primeFactors.card := by
  have hs_pos : 0 < s := by
    obtain ⟨k, hk⟩ := hs_odd; omega
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hab : 2 * (p - 1) * s ^ 2 < p * (Nat.divisors (s ^ 2)).sum id := by
    have hlt := sigma_geom_lt (p := p) (a := a) hp.two_le
    have h1 : (p - 1) * (2 * (p ^ a * s ^ 2)) < p * p ^ a * (Nat.divisors (s ^ 2)).sum id := by
      have hpos_sig : 0 < (Nat.divisors (s ^ 2)).sum id :=
        Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx)
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hs_pos 2).ne'⟩⟩
      calc (p - 1) * (2 * (p ^ a * s ^ 2))
          = (p - 1) * ((Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id) := by rw [heq]
        _ = ((p - 1) * (Finset.range (a + 1)).sum (fun i => p ^ i)) * (Nat.divisors (s ^ 2)).sum id := by ring
        _ < (p * p ^ a) * (Nat.divisors (s ^ 2)).sum id := Nat.mul_lt_mul_of_pos_right hlt hpos_sig
        _ = p * p ^ a * (Nat.divisors (s ^ 2)).sum id := by ring
    exact Nat.lt_of_mul_lt_mul_left (show p ^ a * (2 * (p - 1) * s ^ 2) <
        p ^ a * (p * (Nat.divisors (s ^ 2)).sum id) by linarith)
  by_contra hlt2
  have hcases : s.primeFactors.card = 0 ∨ s.primeFactors.card = 1 := by omega
  rcases hcases with h0 | h1
  · have hs1 : s = 1 := by
      by_contra hne
      have hne' : s.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      have := Finset.card_pos.mpr hne'
      omega
    subst hs1
    simp at hab
    omega
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_mem : q ∈ s.primeFactors := by rw [hq_eq]; simp
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_odd : Odd q := hs_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
    let e := s.factorization q
    have hs_pow : s = q ^ e := by
      have h := Nat.prod_factorization_pow_eq_self hs_pos.ne'
      rw [Finsupp.prod, Nat.support_factorization, hq_eq, Finset.prod_singleton] at h
      exact h.symm
    have hq_lt : (q - 1) * (Nat.divisors (s ^ 2)).sum id < q * s ^ 2 := by
      rw [hs_pow, ← pow_mul, mul_comm e 2, sigma_prime_pow_eq q (2 * e) hq_pr]
      exact sigma_geom_lt hq_pr.two_le
    have hcomb : 2 * (p - 1) * (q - 1) * s ^ 2 < p * q * s ^ 2 := by
      have hmul1 := Nat.mul_lt_mul_of_pos_left hab (show 0 < q - 1 by omega)
      have hmul2 := Nat.mul_lt_mul_of_pos_left hq_lt hp.pos
      calc 2 * (p - 1) * (q - 1) * s ^ 2
          = (q - 1) * (2 * (p - 1) * s ^ 2) := by ring
        _ < (q - 1) * (p * (Nat.divisors (s ^ 2)).sum id) := hmul1
        _ = p * ((q - 1) * (Nat.divisors (s ^ 2)).sum id) := by ring
        _ < p * (q * s ^ 2) := hmul2
        _ = p * q * s ^ 2 := by ring
    have hfin := Nat.lt_of_mul_lt_mul_right hcomb
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hfin
    nlinarith

-- ============================================================================
-- Section 3: Eliminating 8 primes for a = 5 via abundancy product bound
-- ============================================================================

private lemma kill_a5_of_list {p s : ℕ} (hp : p.Prime) (hs_odd : Odd s) (hcop : Nat.Coprime p s)
    (heq : (Finset.range 6).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id =
      2 * (p ^ 5 * s ^ 2))
    (qs : List ℕ) (hnodup : qs.Nodup)
    (hpr : ∀ q ∈ qs, q.Prime ∧ 2 < q ∧ q ∣ (Finset.range 6).sum (fun i => p ^ i))
    (hgt : 2 * p ^ 5 * (qs.map (fun q => q ^ 2)).prod <
      (Finset.range 6).sum (fun i => p ^ i) * (qs.map (fun q => q ^ 2 + q + 1)).prod) :
    False := by
  have hs_pos : 0 < s := by obtain ⟨k, hk⟩ := hs_odd; omega
  have hsig_dvd : (Finset.range 6).sum (fun i => p ^ i) ∣ 2 * (p ^ 5 * s ^ 2) :=
    ⟨(Nat.divisors (s ^ 2)).sum id, heq.symm⟩
  have hdvd_s : ∀ q ∈ qs.toFinset, q ∣ s := by
    intro q hq
    have hqm := List.mem_toFinset.mp hq
    obtain ⟨hq_pr, hq_gt2, hq_div⟩ := hpr q hqm
    have h1 : q ∣ 2 * (p ^ 5 * s ^ 2) := hq_div.trans hsig_dvd
    have hcop2 : Nat.Coprime q 2 :=
      (hq_pr.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    have h2 : q ∣ p ^ 5 * s ^ 2 := hcop2.dvd_of_dvd_mul_left h1
    have hqp : q ≠ p := by
      intro hEq; subst hEq
      have hmod : (Finset.range 6).sum (fun i => q ^ i) % q = 1 := by
        simp [Finset.sum_range_succ, pow_succ]
        exact Nat.mod_eq_of_lt hq_pr.one_lt
      have h0 := Nat.mod_eq_zero_of_dvd hq_div
      omega
    have hcop_p : Nat.Coprime q (p ^ 5) :=
      ((Nat.coprime_primes hq_pr hp).mpr hqp).pow_right 5
    have _ := hcop
    exact hq_pr.dvd_of_dvd_pow (hcop_p.dvd_of_dvd_mul_left h2)
  have hab := abundancy_prod_bound hs_pos qs.toFinset
    (fun q hq => (hpr q (List.mem_toFinset.mp hq)).1) hdvd_s
  rw [List.prod_toFinset _ hnodup, List.prod_toFinset _ hnodup] at hab
  have hmul := Nat.mul_le_mul_left ((Finset.range 6).sum (fun i => p ^ i)) hab
  have hle : (Finset.range 6).sum (fun i => p ^ i) * (qs.map (fun q => q ^ 2 + q + 1)).prod * s ^ 2 ≤
      2 * p ^ 5 * (qs.map (fun q => q ^ 2)).prod * s ^ 2 := by
    calc (Finset.range 6).sum (fun i => p ^ i) * (qs.map (fun q => q ^ 2 + q + 1)).prod * s ^ 2
        = (Finset.range 6).sum (fun i => p ^ i) * ((qs.map (fun q => q ^ 2 + q + 1)).prod * s ^ 2) := by ring
      _ ≤ (Finset.range 6).sum (fun i => p ^ i) * ((qs.map (fun q => q ^ 2)).prod * (Nat.divisors (s ^ 2)).sum id) := hmul
      _ = (qs.map (fun q => q ^ 2)).prod * ((Finset.range 6).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id) := by ring
      _ = (qs.map (fun q => q ^ 2)).prod * (2 * (p ^ 5 * s ^ 2)) := by rw [heq]
      _ = 2 * p ^ 5 * (qs.map (fun q => q ^ 2)).prod * s ^ 2 := by ring
  have hfin := Nat.le_of_mul_le_mul_right hle (pow_pos hs_pos 2)
  omega

private lemma kill_a5_primes {p s : ℕ} (hp : p.Prime) (hs_odd : Odd s) (hcop : Nat.Coprime p s)
    (heq : (Finset.range 6).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id =
      2 * (p ^ 5 * s ^ 2))
    (hmem : p ∈ ([5, 29, 89, 101, 109, 149, 229, 269] : List ℕ)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 7, 31] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 5, 13, 67, 271] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 5, 7, 373, 8011] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 7, 13, 17, 37, 10303] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 5, 7, 11, 61, 193, 571] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 5, 7, 31, 103, 7351] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 5, 7, 23, 97, 181, 7459] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine kill_a5_of_list hp hs_odd hcop heq [3, 5, 7, 13, 37, 151, 3433] (by decide) ?_ (by norm_num)
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩

-- ============================================================================
-- Section 4: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Exponent `a = 5` with the 8 abundancy-eliminated primes
`{5, 29, 89, 101, 109, 149, 229, 269}` removed (21 primes remain), carrying
`(p + 1) / 2 ∣ s ^ 2`, `2 * (p - 1) * s ^ 2 < p * σ(s ^ 2)`, and `2 ≤ ω(s)`. -/
def H1 : Prop :=
  ∀ p s : ℕ, p ≤ 300 → Nat.Prime p → p % 4 = 1 →
    p ∉ ([5, 29, 89, 101, 109, 149, 229, 269] : List ℕ) →
    Odd s → Nat.Coprime p s →
    (p + 1) / 2 ∣ s ^ 2 →
    2 ≤ s.primeFactors.card →
    2 * (p - 1) * s ^ 2 < p * (Nat.divisors (s ^ 2)).sum id →
    (Finset.range 6).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id ≠
      2 * (p ^ 5 * s ^ 2)

/-- Higher exponent `a ≥ 9`, `a ≡ 1 (mod 4)`, `p ≤ 300`, carrying
`(p + 1) / 2 ∣ s ^ 2`, `2 * (p - 1) * s ^ 2 < p * σ(s ^ 2)`, and `2 ≤ ω(s)`. -/
def H2 : Prop :=
  ∀ p a s : ℕ, p ≤ 300 → Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 9 ≤ a →
    Odd s → Nat.Coprime p s →
    (p + 1) / 2 ∣ s ^ 2 →
    2 ≤ s.primeFactors.card →
    2 * (p - 1) * s ^ 2 < p * (Nat.divisors (s ^ 2)).sum id →
    (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id ≠
      2 * (p ^ a * s ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H1_R2_H3_R1.H1 := by
  intro h1 h2 p a s hp300 hp hpmod hamod ha5 hs_odd hcop heq
  have hs_pos : 0 < s := by obtain ⟨k, hk⟩ := hs_odd; omega
  have hhalf := half_succ_dvd_sq hp hpmod hamod heq
  have hcard := omega_s_ge_two hp hpmod hs_odd heq
  have hab : 2 * (p - 1) * s ^ 2 < p * (Nat.divisors (s ^ 2)).sum id := by
    have hlt := sigma_geom_lt (p := p) (a := a) hp.two_le
    have hpos_sig : 0 < (Nat.divisors (s ^ 2)).sum id :=
      Finset.sum_pos (fun x hx => Nat.pos_of_mem_divisors hx)
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hs_pos 2).ne'⟩⟩
    have h1' : (p - 1) * (2 * (p ^ a * s ^ 2)) < p * p ^ a * (Nat.divisors (s ^ 2)).sum id := by
      calc (p - 1) * (2 * (p ^ a * s ^ 2))
          = ((p - 1) * (Finset.range (a + 1)).sum (fun i => p ^ i)) *
              (Nat.divisors (s ^ 2)).sum id := by rw [← heq]; ring
        _ < (p * p ^ a) * (Nat.divisors (s ^ 2)).sum id := Nat.mul_lt_mul_of_pos_right hlt hpos_sig
        _ = p * p ^ a * (Nat.divisors (s ^ 2)).sum id := by ring
    exact Nat.lt_of_mul_lt_mul_left (show p ^ a * (2 * (p - 1) * s ^ 2) <
        p ^ a * (p * (Nat.divisors (s ^ 2)).sum id) by linarith)
  by_cases ha_eq5 : a = 5
  · subst ha_eq5
    by_cases hmem : p ∈ ([5, 29, 89, 101, 109, 149, 229, 269] : List ℕ)
    · exact kill_a5_primes hp hs_odd hcop heq hmem
    · exact h1 p s hp300 hp hpmod hmem hs_odd hcop hhalf hcard hab heq
  · have ha9 : 9 ≤ a := by omega
    exact h2 p a s hp300 hp hpmod hamod ha9 hs_odd hcop hhalf hcard hab heq

end OMA.R_oeis_a064591_R1_H1_R2_H3_R1_H1_R1
