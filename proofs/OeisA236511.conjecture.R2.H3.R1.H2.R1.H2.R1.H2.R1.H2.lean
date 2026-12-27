import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @Pampasgras

/-! Elementary Selberg upper-bound sieve proof of the short-interval Chebyshev bound:
    for all N >= 2^72, sum_{n = N+1}^{N + N/30} Lambda(n) <= (8/100) * N.

    1. Set H = N / 30, L = Nat.log 2 H >= 67, k = (47 * L) / 100 >= 31, and z = 2^k.
    2. Over D = {d in [1, z] | Squarefree d}, define S = sum_{m in D} 1 / phi(m) and
       Selberg weights lam(d) = (mu(d) * d / S) * sum_{m in D, d | m} 1 / phi(m).
    3. We prove lam(1) = 1, the diagonalized quadratic form identity
       sum_{d1, d2 in D} lam(d1) * lam(d2) / lcm(d1, d2) = 1 / S (via gcd * lcm = d1 * d2
       and sum_{m | g} phi(m) = g plus Mobius inversion), and the interval remainder bound
       sum_{d in D} |lam(d)| <= (9/2) * z / S (via prod_{p <= z} (1 + 2/(p*(p-1))) <= 9/2).
    4. Unique radical factorization gives S >= sum_{n=1}^z 1/n >= log z + 47/100.
    5. Combining pi(N+H) - pi(N) <= H / S + ((9/2) * z / S)^2 with Chebyshev.psi_sub_theta_le
       for prime powers yields psi(N+H) - psi(N) <= (8/100) * N for all N >= 2^72. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace OeisA236511SelbergH2

private lemma harmonic_lower (z : ℕ) (hz : 4 ≤ z) :
    Real.log ((z : ℝ) + 1) + (47 / 100 : ℝ) ≤ ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z, hz using Nat.le_induction with
  | base =>
    have hsum : ∑ n ∈ Icc (1 : ℕ) 4, (1 : ℝ) / (n : ℝ) = 25 / 12 := by
      have : Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
      rw [this]
      norm_num
    rw [hsum]
    have hlog5 : Real.log (5 : ℝ) ≤ 161 / 100 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
      rw [Real.log_div (by norm_num) (by norm_num),
        show (125 : ℝ) = (5 : ℝ) ^ 3 by norm_num,
        show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num,
        Real.log_pow, Real.log_pow] at h1
      have hlog2 := Real.log_two_lt_d9
      norm_num at h1
      linarith
    have hcast : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
    rw [hcast]
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
    rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
    have hsub : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    rw [hsub] at hlog
    push_cast
    have hcast2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hcast2]
    linarith

private lemma geom_inv_pow_sum_le (p K : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Icc 1 K, (1 : ℝ) / ((p : ℝ) ^ e) ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hclosed : ∑ e ∈ Icc 1 K, (1 : ℝ) / ((p : ℝ) ^ e) =
      (1 - (1 : ℝ) / ((p : ℝ) ^ K)) / ((p : ℝ) - 1) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
      have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_ne
      field_simp
      ring
  rw [hclosed]
  have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ K) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hp1_pos.le

private lemma totient_eq_prod_sub_one_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  have htot : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_prime : p.Prime := hs_prime p hp
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
      rw [Nat.totient_mul hcop, Nat.totient_prime ha_prime, ih hs_prime]
  exact htot m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma harmonic_le_sum_inv_totient (z : ℕ) :
    ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      ∑ m ∈ (Icc 1 z).filter Squarefree, (1 : ℝ) / (m.totient : ℝ) := by
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ Icc 1 z, rad n ∈ (Icc 1 z).filter Squarefree := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnz : n ≤ z := (Finset.mem_Icc.mp hn).2
    have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_pos : 1 ≤ rad n := Nat.pos_of_dvd_of_pos hrad_dvd (by omega)
    have hrad_le : rad n ≤ z := le_trans (Nat.le_of_dvd (by omega) hrad_dvd) hnz
    have hrad_sqf : Squarefree (rad n) := by
      have hsq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha_p := hs a (Finset.mem_insert_self a s)
          have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun h => ha (h ▸ hp))
          exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩
      exact hsq n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sqf⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2
  have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  set F : Finset (m.primeFactors → ℕ) :=
    Fintype.piFinset (fun _ : m.primeFactors => Icc 1 z)
  have hprod_sum :
      ∏ p ∈ m.primeFactors, ∑ e ∈ Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ e) =
      ∑ f ∈ F, ∏ p : m.primeFactors, (1 : ℝ) / (((p : ℕ) : ℝ) ^ (f p)) := by
    rw [← Finset.prod_coe_sort m.primeFactors, Finset.prod_univ_sum]
  have hfiber_le :
      ∑ n ∈ (Icc 1 z).filter (fun n => rad n = m), (1 : ℝ) / (n : ℝ) ≤
      ∑ f ∈ F, ∏ p : m.primeFactors, (1 : ℝ) / (((p : ℕ) : ℝ) ^ (f p)) := by
    let g : ℕ → (m.primeFactors → ℕ) := fun n p => n.factorization (p : ℕ)
    have hpf_eq : ∀ n ∈ (Icc 1 z).filter (fun n => rad n = m), n.primeFactors = m.primeFactors := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      rw [← hn.2]
      ext q
      simp only [Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩
        exact ⟨hq, Finset.dvd_prod_of_mem _ hq_mem,
          (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'⟩
      · rintro ⟨hq, hdvd, _⟩
        have hq_mem : q ∈ n.primeFactors := by
          by_contra hnot
          have hcop : Nat.Coprime q (rad n) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hq (Nat.prime_of_mem_primeFactors hp)).mpr
                (fun h => hnot (h ▸ hp))
          exact hq.coprime_iff_not_dvd.mp hcop hdvd
        exact ⟨hq, Nat.dvd_of_mem_primeFactors hq_mem, hn0⟩
    have hg_maps : ((Icc 1 z).filter (fun n => rad n = m)).image g ⊆ F := by
      intro f hf
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
      have hpf := hpf_eq n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      rw [Fintype.mem_piFinset]
      intro p
      have hp_mem : (p : ℕ) ∈ n.primeFactors := hpf.symm ▸ p.2
      have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hfac_pos : 1 ≤ n.factorization (p : ℕ) := by
        have := Nat.Prime.factorization_pos_of_dvd hp_prime hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
        omega
      have hfac_le : n.factorization (p : ℕ) ≤ z := by
        have hpow_le : (p : ℕ) ^ n.factorization (p : ℕ) ≤ n :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n (p : ℕ))
        have h2 : n.factorization (p : ℕ) < 2 ^ n.factorization (p : ℕ) := Nat.lt_two_pow_self
        have h3 : 2 ^ n.factorization (p : ℕ) ≤ (p : ℕ) ^ n.factorization (p : ℕ) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        omega
      exact Finset.mem_Icc.mpr ⟨hfac_pos, hfac_le⟩
    have hg_inj : Set.InjOn g ((Icc 1 z).filter (fun n => rad n = m)) := by
      intro n1 hn1 n2 hn2 heq
      have hpf1 := hpf_eq n1 hn1
      have hpf2 := hpf_eq n2 hn2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      have hn1_0 : n1 ≠ 0 := by omega
      have hn2_0 : n2 ≠ 0 := by omega
      rw [← Nat.prod_factorization_pow_eq_self hn1_0, ← Nat.prod_factorization_pow_eq_self hn2_0]
      simp only [Finsupp.prod, Nat.support_factorization, hpf1, hpf2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congrFun heq ⟨p, hp⟩
      dsimp [g] at this
      rw [this]
    have hval :
        ∑ n ∈ (Icc 1 z).filter (fun n => rad n = m), (1 : ℝ) / (n : ℝ) =
        ∑ f ∈ ((Icc 1 z).filter (fun n => rad n = m)).image g,
          ∏ p : m.primeFactors, (1 : ℝ) / (((p : ℕ) : ℝ) ^ (f p)) := by
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hpf := hpf_eq n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hprod_eq : (n : ℝ) = ∏ p : m.primeFactors, (((p : ℕ) : ℝ) ^ (n.factorization (p : ℕ))) := by
        have hnat : n = ∏ p ∈ m.primeFactors, p ^ (n.factorization p) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
          simp only [Finsupp.prod, Nat.support_factorization, hpf]
        conv_lhs => rw [hnat]
        rw [Nat.cast_prod, ← Finset.prod_coe_sort m.primeFactors]
        simp only [Nat.cast_pow]
      rw [hprod_eq, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by simp [g, one_div]
    rw [hval]
    exact Finset.sum_le_sum_of_subset_of_nonneg hg_maps
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  calc
    ∑ n ∈ (Icc 1 z).filter (fun n => rad n = m), (1 : ℝ) / (n : ℝ)
      ≤ ∏ p ∈ m.primeFactors, ∑ e ∈ Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ e) := by
        rw [hprod_sum]; exact hfiber_le
    _ ≤ ∏ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
        intro p hp
        exact geom_inv_pow_sum_le p z (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (1 : ℝ) / (m.totient : ℝ) := by
        rw [totient_eq_prod_sub_one_of_squarefree hm_sqf, Nat.cast_prod, one_div,
          ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
        rw [Nat.cast_sub hp1, Nat.cast_one, one_div]

private lemma sum_inv_totient_lower (z : ℕ) (hz : 4 ≤ z) :
    Real.log ((z : ℝ) + 1) + (47 / 100 : ℝ) ≤
      ∑ m ∈ (Icc 1 z).filter Squarefree, (1 : ℝ) / (m.totient : ℝ) :=
  le_trans (harmonic_lower z hz) (harmonic_le_sum_inv_totient z)

private lemma prod_one_add_two_div_le (z : ℕ) :
    ∏ p ∈ (Icc 1 z).filter Nat.Prime, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 9 / 2 := by
  set P := (Icc 1 z).filter Nat.Prime
  set P5 := P.filter (fun p => 5 ≤ p)
  set P23 := P.filter (fun p => ¬ 5 ≤ p)
  have hsplit :
      ∏ p ∈ P, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
      (∏ p ∈ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) *
      (∏ p ∈ P5, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not P (fun p => 5 ≤ p) _).symm
  have hP23_sub : P23 ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    simp only [P23, P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 := hp.1.2.two_le
    have : p = 2 ∨ p = 3 := by
      have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp.1.2 (by decide)
      omega
    rcases this with rfl | rfl <;> simp
  have hP23_le : ∏ p ∈ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 8 / 3 := by
    have hge1 : ∀ p ∈ ({2, 3} : Finset ℕ), 1 ≤ 1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num
    have hmul :
        (∏ p ∈ ({2, 3} : Finset ℕ) \ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) *
        (∏ p ∈ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) =
        ∏ p ∈ ({2, 3} : Finset ℕ), (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
      Finset.prod_sdiff hP23_sub
    have hsdiff_ge1 : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) \ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, (1 : ℝ) ≤ 1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) →
          1 ≤ ∏ p ∈ s, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self a s))
            (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
      exact haux _ fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
    have hP23_nn : 0 ≤ ∏ p ∈ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
      Finset.prod_nonneg fun p hp => le_trans (by norm_num) (hge1 p (hP23_sub hp))
    have h23_val : ∏ p ∈ ({2, 3} : Finset ℕ), (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) = 8 / 3 := by
      norm_num
    nlinarith
  have htele : ∀ K : ℕ, ∑ n ∈ Icc 5 K, (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / 2 := by
    intro K
    by_cases hK : K < 5
    · have : Icc 5 K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      norm_num
    · push Not at hK
      have hexact : ∑ n ∈ Icc 5 K, (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
          1 / 2 - 2 / (K : ℝ) := by
        induction K, hK using Nat.le_induction with
        | base =>
          have : Icc 5 5 = {5} := by decide
          rw [this]
          norm_num
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
          have hm_sub : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
          push_cast
          rw [hm_sub]
          field_simp
          ring
      rw [hexact]
      have : (0 : ℝ) ≤ 2 / (K : ℝ) := by positivity
      linarith
  have hP5_le : ∏ p ∈ P5, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp (1 / 2) := by
    calc
      ∏ p ∈ P5, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∏ p ∈ P5, Real.exp ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
          · have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
            have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            have : (0 : ℝ) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              apply div_nonneg (by norm_num)
              nlinarith
            linarith
          · rw [add_comm]
            exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ P5, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ n ∈ Icc 5 z, (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
          apply Real.exp_le_exp.mpr
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro p hp
            simp only [P5, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨hp.2, hp.1.1.2⟩
          · intro n hn _
            have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            apply div_nonneg (by norm_num)
            nlinarith
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (htele z)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h1 : Real.exp 1 < (165 / 100 : ℝ) ^ 2 := by
      have := Real.exp_one_lt_d9
      linarith [show (2.7182818286 : ℝ) < (165 / 100 : ℝ) ^ 2 by norm_num]
    by_contra hgt
    push Not at hgt
    have : (165 / 100 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  rw [hsplit]
  have hP23_nonneg : 0 ≤ ∏ p ∈ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
    have : 0 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg (by norm_num) (by nlinarith)
    linarith
  have hP5_nonneg : 0 ≤ ∏ p ∈ P5, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have : 0 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg (by norm_num) (by nlinarith)
    linarith
  calc
    (∏ p ∈ P23, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) *
        (∏ p ∈ P5, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))))
      ≤ (8 / 3 : ℝ) * (165 / 100 : ℝ) :=
        mul_le_mul hP23_le (le_trans hP5_le hexp_half) hP5_nonneg (by norm_num)
    _ ≤ 9 / 2 := by norm_num

private lemma sum_divisors_div_totient_of_squarefree {m : ℕ} (hm : Squarefree m) :
    (∑ d ∈ m.divisors, (d : ℝ)) / (m.totient : ℝ) =
      ∑ d ∈ m.divisors, (2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hdiv_mul : ∀ a b : ℕ, (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
    intro a b
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists, mul_ne_zero_iff]
    constructor
    · rintro ⟨hdvd, ha0, hb0⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hdvd
      exact ⟨x, y, ⟨⟨hx, ha0⟩, ⟨hy, hb0⟩⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, ha0⟩, ⟨hy, hb0⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hx hy, ha0, hb0⟩
  have hdiv_eq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ d ∈ (∏ p ∈ s, p).divisors, (d : ℝ)) = ∏ p ∈ s, ((p : ℝ) + 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_p := hs a (Finset.mem_insert_self a s)
      have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun h => ha (h ▸ hp))
      rw [hdiv_mul a (∏ p ∈ s, p), Finset.sum_image]
      · rw [Finset.sum_product, ← ih hs_p]
        have hda : a.divisors = {1, a} := Nat.Prime.divisors ha_p
        rw [hda, Finset.sum_pair ha_p.ne_one.symm]
        simp only [Nat.cast_mul, ← Finset.mul_sum, Nat.cast_one]
        ring
      · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
        have h1c : Nat.Coprime x1 y2 :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1.1)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors h2.2)
        have h2c : Nat.Coprime x2 y1 :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2.1)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors h1.2)
        have hx : x1 = x2 := Nat.dvd_antisymm
          (h1c.dvd_of_dvd_mul_right ⟨y1, heq.symm⟩) (h2c.dvd_of_dvd_mul_right ⟨y2, heq⟩)
        have hy : y1 = y2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1.1)
          (by dsimp at heq; rw [← hx] at heq; exact heq)
        exact Prod.ext hx hy
  have hrhs_eq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ d ∈ (∏ p ∈ s, p).divisors, (2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ)) =
        ∏ p ∈ s, (1 + (2 : ℝ) / ((p : ℝ) - 1)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_p := hs a (Finset.mem_insert_self a s)
      have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun h => ha (h ▸ hp))
      rw [hdiv_mul a (∏ p ∈ s, p)]
      have hbij :
          ∑ d ∈ (a.divisors ×ˢ (∏ p ∈ s, p).divisors).image (fun x => x.1 * x.2),
            (2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) =
          (∑ x ∈ a.divisors, (2 : ℝ) ^ x.primeFactors.card / (x.totient : ℝ)) *
          (∑ y ∈ (∏ p ∈ s, p).divisors, (2 : ℝ) ^ y.primeFactors.card / (y.totient : ℝ)) := by
        rw [Finset.sum_image]
        · rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hx_dvd : x ∣ a := Nat.dvd_of_mem_divisors hx
          have hy_dvd : y ∣ ∏ p ∈ s, p := Nat.dvd_of_mem_divisors hy
          have hxy_cop : Nat.Coprime x y := hcop.coprime_dvd_left hx_dvd |>.coprime_dvd_right hy_dvd
          rw [Nat.totient_mul hxy_cop, Nat.cast_mul, hxy_cop.primeFactors_mul,
            Finset.card_union_of_disjoint hxy_cop.disjoint_primeFactors, pow_add, mul_div_mul_comm]
        · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
          have h1c : Nat.Coprime x1 y2 :=
            (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1.1)).coprime_dvd_right
              (Nat.dvd_of_mem_divisors h2.2)
          have h2c : Nat.Coprime x2 y1 :=
            (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2.1)).coprime_dvd_right
              (Nat.dvd_of_mem_divisors h1.2)
          have hx12 : x1 ∣ x2 := h1c.dvd_of_dvd_mul_right ⟨y1, heq.symm⟩
          have hx21 : x2 ∣ x1 := h2c.dvd_of_dvd_mul_right ⟨y2, heq⟩
          have hx : x1 = x2 := Nat.dvd_antisymm hx12 hx21
          have hx0 : 0 < x1 := Nat.pos_of_mem_divisors h1.1
          have hy : y1 = y2 := Nat.eq_of_mul_eq_mul_left hx0 (by dsimp at heq; rw [← hx] at heq; exact heq)
          exact Prod.ext hx hy
      rw [hbij, ih hs_p]
      congr 1
      have hda : a.divisors = {1, a} := Nat.Prime.divisors ha_p
      rw [hda, Finset.sum_pair ha_p.ne_one.symm, Nat.Prime.primeFactors ha_p, Finset.card_singleton,
        Nat.totient_prime ha_p, Nat.primeFactors_one, Finset.card_empty, Nat.totient_one,
        Nat.cast_sub ha_p.one_le]
      norm_num
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  have hpf : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hdiv_eq m.primeFactors hpf, hrhs_eq m.primeFactors hpf,
    totient_eq_prod_sub_one_of_squarefree (by rw [Nat.prod_primeFactors_of_squarefree hm]; exact hm),
    Nat.prod_primeFactors_of_squarefree hm, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub hp1, Nat.cast_one]
  field_simp [hp_sub]
  ring

private lemma sum_sqfree_two_pow_div_le (z : ℕ) :
    ∑ d ∈ (Icc 1 z).filter Squarefree, (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (d.totient : ℝ)) ≤
      9 / 2 := by
  set P := (Icc 1 z).filter Nat.Prime
  have hprod :
      ∏ p ∈ P, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ s ∈ P.powerset, ∏ p ∈ s, ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.prod_one_add]
  have hle :
      ∑ d ∈ (Icc 1 z).filter Squarefree, (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (d.totient : ℝ)) ≤
      ∑ s ∈ P.powerset, ∏ p ∈ s, ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hg_maps : ((Icc 1 z).filter Squarefree).image Nat.primeFactors ⊆ P.powerset := by
      intro s hs
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      rw [Finset.mem_powerset]
      intro p hp
      have hp_p := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hp_p.one_le, le_trans (Nat.le_of_dvd (by omega) hp_dvd) hd.1.2⟩, hp_p⟩
    have hg_inj : Set.InjOn Nat.primeFactors ((Icc 1 z).filter Squarefree) := by
      intro d1 hd1 d2 hd2 heq
      have h1 := (Finset.mem_filter.mp hd1).2
      have h2 := (Finset.mem_filter.mp hd2).2
      rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
    have hval :
        ∑ d ∈ (Icc 1 z).filter Squarefree, (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (d.totient : ℝ)) =
        ∑ s ∈ ((Icc 1 z).filter Squarefree).image Nat.primeFactors,
          ∏ p ∈ s, ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
      have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        rw [Nat.cast_prod]
      have htot_d : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        rw [totient_eq_prod_sub_one_of_squarefree hsq, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      rw [hprod_d, htot_d, ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_div_distrib]
    rw [hval]
    refine Finset.sum_le_sum_of_subset_of_nonneg hg_maps fun s hs _ => ?_
    refine Finset.prod_nonneg fun p hp => ?_
    have hp_mem := Finset.mem_powerset.mp hs hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.two_le
    exact div_nonneg (by norm_num) (by nlinarith)
  exact le_trans hle (by rw [← hprod]; exact prod_one_add_two_div_le z)

private lemma sum_sqfree_sigma_div_totient_le (z : ℕ) :
    ∑ m ∈ (Icc 1 z).filter Squarefree, (∑ d ∈ m.divisors, (d : ℝ)) / (m.totient : ℝ) ≤
      (9 / 2 : ℝ) * (z : ℝ) := by
  set D := (Icc 1 z).filter Squarefree
  have h1 :
      ∑ m ∈ D, (∑ d ∈ m.divisors, (d : ℝ)) / (m.totient : ℝ) =
      ∑ m ∈ D, ∑ d ∈ D, (if d ∣ m then (2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2
    have hm_le : m ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    rw [sum_divisors_div_totient_of_squarefree hm_sqf, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, D]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
        le_trans (Nat.le_of_dvd (by omega) hdvd) hm_le⟩,
        hm_sqf.squarefree_of_dvd hdvd⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ d ∈ D, ∑ m ∈ D, (if d ∣ m then (2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) else 0) ≤
      ∑ d ∈ D, ((z : ℝ) / (d : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ)) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcard : ((D.filter (fun m => d ∣ m)).card : ℝ) ≤ (z : ℝ) / (d : ℝ) := by
      have hsub : D.filter (fun m => d ∣ m) ⊆ (Icc 1 (z / d)).image (fun q => d * q) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, D] at hm
        rcases hm.2 with ⟨q, rfl⟩
        refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hq0
          have : q = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm.1.1.2)
      have hle_nat : (D.filter (fun m => d ∣ m)).card ≤ z / d := by
        calc
          (D.filter (fun m => d ∣ m)).card
            ≤ ((Icc 1 (z / d)).image (fun q => d * q)).card := Finset.card_le_card hsub
          _ ≤ (Icc 1 (z / d)).card := Finset.card_image_le
          _ = z / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
      rw [le_div_iff₀ hd_rpos]
      have : (D.filter (fun m => d ∣ m)).card * d ≤ z :=
        le_trans (Nat.mul_le_mul_right d hle_nat) (Nat.div_mul_le_self z d)
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    ∑ d ∈ D, ∑ m ∈ D, (if d ∣ m then (2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ) else 0)
      ≤ ∑ d ∈ D, ((z : ℝ) / (d : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (d.totient : ℝ)) := h2
    _ = (z : ℝ) * ∑ d ∈ D, (2 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (d.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (z : ℝ) * (9 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_sqfree_two_pow_div_le z) (Nat.cast_nonneg z)
    _ = (9 / 2 : ℝ) * (z : ℝ) := by ring

private lemma card_multiples_in_window (N H q : ℕ) (hq : 1 ≤ q) :
    |(((Icc (N + 1) (N + H)).filter (fun n => q ∣ n)).card : ℝ) - (H : ℝ) / (q : ℝ)| ≤ 1 := by
  have hbij : ((Icc (N + 1) (N + H)).filter (fun n => q ∣ n)).card =
      (Icc (N / q + 1) ((N + H) / q)).card := by
    symm
    refine Finset.card_bij (fun m _ => q * m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right q m⟩
      · have h1 : N < q * (N / q + 1) := by
          have := Nat.div_add_mod N q
          have := Nat.mod_lt N (by omega : 0 < q)
          nlinarith
        nlinarith
      · have := (Nat.le_div_iff_mul_le (by omega)).mp hm.2
        linarith
    · intro m1 _ m2 _ heq
      exact Nat.eq_of_mul_eq_mul_left (by omega) heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨m, rfl⟩
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · have : N / q < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn.1.2)
  rw [hbij, Nat.card_Icc]
  have hdiv_le : N / q ≤ (N + H) / q := Nat.div_le_div_right (by omega)
  have hcard : (N + H) / q + 1 - (N / q + 1) = (N + H) / q - N / q := by omega
  rw [hcard, Nat.cast_sub hdiv_le]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlo1 : q * (N / q) ≤ N := Nat.mul_div_le N q
  have hhi1 : N < q * (N / q + 1) := by
    have := Nat.div_add_mod N q; have := Nat.mod_lt N (by omega : 0 < q); nlinarith
  have hlo2 : q * ((N + H) / q) ≤ N + H := Nat.mul_div_le (N + H) q
  have hhi2 : N + H < q * ((N + H) / q + 1) := by
    have := Nat.div_add_mod (N + H) q; have := Nat.mod_lt (N + H) (by omega : 0 < q); nlinarith
  have hr1 : (q : ℝ) * ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo1
  have hr2 : (N : ℝ) < (q : ℝ) * (((N / q : ℕ) : ℝ) + 1) := by exact_mod_cast hhi1
  have hr3 : (q : ℝ) * (((N + H) / q : ℕ) : ℝ) ≤ (N : ℝ) + (H : ℝ) := by exact_mod_cast hlo2
  have hr4 : (N : ℝ) + (H : ℝ) < (q : ℝ) * ((((N + H) / q : ℕ) : ℝ) + 1) := by exact_mod_cast hhi2
  rw [abs_le]
  constructor
  · have : (H : ℝ) / (q : ℝ) ≤ (((N + H) / q : ℕ) : ℝ) - ((N / q : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hq_pos]
      nlinarith
    linarith
  · have : (((N + H) / q : ℕ) : ℝ) - ((N / q : ℕ) : ℝ) - 1 ≤ (H : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      nlinarith
    linarith

private lemma selberg_sieve_primes (N H z : ℕ) (hz : 4 ≤ z) (hzN : z ≤ N) :
    (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) ≤
      (H : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100) +
      ((9 / 2 : ℝ) * (z : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100)) ^ 2 := by
  set D := (Icc 1 z).filter Squarefree
  set S : ℝ := ∑ m ∈ D, (1 : ℝ) / (m.totient : ℝ)
  have hS_lo : Real.log ((z : ℝ) + 1) + 47 / 100 ≤ S := sum_inv_totient_lower z hz
  have hS_pos : 0 < S := by
    have hlog_pos : 0 ≤ Real.log ((z : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z])
    linarith
  let lam : ℕ → ℝ := fun d =>
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d : ℝ) / S *
      ∑ m ∈ D.filter (fun m => d ∣ m), (1 : ℝ) / (m.totient : ℝ)
  have hlam1 : lam 1 = 1 := by
    dsimp [lam]
    have hfilt : D.filter (fun m => 1 ∣ m) = D := by
      ext m; simp
    rw [hfilt, ArithmeticFunction.moebius_apply_one]
    simp only [Int.cast_one, Nat.cast_one, mul_one]
    have hS_ne : S ≠ 0 := hS_pos.ne'
    change 1 / S * S = 1
    field_simp
  have hpi_le_sq :
      (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) ≤
      ∑ n ∈ Icc (N + 1) (N + H), (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hp : n.Prime
    · rw [if_pos hp, Nat.cast_one]
      have hfilt : D.filter (fun d => d ∣ n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, D]
        constructor
        · rintro ⟨⟨⟨_, hdz⟩, _⟩, hdvd⟩
          rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
          · rfl
          · have := (Finset.mem_Icc.mp hn).1
            omega
        · rintro rfl
          exact ⟨⟨⟨by omega, by omega⟩, squarefree_one⟩, one_dvd n⟩
      rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
    · rw [if_neg hp]
      exact sq_nonneg _
  have hexpand :
      ∑ n ∈ Icc (N + 1) (N + H), (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Icc (N + 1) (N + H)).filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
    have h1 :
        ∑ n ∈ Icc (N + 1) (N + H), (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 =
        ∑ n ∈ Icc (N + 1) (N + H),
          ∑ d1 ∈ D, ∑ d2 ∈ D, (if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      by_cases h1 : d1 ∣ n
      · rw [if_pos h1]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        by_cases h2 : d2 ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun d2 _ => ?_
        have hnot : ¬ Nat.lcm d1 d2 ∣ n := fun h => h1 ((Nat.lcm_dvd_iff.mp h).1)
        rw [if_neg hnot]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err :
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Icc (N + 1) (N + H)).filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
      (H : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / ((Nat.lcm d1 d2 : ℕ) : ℝ)) +
      (∑ d ∈ D, |lam d|) ^ 2 := by
    have hsq_abs : (∑ d ∈ D, |lam d|) ^ 2 = ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => by rw [Finset.mul_sum]
    rw [hsq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d1 hd1 => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d2 hd2 => ?_
    have hd1_pos : 1 ≤ d1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1
    have hd2_pos : 1 ≤ d2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1
    have hlcm_pos : 1 ≤ Nat.lcm d1 d2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hrem := card_multiples_in_window N H (Nat.lcm d1 d2) hlcm_pos
    set c : ℝ := (((Icc (N + 1) (N + H)).filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ)
    set q : ℝ := (Nat.lcm d1 d2 : ℝ)
    have hdiff : lam d1 * lam d2 * (c - (H : ℝ) / q) ≤ |lam d1| * |lam d2| := by
      calc
        lam d1 * lam d2 * (c - (H : ℝ) / q)
          ≤ |lam d1 * lam d2 * (c - (H : ℝ) / q)| := le_abs_self _
        _ = |lam d1| * |lam d2| * |c - (H : ℝ) / q| := by rw [abs_mul, abs_mul]
        _ ≤ |lam d1| * |lam d2| * 1 :=
            mul_le_mul_of_nonneg_left hrem (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |lam d1| * |lam d2| := mul_one _
    have : (H : ℝ) * (lam d1 * lam d2 / q) = lam d1 * lam d2 * ((H : ℝ) / q) := by ring
    linarith
  have hdiag :
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / ((Nat.lcm d1 d2 : ℕ) : ℝ) = 1 / S := by
    have hstep1 :
        ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / ((Nat.lcm d1 d2 : ℕ) : ℝ) =
        ∑ m ∈ D, (m.totient : ℝ) * (∑ d ∈ D.filter (fun d => m ∣ d), lam d / (d : ℝ)) ^ 2 := by
      have hinner :
          ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / ((Nat.lcm d1 d2 : ℕ) : ℝ) =
          ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m ∈ D,
            (if m ∣ d1 ∧ m ∣ d2 then (m.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
             else 0) := by
        refine Finset.sum_congr rfl fun d1 hd1 => ?_
        refine Finset.sum_congr rfl fun d2 hd2 => ?_
        have hd1_pos : 1 ≤ d1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1
        have hd2_pos : 1 ≤ d2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1
        have hd1_sqf : Squarefree d1 := (Finset.mem_filter.mp hd1).2
        have hd1_le : d1 ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        have hgl : Nat.gcd d1 d2 * Nat.lcm d1 d2 = d1 * d2 := Nat.gcd_mul_lcm d1 d2
        have hg_sum : ∑ m ∈ (Nat.gcd d1 d2).divisors, (m.totient : ℝ) = (Nat.gcd d1 d2 : ℝ) := by
          exact_mod_cast Nat.sum_totient (Nat.gcd d1 d2)
        have hfilt_eq : D.filter (fun m => m ∣ d1 ∧ m ∣ d2) = (Nat.gcd d1 d2).divisors := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff, D]
          constructor
          · rintro ⟨_, h1, h2⟩
            exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left d2 (by omega)).ne'⟩
          · rintro ⟨⟨h1, h2⟩, _⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega),
              le_trans (Nat.le_of_dvd (by omega) h1) hd1_le⟩,
              hd1_sqf.squarefree_of_dvd h1⟩, h1, h2⟩
        rw [← Finset.sum_filter, hfilt_eq]
        have hfactor :
            ∑ m ∈ (Nat.gcd d1 d2).divisors,
              (m.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) =
            (∑ m ∈ (Nat.gcd d1 d2).divisors, (m.totient : ℝ)) *
              ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hfactor, hg_sum]
        have hd1_ne : (d1 : ℝ) ≠ 0 := by positivity
        have hd2_ne : (d2 : ℝ) ≠ 0 := by positivity
        have hlcm_ne : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
        have hgl_r : (Nat.gcd d1 d2 : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
          exact_mod_cast hgl
        field_simp
        linear_combination (lam d1 * lam d2) * hgl_r.symm
      rw [hinner]
      calc
        ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m ∈ D,
            (if m ∣ d1 ∧ m ∣ d2 then (m.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
             else 0)
          = ∑ d1 ∈ D, ∑ m ∈ D, ∑ d2 ∈ D,
              (if m ∣ d1 ∧ m ∣ d2 then (m.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
               else 0) := by
            refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
        _ = ∑ m ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
              (if m ∣ d1 ∧ m ∣ d2 then (m.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))
               else 0) := Finset.sum_comm
        _ = ∑ m ∈ D, (m.totient : ℝ) * (∑ d ∈ D.filter (fun d => m ∣ d), lam d / (d : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            simp_rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d1 _ => ?_
            by_cases h1 : m ∣ d1
            · rw [if_pos h1]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              by_cases h2 : m ∣ d2
              · simp [h1, h2]; ring
              · simp [h1, h2]
            · rw [if_neg h1]
              refine Finset.sum_eq_zero fun d2 _ => ?_
              simp [h1]
    have hy_val : ∀ k ∈ D,
        ∑ d ∈ D.filter (fun d => k ∣ d), lam d / (d : ℝ) =
          ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (S * (k.totient : ℝ)) := by
      intro k hk
      have hswap :
          ∑ d ∈ D.filter (fun d => k ∣ d), lam d / (d : ℝ) =
          (1 / S) * ∑ m ∈ D.filter (fun m => k ∣ m),
            ((1 : ℝ) / (m.totient : ℝ)) *
              ∑ d ∈ D.filter (fun d => k ∣ d ∧ d ∣ m), ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
        have h1 :
            ∑ d ∈ D.filter (fun d => k ∣ d), lam d / (d : ℝ) =
            ∑ d ∈ D.filter (fun d => k ∣ d), ∑ m ∈ D.filter (fun m => k ∣ m),
              (if d ∣ m then (1 / S) * ((1 : ℝ) / (m.totient : ℝ)) *
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
          have hkd : k ∣ d := (Finset.mem_filter.mp hd).2
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          have hlam_div : lam d / (d : ℝ) =
              ((1 / S) * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
                ∑ m ∈ D.filter (fun m => d ∣ m), (1 : ℝ) / (m.totient : ℝ) := by
            dsimp [lam]
            field_simp
          rw [hlam_div, Finset.mul_sum, ← Finset.sum_filter]
          have hfeq : (D.filter (fun m => k ∣ m)).filter (fun m => d ∣ m) =
              D.filter (fun m => d ∣ m) := by
            ext m
            simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, dvd_trans hkd h.2⟩, h.2⟩⟩
          rw [hfeq]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
        have hfeq : (D.filter (fun d => k ∣ d)).filter (fun d => d ∣ m) =
            D.filter (fun d => k ∣ d ∧ d ∣ m) := by
          ext d; simp [and_assoc]
        rw [hfeq]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [hswap]
      have hcollapse :
          ∑ m ∈ D.filter (fun m => k ∣ m),
            ((1 : ℝ) / (m.totient : ℝ)) *
              ∑ d ∈ D.filter (fun d => k ∣ d ∧ d ∣ m), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
          ((1 : ℝ) / (k.totient : ℝ)) * ((ArithmeticFunction.moebius k : ℤ) : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨hk, dvd_refl k⟩)]
        have hself : D.filter (fun d => k ∣ d ∧ d ∣ k) = {k} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => Nat.dvd_antisymm h.2.2 h.2.1,
            fun h => by subst h; exact ⟨hk, dvd_refl _, dvd_refl _⟩⟩
        rw [hself, Finset.sum_singleton]
        have hrest :
            ∑ m ∈ (D.filter (fun m => k ∣ m)).erase k,
              ((1 : ℝ) / (m.totient : ℝ)) *
                ∑ d ∈ D.filter (fun d => k ∣ d ∧ d ∣ m), ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hne : m ≠ k := (Finset.mem_erase.mp hm).1
          have hmD := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1
          have hkm : k ∣ m := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
          have hm_sqf : Squarefree m := (Finset.mem_filter.mp hmD).2
          have hm_le : m ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmD).1).2
          have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmD).1).1
          have hq_ne1 : m / k ≠ 1 := by
            intro h1
            have : k * (m / k) = m := Nat.mul_div_cancel' hkm
            rw [h1, mul_one] at this
            exact hne this.symm
          have hinner_zero :
              ∑ d ∈ D.filter (fun d => k ∣ d ∧ d ∣ m), ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 0 := by
            have hbij :
                ∑ d ∈ D.filter (fun d => k ∣ d ∧ d ∣ m), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
                ∑ t ∈ (m / k).divisors, ((ArithmeticFunction.moebius (k * t) : ℤ) : ℝ) := by
              symm
              refine Finset.sum_bij (fun t _ => k * t) ?_ ?_ ?_ ?_
              · intro t ht
                have ht_dvd : t ∣ m / k := Nat.dvd_of_mem_divisors ht
                have hkt_dvd : k * t ∣ m := by
                  have h1 : k * t ∣ k * (m / k) := mul_dvd_mul_left k ht_dvd
                  rwa [Nat.mul_div_cancel' hkm] at h1
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_dvd_of_pos hkt_dvd (by omega),
                   le_trans (Nat.le_of_dvd (by omega) hkt_dvd) hm_le⟩,
                  hm_sqf.squarefree_of_dvd hkt_dvd⟩, dvd_mul_right k t, hkt_dvd⟩
              · intro t1 _ t2 _ heq
                have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm (by omega)
                exact Nat.eq_of_mul_eq_mul_left hk_pos heq
              · intro d hd
                have hkd : k ∣ d := (Finset.mem_filter.mp hd).2.1
                have hdm : d ∣ m := (Finset.mem_filter.mp hd).2.2
                rcases hkd with ⟨t, rfl⟩
                have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm (by omega)
                refine ⟨t, Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd (by omega) hkm) hk_pos).ne'⟩, rfl⟩
                exact (Nat.dvd_div_iff_mul_dvd hkm).mpr hdm
              · intro _ _; rfl
            rw [hbij]
            have hcop_km : Nat.Coprime k (m / k) := by
              have hprod : k * (m / k) = m := Nat.mul_div_cancel' hkm
              rw [← hprod] at hm_sqf
              exact (Nat.squarefree_mul_iff.mp hm_sqf).1
            have hmul_mu :
                ∑ t ∈ (m / k).divisors, ((ArithmeticFunction.moebius (k * t) : ℤ) : ℝ) =
                ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
                  ∑ t ∈ (m / k).divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t ht => ?_
              have hcop_kt : Nat.Coprime k t := hcop_km.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
              rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_kt, Int.cast_mul]
            rw [hmul_mu]
            have hsum_mu : ∑ t ∈ (m / k).divisors, (ArithmeticFunction.moebius t : ℤ) = 0 := by
              have h := congrArg (fun f => f (m / k)) ArithmeticFunction.moebius_mul_coe_zeta
              simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
                ArithmeticFunction.zeta_apply] at h
              have hsum_eq :
                  ∑ x ∈ (m / k).divisorsAntidiagonal,
                    ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
                  ∑ t ∈ (m / k).divisors, (ArithmeticFunction.moebius t : ℤ) := by
                rw [Nat.sum_divisorsAntidiagonal
                  (fun a b => ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
                refine Finset.sum_congr rfl fun t ht => ?_
                have hdiv_ne : m / k / t ≠ 0 := by
                  have hq_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkm)
                    (Nat.pos_of_dvd_of_pos hkm (by omega))
                  have ht_le : t ≤ m / k := Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_divisors ht)
                  have ht_pos : 0 < t := Nat.pos_of_mem_divisors ht
                  exact (Nat.div_pos ht_le ht_pos).ne'
                rw [if_neg hdiv_ne, mul_one]
              rw [← hsum_eq]
              simpa [ArithmeticFunction.one_apply, hq_ne1] using h
            have hsum_mu_r : ∑ t ∈ (m / k).divisors, ((ArithmeticFunction.moebius t : ℤ) : ℝ) = 0 := by
              exact_mod_cast hsum_mu
            rw [hsum_mu_r, mul_zero]
          rw [hinner_zero, mul_zero]
        rw [hrest, add_zero]
      rw [hcollapse]
      ring
    rw [hstep1]
    have hsum_eq :
        ∑ m ∈ D, (m.totient : ℝ) * (∑ d ∈ D.filter (fun d => m ∣ d), lam d / (d : ℝ)) ^ 2 =
        (1 / S ^ 2) * ∑ m ∈ D, (1 : ℝ) / (m.totient : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hy_val m hm]
      have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have htot_ne : (m.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
      have hmu_sq : ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hm_sqf]
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hS_ne : S ≠ 0 := hS_pos.ne'
      field_simp
      rw [hmu_sq]
    rw [hsum_eq]
    change (1 / S ^ 2) * S = 1 / S
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp
  have hsum_abs_lam : ∑ d ∈ D, |lam d| ≤ (9 / 2 : ℝ) * (z : ℝ) / S := by
    have h1 :
        ∑ d ∈ D, |lam d| =
        (1 / S) * ∑ m ∈ D, (∑ d ∈ m.divisors, (d : ℝ)) / (m.totient : ℝ) := by
      have habs : ∀ d ∈ D, |lam d| =
          (1 / S) * ((d : ℝ) * ∑ m ∈ D.filter (fun m => d ∣ m), (1 : ℝ) / (m.totient : ℝ)) := by
        intro d hd
        dsimp [lam]
        have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2
        have hmu_abs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf]
          norm_cast
          simp
        have hsum_nonneg : 0 ≤ ∑ m ∈ D.filter (fun m => d ∣ m), (1 : ℝ) / (m.totient : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [abs_mul, abs_div, abs_mul, hmu_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg d),
          abs_of_pos hS_pos, abs_of_nonneg hsum_nonneg]
        ring
      rw [Finset.sum_congr rfl habs, ← Finset.mul_sum]
      congr 1
      have h2 :
          ∑ d ∈ D, (d : ℝ) * ∑ m ∈ D.filter (fun m => d ∣ m), (1 : ℝ) / (m.totient : ℝ) =
          ∑ d ∈ D, ∑ m ∈ D, (if d ∣ m then (d : ℝ) / (m.totient : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2
      have hm_le : m ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      rw [← Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, D]
      constructor
      · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hm_le⟩,
          hm_sqf.squarefree_of_dvd hdvd⟩, hdvd⟩
    rw [h1]
    have hsigma := sum_sqfree_sigma_div_totient_le z
    calc
      (1 / S) * ∑ m ∈ D, (∑ d ∈ m.divisors, (d : ℝ)) / (m.totient : ℝ)
        ≤ (1 / S) * ((9 / 2 : ℝ) * (z : ℝ)) :=
          mul_le_mul_of_nonneg_left hsigma (by positivity)
      _ = (9 / 2 : ℝ) * (z : ℝ) / S := by ring
  have hS_lo_pos : 0 < Real.log ((z : ℝ) + 1) + 47 / 100 := by
    have : 0 ≤ Real.log ((z : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z])
    linarith
  have hterm1 : (H : ℝ) / S ≤ (H : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg H) hS_lo_pos hS_lo
  have hterm2 : (∑ d ∈ D, |lam d|) ^ 2 ≤
      ((9 / 2 : ℝ) * (z : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100)) ^ 2 := by
    have h1 : ∑ d ∈ D, |lam d| ≤ (9 / 2 : ℝ) * (z : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100) :=
      le_trans hsum_abs_lam (div_le_div_of_nonneg_left (by positivity) hS_lo_pos hS_lo)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2
  have hcomb : (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) ≤
      (H : ℝ) * (1 / S) + (∑ d ∈ D, |lam d|) ^ 2 := by
    calc
      (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ)
        ≤ ∑ n ∈ Icc (N + 1) (N + H), (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 := hpi_le_sq
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
            (((Icc (N + 1) (N + H)).filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := hexpand
      _ ≤ (H : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / ((Nat.lcm d1 d2 : ℕ) : ℝ)) +
            (∑ d ∈ D, |lam d|) ^ 2 := hmain_err
      _ = (H : ℝ) * (1 / S) + (∑ d ∈ D, |lam d|) ^ 2 := by rw [hdiag]
  rw [mul_one_div] at hcomb
  linarith

theorem H2_proved : ∀ N : ℕ, 2 ^ 72 ≤ N →
    ∑ n ∈ Finset.Icc (N + 1) (N + N / 30), ArithmeticFunction.vonMangoldt n ≤ (8 / 100 : ℝ) * N := by
  intro N hN72
  set H : ℕ := N / 30
  have hH67 : 2 ^ 67 ≤ H := by
    have hdiv : 2 ^ 67 ≤ 2 ^ 72 / 30 := by decide
    dsimp [H]; omega
  set L : ℕ := Nat.log 2 H
  have hL67 : 67 ≤ L := Nat.le_log_of_pow_le (by decide) hH67
  have h2L_le : 2 ^ L ≤ H := Nat.pow_log_le_self 2 (by omega)
  have hH_lt : H < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) H
  set k : ℕ := 47 * L / 100
  have hk31 : 31 ≤ k := by dsimp [k]; omega
  have h2k5 : 2 * k + 5 ≤ L := by dsimp [k]; omega
  set z : ℕ := 2 ^ k
  have hz4 : 4 ≤ z := le_trans (by decide : 4 ≤ 2 ^ 31) (Nat.pow_le_pow_right (by decide) hk31)
  have hzN : z ≤ N := by
    have hzH : z ≤ H := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2L_le
    dsimp [H] at hzH; omega
  have hpi := selberg_sieve_primes N H z hz4 hzN
  have hNH_pos : (0 : ℝ) < ((N + H : ℕ) : ℝ) := by positivity
  have hNH_ge1 : (1 : ℝ) ≤ ((N + H : ℕ) : ℝ) := by
    have : 1 ≤ N + H := by omega
    exact_mod_cast this
  -- Split von Mangoldt sum into primes and non-primes
  have hsplit_vm :
      ∑ n ∈ Icc (N + 1) (N + H), Λ n =
      ∑ n ∈ (Icc (N + 1) (N + H)).filter Nat.Prime, Λ n +
      ∑ n ∈ (Icc (N + 1) (N + H)).filter (fun n => ¬ n.Prime), Λ n :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hprimes_le :
      ∑ n ∈ (Icc (N + 1) (N + H)).filter Nat.Prime, Λ n ≤
      (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) * Real.log ((N + H : ℕ) : ℝ) := by
    calc
      ∑ n ∈ (Icc (N + 1) (N + H)).filter Nat.Prime, Λ n
        ≤ ∑ _n ∈ (Icc (N + 1) (N + H)).filter Nat.Prime, Real.log ((N + H : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_mem := Finset.mem_filter.mp hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_mem.2]
          exact Real.log_le_log (by exact_mod_cast hp_mem.2.pos)
            (by exact_mod_cast (Finset.mem_Icc.mp hp_mem.1).2)
      _ = (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) * Real.log ((N + H : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hnonprimes_le :
      ∑ n ∈ (Icc (N + 1) (N + H)).filter (fun n => ¬ n.Prime), Λ n ≤
      2 * Real.sqrt ((N + H : ℕ) : ℝ) * Real.log ((N + H : ℕ) : ℝ) := by
    have hsub :
        (Icc (N + 1) (N + H)).filter (fun n => ¬ n.Prime) ⊆
        (Ioc 0 ⌊((N + H : ℕ) : ℝ)⌋₊).filter (fun n => ¬ n.Prime) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => Λ n) hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime ((N + H : ℕ) : ℝ)] at h1
    exact le_trans h1 (Chebyshev.psi_sub_theta_le hNH_ge1)
  -- Elementary log bounds
  have hlog2_lo : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogNH_le : Real.log ((N + H : ℕ) : ℝ) ≤ ((L : ℝ) + 6) * Real.log 2 := by
    have hNH_lt : N + H < 2 ^ (L + 6) := by
      have h1 : N + H ≤ 31 * H + 30 := by dsimp [H]; omega
      have h2 : 31 * H + 30 < 32 * 2 ^ (L + 1) := by
        have : 30 < 2 ^ (L + 1) := lt_of_lt_of_le (by decide : 30 < 2 ^ 67) (le_trans hH67 (by omega))
        omega
      have h3 : 32 * 2 ^ (L + 1) = 2 ^ (L + 6) := by ring
      omega
    have h1 : Real.log ((N + H : ℕ) : ℝ) ≤ Real.log ((2 ^ (L + 6) : ℕ) : ℝ) :=
      Real.log_le_log hNH_pos (by exact_mod_cast hNH_lt.le)
    conv_rhs at h1 => rw [Nat.cast_pow, Real.log_pow, Nat.cast_add]; norm_num
    exact h1
  have hlogNH_nonneg : 0 ≤ Real.log ((N + H : ℕ) : ℝ) := Real.log_nonneg hNH_ge1
  have hD_lo : (k : ℝ) * Real.log 2 + 47 / 100 ≤ Real.log ((z : ℝ) + 1) + 47 / 100 := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have h1 : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) := Real.log_le_log hz_pos (by linarith)
    have h2 : Real.log (z : ℝ) = (k : ℝ) * Real.log 2 := by
      dsimp [z]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    linarith
  set D0 : ℝ := (k : ℝ) * Real.log 2 + 47 / 100
  have hD0_pos : 0 < D0 := by
    dsimp [D0]
    have : (31 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk31
    nlinarith
  have hD0_ge21 : (2195 / 100 : ℝ) ≤ D0 := by
    dsimp [D0]
    have : (31 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk31
    nlinarith
  -- Prime power term <= (1/10000) * N
  have hpp_le : 2 * Real.sqrt ((N + H : ℕ) : ℝ) * Real.log ((N + H : ℕ) : ℝ) ≤
      (1 / 10000 : ℝ) * (N : ℝ) := by
    have hsqrt_le : Real.sqrt ((N + H : ℕ) : ℝ) ≤ (2 : ℝ) * Real.sqrt (N : ℝ) := by
      have : ((N + H : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        have : N + H ≤ 4 * N := by dsimp [H]; omega
        exact_mod_cast this
      calc
        Real.sqrt ((N + H : ℕ) : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt this
        _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (N : ℝ) := by norm_num
    have hlog_le_sqrt : Real.log ((N + H : ℕ) : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (N : ℝ)) := by
      have hq_pos : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := by positivity
      have h4 : Real.sqrt (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) := by
        have hsq : Real.sqrt (Real.sqrt (N : ℝ)) ^ 2 = Real.sqrt (N : ℝ) :=
          Real.sq_sqrt (Real.sqrt_nonneg _)
        calc
          Real.sqrt (Real.sqrt (N : ℝ)) ^ 4 = (Real.sqrt (Real.sqrt (N : ℝ)) ^ 2) ^ 2 := by ring
          _ = Real.sqrt (N : ℝ) ^ 2 := by rw [hsq]
          _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      have hNH2 : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : N + H ≤ 2 * N := by dsimp [H]; omega
        exact_mod_cast this
      have h1 : Real.log ((N + H : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log hNH_pos hNH2
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have h2 : Real.log (N : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (N : ℝ))) := by
        conv_lhs => rw [← h4]
        rw [Real.log_pow]
        norm_num
      have h3 := Real.log_le_sub_one_of_pos hq_pos
      linarith
    have hq_ge : (2 ^ 18 : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
      have h1 : ((2 ^ 18 : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) := by
        have : 2 ^ 72 ≤ N := hN72
        have h2 : ((2 ^ 72 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        norm_num at h2 ⊢
        linarith
      have h2 : (2 ^ 18 : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 ^ 18 : ℝ) ^ 2)]
        exact Real.sqrt_le_sqrt h1
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 ^ 18 : ℝ))]
      exact Real.sqrt_le_sqrt h2
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := by positivity
    have hsq_N : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hq_sq : Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hstep1 : 2 * Real.sqrt ((N + H : ℕ) : ℝ) * Real.log ((N + H : ℕ) : ℝ) ≤
        16 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) := by
      calc
        2 * Real.sqrt ((N + H : ℕ) : ℝ) * Real.log ((N + H : ℕ) : ℝ)
          ≤ 2 * (2 * Real.sqrt (N : ℝ)) * (4 * Real.sqrt (Real.sqrt (N : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul h1 hlog_le_sqrt hlogNH_nonneg (by positivity)
        _ = 16 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) := by ring
    have hstep2 : 16 * Real.sqrt (Real.sqrt (N : ℝ)) ≤ (1 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by
      have h1 : (16 : ℝ) ≤ (1 / 10000 : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) := by linarith
      calc
        16 * Real.sqrt (Real.sqrt (N : ℝ))
          ≤ ((1 / 10000 : ℝ) * Real.sqrt (Real.sqrt (N : ℝ))) * Real.sqrt (Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (1 / 10000 : ℝ) * (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ))) := by ring
        _ = (1 / 10000 : ℝ) * Real.sqrt (N : ℝ) := by rw [hq_sq]
    nlinarith
  -- Main + error term from Selberg sieve <= (799 / 10000) * N
  have hH_le_N : (H : ℝ) ≤ (N : ℝ) / 30 := by
    have : 30 * H ≤ N := Nat.mul_div_le N 30
    have : (30 : ℝ) * (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hmain_err_le :
      ((H : ℝ) / D0 + ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2) * Real.log ((N + H : ℕ) : ℝ) ≤
      (799 / 10000 : ℝ) * (N : ℝ) := by
    have hz2_div : ((z : ℝ) ^ 2) ≤ (H : ℝ) / ((2 ^ (L - 2 * k) : ℕ) : ℝ) := by
      have hnat : z ^ 2 * 2 ^ (L - 2 * k) ≤ H := by
        have h1 : z ^ 2 * 2 ^ (L - 2 * k) = 2 ^ L := by
          dsimp [z]
          rw [← pow_mul, ← pow_add]
          congr 1; omega
        rw [h1]; exact h2L_le
      have hpos : (0 : ℝ) < ((2 ^ (L - 2 * k) : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hpos]
      exact_mod_cast hnat
    -- Split by L - 2*k = 5 vs 6 <= L - 2*k
    by_cases hd5 : L - 2 * k = 5
    · have hL_eq : (L : ℝ) + 6 = 2 * (k : ℝ) + 11 := by
        have : L + 6 = 2 * k + 11 := by omega
        exact_mod_cast this
      have hratio : ((L : ℝ) + 6) * Real.log 2 / D0 ≤ 2323 / 1000 := by
        rw [div_le_iff₀ hD0_pos, hL_eq]
        dsimp [D0]
        have hk_r : (31 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk31
        nlinarith
      have hmain : (H : ℝ) / D0 * Real.log ((N + H : ℕ) : ℝ) ≤ (775 / 10000 : ℝ) * (N : ℝ) := by
        calc
          (H : ℝ) / D0 * Real.log ((N + H : ℕ) : ℝ)
            ≤ (H : ℝ) / D0 * (((L : ℝ) + 6) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hlogNH_le (by positivity)
          _ = (H : ℝ) * (((L : ℝ) + 6) * Real.log 2 / D0) := by ring
          _ ≤ ((N : ℝ) / 30) * (2323 / 1000 : ℝ) :=
              mul_le_mul hH_le_N hratio (by positivity) (by positivity)
          _ ≤ (775 / 10000 : ℝ) * (N : ℝ) := by linarith
      have herr : ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2 * Real.log ((N + H : ℕ) : ℝ) ≤
          (24 / 10000 : ℝ) * (N : ℝ) := by
        have h32 : ((2 ^ (L - 2 * k) : ℕ) : ℝ) = 32 := by rw [hd5]; norm_num
        rw [h32] at hz2_div
        have hdiv : ((L : ℝ) + 6) * Real.log 2 / (D0 * D0) ≤ (2323 / 1000 : ℝ) / (2195 / 100 : ℝ) := by
          rw [← div_div]
          exact div_le_div₀ (by norm_num) hratio (by norm_num) hD0_ge21
        calc
          ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2 * Real.log ((N + H : ℕ) : ℝ)
            = (81 / 4 : ℝ) * (z : ℝ) ^ 2 * (Real.log ((N + H : ℕ) : ℝ) / (D0 * D0)) := by ring
          _ ≤ (81 / 4 : ℝ) * ((H : ℝ) / 32) * ((((L : ℝ) + 6) * Real.log 2) / (D0 * D0)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hz2_div (by norm_num))
                (div_le_div_of_nonneg_right hlogNH_le (by positivity))
                (by positivity) (by positivity)
          _ ≤ (81 / 4 : ℝ) * (((N : ℝ) / 30) / 32) * ((2323 / 1000 : ℝ) / (2195 / 100 : ℝ)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_le_N (by norm_num)) (by norm_num))
                hdiv (by positivity) (by positivity)
          _ ≤ (24 / 10000 : ℝ) * (N : ℝ) := by linarith
      linarith
    · have hd6 : 6 ≤ L - 2 * k := by omega
      have h64 : (64 : ℝ) ≤ ((2 ^ (L - 2 * k) : ℕ) : ℝ) := by
        have : 2 ^ 6 ≤ 2 ^ (L - 2 * k) := Nat.pow_le_pow_right (by decide) hd6
        have : (64 : ℕ) ≤ 2 ^ (L - 2 * k) := by omega
        exact_mod_cast this
      have hz2_64 : (z : ℝ) ^ 2 ≤ (H : ℝ) / 64 :=
        le_trans hz2_div (div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by norm_num) h64)
      have hLk : 47 * (L + 6) ≤ 100 * k + 381 := by dsimp [k]; omega
      have hLk_r : (47 : ℝ) * ((L : ℝ) + 6) ≤ (100 : ℝ) * (k : ℝ) + 381 := by exact_mod_cast hLk
      have hratio : ((L : ℝ) + 6) * Real.log 2 / D0 ≤ 2356 / 1000 := by
        rw [div_le_iff₀ hD0_pos]
        dsimp [D0]
        have hk_r : (31 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk31
        have h1 : (47 : ℝ) * (((L : ℝ) + 6) * Real.log 2) ≤
            (100 * (k : ℝ) + 381) * Real.log 2 := by
          calc
            (47 : ℝ) * (((L : ℝ) + 6) * Real.log 2)
              = (47 * ((L : ℝ) + 6)) * Real.log 2 := by ring
            _ ≤ (100 * (k : ℝ) + 381) * Real.log 2 :=
                mul_le_mul_of_nonneg_right hLk_r (by linarith)
        have h2 : (100 * (k : ℝ) + 381) * Real.log 2 ≤
            47 * (2356 / 1000 * ((k : ℝ) * Real.log 2 + 47 / 100)) := by
          have hmul_k : (31 : ℝ) * (6931 / 10000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
            mul_le_mul hk_r hlog2_lo.le (by norm_num) (by positivity)
          have h381 : (381 : ℝ) * Real.log 2 ≤ 381 * (6932 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog2_hi.le (by norm_num)
          linarith
        linarith
      have hmain : (H : ℝ) / D0 * Real.log ((N + H : ℕ) : ℝ) ≤ (786 / 10000 : ℝ) * (N : ℝ) := by
        calc
          (H : ℝ) / D0 * Real.log ((N + H : ℕ) : ℝ)
            ≤ (H : ℝ) / D0 * (((L : ℝ) + 6) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hlogNH_le (by positivity)
          _ = (H : ℝ) * (((L : ℝ) + 6) * Real.log 2 / D0) := by ring
          _ ≤ ((N : ℝ) / 30) * (2356 / 1000 : ℝ) :=
              mul_le_mul hH_le_N hratio (by positivity) (by positivity)
          _ ≤ (786 / 10000 : ℝ) * (N : ℝ) := by linarith
      have herr : ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2 * Real.log ((N + H : ℕ) : ℝ) ≤
          (13 / 10000 : ℝ) * (N : ℝ) := by
        have hdiv : ((L : ℝ) + 6) * Real.log 2 / (D0 * D0) ≤ (2356 / 1000 : ℝ) / (2195 / 100 : ℝ) := by
          rw [← div_div]
          exact div_le_div₀ (by norm_num) hratio (by norm_num) hD0_ge21
        calc
          ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2 * Real.log ((N + H : ℕ) : ℝ)
            = (81 / 4 : ℝ) * (z : ℝ) ^ 2 * (Real.log ((N + H : ℕ) : ℝ) / (D0 * D0)) := by ring
          _ ≤ (81 / 4 : ℝ) * ((H : ℝ) / 64) * ((((L : ℝ) + 6) * Real.log 2) / (D0 * D0)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hz2_64 (by norm_num))
                (div_le_div_of_nonneg_right hlogNH_le (by positivity))
                (by positivity) (by positivity)
          _ ≤ (81 / 4 : ℝ) * (((N : ℝ) / 30) / 64) * ((2356 / 1000 : ℝ) / (2195 / 100 : ℝ)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_le_N (by norm_num)) (by norm_num))
                hdiv (by positivity) (by positivity)
          _ ≤ (13 / 10000 : ℝ) * (N : ℝ) := by linarith
      linarith
  have hpi_D0 :
      (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) ≤
      (H : ℝ) / D0 + ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2 := by
    have h1 : (H : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100) ≤ (H : ℝ) / D0 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg H) hD0_pos hD_lo
    have h2 : ((9 / 2 : ℝ) * (z : ℝ) / (Real.log ((z : ℝ) + 1) + 47 / 100)) ^ 2 ≤
        ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith))
        (div_le_div_of_nonneg_left (by positivity) hD0_pos hD_lo) 2
    linarith
  have hprimes_final :
      ∑ n ∈ (Icc (N + 1) (N + H)).filter Nat.Prime, Λ n ≤ (799 / 10000 : ℝ) * (N : ℝ) := by
    calc
      ∑ n ∈ (Icc (N + 1) (N + H)).filter Nat.Prime, Λ n
        ≤ (((Icc (N + 1) (N + H)).filter Nat.Prime).card : ℝ) * Real.log ((N + H : ℕ) : ℝ) :=
          hprimes_le
      _ ≤ ((H : ℝ) / D0 + ((9 / 2 : ℝ) * (z : ℝ) / D0) ^ 2) * Real.log ((N + H : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hpi_D0 hlogNH_nonneg
      _ ≤ (799 / 10000 : ℝ) * (N : ℝ) := hmain_err_le
  rw [hsplit_vm]
  linarith

end OeisA236511SelbergH2

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := OeisA236511SelbergH2.H2_proved
