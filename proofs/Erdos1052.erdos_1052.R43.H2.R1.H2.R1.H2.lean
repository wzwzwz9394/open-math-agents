import OMAReductions.R_Erdos1052_erdos_1052_R43_H2_R1_H2_R1

/-! Proof of Erdos1052.erdos_1052.R43.H2.R1.H2.R1.H2.

For each odd prime p in P with exponent e p >= 1, put
  f p = (1 + p ^ e p).factorization 2
  g p = sum over q in P of (1 + p ^ e p).factorization q.
The divisibility prod (1 + p ^ e p) | 2^b * prod p ^ e p gives
  sum f <= b   and   sum g <= sum e.
We prove pointwise for every p in P that
  3 + [ (1 + p) / 2 not in P ] <= f p + g p + e p + [ p = 3 ],
checking e p >= 3, e p = 2, non-head e p = 1, p = 3,
head e p = 1 with p = 1 mod 4 (so (1+p)/2 is odd, >= 3, not in P,
hence has at least two odd prime factors with multiplicity in P), and
head e p = 1 with p = 3 mod 4, p >= 7 (either v_2(1+p) >= 3 or (1+p)/4 >= 2
has an odd prime factor in P). Summing over P yields the bound.
-/

open Finset

private lemma mem_P_of_odd_prime_dvd {P : Finset ℕ} {e : ℕ → ℕ} {b p r : ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2 ∧ 0 < e x)
    (hdvd : (∏ x ∈ P, (1 + x ^ e x)) ∣ 2 ^ b * (∏ x ∈ P, x ^ e x))
    (hp : p ∈ P) (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrdvd : r ∣ 1 + p ^ e p) :
    r ∈ P := by
  have h1 : 1 + p ^ e p ∣ ∏ x ∈ P, (1 + x ^ e x) :=
    Finset.dvd_prod_of_mem (fun x => 1 + x ^ e x) hp
  have hrprod : r ∣ 2 ^ b * (∏ x ∈ P, x ^ e x) :=
    (hrdvd.trans h1).trans hdvd
  rcases hr.dvd_mul.mp hrprod with h2 | hM
  · have h2' : r ∣ 2 := hr.dvd_of_dvd_pow h2
    have hEq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2'
    exact absurd hEq hr2
  · rw [hr.prime.dvd_finsetProd_iff] at hM
    obtain ⟨q, hq, hrq⟩ := hM
    have hrq' : r ∣ q := hr.dvd_of_dvd_pow hrq
    have hEq : r = q := (Nat.prime_dvd_prime_iff_eq hr (hP q hq).1).mp hrq'
    simpa [hEq] using hq

private lemma one_le_fact_le_sum {P : Finset ℕ} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ∈ P) (hrp : Nat.Prime r) (hd : r ∣ n) :
    1 ≤ ∑ q ∈ P, n.factorization q := by
  have hpos : 1 ≤ n.factorization r := by
    have h := (hrp.dvd_iff_one_le_factorization hn).mp hd
    exact h
  have hle : n.factorization r ≤ ∑ q ∈ P, n.factorization q :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
  omega

private lemma minFac_odd_prime {m : ℕ} (hm : 2 ≤ m) (hodd : ¬ 2 ∣ m) :
    Nat.Prime m.minFac ∧ m.minFac ≠ 2 ∧ m.minFac ∣ m := by
  have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hne2 : m.minFac ≠ 2 := by
    intro h2
    apply hodd
    simpa [h2] using hd
  exact ⟨hp, hne2, hd⟩

private lemma per_prime_bound {P : Finset ℕ} {e : ℕ → ℕ} {b p : ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2 ∧ 0 < e x)
    (hdvd : (∏ x ∈ P, (1 + x ^ e x)) ∣ 2 ^ b * (∏ x ∈ P, x ^ e x))
    (hp : p ∈ P) :
    3 + (if (1 + p) / 2 ∉ P then 1 else 0) ≤
      (1 + p ^ e p).factorization 2 +
        (∑ q ∈ P, (1 + p ^ e p).factorization q) + e p +
        (if p = 3 then 1 else 0) := by
  obtain ⟨hpr, hp2, hepos⟩ := hP p hp
  have hpodd : p % 2 = 1 := by
    have := hpr.eq_two_or_odd
    rcases this with h | h
    · exact absurd h hp2
    · exact h
  have hge3 : 3 ≤ p := by
    have := hpr.two_le
    omega
  have hn0 : 1 + p ^ e p ≠ 0 := by omega
  have hpow_odd : p ^ e p % 2 = 1 := by
    rw [Nat.pow_mod, hpodd, one_pow]
    norm_num
  have h2dvd : 2 ∣ 1 + p ^ e p := by omega
  have hf1 : 1 ≤ (1 + p ^ e p).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2dvd
  by_cases he3 : 3 ≤ e p
  · split_ifs <;> omega
  by_cases he2 : e p = 2
  · have hsum1 : 1 ≤ ∑ q ∈ P, (1 + p ^ e p).factorization q := by
      have hp4 : (p * p) % 4 = 1 := by
        have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h with h | h <;> simp [Nat.mul_mod, h]
      have hsq : p ^ e p = p * p := by rw [he2, sq]
      let m := (1 + p ^ e p) / 2
      have hm2 : 2 ≤ m := by
        have h9 : 9 ≤ p * p := by nlinarith
        omega
      have hmodd : ¬ 2 ∣ m := by omega
      have hmeq : 1 + p ^ e p = 2 * m := by omega
      obtain ⟨hrp, hr2, hrm⟩ := minFac_odd_prime hm2 hmodd
      have hrdvd : m.minFac ∣ 1 + p ^ e p := by
        rw [hmeq]
        exact dvd_mul_of_dvd_right hrm 2
      have hrP : m.minFac ∈ P := mem_P_of_odd_prime_dvd hP hdvd hp hrp hr2 hrdvd
      exact one_le_fact_le_sum hn0 hrP hrp hrdvd
    split_ifs <;> omega
  have he1 : e p = 1 := by omega
  have hval : 1 + p ^ e p = 1 + p := by rw [he1, pow_one]
  by_cases hhead : (1 + p) / 2 ∈ P
  · have hqP : (1 + p) / 2 ∈ P := hhead
    have hqpr : Nat.Prime ((1 + p) / 2) := (hP _ hqP).1
    have hqd : (1 + p) / 2 ∣ 1 + p ^ e p := by
      rw [hval]
      refine ⟨2, ?_⟩
      omega
    have hsum1 : 1 ≤ ∑ q ∈ P, (1 + p ^ e p).factorization q :=
      one_le_fact_le_sum hn0 hqP hqpr hqd
    simp [hhead]
    omega
  by_cases hp3 : p = 3
  · subst hp3
    have hf2 : 2 ≤ (1 + 3 ^ e 3).factorization 2 := by
      have h4 : 1 + 3 ^ e 3 = 2 ^ 2 := by rw [hval]; norm_num
      rw [h4, Nat.prime_two.factorization_pow]
      simp
    split_ifs <;> omega
  have hge5 : 5 ≤ p := by
    have : p ≠ 4 := by omega
    omega
  by_cases hpmod4 : p % 4 = 1
  · -- (1 + p) / 2 is odd, >= 3, and not in P, so it has >= 2 prime factors (with mult.) in P.
    let q := (1 + p) / 2
    have hq3 : 3 ≤ q := by omega
    have hqodd : ¬ 2 ∣ q := by omega
    have hqeq : 1 + p ^ e p = 2 * q := by omega
    have hqd : q ∣ 1 + p ^ e p := by
      rw [hqeq]
      exact dvd_mul_left q 2
    obtain ⟨hrp, hr2, hrq⟩ := minFac_odd_prime (by omega : 2 ≤ q) hqodd
    set r := q.minFac
    have hrdvd : r ∣ 1 + p ^ e p := hrq.trans hqd
    have hrP : r ∈ P := mem_P_of_odd_prime_dvd hP hdvd hp hrp hr2 hrdvd
    obtain ⟨q', hq'⟩ := hrq
    have hq'ne1 : q' ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hq'
      have : q ∈ P := by simpa [hq'] using hrP
      exact hhead this
    have hq'pos : 0 < q' := by
      by_contra h0
      have : q' = 0 := by omega
      rw [this, mul_zero] at hq'
      omega
    have hq'2 : 2 ≤ q' := by omega
    have hq'odd : ¬ 2 ∣ q' := by
      intro h2q'
      apply hqodd
      rw [hq']
      exact dvd_mul_of_dvd_right h2q' r
    obtain ⟨hsp, hs2, hsq'⟩ := minFac_odd_prime hq'2 hq'odd
    set s := q'.minFac
    have hsdvd : s ∣ 1 + p ^ e p := by
      refine hsq'.trans ?_
      exact (dvd_mul_left q' r).trans (by rw [← hq']; exact hqd)
    have hsP : s ∈ P := mem_P_of_odd_prime_dvd hP hdvd hp hsp hs2 hsdvd
    have hsum2 : 2 ≤ ∑ x ∈ P, (1 + p ^ e p).factorization x := by
      by_cases hrs : r = s
      · have hrr : r ^ 2 ∣ 1 + p ^ e p := by
          have : r * r ∣ r * q' := Nat.mul_dvd_mul_left r (by simpa [hrs] using hsq')
          rw [← hq'] at this
          simpa [sq] using this.trans hqd
        have hfr : 2 ≤ (1 + p ^ e p).factorization r :=
          (hrp.pow_dvd_iff_le_factorization hn0).mp hrr
        have hle : (1 + p ^ e p).factorization r ≤ ∑ x ∈ P, (1 + p ^ e p).factorization x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrP
        omega
      · have hfr : 1 ≤ (1 + p ^ e p).factorization r :=
          (hrp.dvd_iff_one_le_factorization hn0).mp hrdvd
        have hfs : 1 ≤ (1 + p ^ e p).factorization s :=
          (hsp.dvd_iff_one_le_factorization hn0).mp hsdvd
        have hsub : ({r, s} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle : ∑ x ∈ ({r, s} : Finset ℕ), (1 + p ^ e p).factorization x ≤
            ∑ x ∈ P, (1 + p ^ e p).factorization x :=
          Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_pair hrs] at hle
        omega
    simp [hhead, hp3]
    omega
  · -- p % 4 = 3 and p >= 7, so 4 | 1 + p.
    have hp43 : p % 4 = 3 := by omega
    have hge7 : 7 ≤ p := by
      have : p ≠ 6 := by omega
      omega
    have h4dvd : 2 ^ 2 ∣ 1 + p ^ e p := by omega
    have hf2 : 2 ≤ (1 + p ^ e p).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h4dvd
    by_cases hf3 : 3 ≤ (1 + p ^ e p).factorization 2
    · simp [hhead, hp3]
      omega
    · have hfeq2 : (1 + p ^ e p).factorization 2 = 2 := by omega
      have h8ndvd : ¬ 2 ^ 3 ∣ 1 + p ^ e p := by
        intro h8
        have := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h8
        omega
      let m := (1 + p ^ e p) / 4
      have hmeq : 1 + p ^ e p = 4 * m := by omega
      have hm2 : 2 ≤ m := by omega
      have hmodd : ¬ 2 ∣ m := by omega
      obtain ⟨hrp, hr2, hrm⟩ := minFac_odd_prime hm2 hmodd
      have hrdvd : m.minFac ∣ 1 + p ^ e p := by
        rw [hmeq]
        exact dvd_mul_of_dvd_right hrm 4
      have hrP : m.minFac ∈ P := mem_P_of_odd_prime_dvd hP hdvd hp hrp hr2 hrdvd
      have hsum1 : 1 ≤ ∑ q ∈ P, (1 + p ^ e p).factorization q :=
        one_le_fact_le_sum hn0 hrP hrp hrdvd
      simp [hhead, hp3]
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R43_H2_R1_H2_R1.H2 := by
  intro P e b hP hdvd
  have hS0 : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p _
    omega
  have hM0 : (∏ p ∈ P, p ^ e p) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    exact pow_ne_zero _ (hP p hp).1.ne_zero
  have hRHS0 : 2 ^ b * (∏ p ∈ P, p ^ e p) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hM0
  have hfact_le : (∏ p ∈ P, (1 + p ^ e p)).factorization ≤
      (2 ^ b * (∏ p ∈ P, p ^ e p)).factorization :=
    (Nat.factorization_le_iff_dvd hS0 hRHS0).mpr hdvd
  have hfact_S : (∏ p ∈ P, (1 + p ^ e p)).factorization =
      ∑ p ∈ P, (1 + p ^ e p).factorization :=
    Nat.factorization_prod (fun p _ => by omega)
  have hfact_M : (∏ p ∈ P, p ^ e p).factorization =
      ∑ p ∈ P, (p ^ e p).factorization :=
    Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).1.ne_zero)
  have h2notP : 2 ∉ P := fun h2 => (hP 2 h2).2.1 rfl
  -- Bound on 2-adic valuations: sum f <= b.
  have hsum_f : ∑ p ∈ P, (1 + p ^ e p).factorization 2 ≤ b := by
    have hle := hfact_le 2
    rw [hfact_S, Finsupp.finsetSum_apply] at hle
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hM0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, hfact_M, Finsupp.finsetSum_apply] at hle
    have hM2 : ∑ p ∈ P, (p ^ e p).factorization 2 = 0 := by
      refine Finset.sum_eq_zero ?_
      intro p hp
      rw [(hP p hp).1.factorization_pow]
      have hne : p ≠ 2 := (hP p hp).2.1
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
    rw [hM2, add_zero, Finsupp.single_eq_same] at hle
    exact hle
  -- Bound on odd prime valuations: for each q in P, sum_p v_q(1 + p^{e p}) <= e q.
  have hsum_q : ∀ q ∈ P, ∑ p ∈ P, (1 + p ^ e p).factorization q ≤ e q := by
    intro q hq
    have hle := hfact_le q
    rw [hfact_S, Finsupp.finsetSum_apply] at hle
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hM0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, hfact_M, Finsupp.finsetSum_apply] at hle
    have hq2 : q ≠ 2 := (hP q hq).2.1
    have h2q : (Finsupp.single 2 b) q = 0 := Finsupp.single_eq_of_ne hq2
    have hMq : ∑ p ∈ P, (p ^ e p).factorization q = e q := by
      calc ∑ p ∈ P, (p ^ e p).factorization q
          = ∑ p ∈ P, (Finsupp.single p (e p)) q := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [(hP p hp).1.factorization_pow]
        _ = ∑ p ∈ P, (if p = q then e p else 0) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            by_cases hpq : p = q
            · subst hpq; simp
            · simp [hpq, Finsupp.single_eq_of_ne (Ne.symm hpq)]
        _ = e q := by simp [hq]
    rw [h2q, zero_add, hMq] at hle
    exact hle
  have hsum_g : ∑ p ∈ P, ∑ q ∈ P, (1 + p ^ e p).factorization q ≤ ∑ q ∈ P, e q := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hsum_q
  -- Sum the pointwise bound over P.
  have hpt : ∑ p ∈ P, (3 + if (1 + p) / 2 ∉ P then 1 else 0) ≤
      ∑ p ∈ P, ((1 + p ^ e p).factorization 2 +
        (∑ q ∈ P, (1 + p ^ e p).factorization q) + e p +
        (if p = 3 then 1 else 0)) :=
    Finset.sum_le_sum (fun p hp => per_prime_bound hP hdvd hp)
  have h3le : ∑ p ∈ P, (if p = 3 then 1 else 0) ≤ 1 := by
    by_cases h3 : 3 ∈ P
    · simp [h3]
    · simp [h3]
  have hLHS : ∑ p ∈ P, (3 + if (1 + p) / 2 ∉ P then 1 else 0) =
      3 * P.card + (P.filter fun p => (1 + p) / 2 ∉ P).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_filter]
    ring
  have hRHS : ∑ p ∈ P, ((1 + p ^ e p).factorization 2 +
      (∑ q ∈ P, (1 + p ^ e p).factorization q) + e p +
      (if p = 3 then 1 else 0)) =
      (∑ p ∈ P, (1 + p ^ e p).factorization 2) +
        (∑ p ∈ P, ∑ q ∈ P, (1 + p ^ e p).factorization q) +
        (∑ p ∈ P, e p) + (∑ p ∈ P, if p = 3 then 1 else 0) := by
    simp only [Finset.sum_add_distrib]
  rw [hLHS, hRHS] at hpt
  omega
