import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1 (exchange)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
lemma twenty {U : Finset ℕ} (h : ∀ q ∈ U, q.Prime ∧ 2 < q) (hc : U.card = 20) :
    (∏ q ∈ U, q) ≤ 4 * (∏ q ∈ U, (q-1)) := by
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have v := exchange (fun p => p) (fun p => p-1) U S
    (by rw [hc]; decide) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn s hs _
      have ps := h p hp
      have pl : 73 < p := by
        by_contra! le
        have test : ∀ z : Fin 74, z.val.Prime → 2 < z.val → z.val ∈ S := by decide
        exact hn (test ⟨p, by omega⟩ ps.1 ps.2)
      have sl : 0 < s ∧ s ≤ 73 := by simp [S] at hs; omega
      have eq : p*(s-1)+p = (p-1)*s+s := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (s-1).succ = s by omega, show (p-1).succ = p by omega]
      omega)
  have num : (∏ p ∈ S, p) ≤ 4 * (∏ p ∈ S, (p-1)) := by decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ S, (p-1) by decide)
  refine v.trans ?_
  rw [Nat.mul_assoc 4, Nat.mul_left_comm 4]
  exact Nat.mul_le_mul_left _ num

lemma x_rate {x p : ℕ} (xp : 0 < x) (ex : 2 ∣ x) (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x) : 2 * p * x.totient ≤ (p-1) * x := by
  have hx2 : 2 ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ex, xp.ne'⟩
  have hxp : p ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, dv, xp.ne'⟩
  have sub : ({2, p} : Finset ℕ) ⊆ x.primeFactors := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hx2
    · exact (mem_singleton.mp hq).symm ▸ hxp
  have v := exchange (fun q => q) (fun q => q - 1) {2, p} x.primeFactors
    (card_le_card sub) (fun q _ => Nat.sub_le _ _) (by
      intro q hq hn
      exact False.elim (hn (sub hq)))
  have hnot : 2 ∉ ({p} : Finset ℕ) := fun h => hp.ne (mem_singleton.mp h)
  simp only [prod_insert hnot, prod_singleton, show (2 : ℕ) - 1 = 1 by decide, one_mul] at v
  have upper := Nat.mul_le_mul_left (x / ∏ q ∈ x.primeFactors, q) v
  rw [mul_left_comm _ (2 * p), ← Nat.totient_eq_div_primeFactors_mul,
    mul_left_comm _ (p - 1), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)] at upper
  exact upper

lemma predecessor {E O p : ℕ} (ep : 0 < E) (op : 0 < O) (co : E.Coprime O)
    (transfer : p ∣ E.totient → p ∣ O.totient) (pp : p.Prime) (sq : p^2 ∣ E) :
    ∃ q ∈ O.primeFactors, p ∣ q-1 := by
  have hd : p ∣ E.totient := by
    obtain ⟨k, hk⟩ := sq
    rw [hk, pow_two, Nat.mul_assoc, Nat.totient_mul_of_prime_of_dvd pp (dvd_mul_right p k)]
    exact dvd_mul_right _ _
  have hd := transfer hd
  rw [Nat.totient_eq_div_primeFactors_mul] at hd
  rcases pp.dvd_mul.mp hd with hquot | hprod
  · have hdiv : O / (∏ q ∈ O.primeFactors, q) ∣ O :=
      ⟨∏ q ∈ O.primeFactors, q, (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)).symm⟩
    rw [pow_two] at sq
    have he := pp.mem_primeFactors ((dvd_mul_right p p).trans sq) ep.ne'
    have ho := pp.mem_primeFactors (hquot.trans hdiv) op.ne'
    have hg := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors he) (Nat.dvd_of_mem_primeFactors ho)
    rw [co.gcd_eq_one] at hg
    exact (pp.ne_one (Nat.eq_one_of_dvd_one hg)).elim
  · exact (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q-1)).mp hprod

lemma double_gap {p q : ℕ} (pp : p.Prime) (hp : 2 < p) (pq : q.Prime) (hq : 2 < q) (dv : p ∣ q-1) : 2*p < q := by
  obtain ⟨k, hk⟩ := dv
  have hk2 : 2 ≤ k := by
    by_contra h
    have hc : k = 0 ∨ k = 1 := by omega
    rcases hc with rfl | rfl
    · rw [mul_zero] at hk
      omega
    · rw [mul_one] at hk
      obtain ⟨a, ha⟩ := pp.odd_of_ne_two (by omega)
      obtain ⟨b, hb⟩ := pq.odd_of_ne_two (by omega)
      omega
  have hmul := Nat.mul_le_mul_left p hk2
  omega

-- The two factors (1-1/q) and (1-1/r) together cost at most 1/p.
lemma two_large {p q r : ℕ} (hp : 2 < p) (hq : 2*p < q) (hr : 2*p < r) :
    (p-1)*r*q ≤ p*(r-1)*(q-1) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  simp only [Nat.succ_sub_one]
  have v := Nat.mul_le_mul_right q (show 2*p+2 ≤ r by omega)
  have w := Nat.mul_le_mul_right r (show 2*p+2 ≤ q by omega)
  nlinarith only [v,w, show 2*p+2 ≤ q by omega, show 2*p+2 ≤ r by omega,
    Nat.zero_le (r*q)]

lemma y_rate {p y r q : ℕ} (hp : 2 < p)
    (pc : ∀ t ∈ y.primeFactors, t.Prime ∧ 2 < t)
    (hc : y.primeFactors.card = 22)
    (hr : r ∈ y.primeFactors) (hq : q ∈ y.primeFactors.erase r)
    (rq : 2*p < q) (rr : 2*p < r) :
    (p-1)*y ≤ 4*p*y.totient := by
  let U := (y.primeFactors.erase r).erase q
  have n : U.card = 20 := by
    unfold U
    rw [card_erase_of_mem hq, card_erase_of_mem hr, hc]
  have h := twenty (U := U)
    (fun t ht => pc t (mem_of_mem_erase (mem_of_mem_erase ht))) n
  have s : (p-1)*(∏ t ∈ y.primeFactors, t) ≤ 4*p*(∏ t ∈ y.primeFactors, (t-1)) := by
    rw [← mul_prod_erase y.primeFactors (fun t => t) hr,
        ← mul_prod_erase y.primeFactors (fun t => t-1) hr,
        ← mul_prod_erase (y.primeFactors.erase r) (fun t => t) hq,
        ← mul_prod_erase (y.primeFactors.erase r) (fun t => t-1) hq]
    simpa only [U,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul (two_large hp rq rr) h
  have z := Nat.mul_le_mul_left (y / ∏ t ∈ y.primeFactors, t) s
  rw [mul_left_comm _ (p-1), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y),
    mul_left_comm _ (4*p), ← Nat.totient_eq_div_primeFactors_mul] at z
  exact z

theorem separation {x y r p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22)
    (hr : r ∈ y.primeFactors) (top : ∀ q ∈ y.primeFactors, q ≤ r)
    (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x) :
    ∀ q ∈ y.primeFactors.erase r, q ≤ 2*p := by
  have pc (q : ℕ) (hq : q ∈ y.primeFactors) : q.Prime ∧ 2 < q := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    refine ⟨pr,?_⟩
    have := pr.two_le
    by_contra! h
    rw [show q = 2 by omega] at hd
    omega
  have upper := x_rate xp ex pp hp dv
  rw [eq, show 2*p*(2*y.totient) = 4*p*y.totient by ring] at upper
  have strict := Nat.mul_lt_mul_of_pos_left (show x < y by omega) (show 0 < p-1 by omega)
  intro q hq
  by_contra! high
  have high' := high.trans_le (top q (mem_of_mem_erase hq))
  exact (not_le_of_gt (upper.trans_lt strict)) (y_rate hp pc hc hr hq high high')

-- Every odd prime square from E must be accounted for by the very largest
-- prime of y, even if E is only a divisor of x.
theorem repeated {x y r E O p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22)
    (hr : r ∈ y.primeFactors) (top : ∀ q ∈ y.primeFactors, q ≤ r)
    (ed : E ∣ x) (od : O ∣ y) (transfer : p ∣ E.totient → p ∣ O.totient)
    (pp : p.Prime) (hp : 2 < p) (sq : p^2 ∣ E) :
    r ∣ O ∧ p ∣ r-1 ∧ 2*p < r := by
  have yp : 0 < y := by omega
  have cop : x.Coprime y := by rw [gap, Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
  obtain ⟨q,hq,hpre⟩ := predecessor (Nat.pos_of_dvd_of_pos ed xp)
    (Nat.pos_of_dvd_of_pos od yp) (Nat.Coprime.of_dvd ed od cop) transfer pp sq
  have qo := Nat.dvd_of_mem_primeFactors hq
  have qy := qo.trans od
  have pr := Nat.prime_of_mem_primeFactors hq
  have gt : 2 < q := by
    have := pr.two_le
    by_contra! h
    rw [show q = 2 by omega] at qy
    omega
  have large := double_gap pp hp pr gt hpre
  have e : q = r := by
    by_contra h
    have px := (dvd_mul_right p p).trans ((by simpa only [pow_two] using sq : p*p ∣ E).trans ed)
    exact (not_le_of_gt large) (separation xp ex gap eq hc hr top pp hp px q
      (mem_erase.mpr ⟨h, pr.mem_primeFactors qy yp.ne'⟩))
  exact e ▸ (show q ∣ O ∧ p ∣ q-1 ∧ 2*p < q from ⟨qo,hpre,large⟩)

theorem simple_away {x y r E O : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22)
    (hr : r ∈ y.primeFactors) (top : ∀ q ∈ y.primeFactors, q ≤ r)
    (ed : E ∣ x) (od : O ∣ y) (same : E.totient = O.totient)
    (miss : ¬ r ∣ O) : ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ E := by
  intro p pp hp sq
  exact miss (repeated xp ex gap eq hc hr top ed od (by rw [same]; exact id) pp hp sq).1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1 (exchange)
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1 (cap_y force_y)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
lemma twenty_one {U : Finset ℕ} (h : ∀ q ∈ U, q.Prime ∧ 2 < q) (hc : U.card = 21) :
    22689 * (∏ q ∈ U, q) ≤ 91156 * (∏ q ∈ U, (q-1)) := by
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}
  have v := exchange (fun p => p) (fun p => p-1) U S
    (by rw [hc]; decide) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn s hs _
      have ps := h p hp
      have pl : 79 < p := by
        by_contra! le
        have test : ∀ z : Fin 80, z.val.Prime → 2 < z.val → z.val ∈ S := by decide
        exact hn (test ⟨p, by omega⟩ ps.1 ps.2)
      have sl : 0 < s ∧ s ≤ 79 := by simp [S] at hs; omega
      have eq : p*(s-1)+p = (p-1)*s+s := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (s-1).succ = s by omega, show (p-1).succ = p by omega]
      omega)
  have num : 22689 * (∏ p ∈ S, p) ≤ 91156 * (∏ p ∈ S, (p-1)) := by decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ S, (p-1) by decide)
  rw [mul_assoc 22689, mul_assoc 91156]
  refine (Nat.mul_le_mul_left 22689 v).trans ?_
  rw [mul_left_comm 22689, mul_left_comm 91156]
  exact Nat.mul_le_mul_left _ num


lemma at_tail {x y r p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hr : r ∈ y.primeFactors)
    (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x) :
    4*p*(r-1)*(∏ q ∈ y.primeFactors.erase r, (q-1)) <
    (p-1)*r*(∏ q ∈ y.primeFactors.erase r, q) := by
  have a := x_rate xp ex pp hp dv
  rw [eq, show 2*p*(2*y.totient) = 4*p*y.totient by ring] at a
  have lower := a.trans_lt (Nat.mul_lt_mul_of_pos_left
    (show x < y by omega) (show 0 < p-1 by omega))
  have small : 4*p*(∏ q ∈ y.primeFactors, (q-1)) <
      (p-1)*(∏ q ∈ y.primeFactors, q) := by
    by_contra! h
    have z := Nat.mul_le_mul_left (y / ∏ t ∈ y.primeFactors, t) h
    rw [mul_left_comm _ (p-1), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y),
      mul_left_comm _ (4*p), ← Nat.totient_eq_div_primeFactors_mul] at z
    exact (not_le_of_gt lower) z
  rw [← mul_prod_erase y.primeFactors (fun q => q-1) hr,
      ← mul_prod_erase y.primeFactors (fun q => q) hr] at small
  simpa only [mul_assoc] using small

lemma numeric {p r A B : ℕ} (hp : 2 < p) (hr : 2*p < r)
    (s : 22689*A ≤ 91156*B) (v : 4*p*(r-1)*B < (p-1)*r*A) :
    4*B < A ∧ 22789*r < p*(100*r+22689) := by
  have f : (p-1)*r ≤ p*(r-1) := by
    have l : p*(r-1)+p = (p-1)*r+r := by
      rw [← Nat.mul_succ, ← Nat.succ_mul, show (r-1).succ = r by omega,
        show (p-1).succ = p by omega]
    omega
  constructor
  · by_contra! bad
    have le := Nat.mul_le_mul f bad
    apply (not_le_of_gt v)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using le
  · have j := Nat.mul_le_mul_left (p*(r-1)) s
    have lt : 22689*(p*(r-1))*A < 22789*((p-1)*r)*A := by
      nlinarith only [j, Nat.mul_lt_mul_of_pos_left v (show 0 < 22789 by decide)]
    have cmp := Nat.lt_of_mul_lt_mul_right lt
    have l : p*(r-1)+p = (p-1)*r+r := by
      rw [← Nat.mul_succ, ← Nat.succ_mul, show (r-1).succ = r by omega,
        show (p-1).succ = p by omega]
    have m : (p-1)*r+r = p*r := by
      rw [← Nat.succ_mul, show (p-1).succ = p by omega]
    nlinarith only [cmp,l,m]

set_option maxRecDepth 2048 in
lemma repeated_size {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (dv : p ∣ r-1)
    (gt : 2*p < r) (cmp : 22789*r < p*(100*r+22689)) : 131 ≤ p ∧ 263 ≤ r := by
  have high : 113 < p := by
    by_contra! small
    nlinarith only [cmp, gt, Nat.mul_le_mul_right r small]
  have first : 131 ≤ p := by
    by_contra! low
    have tbl : ∀ i : Fin 131, i.val.Prime → 113 < i.val → i.val = 127 := by decide
    have h := tbl ⟨p,low⟩ hp high
    change p = 127 at h
    subst p
    have : r = 255 := by omega
    subst r
    exact (by decide : ¬ Nat.Prime 255) hr
  omega

lemma thin_of_density {S : Finset ℕ} (h : ∀ q ∈ S, q.Prime ∧ 2 < q)
    (n : S.card = 21) (a : 4*(∏ q ∈ S, (q-1)) < ∏ q ∈ S, q) : (∀ q ∈ S, q ≤ 113) ∧ (∀ q : ℕ, q.Prime → 2 < q → q ≤ 61 → q ∈ S) := by
  let z := ∏ q ∈ S, q
  have zp : 0 < z := Finset.prod_pos fun q hq => (h q hq).1.pos
  have sz : z.primeFactors = S := Nat.primeFactors_prod fun q hq => (h q hq).1
  have odd : Odd z := by
    have miss : ¬ 2 ∣ z := by
      intro hd
      have t := Nat.prime_two.mem_primeFactors hd zp.ne'
      rw [sz] at t
      exact (lt_irrefl 2) (h 2 t).2
    rw [Nat.odd_iff]; omega
  have den : 4*z.totient < z := by
    rw [Nat.totient_eq_div_primeFactors_mul, sz,
        show z / (∏ q ∈ S, q) = 1 from Nat.div_self zp, one_mul]
    exact a
  have cnt : z.primeFactors.card = 21 := by rw [sz,n]
  have cap := cap_y odd den cnt
  rw [sz] at cap
  refine ⟨cap,?_⟩
  intro q hq big lim
  rw [← sz]
  exact hq.mem_primeFactors (force_y odd den cnt q hq big lim) zp.ne'

-- An odd repeated factor anywhere on the even side forces the other 21
-- primes into the same restricted set as in the previous support size.
theorem repeated_profile {x y r p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22)
    (hr : r ∈ y.primeFactors) (top : ∀ q ∈ y.primeFactors, q ≤ r)
    (pp : p.Prime) (hp : 2 < p) (sq : p^2 ∣ x) :
    p ∣ r-1 ∧ 131 ≤ p ∧ 263 ≤ r ∧ 22789*r < p*(100*r+22689) ∧ 4*(∏ q ∈ y.primeFactors.erase r, (q-1)) < ∏ q ∈ y.primeFactors.erase r, q := by
  have move : p ∣ x.totient → p ∣ y.totient := by
    intro hd
    rw [eq] at hd
    rcases pp.dvd_mul.mp hd with d | d
    · have l := Nat.le_of_dvd (show 0 < 2 by decide) d
      omega
    · exact d
  obtain ⟨_,dvd,gt⟩ := repeated xp ex gap eq hc hr top (dvd_refl x) (dvd_refl y) move pp hp sq
  have pc (q : ℕ) (hq : q ∈ y.primeFactors.erase r) : q.Prime ∧ 2 < q := by
    have mem := mem_of_mem_erase hq
    have pr := Nat.prime_of_mem_primeFactors mem
    have hd := Nat.dvd_of_mem_primeFactors mem
    refine ⟨pr,?_⟩
    have := pr.two_le
    by_contra! h
    rw [show q = 2 by omega] at hd
    omega
  have n : (y.primeFactors.erase r).card = 21 := by rw [card_erase_of_mem hr,hc]
  have px := (dvd_mul_right p p).trans (show p*p ∣ x by simpa only [pow_two] using sq)
  obtain ⟨low,cmp⟩ := numeric hp gt (twenty_one pc n) (at_tail xp ex gap eq hr pp hp px)
  obtain ⟨sp,sr⟩ := repeated_size pp (Nat.prime_of_mem_primeFactors hr) dvd gt cmp
  exact ⟨dvd,sp,sr,cmp,low⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
lemma twenty_three {U : Finset ℕ} (h : ∀ q ∈ U, q.Prime ∧ 2 < q) (hc : U.card = 23) :
    5041 * (∏ q ∈ U, q) ≤ 20736 * (∏ q ∈ U, (q-1)) := by
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89}
  have v := exchange (fun p => p) (fun p => p-1) U S
    (by rw [hc]; decide) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn s hs _
      have ps := h p hp
      have pl : 89 < p := by
        by_contra! le
        have test : ∀ z : Fin 90, z.val.Prime → 2 < z.val → z.val ∈ S := by decide
        exact hn (test ⟨p, by omega⟩ ps.1 ps.2)
      have sl : 0 < s ∧ s ≤ 89 := by simp [S] at hs; omega
      have eq : p*(s-1)+p = (p-1)*s+s := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (s-1).succ = s by omega, show (p-1).succ = p by omega]
      omega)
  have num : 5041 * (∏ p ∈ S, p) ≤ 20736 * (∏ p ∈ S, (p-1)) := by decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ p ∈ S, (p-1) by decide)
  rw [mul_assoc 5041, mul_assoc 20736]
  refine (Nat.mul_le_mul_left 5041 v).trans ?_
  rw [mul_left_comm 5041, mul_left_comm 20736]
  exact Nat.mul_le_mul_left _ num

-- Adjoin a prime of x to the disjoint set of 22 primes of y.
set_option maxHeartbeats 600000 in
lemma lower_odd {x y p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22) (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x) :
    73 ≤ p := by
  have miss : p ∉ y.primeFactors := by
    intro hm
    have d := Nat.dvd_of_mem_primeFactors hm
    rw [gap] at d
    exact pp.not_dvd_one ((Nat.dvd_add_right dv).mp d)
  have hc' : (insert p y.primeFactors).card = 23 := by
    rw [card_insert_of_notMem miss,hc]
  have pc (q : ℕ) (hq : q ∈ insert p y.primeFactors) : q.Prime ∧ 2 < q := by
    rcases mem_insert.mp hq with rfl|hm
    · exact ⟨pp,hp⟩
    have pr := Nat.prime_of_mem_primeFactors hm
    have d := Nat.dvd_of_mem_primeFactors hm
    refine ⟨pr,?_⟩
    have := pr.two_le
    by_contra! h
    rw [show q = 2 by omega] at d
    omega
  have lo := twenty_three pc hc'
  rw [prod_insert miss,prod_insert miss] at lo
  have a := x_rate xp ex pp hp dv
  rw [eq, show 2*p*(2*y.totient) = 4*p*y.totient by ring] at a
  have upper := a.trans_lt (Nat.mul_lt_mul_of_pos_left
    (show x < y by omega) (show 0 < p-1 by omega))
  have small : 4*p*(∏ q ∈ y.primeFactors, (q-1)) <
      (p-1)*(∏ q ∈ y.primeFactors, q) := by
    by_contra! h
    have z := Nat.mul_le_mul_left (y / ∏ t ∈ y.primeFactors, t) h
    rw [mul_left_comm _ (p-1), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y),
      mul_left_comm _ (4*p), ← Nat.totient_eq_div_primeFactors_mul] at z
    exact (not_le_of_gt upper) z
  by_contra! h
  have ratio := Nat.pow_le_pow_left (show 72*(p-1) ≤ 71*p by omega) 2
  have e1 := Nat.mul_le_mul_right p lo
  have e2 := Nat.mul_lt_mul_of_pos_left small (show 0 < 5184*(p-1) by
    exact Nat.mul_pos (by decide) (by omega))
  have e3 := Nat.mul_le_mul_right (∏ q ∈ y.primeFactors, q) ratio
  nlinarith only [e1,e2,e3]

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1 (even_gcd odd_gcd)

-- Z is written first, independent of which neighbor is largest.
lemma original {k Z J E D : ℕ} (a : ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3))) :
    k%3 ≠ 1 ∧ (k+1)*(k+3)/3 = Z*J ∧
    (let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
     (F (k+4) = F (k+1) ∧ F (k+3) = F k) ↔
      (E.totient = Z.totient ∧ D.totient = J.totient)) := by
  rcases a with ⟨e,d,z,j⟩ | ⟨e,d,z,j⟩
  · have m : (k+1)*(k+3)/3 = Z*J := by
      rw [← z, ← j, show J*(3*Z) = 3*(Z*J) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    refine ⟨by omega,m,?_⟩
    dsimp only
    rw [if_neg (show ¬ 3 ∣ k+4 by omega), if_neg (show ¬ 3 ∣ k+1 by omega),
        if_pos (show 3 ∣ k+3 by omega), if_pos (show 3 ∣ k by omega),
        show (k+3)/3 = Z by omega, show k/3 = E by omega, d, j]
    exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
  · have m : (k+1)*(k+3)/3 = Z*J := by
      rw [← z, ← j, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    refine ⟨by omega,m,?_⟩
    dsimp only
    rw [if_pos (show 3 ∣ k+4 by omega), if_pos (show 3 ∣ k+1 by omega),
        if_neg (show ¬ 3 ∣ k+3 by omega), if_neg (show ¬ 3 ∣ k by omega),
        show (k+4)/3 = E by omega, show (k+1)/3 = Z by omega, d, j]
    exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩

lemma translate {k Z J E D : ℕ} (big : 1268393623316648 ≤ k)
    (div : k%4 = 0) (a : ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)))
    (et : E.totient = Z.totient) (dt : D.totient = J.totient) :
    0 < E*D ∧ 2 ∣ E*D ∧ Z*J = E*D+1 ∧ Z.Coprime J ∧ (E*D).totient = 2*(Z*J).totient := by
  have ep : 0 < E := by rcases a with h|h <;> omega
  have dp : 0 < D := by rcases a with h|h <;> omega
  have ef : 4 ∣ E := by rcases a with h|h <;> omega
  have df : 4 ∣ D := by rcases a with h|h <;> omega
  have go : Z.Coprime J := odd_gcd (by rcases a with h|h <;> omega)
    (by rcases a with h|h <;> omega)
  have ge : E.gcd D = 4 := even_gcd ef df (by rcases a with h|h <;> omega)
  have gap : Z*J = E*D+1 := by
    rcases a with ⟨e,d,z,j⟩ | ⟨e,d,z,j⟩
    · rw [show Z = E+1 by omega, show D = 3*E+4 by omega, show J = 3*E+1 by omega]
      ring
    · rw [show E = Z+1 by omega, show J = D+3 by omega]
      nlinarith only [show D+1 = 3*Z by omega]
  have tot := Nat.totient_gcd_mul_totient_mul E D
  rw [ge,show Nat.totient 4 = 2 by decide,et,dt,← Nat.totient_mul go] at tot
  exact ⟨Nat.mul_pos ep dp,dvd_mul_of_dvd_left ((by decide : 2 ∣ 4).trans ef) D,
    gap,go,by omega⟩

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1 (one_large)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma table :
    ∀ a ∈ ({67,71,73,79,83} : Finset ℕ), ∀ b ∈ ({67,71,73,79,83} : Finset ℕ), a < b → ∀ t ∈ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ),
    (∀ i ∈ ({67,71,73,79,83} : Finset ℕ), i = a ∨ i = b ∨ i < t) →
    4*(t-1)*32836137597980331433839820800000*a*b <
      t*133532257844637925677812008996395*(a-1)*(b-1) →
    (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) := by decide

lemma ordered_pair {W : Finset ℕ} (size : W.card = 2) :
    ∃ a b : ℕ, a < b ∧ W = {a,b} := by
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp size
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨a,b,lt,eq⟩
  · exact ⟨b,a,lt,eq.trans (by ext; simp [or_comm])⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 750000 in
lemma tail_products {U : Finset ℕ} (sub : U ⊆ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ)) {a b : ℕ}
    (lt : a < b) (missing : ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ U = {a,b}) :
    a*b*(∏ p ∈ U, p) = 133532257844637925677812008996395 ∧
    (a-1)*(b-1)*(∏ p ∈ U, (p-1)) = 32836137597980331433839820800000 := by
  have ne : a ∉ ({b} : Finset ℕ) := by simp [lt.ne]
  have x : (∏ p ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ), p) = 133532257844637925677812008996395 := by decide
  have y : (∏ p ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ), (p-1)) = 32836137597980331433839820800000 := by decide
  rw [← prod_sdiff sub, missing, prod_insert ne, prod_singleton] at x y
  exact ⟨x,y⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
theorem listed_of_density {S : Finset ℕ}
    (pc : ∀ q ∈ S, q.Prime ∧ 2 < q) (size : S.card = 21)
    (low : 4*(∏ q ∈ S, (q-1)) < ∏ q ∈ S, q) : ∃ a b t : ℕ, (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧ S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b}) := by
  obtain ⟨cap,force⟩ := thin_of_density pc size low
  have ne : S.Nonempty := card_pos.mp (by omega)
  let t := S.max' ne
  let U := S.erase t
  have mem : t ∈ S := max'_mem S ne
  have top (q : ℕ) (hq : q ∈ S) : q ≤ t := le_max' S q hq
  have small : ∀ q ∈ U, q ≤ 83 := one_large
    (fun q h => ⟨(pc q h).1,(pc q h).2,cap q h⟩) size (by omega) mem top
  have sub : U ⊆ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) := by
    intro q hq
    have test : ∀ i : Fin 84, i.val.Prime → 2 < i.val → i.val ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) := by decide
    have pp := pc q (mem_of_mem_erase hq)
    exact test ⟨q,Nat.lt_succ_of_le (small q hq)⟩ pp.1 pp.2
  have card : (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ U).card = 2 := by
    rw [card_sdiff_of_subset sub, show ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ).card = 22 by decide]
    unfold U
    rw [card_erase_of_mem mem,size]
  have wide : 61 < t := by
    have lt : 61 ≤ t := top 61 (force 61 (by decide) (by decide) (by decide))
    by_contra! h
    have s : S ⊆ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ ({67,71,73,79,83} : Finset ℕ) := by
      intro q hq
      have test : ∀ i : Fin 62, i.val.Prime → 2 < i.val → i.val ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ ({67,71,73,79,83} : Finset ℕ) := by decide
      have p := pc q hq
      exact test ⟨q,by have := top q hq; omega⟩ p.1 p.2
    have le := card_le_card s
    rw [size] at le
    exact (by decide : ¬ 21 ≤ (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ ({67,71,73,79,83} : Finset ℕ)).card) le
  have choose (i : ℕ) (hi : i ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ U) : i ∈ ({67,71,73,79,83} : Finset ℕ) := by
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hi
    have test : ∀ j ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ), j ∈ ({67,71,73,79,83} : Finset ℕ) ∨ (j.Prime ∧ 2 < j ∧ j ≤ 61) := by decide
    rcases test i hb with yes|⟨p,h,s⟩
    · exact yes
    · exact (hn (mem_erase.mpr ⟨by omega,force i p h s⟩)).elim
  obtain ⟨a,b,lt,missing⟩ := ordered_pair card
  have ain : a ∈ ({67,71,73,79,83} : Finset ℕ) := choose a (by rw [missing]; simp)
  have bin : b ∈ ({67,71,73,79,83} : Finset ℕ) := choose b (by rw [missing]; simp)
  have tin : t ∈ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ) := by
    have test : ∀ i : Fin 114, i.val.Prime → 61 < i.val → i.val ∈ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ) := by decide
    exact test ⟨t,Nat.lt_succ_of_le (cap t mem)⟩ (pc t mem).1 wide
  have smaller (j : ℕ) (hj : j ∈ ({67,71,73,79,83} : Finset ℕ)) : j = a ∨ j = b ∨ j < t := by
    have hb : j ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) := (show ∀ i ∈ ({67,71,73,79,83} : Finset ℕ), i ∈ ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) by decide) j hj
    by_cases h : j ∈ U
    · exact Or.inr (Or.inr (lt_of_le_of_ne (top j (mem_of_mem_erase h)) (mem_erase.mp h).1))
    · have h' := mem_sdiff.mpr ⟨hb,h⟩
      rw [missing] at h'
      rcases mem_insert.mp h' with ja|jb
      · exact Or.inl ja
      · exact Or.inr (Or.inl (mem_singleton.mp jb))
  have num : 4*(t-1)*32836137597980331433839820800000*a*b <
      t*133532257844637925677812008996395*(a-1)*(b-1) := by
    obtain ⟨x,y⟩ := tail_products sub lt missing
    rw [← x,← y]
    rw [← mul_prod_erase S (fun p => p-1) mem, ← mul_prod_erase S (fun p => p) mem] at low
    have pos : 0 < (a-1)*(b-1)*a*b := by
      have test : ∀ i ∈ ({67,71,73,79,83} : Finset ℕ), 1 < i := by decide
      have ha := test a ain
      have hb := test b bin
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    simpa only [U,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_lt_mul_of_pos_right low pos
  refine ⟨a,b,t,table a ain b bin lt t tin smaller num,?_⟩
  rw [← missing, Finset.sdiff_sdiff_eq_self sub]
  exact (insert_erase mem).symm

def H1 : Prop :=
  ∀ i : ℕ, i = 2^37 → ∀ k Z J E D r : ℕ,
    1268393623316648 ≤ k → k+4 ≤ (2^186)^i → k%4 = 0 →
    ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)) →
    E.totient = Z.totient → D.totient = J.totient →
    let x := E*D
    let y := Z*J
    let S := y.primeFactors.erase r
    3 ∣ y → y.primeFactors.card = 22 → r ∈ y.primeFactors →
    (∀ q ∈ y.primeFactors, q ≤ r) →
    (∀ q ∈ S, q ≤ 239) → (4096 ≤ r → ∀ q ∈ S, q ≤ 113) →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ x → 73 ≤ p ∧ (∀ q ∈ S, q ≤ 2*p)) →
    (∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ x) → False

def H2 : Prop :=
  ∀ i : ℕ, i = 2^37 → ∀ k Z J E D r : ℕ,
    1268393623316648 ≤ k → k+4 ≤ (2^186)^i → k%4 = 0 →
    ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)) →
    E.totient = Z.totient → D.totient = J.totient →
    let x := E*D
    let y := Z*J
    let S := y.primeFactors.erase r
    3 ∣ y → y.primeFactors.card = 22 → r ∈ y.primeFactors →
    (∀ q ∈ y.primeFactors, q ≤ r) →
    263 ≤ r →
    ((¬ r ∣ Z ∧ ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ E) ∨
     (¬ r ∣ J ∧ ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ D)) →
    (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p^2 ∣ x) →
    (∀ p : ℕ, p.Prime → 2 < p → p^2 ∣ x →
      p ∣ r-1 ∧ 131 ≤ p ∧ 22789*r < p*(100*r+22689)) →
    (∃ a b t : ℕ, (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
      S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) → False

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1.H1 := by
  rintro simple repeatCase i hi k big lim div rem y fn hc three ⟨r,hr,top,low,high⟩ eq1 eq2
  obtain ⟨Z,J,E,D,layout⟩ : ∃ Z J E D : ℕ, ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)) := by
    rcases (show k%3 = 0 ∨ k%3 = 2 by omega) with m|m
    · exact ⟨k/3+1,k+1,k/3,k+4,Or.inl ⟨by omega,rfl,by omega,rfl⟩⟩
    · exact ⟨(k+1)/3,k+3,(k+4)/3,k,Or.inr ⟨by omega,rfl,by omega,rfl⟩⟩
  obtain ⟨_,prod,cmp⟩ := original layout
  have yid : y = Z*J := prod
  rw [yid] at hc three hr top low high
  obtain ⟨et,dt⟩ := cmp.mp ⟨eq1,eq2⟩
  obtain ⟨xp,ex,gap,go,eq⟩ := translate big div layout et dt
  by_cases h : ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ E*D
  · refine simple i hi k Z J E D r big lim div layout et dt three hc hr top low high ?_ h
    intro p pp hp dv
    exact ⟨lower_odd xp ex gap eq hc pp hp dv,separation xp ex gap eq hc hr top pp hp dv⟩
  push Not at h
  obtain ⟨p,pp,hp,sq⟩ := h
  obtain ⟨_,_,sr,_,den⟩ := repeated_profile xp ex gap eq hc hr top pp hp sq
  refine repeatCase i hi k Z J E D r big lim div layout et dt three hc hr top sr ?_
    ⟨p,pp,hp,sq⟩ ?_ ?_
  · by_cases rh : r ∣ Z
    · have nj : ¬ r ∣ J := by
        intro j
        have u := Nat.dvd_gcd rh j
        rw [go.gcd_eq_one] at u
        exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one u
      exact Or.inr ⟨nj,simple_away xp ex gap eq hc hr top (dvd_mul_left D E)
        (dvd_mul_left J Z) dt nj⟩
    · exact Or.inl ⟨rh,simple_away xp ex gap eq hc hr top (dvd_mul_right E D)
        (dvd_mul_right Z J) et rh⟩
  · intro q pq hq sq'
    obtain ⟨u,b,_,rate,_⟩ := repeated_profile xp ex gap eq hc hr top pq hq sq'
    exact ⟨u,b,rate⟩
  · have pc (q : ℕ) (hq : q ∈ (Z*J).primeFactors.erase r) : q.Prime ∧ 2 < q := by
      have mem := mem_of_mem_erase hq
      have pr := Nat.prime_of_mem_primeFactors mem
      have hd := Nat.dvd_of_mem_primeFactors mem
      refine ⟨pr,?_⟩
      have := pr.two_le
      by_contra! h
      rw [show q = 2 by omega] at hd
      omega
    exact listed_of_density pc (by rw [card_erase_of_mem hr,hc]) den

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1
