import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1 (separation double_gap translate twenty_one)

theorem two_factors {p q r : Nat} (qr : q ≤ r)
    (rate : 22689*p*q*(r-1) < 22789*(p-1)*(q-1)*r) :
    22789 < 100*p := by
  have cmp : (q-1)*r ≤ q*(r-1) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    omega
  have h : (22689*p)*(q*(r-1)) < (22789*(p-1))*(q*(r-1)) := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le rate (by
      rw [Nat.mul_assoc (22789*(p-1))]
      exact Nat.mul_le_mul_left _ cmp)
  have f := Nat.lt_of_mul_lt_mul_right h
  rw [Nat.mul_sub, Nat.mul_one] at f
  omega

theorem ceiling {p r : Nat} (up : p ≤ 227)
    (rate : 22789*r < p*(100*r+22689)) :
    r < 255*p := by
  have a : p*(100*r) ≤ 227*(100*r) := Nat.mul_le_mul_right _ up
  rw [Nat.mul_add, Nat.mul_comm p 22689] at rate
  omega

theorem multiplicity {p r : Nat} (low : 131 ≤ p) (up : p ≤ 227)
    (rate : 22789*r < p*(100*r+22689)) (large : 1 < r) :
    ¬ 2*p*p ∣ r-1 := by
  intro dvd
  have top := ceiling up rate
  have f := Nat.le_of_dvd (show 0 < r-1 by omega) dvd
  have g : 255*p ≤ 2*p*p := Nat.mul_le_mul_right p (by omega)
  omega

set_option maxHeartbeats 1500000 in
theorem four_table :
    ∀ i : Fin 48, ∃ d : Fin 20, 2 ≤ d.val ∧
      (d.val ∣ (229+i.val) ∨ d.val ∣ 4*(229+i.val)+1) := by
  decide

set_option maxHeartbeats 1500000 in
theorem two_table :
    ∀ i : Fin 42, ∃ d : Fin 20, 2 ≤ d.val ∧
      (d.val ∣ (512+i.val) ∨ d.val ∣ 2*(512+i.val)+1) := by
  decide

theorem window {p Q : Nat}
    (low : 229 ≤ p) (pos : 1 < Q) (up : Q < 1109)
    (dvd : 2*p ∣ Q-1)
    (clear : ∀ d : Fin 20, 2 ≤ d.val → ¬ d.val ∣ p ∧ ¬ d.val ∣ Q) :
    Q = 2*p+1 ∧ Q < 1024 := by
  obtain ⟨m, hm⟩ := dvd
  have sm : m < 3 := by
    apply Nat.lt_of_not_ge
    intro lg
    have e := Nat.mul_le_mul_left (2*p) lg
    rw [Nat.mul_comm (2*p) 3] at e
    omega
  have ne : m ≠ 0 := by
    intro eq
    rw [eq, Nat.mul_zero] at hm
    omega
  have key : m = 1 := by
    by_cases h : m = 1
    · exact h
    · have h2 : m = 2 := by omega
      rw [h2, Nat.mul_comm (2*p) 2] at hm
      obtain ⟨d,hlo,ob⟩ := four_table ⟨p-229,by omega⟩
      change d.val ∣ 229+(p-229) ∨ d.val ∣ 4*(229+(p-229))+1 at ob
      rw [show 229+(p-229)=p by omega, show 4*p+1=Q by omega] at ob
      exact False.elim (ob.elim (clear d hlo).1 (clear d hlo).2)
  rw [key,Nat.mul_one] at hm
  refine ⟨by omega, ?_⟩
  apply Nat.lt_of_not_ge
  intro hi
  obtain ⟨d,hlo,ob⟩ := two_table ⟨p-512,by omega⟩
  change d.val ∣ 512+(p-512) ∨ d.val ∣ 2*(512+(p-512))+1 at ob
  rw [show 512+(p-512)=p by omega, show 2*p+1=Q by omega] at ob
  exact ob.elim (clear d hlo).1 (clear d hlo).2

lemma second_rate {x p q : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (pp : p.Prime) (hp : 2 < p) (dp : p ∣ x)
    (pq : q.Prime) (hq : 2 < q) (dq : q ∣ x) (ne : p ≠ q) :
    2*p*q*x.totient ≤ (p-1)*(q-1)*x := by
  have sub : ({2, p, q} : Finset ℕ) ⊆ x.primeFactors := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ex, xp.ne'⟩
    rcases mem_insert.mp ht with rfl | ht
    · exact Nat.mem_primeFactors.mpr ⟨pp, dp, xp.ne'⟩
    rw [mem_singleton.mp ht]
    exact Nat.mem_primeFactors.mpr ⟨pq, dq, xp.ne'⟩
  have v := OMA.R_oeis_a318988_R2_H3_R1.exchange
    (fun t => t) (fun t => t-1) {2, p, q} x.primeFactors
    (card_le_card sub) (fun t _ => Nat.sub_le _ _) (by
      intro t ht hn
      exact False.elim (hn (sub ht)))
  have h2 : 2 ∉ ({p, q} : Finset ℕ) := by
    intro h
    exact (mem_insert.mp h).elim hp.ne (fun h => hq.ne (mem_singleton.mp h))
  have hne : p ∉ ({q} : Finset ℕ) := fun h => ne (mem_singleton.mp h)
  simp only [prod_insert h2, prod_insert hne, prod_singleton,
    show (2 : ℕ) - 1 = 1 by decide, one_mul] at v
  rw [← Nat.mul_assoc 2 p q] at v
  have upper := Nat.mul_le_mul_left (x / ∏ t ∈ x.primeFactors, t) v
  rw [mul_left_comm _ (2*p*q), ← Nat.totient_eq_div_primeFactors_mul,
    mul_left_comm _ ((p-1)*(q-1)), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)] at upper
  exact upper

set_option maxHeartbeats 1000000 in
lemma density_two {x y r p q : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22) (hr : r ∈ y.primeFactors)
    (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x)
    (pq : q.Prime) (hq : 2 < q) (dq : q ∣ x) (ne : p ≠ q) :
    22689*p*q*(r-1) < 22789*(p-1)*(q-1)*r := by
  have a := second_rate xp ex pp hp dv pq hq dq ne
  rw [eq, show 2*p*q*(2*y.totient) = 4*p*q*y.totient by ring] at a
  have lower := a.trans_lt (Nat.mul_lt_mul_of_pos_left
    (show x < y by omega) (Nat.mul_pos (show 0 < p-1 by omega) (show 0 < q-1 by omega)))
  have small : 4*p*q*(∏ t ∈ y.primeFactors, (t-1)) <
      (p-1)*(q-1)*(∏ t ∈ y.primeFactors, t) := by
    by_contra! h
    have z := Nat.mul_le_mul_left (y / ∏ t ∈ y.primeFactors, t) h
    rw [mul_left_comm _ ((p-1)*(q-1)), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y),
      mul_left_comm _ (4*p*q), ← Nat.totient_eq_div_primeFactors_mul] at z
    exact (not_le_of_gt lower) z
  rw [← mul_prod_erase y.primeFactors (fun t => t-1) hr,
      ← mul_prod_erase y.primeFactors (fun t => t) hr] at small
  have pc (t : ℕ) (ht : t ∈ y.primeFactors.erase r) : t.Prime ∧ 2 < t := by
    have mem := mem_of_mem_erase ht
    have pr := Nat.prime_of_mem_primeFactors mem
    have hd := Nat.dvd_of_mem_primeFactors mem
    refine ⟨pr,?_⟩
    have := pr.two_le
    by_contra! h
    rw [show t = 2 by omega] at hd
    omega
  let A := ∏ t ∈ y.primeFactors.erase r, t
  let B := ∏ t ∈ y.primeFactors.erase r, (t-1)
  have s : 22689*A ≤ 91156*B := twenty_one pc (by rw [card_erase_of_mem hr, hc])
  have v : 4*p*q*(r-1)*B < (p-1)*(q-1)*r*A := by
    simpa only [A, B, mul_assoc] using small
  have j := Nat.mul_le_mul_left (p*q*(r-1)) s
  have lt : 22689*p*q*(r-1)*A < 22789*(p-1)*(q-1)*r*A := by
    nlinarith only [j, Nat.mul_lt_mul_of_pos_left v (show 0 < 22789 by decide)]
  exact Nat.lt_of_mul_lt_mul_right lt

-- Removing one copy of p strips the forced factor p from the totient.
-- The equivalence applies to arbitrary powers and products, not just primes.
theorem transfer {x y r p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22) (hr : r ∈ y.primeFactors)
    (top : ∀ q ∈ y.primeFactors, q ≤ r) (rr : 263 ≤ r)
    (pp : p.Prime) (hp : 2 < p) (sq : p^2 ∣ x) :
    ∀ d : ℕ, (∀ t : ℕ, t.Prime → t ∣ d → 2 < t ∧ t ∣ x) →
      (d ∣ (x/p).totient ↔ 2*p*d ∣ r-1) := by
  intro d hd
  rw [pow_two] at sq
  have px : p ∣ x := (dvd_mul_right p p).trans sq
  have div : p ∣ x/p := Nat.dvd_of_mul_dvd_mul_left pp.pos
    (by rw [Nat.mul_div_cancel' px]; exact sq)
  have co : x.Coprime y := by
    rw [gap, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  let A := y / (∏ t ∈ y.primeFactors, t)
  let B := ∏ t ∈ y.primeFactors.erase r, (t-1)
  have ay : A ∣ y :=
    ⟨∏ t ∈ y.primeFactors, t, (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y)).symm⟩
  have lift : ∀ t : ℕ, t.Prime → t ∣ p*d → 2 < t ∧ t ∣ x := by
    intro t ht dv
    rcases ht.dvd_mul.mp dv with u | u
    · rcases (Nat.dvd_prime pp).mp u with h | h
      · exact (ht.ne_one h).elim
      · rw [h]; exact ⟨hp,px⟩
    · exact hd t ht u
  have fact : p*(x/p).totient = (2*A*B)*(r-1) := by
    rw [← Nat.totient_mul_of_prime_of_dvd pp div, Nat.mul_div_cancel' px,
      eq, Nat.totient_eq_div_primeFactors_mul,
      ← mul_prod_erase y.primeFactors (fun t => t-1) hr]
    change 2*(A*((r-1)*B)) = _
    ac_rfl
  have dc : (p*d).Coprime (2*A*B) := by
    change Nat.gcd (p*d) (2*A*B) = 1
    by_contra ng
    obtain ⟨t, pt, hg⟩ := Nat.exists_prime_and_dvd ng
    obtain ⟨lt,tx⟩ := lift t pt (hg.trans (Nat.gcd_dvd_left _ _))
    rcases pt.dvd_mul.mp (hg.trans (Nat.gcd_dvd_right (p*d) (2*A*B))) with ha | hb
    · rcases pt.dvd_mul.mp ha with ht | hA
      · exact (not_le_of_gt lt) (Nat.le_of_dvd (by decide : 0 < 2) ht)
      · have g := Nat.dvd_gcd tx (hA.trans ay)
        rw [co.gcd_eq_one] at g
        exact pt.not_dvd_one g
    · obtain ⟨q, hq, tq⟩ := (pt.prime.dvd_finsetProd_iff (fun q : ℕ => q-1)).mp hb
      have pq := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
      have qy := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hq)
      have h := pq.two_le
      have qo : 2 < q := by
        by_contra! h'
        rw [show q = 2 by omega] at qy
        omega
      exact (not_lt_of_ge (separation xp ex gap eq hc hr top pt lt tx q hq))
        (double_gap pt lt pq qo tq)
  rw [Nat.mul_assoc 2 p d]
  constructor
  · intro h
    have u := Nat.mul_dvd_mul_left p h
    rw [fact] at u
    have v := dc.dvd_of_dvd_mul_left u
    obtain ⟨b,hb⟩ := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two (by omega)
    have hbr : r-1 = 2*b := by omega
    rw [hbr] at v ⊢
    have cp : (p*d).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬ 2 ∣ p*d from fun e => (Nat.lt_irrefl 2) (lift 2 Nat.prime_two e).1)).symm
    exact Nat.mul_dvd_mul_left 2 (cp.dvd_of_dvd_mul_left v)
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left pp.pos
    rw [fact]
    exact dvd_mul_of_dvd_right ((dvd_mul_left (p*d) 2).trans h) _

lemma odd_large {p : ℕ} (pp : p.Prime) (hp : 2 < p)
    (bound : 22789 < 100*p) : 229 ≤ p := by
  obtain ⟨j,hj⟩ := pp.odd_of_ne_two (by omega)
  omega

lemma no_small_divisor {p d : ℕ} (pp : p.Prime) (lo : 2 ≤ d) (hi : d < p) :
    ¬ d ∣ p := by
  intro dv
  rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega

lemma same_factor {p r : ℕ} (pp : p.Prime) (lp : 229 ≤ p)
    (pr : r.Prime) (rr : 263 ≤ r) (dvd : 2*p*p ∣ r-1) :
    209765 ≤ r := by
  obtain ⟨m,hm⟩ := dvd
  have large : 2 ≤ m := by
    by_contra! h
    rcases (show m = 0 ∨ m = 1 by omega) with z|u
    · rw [z,mul_zero] at hm
      omega
    · rw [u,mul_one] at hm
      have np := no_small_divisor (d:=3) pp (by decide) (by omega)
      have nr := no_small_divisor (d:=3) pr (by decide) (by omega)
      apply nr
      rw [show r = 2*p*p+1 by omega,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,
        Nat.mul_mod (2*p) p 3,Nat.mul_mod 2 p 3]
      rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with v|v <;> rw [v] <;> decide
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 lp) lp
  have b := Nat.mul_le_mul a large
  omega

lemma supported_prime {t x : ℕ} (pt : t.Prime) (ht : 2 < t) (tx : t ∣ x) :
    ∀ q : ℕ, q.Prime → q ∣ t → 2 < q ∧ q ∣ x := by
  intro q hq dv
  rcases (Nat.dvd_prime pt).mp dv with h|h
  · exact (hq.ne_one h).elim
  · rw [h]; exact ⟨ht,tx⟩

set_option maxHeartbeats 1000000 in
lemma shared_distinct {p t r : ℕ} (a : 229 ≤ p) (b : 229 ≤ t)
    (rr : 2*p*t < r)
    (rate : 22689*p*t*(r-1) < 22789*(p-1)*(t-1)*r) : 400000 < r := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by
    intro h
    nlinarith only [a, h])
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by
    intro h
    nlinarith only [b, h])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) rr))
  simp only [Nat.succ_sub_one] at rate
  simp only [Nat.succ_eq_add_one] at a b rr rate ⊢
  have small : i*j < k := by
    nlinarith only [rr, Nat.zero_le i, Nat.zero_le j, Nat.zero_le (i*j)]
  have cmp : 22689*(i+1)*(j+1) < 22789*(i*j+1) := by
    have h : 22689*(i+1)*(j+1)*k < 22789*(i*j+1)*k := by
      nlinarith only [rate, small]
    exact Nat.lt_of_mul_lt_mul_right h
  have am : 4*(i*j) ≤ (i+j)*(i+j) := by
    rcases le_total i j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [Nat.zero_le (d*d)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [Nat.zero_le (d*d)]
  have large : 900 < i+j := by
    apply lt_of_not_ge
    intro h
    have bound := Nat.mul_le_mul_right (i+j) h
    nlinarith only [cmp, am, bound, a, b]
  nlinarith only [cmp, large, rr]

-- Only the bounded prime configurations. After cancelling one copy
-- of p, no odd prime of x can occur in the remaining totient.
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
    263 ≤ r →
    ((¬ r ∣ Z ∧ ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ E) ∨
     (¬ r ∣ J ∧ ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ D)) →
    (∀ p : ℕ, p.Prime → 2 < p → p^2 ∣ x →
      p ∣ r-1 ∧ 131 ≤ p ∧ 22789*r < p*(100*r+22689)) →
    (∃ a b t : ℕ, (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
      S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) →
    ∀ p : ℕ, p.Prime → 2 < p → p^2 ∣ x → 2*p ∣ r-1 →
    ((p ≤ 227 ∧ r < 255*p) ∨ (229 ≤ p ∧ r = 2*p+1 ∧ r < 1024)) →
    (∀ q : ℕ, q.Prime → 2 < q → q ∣ x → q ≠ p → 229 ≤ q ∧ (p ≤ 227 → r < q)) →
    (∀ t : ℕ, t.Prime → 2 < t → t ∣ x → ¬ t ∣ (x/p).totient) → False

-- Larger primes. The equivalence controls products and arbitrary
-- multiplicities, even when r is larger than all the numerical cutoffs.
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
    (∀ p : ℕ, p.Prime → 2 < p → p^2 ∣ x →
      p ∣ r-1 ∧ 131 ≤ p ∧ 22789*r < p*(100*r+22689)) →
    (∃ a b t : ℕ, (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
      S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) →
    ∀ p : ℕ, p.Prime → 2 < p → p^2 ∣ x → 2*p ∣ r-1 →
    1109 ≤ r →
    (∀ q : ℕ, q.Prime → 2 < q → q ∣ x → 229 ≤ q) →
    (∀ d : ℕ, (∀ t : ℕ, t.Prime → t ∣ d → 2 < t ∧ t ∣ x) →
      (d ∣ (x/p).totient ↔ 2*p*d ∣ r-1)) →
    (∀ t : ℕ, t.Prime → 2 < t → t ∣ x → t ∣ (x/p).totient →
      209765 ≤ r ∧ (t = p ∨ 400000 < r)) → False

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro bounded large i hi k Z J E D r big lim div layout et dt
  dsimp only
  intro three hc hr top rr away existsP profile listed
  obtain ⟨xp,ex,gap,_,eq⟩ := translate big div layout et dt
  obtain ⟨p,pp,hp,sq⟩ := existsP
  obtain ⟨dv,lp,rate⟩ := profile p pp hp sq
  have pr := Nat.prime_of_mem_primeFactors hr
  have px : p ∣ E*D := (dvd_mul_right p p).trans (show p*p ∣ E*D by simpa only [pow_two] using sq)
  have pl : p < r := by
    have := Nat.le_of_dvd (show 0 < r-1 by omega) dv
    omega
  have transport := transfer xp ex gap eq hc hr top rr pp hp sq
  have twice : 2*p ∣ r-1 := by
    have one : ∀ t : ℕ, t.Prime → t ∣ 1 → 2 < t ∧ t ∣ E*D :=
      fun t pt h => (pt.not_dvd_one h).elim
    simpa only [mul_one] using (transport 1 one).mp (one_dvd _)
  have others (q : ℕ) (pq : q.Prime) (hq : 2 < q) (dq : q ∣ E*D) (ne : q ≠ p) :
      229 ≤ q :=
    odd_large pq hq (two_factors pl.le (density_two xp ex gap eq hc hr pq hq dq pp hp px ne))
  have inter (t : ℕ) (pt : t.Prime) (ht : 2 < t) (tx : t ∣ E*D)
      (share : t ∣ (E*D/p).totient) :
      209765 ≤ r ∧ (t = p ∨ 400000 < r) := by
    have tr := (transport t (supported_prime pt ht tx)).mp share
    have cut := Nat.le_of_dvd (show 0 < r-1 by omega) tr
    have le : t ≤ r := by
      have l := Nat.le_of_dvd (show 0 < r-1 by omega) ((dvd_mul_left t (2*p)).trans tr)
      omega
    by_cases h : t = p
    · subst t
      have b : 229 ≤ p := by
        obtain ⟨j,hj⟩ := pp.odd_of_ne_two (by omega)
        by_contra! h
        exact multiplicity lp (by omega) rate (by omega) tr
      exact ⟨same_factor pp b pr rr tr, Or.inl rfl⟩
    · have cmp := density_two xp ex gap eq hc hr pp hp px pt ht tx (Ne.symm h)
      have a := odd_large pp hp (two_factors le cmp)
      have b := others t pt ht tx h
      have z := shared_distinct a b (show 2*p*t < r by omega) cmp
      exact ⟨by omega, Or.inr z⟩
  by_cases small : p ≤ 227 ∨ r < 1109
  · have branch : (p ≤ 227 ∧ r < 255*p) ∨ (229 ≤ p ∧ r = 2*p+1 ∧ r < 1024) := by
      by_cases h : p ≤ 227
      · exact Or.inl ⟨h,ceiling h rate⟩
      have high : 229 ≤ p := by
        obtain ⟨j,hj⟩ := pp.odd_of_ne_two (by omega)
        omega
      refine Or.inr ⟨high,window high (by omega) (by omega) twice ?_⟩
      intro d low
      have ld := d.isLt
      exact ⟨no_small_divisor pp low (by omega),no_small_divisor pr low (by omega)⟩
    have cap : r < 57885 := by omega
    refine bounded i hi k Z J E D r big lim div layout et dt three hc hr top rr away profile
      listed p pp hp sq twice branch ?_ ?_
    · intro q pq hq dq ne
      refine ⟨others q pq hq dq ne, ?_⟩
      intro low
      by_contra! le
      have g := two_factors le (density_two xp ex gap eq hc hr pp hp px pq hq dq (Ne.symm ne))
      omega
    · intro t pt ht tx share
      have z := (inter t pt ht tx share).1
      omega
  · have high : 229 ≤ p := by
      obtain ⟨j,hj⟩ := pp.odd_of_ne_two (by omega)
      omega
    refine large i hi k Z J E D r big lim div layout et dt three hc hr top rr away profile
      listed p pp hp sq twice (by omega) ?_ transport inter
    intro q pq hq dq
    by_cases h : q = p
    · rw [h]; exact high
    · exact others q pq hq dq h

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
