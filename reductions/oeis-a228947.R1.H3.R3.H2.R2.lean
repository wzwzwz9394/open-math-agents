import OMAReductions.R_oeis_a228947_R1_H3_R3

-- Reduction oeis-a228947.R1.H3.R3.H2.R2 of step oeis-a228947.R1.H3.R3.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A228947
-- The parent reduction by @kumagi supplies the valuation identity,
-- sigma_prod and sigma_mul_totient_le_sq. The latter inequality also
-- underlies Theorem 1 of Iannucci (JIS 20, 2017, article 17.6.2).
-- Here a weighted product turns the valuation identity into an exponential
-- lower bound for m. At a prime q other than l, the first unit of valuation
-- costs at least 284 after weighting by the 105th power of the local
-- abundancy. Each additional unit costs at least q^3, hence at least 343.
-- All inequalities below are integral.

namespace OMA.R_oeis_a228947_R1_H3_R3_H2_R2
open ArithmeticFunction Finset OMA.R_oeis_a228947_R1_H3_R3

set_option maxHeartbeats 4000000 in
private lemma price (q : ℕ) : 284 * q^105 ≤ q * (q+1)^105 := by
  by_cases h : q < 284
  · have small : ∀ u : Fin 284, 284 * u.val^105 ≤ u.val * (u.val+1)^105 := by
      decide +kernel
    exact small ⟨q,h⟩
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

private lemma grow (a : ℕ) : 6*a+3 ≤ 3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ _ (a+1)]; omega

private lemma geom_low (q e : ℕ) (he : 1 ≤ e) :
    (q+1) * q^(2*e-1) ≤ (∑ i ∈ range (2*e+1), q^i) := by
  let k := 2*e-1
  have hk : 2*e = k+1 := by dsimp [k]; omega
  change (q+1)*q^k ≤ _
  rw [hk, sum_range_succ, sum_range_succ, pow_succ']
  rw [add_mul, one_mul, add_comm (q * q^k)]
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _

private lemma cost {q e l : ℕ} (hq : 7 ≤ q) (hl : 3 ≤ l) (hp : l.Prime)
    (h : ∃ a : ℕ, 0 < a ∧ 2*e+1 = l^a) :
    284^((2*e+1).factorization l) * (q^(2*e))^105 ≤ q^e * ((∑ i ∈ range (2*e+1), q^i))^105 := by
  obtain ⟨a, ha, he⟩ := h
  cases a with
  | zero => omega
  | succ a =>
    have hcost : 3*a+1 ≤ e := by
      have := (grow a).trans (Nat.pow_le_pow_left hl (a+1))
      omega
    have hq3 : 284 ≤ q^3 :=
      le_trans (by decide : 284 ≤ 7^3) (Nat.pow_le_pow_left hq _)
    have hqe : 284^a * q ≤ q^e := by
      calc 284^a * q ≤ (q^3)^a * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq3 _)
           _ = q^(3*a+1) := by rw [pow_succ q (3*a), pow_mul]
           _ ≤ q^e := Nat.pow_le_pow_right (by omega) hcost
    have hf : (2*e+1).factorization l = a+1 := by rw [he, Nat.factorization_pow_self hp]
    rw [hf, pow_succ 284]
    have hu : q^(2*e) = q * q^(2*e-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc
      _ = 284^a * (284*q^105) * (q^(2*e-1))^105 := by rw [hu, mul_pow]; simp only [mul_assoc]
      _ ≤ 284^a * (q*(q+1)^105) * (q^(2*e-1))^105 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price q))
      _ = (284^a*q) * ((q+1)*q^(2*e-1))^105 := by rw [mul_pow]; simp only [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul hqe (Nat.pow_le_pow_left (geom_low q e (by omega)) _)

private lemma budget {m l : ℕ} (hl : l ∈ m.primeFactors)
    (hl3 : 3 ≤ l)
    (hpow : ∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a)
    (hres : ∀ q ∈ m.primeFactors.erase l, l ∣ q-1)
    (hsum : (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l) :
    (284^(2*m.factorization l)) *
      (∏ q ∈ m.primeFactors.erase l, q^(2*m.factorization q))^105 ≤
    (∏ q ∈ m.primeFactors.erase l, q^m.factorization q) *
      (∏ q ∈ m.primeFactors.erase l, (∑ i ∈ range (2*(m.factorization q)+1), q^i))^105 := by
  rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_pow, ← prod_pow,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod'
  intro q hq
  have hmem := (mem_erase.mp hq).2
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hq7 : 7 ≤ q := by
    have hq2 := hp.two_le
    have hd := hres q hq
    have hle := Nat.le_of_dvd (show 0 < q-1 by omega) hd
    by_contra! hsmall
    have hlodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hl).odd_of_ne_two (by omega))
    have hqodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hq5 : q = 5 := by omega
    have hl3a : l = 3 := by omega
    rw [hq5, hl3a] at hd
    norm_num at hd
  exact cost hq7 hl3 (Nat.prime_of_mem_primeFactors hl) (hpow q hmem)

private lemma golden (n : ℕ) (h : sigma 1 n = n + Nat.totient n) :
    100000 * sigma 1 n ≤ 161804 * n := by
  have hmul := sigma_mul_totient_le_sq n
  rw [h] at hmul ⊢
  by_contra! hn
  have hb : 61804*n < 100000 * Nat.totient n := by omega
  nlinarith [Nat.mul_self_lt_mul_self hb, Nat.mul_le_mul_left n hb.le]

private lemma local3 (e : ℕ) (he : 4 ≤ e) :
    9841 * 3^(2*e) ≤ 6561 * (∑ i ∈ range (2*e+1), 3^i) := by
  have hh := OMA.R_oeis_a228947_R1_H3_R3.geom_sum_mul (show 1 ≤ 3 by decide) (2*e+1)
  rw [pow_succ] at hh
  have hl : 6561 ≤ 3^(2*e) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 8 ≤ 2*e by omega)
  norm_num at hh
  omega

private lemma combine {u v x y b c : ℕ} (hu : 0 < u)
    (h : b*u ≤ c*v) (hgold : 100000*(v*y) ≤ 161804*(u*x)) :
    (b*100000)*y ≤ (c*161804)*x := by
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    u*((b*100000)*y) = b*u*(100000*y) := by ring
    _ ≤ c*v*(100000*y) := Nat.mul_le_mul_right _ h
    _ = c*(100000*(v*y)) := by ring
    _ ≤ c*(161804*(u*x)) := Nat.mul_le_mul_left _ hgold
    _ = u*((c*161804)*x) := by ring

private lemma finish {x y L R z a b : ℕ} (hx : 0 < x)
    (h : z*x^105 ≤ R*y^105) (hr : a*y ≤ b*x) :
    L*z*a^105 ≤ L*R*b^105 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx 105)
  calc
    L*z*a^105*x^105 = L*a^105*(z*x^105) := by ring
    _ ≤ L*a^105*(R*y^105) := Nat.mul_le_mul_left _ h
    _ = L*R*(a*y)^105 := by rw [mul_pow]; ring
    _ ≤ L*R*(b*x)^105 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = L*R*b^105*x^105 := by rw [mul_pow]; ring

private lemma weighted {m l b c : ℕ} (ho : Odd m) (hl : l ∈ m.primeFactors)
    (hlo : Odd l)
    (hpow : ∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a)
    (hres : ∀ q ∈ m.primeFactors.erase l, l ∣ q-1)
    (hsum : (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l)
    (heq : sigma 1 (m^2) = m^2 + Nat.totient (m^2))
    (h : b*l^(2*m.factorization l) ≤ c*(∑ i ∈ range (2*(m.factorization l)+1), l^i)) :
    l^m.factorization l * 284^(2*m.factorization l) * (b*100000)^105 ≤
      m * (c*161804)^105 := by
  have hm := ho.pos
  have hl3 : 3 ≤ l := by have := (Nat.prime_of_mem_primeFactors hl).two_le; have := Nat.odd_iff.mp hlo; omega
  have hm2 : m^2 = ∏ q ∈ m.primeFactors, q^(2*m.factorization q) := by
    have he := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm.ne')
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.factorization_pow] at he
    simpa only [Finsupp.smul_apply,smul_eq_mul] using he
  have hs : sigma 1 (m^2) = ∏ q ∈ m.primeFactors, (∑ i ∈ range (2*(m.factorization q)+1), q^i) :=
    sigma_prod _ hm.ne'
  have hgold := golden _ heq
  rw [hs, hm2, ← mul_prod_erase _ _ hl, ← mul_prod_erase _ (fun q => q^(2*m.factorization q)) hl] at hgold
  have hratio := combine (pow_pos (by omega : 0 < l) _) h hgold
  have hx : 0 < ∏ q ∈ m.primeFactors.erase l, q^(2*m.factorization q) := by
    apply prod_pos
    intro q hq
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos _
  have hc := finish (L := l^m.factorization l) hx (budget hl hl3 hpow hres hsum) hratio
  rw [mul_prod_erase _ (fun q => q^m.factorization q) hl, ← Nat.prod_primeFactors_pow_factorization hm.ne'] at hc
  exact hc

private lemma lower3 {e m : ℕ} (he : 4 ≤ e)
    (h : 3^e * 284^(2*e) * (9841*100000)^105 ≤ m * (6561*161804)^105) :
    1197913540526396969 ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (6561*161804:ℕ)^105 by decide)
  calc
    _ ≤ 3^4 * 284^8 * (9841*100000)^105 := by decide +kernel
    _ ≤ 3^e * 284^(2*e) * (9841*100000)^105 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    _ ≤ _ := h

private lemma lower5 {l e m : ℕ} (hl : 5 ≤ l) (he : 12 ≤ e)
    (h : l^e * 284^(2*e) * (1*100000)^105 ≤ m * (1*161804)^105) :
    2 * 10^45 ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (1*161804:ℕ)^105 by decide)
  calc
    _ ≤ 5^12 * 284^24 * (1*100000)^105 := by decide +kernel
    _ ≤ l^e * 284^(2*e) * (1*100000)^105 := by
      have hle := (Nat.pow_le_pow_left hl 12).trans (Nat.pow_le_pow_right (by omega) he)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hle (Nat.pow_le_pow_right (by decide) (by omega)))
    _ ≤ _ := h

/-- At l = 3 the first nine terms already consume nearly all the available
abundancy. The second bound scales exponentially with the valuation. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1197913540526396969 ≤ m → 4 ≤ m.primeFactors.card →
    3 ∈ m.primeFactors →
    (∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = 3^a) →
    (∀ q ∈ m.primeFactors.erase 3, 3 ∣ q-1) →
    4 ≤ m.factorization 3 →
    (∑ q ∈ m.primeFactors.erase 3, (2*m.factorization q+1).factorization 3) =
      2*m.factorization 3 →
    3^m.factorization 3 * 284^(2*m.factorization 3) * (9841*100000)^105 ≤
      m * (6561*161804)^105 →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

/-- Larger common prime. The lower bound is uniform in l. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 2 * 10^45 ≤ m → 4 ≤ m.primeFactors.card →
    ∀ l ∈ m.primeFactors, 5 ≤ l → Odd l →
    (∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ q ∈ m.primeFactors.erase l, l ∣ q-1) →
    l < m.primeFactors.card →
    l^2 ≤ 2*m.factorization l+1 →
    (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l →
    l^m.factorization l * 284^(2*m.factorization l) * 100000^105 ≤
      m * 161804^105 →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R3.H2 := by
  intro small large m ho hk l hl hlo hpow hres hcard hhigh hsum heq
  by_cases h3 : l = 3
  · subst l
    have h4 : 4 ≤ m.factorization 3 := by norm_num at hhigh; omega
    have w := weighted ho hl hlo hpow hres hsum heq (local3 _ h4)
    exact small m ho (lower3 h4 w) hk hl hpow hres h4 hsum w heq
  have h5 : 5 ≤ l := by
    have := (Nat.prime_of_mem_primeFactors hl).two_le
    have := Nat.odd_iff.mp hlo
    omega
  have h12 : 12 ≤ m.factorization l := by
    have := Nat.pow_le_pow_left h5 2
    norm_num at this
    omega
  have hf : 1*l^(2*m.factorization l) ≤ 1*(∑ i ∈ range (2*(m.factorization l)+1), l^i) := by
    simp only [one_mul]
    rw [sum_range_succ]
    exact Nat.le_add_left _ _
  have w := weighted ho hl hlo hpow hres hsum heq hf
  have hm := lower5 h5 h12 w
  simp only [one_mul] at w
  exact large m ho hm hk l hl h5 hlo hpow hres hcard hhigh hsum w heq

end OMA.R_oeis_a228947_R1_H3_R3_H2_R2
