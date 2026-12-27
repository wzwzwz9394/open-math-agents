import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1.H1.R1
-- Credit: @ordinarybob

/-!
Every primitively abundant odd number with prime factors 3, 5, 43 and five larger primes,
where v₃(n) ≥ 4 and v₅(n) = 1, is pseudoperfect.

Because v₅(n) = 1 and 3 ∣ n, we have 6 = σ(5) ∣ σ(n) and 3 ∣ 2n, so the excess E = σ(n) - 2n
is a multiple of 6. Since n / 3 is deficient, E < σ(5w) = 6 σ(w), where n = 3^a * 5 * w with
gcd(15, w) = 1. Abundancy forces the largest prime factor of w to satisfy p₅ < 1200.
The proper divisors of 405 = 3^4 * 5 have subset sums realizing every multiple 6k for
0 ≤ k ≤ 53, and since 43 ≤ 53 and every remaining prime factor satisfies p ≤ 1199 ≤ 53 * 44,
every k ≤ 53 σ(w) is a combination ∑_{d ∣ w} c(d) d with 0 ≤ c(d) ≤ 53. Lifting each c(d)
to a subset sum of proper divisors of 405 multiplied by d produces a subset of proper divisors
of n summing to E.
-/

namespace OMA.OddWeirdEight43H1

open Finset ArithmeticFunction
open scoped BigOperators

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_add {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) + p ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le
    omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

private lemma sigma_prime_pow_bound_ge {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p)
    (e : ℕ) : sigma 1 (p ^ e) * (q - 1) < p ^ e * q := by
  have h1 := sigma_prime_pow_mul_pred_lt hp e
  have hp2 : 2 ≤ p := hp.two_le
  have h2 : p * (q - 1) ≤ q * (p - 1) := by
    have h2a : q * (p - 1) = p * q - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
    have h2b : p * (q - 1) = p * q - p := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [h2a, h2b]
    exact Nat.sub_le_sub_left hqp (p * q)
  have h3 : sigma 1 (p ^ e) * (q - 1) * (p - 1) < p ^ e * q * (p - 1) := by
    calc
      sigma 1 (p ^ e) * (q - 1) * (p - 1)
          = sigma 1 (p ^ e) * (p - 1) * (q - 1) := by ring
      _ < p ^ e * p * (q - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (q - 1)) := by ring
      _ ≤ p ^ e * (q * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = p ^ e * q * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sigma_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.sum_pos
    (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hn))
    ⟨1, Nat.one_mem_divisors.mpr hn⟩

private lemma le_sigma_self {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private def MultCovered (m M : ℕ) : Prop :=
  ∀ k ≤ M * sigma 1 m, ∃ c : ℕ → ℕ, (∀ d ∈ m.divisors, c d ≤ M) ∧ ∑ d ∈ m.divisors, c d * d = k

private lemma multCovered_one (M : ℕ) : MultCovered 1 M := by
  intro k hk
  have hsig : sigma 1 1 = 1 := by simp
  rw [hsig, mul_one] at hk
  refine ⟨fun _ => k, ?_, ?_⟩
  · intro d _
    exact hk
  · simp

private lemma divisors_mul_prime_pow_succ {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (e : ℕ) :
    (m * p ^ (e + 1)).divisors =
      (m * p ^ e).divisors ∪ m.divisors.image (· * p ^ (e + 1)) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
    by_cases hje : j ≤ e
    · left
      exact ⟨mul_dvd_mul ha (Nat.pow_dvd_pow p hje),
        mul_ne_zero hm (pow_ne_zero e hp.ne_zero)⟩
    · right
      have hjeq : j = e + 1 := by omega
      subst hjeq
      exact ⟨a, ⟨ha, hm⟩, rfl⟩
  · rintro (⟨hdvd, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩)
    · exact ⟨dvd_trans hdvd (Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p (Nat.le_succ e))),
        mul_ne_zero hm (pow_ne_zero (e + 1) hp.ne_zero)⟩
    · exact ⟨mul_dvd_mul ha dvd_rfl, mul_ne_zero hm (pow_ne_zero (e + 1) hp.ne_zero)⟩

private lemma divisors_mul_prime_pow_disjoint {m p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime m p) (e : ℕ) :
    Disjoint (m * p ^ e).divisors (m.divisors.image (· * p ^ (e + 1))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Nat.mem_divisors] at hx1
  rw [Finset.mem_image] at hx2
  obtain ⟨a, _, rfl⟩ := hx2
  have hpdvd : p ^ (e + 1) ∣ m * p ^ e := dvd_trans (dvd_mul_left _ _) hx1.1
  have hcop' : Nat.Coprime (p ^ (e + 1)) m := (hcop.pow_right (e + 1)).symm
  have hpp : p ^ (e + 1) ∣ p ^ e := hcop'.dvd_of_dvd_mul_left hpdvd
  have hle : p ^ (e + 1) ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) hpp
  have hlt : p ^ e < p ^ (e + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos e) hp.one_lt
  omega

private lemma multCovered_mul_prime_pow {m M p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hcop : Nat.Coprime m p) (hcov : MultCovered m M) (hpM : p ≤ M * sigma 1 m) (e : ℕ) :
    MultCovered (m * p ^ e) M := by
  induction e with
  | zero =>
    simpa using hcov
  | succ e ih =>
    intro k hk
    have hcop_e : Nat.Coprime m (p ^ e) := hcop.pow_right e
    have hcop_s : Nat.Coprime m (p ^ (e + 1)) := hcop.pow_right (e + 1)
    have hsig_s : sigma 1 (m * p ^ (e + 1)) = sigma 1 (m * p ^ e) + p ^ (e + 1) * sigma 1 m := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop_s, sigma_prime_pow_add hp,
        mul_add, ← isMultiplicative_sigma.map_mul_of_coprime hcop_e, mul_comm (sigma 1 m)]
    set P := p ^ (e + 1) with hP_def
    have hP_pos : 0 < P := pow_pos hp.pos (e + 1)
    set B := M * sigma 1 (m * p ^ e)
    set Q := M * sigma 1 m
    have hk' : k ≤ B + Q * P := by
      calc
        k ≤ M * sigma 1 (m * P) := hk
        _ = M * (sigma 1 (m * p ^ e) + P * sigma 1 m) := by rw [hsig_s]
        _ = B + Q * P := by dsimp only [B, Q]; ring
    have hPB : P ≤ B := by
      have hpe_le : p ^ e ≤ sigma 1 (p ^ e) := le_sigma_self (pow_ne_zero e hp.ne_zero)
      have hsig_e : sigma 1 (m * p ^ e) = sigma 1 m * sigma 1 (p ^ e) :=
        isMultiplicative_sigma.map_mul_of_coprime hcop_e
      calc
        P = p * p ^ e := by rw [hP_def, pow_succ']
        _ ≤ (M * sigma 1 m) * sigma 1 (p ^ e) := Nat.mul_le_mul hpM hpe_le
        _ = M * (sigma 1 m * sigma 1 (p ^ e)) := by ring
        _ = B := by rw [← hsig_e]
    set q := min (k / P) Q
    set r := k - q * P
    have hq_le : q ≤ Q := min_le_right _ _
    have hqP_le : q * P ≤ k :=
      le_trans (Nat.mul_le_mul_right P (min_le_left _ _)) (Nat.div_mul_le_self k P)
    have hr_le : r ≤ B := by
      by_cases hdiv : k / P ≤ Q
      · have hq_eq : q = k / P := min_eq_left hdiv
        have hr_eq : r = k % P := by
          have hdm := Nat.div_add_mod k P
          rw [mul_comm] at hdm
          dsimp only [r]
          rw [hq_eq]
          omega
        have hmod_lt : k % P < P := Nat.mod_lt k hP_pos
        omega
      · have hq_eq : q = Q := min_eq_right (le_of_not_ge hdiv)
        dsimp only [r]
        rw [hq_eq]
        omega
    obtain ⟨c1, hc1_le, hc1_sum⟩ := ih r hr_le
    obtain ⟨c2, hc2_le, hc2_sum⟩ := hcov q hq_le
    let c : ℕ → ℕ := fun x => if P ∣ x then c2 (x / P) else c1 x
    have hnot_dvd : ∀ d ∈ (m * p ^ e).divisors, ¬ (P ∣ d) := by
      intro d hd hPd
      have h1 : P ∣ m * p ^ e := dvd_trans hPd (Nat.dvd_of_mem_divisors hd)
      have h2 : P ∣ p ^ e := hcop_s.symm.dvd_of_dvd_mul_left h1
      have hle : P ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) h2
      have hlt : p ^ e < P := by
        rw [hP_def, pow_succ]
        exact lt_mul_of_one_lt_right (pow_pos hp.pos e) hp.one_lt
      omega
    refine ⟨c, ?_, ?_⟩
    · intro d hd
      rw [divisors_mul_prime_pow_succ hm hp e, Finset.mem_union] at hd
      rcases hd with hd1 | hd2
      · simp only [c, if_neg (hnot_dvd d hd1)]
        exact hc1_le d hd1
      · rw [Finset.mem_image] at hd2
        obtain ⟨a, ha, rfl⟩ := hd2
        change c (a * P) ≤ M
        simp only [c, if_pos (dvd_mul_left P a), Nat.mul_div_cancel a hP_pos]
        exact hc2_le a ha
    · rw [divisors_mul_prime_pow_succ hm hp e,
        Finset.sum_union (divisors_mul_prime_pow_disjoint hp hcop e)]
      have hsum1 : ∑ d ∈ (m * p ^ e).divisors, c d * d = r := by
        rw [← hc1_sum]
        refine Finset.sum_congr rfl ?_
        intro d hd
        simp only [c, if_neg (hnot_dvd d hd)]
      have hsum2 : ∑ d ∈ m.divisors.image (· * P), c d * d = q * P := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hP_pos h)]
        calc
          ∑ a ∈ m.divisors, c (a * P) * (a * P)
              = ∑ a ∈ m.divisors, (c2 a * a) * P := by
                refine Finset.sum_congr rfl ?_
                intro a _
                simp only [c, if_pos (dvd_mul_left P a), Nat.mul_div_cancel a hP_pos]
                ring
          _ = (∑ a ∈ m.divisors, c2 a * a) * P := (Finset.sum_mul _ _ _).symm
          _ = q * P := by rw [hc2_sum]
      rw [hsum1, hsum2]
      omega

private def findSub : List ℕ → ℕ → List ℕ
  | _, 0 => []
  | [], _ => []
  | d :: ds, t =>
    if d ≤ t then
      let r := findSub ds (t - d)
      if r.sum + d = t then d :: r else findSub ds t
    else findSub ds t

private def properDivs405 : List ℕ := [135, 81, 45, 27, 15, 9, 5, 3, 1]

private def subset405List (k : ℕ) : List ℕ := findSub properDivs405 (6 * k)

private lemma subset405List_ok :
    ∀ k ∈ List.range 54,
      (subset405List k).Nodup ∧
      (∀ x ∈ subset405List k, x ∣ 405 ∧ x < 405) ∧
      (subset405List k).sum = 6 * k := by
  decide

private lemma list_toFinset_sum {l : List ℕ} (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, x = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), List.sum_cons, ih hl.2]

private lemma odd_prime_step {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  omega

theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro n r ps _hn _ho ha hprim hsort hlen hr ha4 _ha22 hb1 _hbudget
  subst hr
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩ <;>
    (simp only [List.length_nil, List.length_cons] at hlen; try omega)
  have hmem : ∀ q ∈ [3, 5, 43, p1, p2, p3, p4, p5], q ∈ n.primeFactors := by
    intro q hq
    rw [← hsort] at hq
    exact (Finset.mem_sort _).mp hq
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp (hmem 3 (by simp))).2.2
  have hprime_mem : ∀ q ∈ [3, 5, 43, p1, p2, p3, p4, p5], q.Prime ∧ 0 < n.factorization q := by
    intro q hq
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp (hmem q hq)
    exact ⟨hp, hp.factorization_pos_of_dvd hn0 hdvd⟩
  obtain ⟨hp1, _⟩ := hprime_mem p1 (by simp)
  obtain ⟨hp2, _⟩ := hprime_mem p2 (by simp)
  obtain ⟨hp3, _⟩ := hprime_mem p3 (by simp)
  obtain ⟨hp4, _⟩ := hprime_mem p4 (by simp)
  obtain ⟨hp5, _⟩ := hprime_mem p5 (by simp)
  obtain ⟨hp43, he0_pos⟩ := hprime_mem 43 (by simp)
  have hord := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at hord
  rcases List.pairwise_cons.mp hord with ⟨_, hord1⟩
  rcases List.pairwise_cons.mp hord1 with ⟨_, hord2⟩
  rcases List.pairwise_cons.mp hord2 with ⟨h43_all, hord3⟩
  rcases List.pairwise_cons.mp hord3 with ⟨hp1_all, hord4⟩
  rcases List.pairwise_cons.mp hord4 with ⟨hp2_all, hord5⟩
  rcases List.pairwise_cons.mp hord5 with ⟨hp3_all, hord6⟩
  rcases List.pairwise_cons.mp hord6 with ⟨hp4_all, _⟩
  have h43_lt_p1 : 43 < p1 := h43_all p1 (by simp)
  have hp1_lt_p2 : p1 < p2 := hp1_all p2 (by simp)
  have hp2_lt_p3 : p2 < p3 := hp2_all p3 (by simp)
  have hp3_lt_p4 : p3 < p4 := hp3_all p4 (by simp)
  have hp4_lt_p5 : p4 < p5 := hp4_all p5 (by simp)
  have hp1_ge : 47 ≤ p1 := by
    by_contra h
    interval_cases p1 <;> norm_num at hp1
  have hop1 : Odd p1 := hp1.odd_of_ne_two (by omega)
  have hop2 : Odd p2 := hp2.odd_of_ne_two (by omega)
  have hop3 : Odd p3 := hp3.odd_of_ne_two (by omega)
  have hop4 : Odd p4 := hp4.odd_of_ne_two (by omega)
  have hp2_ge : 49 ≤ p2 := le_trans (by omega) (odd_prime_step hop1 hop2 hp1_lt_p2)
  have hp3_ge : 51 ≤ p3 := le_trans (by omega) (odd_prime_step hop2 hop3 hp2_lt_p3)
  have hp4_ge : 53 ≤ p4 := le_trans (by omega) (odd_prime_step hop3 hop4 hp3_lt_p4)
  set a := n.factorization 3
  set e0 := n.factorization 43
  set e1 := n.factorization p1
  set e2 := n.factorization p2
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  have hn_prod :
      3 ^ a * 5 * (43 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) = n := by
    have ht := Nat.prod_factorization_pow_eq_self hn0
    change (n.primeFactors.val.map (fun x => x ^ n.factorization x)).prod = n at ht
    rw [← Finset.sort_eq n.primeFactors (· ≤ ·), hsort, Multiset.map_coe, Multiset.prod_coe] at ht
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hb1,
      pow_one] at ht
    linarith
  set w0 := 43 ^ e0
  set w1 := w0 * p1 ^ e1
  set w2 := w1 * p2 ^ e2
  set w3 := w2 * p3 ^ e3
  set w4 := w3 * p4 ^ e4
  set w := w4 * p5 ^ e5
  have hn_eq : n = 3 ^ a * 5 * w := hn_prod.symm
  have hcop_w0_p1 : Nat.Coprime w0 p1 :=
    ((Nat.coprime_primes hp43 hp1).mpr (by omega)).pow_left e0
  have hcop_w1_p2 : Nat.Coprime w1 p2 :=
    Nat.Coprime.mul_left (((Nat.coprime_primes hp43 hp2).mpr (by omega)).pow_left e0)
      (((Nat.coprime_primes hp1 hp2).mpr (by omega)).pow_left e1)
  have hcop_w2_p3 : Nat.Coprime w2 p3 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (((Nat.coprime_primes hp43 hp3).mpr (by omega)).pow_left e0)
        (((Nat.coprime_primes hp1 hp3).mpr (by omega)).pow_left e1))
      (((Nat.coprime_primes hp2 hp3).mpr (by omega)).pow_left e2)
  have hcop_w3_p4 : Nat.Coprime w3 p4 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (((Nat.coprime_primes hp43 hp4).mpr (by omega)).pow_left e0)
          (((Nat.coprime_primes hp1 hp4).mpr (by omega)).pow_left e1))
        (((Nat.coprime_primes hp2 hp4).mpr (by omega)).pow_left e2))
      (((Nat.coprime_primes hp3 hp4).mpr (by omega)).pow_left e3)
  have hcop_w4_p5 : Nat.Coprime w4 p5 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (((Nat.coprime_primes hp43 hp5).mpr (by omega)).pow_left e0)
            (((Nat.coprime_primes hp1 hp5).mpr (by omega)).pow_left e1))
          (((Nat.coprime_primes hp2 hp5).mpr (by omega)).pow_left e2))
        (((Nat.coprime_primes hp3 hp5).mpr (by omega)).pow_left e3))
      (((Nat.coprime_primes hp4 hp5).mpr (by omega)).pow_left e4)
  have hcop_3_w : Nat.Coprime 3 w := by
    have h3 : Nat.Prime 3 := Nat.prime_three
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_
    · exact ((Nat.coprime_primes h3 hp43).mpr (by omega)).pow_right e0
    · exact ((Nat.coprime_primes h3 hp1).mpr (by omega)).pow_right e1
    · exact ((Nat.coprime_primes h3 hp2).mpr (by omega)).pow_right e2
    · exact ((Nat.coprime_primes h3 hp3).mpr (by omega)).pow_right e3
    · exact ((Nat.coprime_primes h3 hp4).mpr (by omega)).pow_right e4
    · exact ((Nat.coprime_primes h3 hp5).mpr (by omega)).pow_right e5
  have hcop_5_w : Nat.Coprime 5 w := by
    have h5 : Nat.Prime 5 := by decide
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_
    · exact ((Nat.coprime_primes h5 hp43).mpr (by omega)).pow_right e0
    · exact ((Nat.coprime_primes h5 hp1).mpr (by omega)).pow_right e1
    · exact ((Nat.coprime_primes h5 hp2).mpr (by omega)).pow_right e2
    · exact ((Nat.coprime_primes h5 hp3).mpr (by omega)).pow_right e3
    · exact ((Nat.coprime_primes h5 hp4).mpr (by omega)).pow_right e4
    · exact ((Nat.coprime_primes h5 hp5).mpr (by omega)).pow_right e5
  have hcop_3a_5w : Nat.Coprime (3 ^ a) (5 * w) :=
    (Nat.Coprime.mul_right (by decide : Nat.Coprime 3 5) hcop_3_w).pow_left a
  have hsig5 : sigma 1 5 = 6 := by
    rw [show (5 : ℕ) = 5 ^ 1 by norm_num, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    norm_num
  have hsig_w :
      sigma 1 w = sigma 1 (43 ^ e0) * sigma 1 (p1 ^ e1) * sigma 1 (p2 ^ e2) *
        sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4) * sigma 1 (p5 ^ e5) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_w4_p5.pow_right e5),
      isMultiplicative_sigma.map_mul_of_coprime (hcop_w3_p4.pow_right e4),
      isMultiplicative_sigma.map_mul_of_coprime (hcop_w2_p3.pow_right e3),
      isMultiplicative_sigma.map_mul_of_coprime (hcop_w1_p2.pow_right e2),
      isMultiplicative_sigma.map_mul_of_coprime (hcop_w0_p1.pow_right e1)]
  have hsig_n : sigma 1 n = sigma 1 (3 ^ a) * 6 * sigma 1 w := by
    rw [hn_eq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop_3a_5w,
      isMultiplicative_sigma.map_mul_of_coprime hcop_5_w, hsig5, mul_assoc]
  have hp5_lt : p5 < 1200 := by
    by_contra hge
    push Not at hge
    have hb3 : sigma 1 (3 ^ a) * 2 < 3 ^ a * 3 :=
      sigma_prime_pow_mul_pred_lt Nat.prime_three a
    have hb43 : sigma 1 (43 ^ e0) * 42 < 43 ^ e0 * 43 :=
      sigma_prime_pow_mul_pred_lt hp43 e0
    have hb1' : sigma 1 (p1 ^ e1) * 46 < p1 ^ e1 * 47 :=
      sigma_prime_pow_bound_ge hp1 (by omega) hp1_ge e1
    have hb2' : sigma 1 (p2 ^ e2) * 48 < p2 ^ e2 * 49 :=
      sigma_prime_pow_bound_ge hp2 (by omega) hp2_ge e2
    have hb3' : sigma 1 (p3 ^ e3) * 50 < p3 ^ e3 * 51 :=
      sigma_prime_pow_bound_ge hp3 (by omega) hp3_ge e3
    have hb4' : sigma 1 (p4 ^ e4) * 52 < p4 ^ e4 * 53 :=
      sigma_prime_pow_bound_ge hp4 (by omega) hp4_ge e4
    have hb5' : sigma 1 (p5 ^ e5) * 1199 < p5 ^ e5 * 1200 :=
      sigma_prime_pow_bound_ge hp5 (by omega) hge e5
    have hmul_lt :
        sigma 1 n * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199) <
          n * (3 * 6 * 43 * 47 * 49 * 51 * 53 * 1200) := by
      have h1 :
          (sigma 1 (3 ^ a) * 2) * (6 * 5) * (sigma 1 (43 ^ e0) * 42) *
            (sigma 1 (p1 ^ e1) * 46) * (sigma 1 (p2 ^ e2) * 48) *
            (sigma 1 (p3 ^ e3) * 50) * (sigma 1 (p4 ^ e4) * 52) *
            (sigma 1 (p5 ^ e5) * 1199) <
          (3 ^ a * 3) * (5 * 6) * (43 ^ e0 * 43) *
            (p1 ^ e1 * 47) * (p2 ^ e2 * 49) *
            (p3 ^ e3 * 51) * (p4 ^ e4 * 53) *
            (p5 ^ e5 * 1200) := by
        have hp_pos : 0 < 5 * 6 := by decide
        have m1 := Nat.mul_lt_mul_of_pos_right hb3 hp_pos
        have m2 := Nat.mul_lt_mul_of_lt_of_le' m1 (le_of_lt hb43)
          (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e0 hp43.ne_zero)) (by decide))
        have m3 := Nat.mul_lt_mul_of_lt_of_le' m2 (le_of_lt hb1')
          (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e1 hp1.ne_zero)) (by decide))
        have m4 := Nat.mul_lt_mul_of_lt_of_le' m3 (le_of_lt hb2')
          (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e2 hp2.ne_zero)) (by decide))
        have m5 := Nat.mul_lt_mul_of_lt_of_le' m4 (le_of_lt hb3')
          (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e3 hp3.ne_zero)) (by decide))
        have m6 := Nat.mul_lt_mul_of_lt_of_le' m5 (le_of_lt hb4')
          (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e4 hp4.ne_zero)) (by decide))
        have m7 := Nat.mul_lt_mul_of_lt_of_le' m6 (le_of_lt hb5')
          (Nat.mul_pos (sigma_pos_of_ne_zero (pow_ne_zero e5 hp5.ne_zero)) (by decide))
        simpa [mul_comm (6 : ℕ) 5] using m7
      have hlhs :
          sigma 1 n * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199) =
          (sigma 1 (3 ^ a) * 2) * (6 * 5) * (sigma 1 (43 ^ e0) * 42) *
            (sigma 1 (p1 ^ e1) * 46) * (sigma 1 (p2 ^ e2) * 48) *
            (sigma 1 (p3 ^ e3) * 50) * (sigma 1 (p4 ^ e4) * 52) *
            (sigma 1 (p5 ^ e5) * 1199) := by
        rw [hsig_n, hsig_w]
        ring
      have hrhs :
          n * (3 * 6 * 43 * 47 * 49 * 51 * 53 * 1200) =
          (3 ^ a * 3) * (5 * 6) * (43 ^ e0 * 43) *
            (p1 ^ e1 * 47) * (p2 ^ e2 * 49) *
            (p3 ^ e3 * 51) * (p4 ^ e4 * 53) *
            (p5 ^ e5 * 1200) := by
        rw [← hn_prod]
        ring
      rw [hlhs, hrhs]
      exact h1
    have hconst : 3 * 6 * 43 * 47 * 49 * 51 * 53 * 1200 ≤
        2 * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199) := by norm_num
    have hlt2 : sigma 1 n * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199) <
        (2 * n) * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199) := by
      calc
        sigma 1 n * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199)
            < n * (3 * 6 * 43 * 47 * 49 * 51 * 53 * 1200) := hmul_lt
        _ ≤ n * (2 * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (2 * 5 * 42 * 46 * 48 * 50 * 52 * 1199) := by ring
    have hsig_lt : sigma 1 n < 2 * n := Nat.lt_of_mul_lt_mul_right hlt2
    have hsig_gt : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp ha
    omega
  -- Excess bound: E = sigma 1 n - 2 * n < 6 * sigma 1 w and 6 ∣ E
  set d3 := 3 ^ (a - 1) * (5 * w)
  have hd3_eq : 3 * d3 = n := by
    have ha1 : a - 1 + 1 = a := by omega
    calc
      3 * d3 = (3 ^ (a - 1) * 3) * (5 * w) := by ring
      _ = 3 ^ (a - 1 + 1) * (5 * w) := by rw [pow_succ]
      _ = 3 ^ a * 5 * w := by rw [ha1, mul_assoc]
      _ = n := hn_eq.symm
  have hd3_lt : d3 < n := by
    have hd3_pos : 0 < d3 := by
      by_contra h0
      have : d3 = 0 := by omega
      rw [this, mul_zero] at hd3_eq
      exact hn0 hd3_eq.symm
    omega
  have hd3_def : sigma 1 d3 < 2 * d3 := by
    have hdef := hprim d3 (Nat.mem_properDivisors.mpr ⟨⟨3, by linarith⟩, hd3_lt⟩)
    unfold Nat.Deficient at hdef
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_d3 : sigma 1 d3 = sigma 1 (3 ^ (a - 1)) * (6 * sigma 1 w) := by
    have hcop_d3 : Nat.Coprime (3 ^ (a - 1)) (5 * w) :=
      (Nat.Coprime.mul_right (by decide : Nat.Coprime 3 5) hcop_3_w).pow_left (a - 1)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_d3,
      isMultiplicative_sigma.map_mul_of_coprime hcop_5_w, hsig5]
  have hsig_3a : sigma 1 (3 ^ a) = sigma 1 (3 ^ (a - 1)) * 3 + 1 := by
    have ha1 : a - 1 + 1 = a := by omega
    conv_lhs => rw [← ha1]
    exact sigma_prime_pow_succ Nat.prime_three (a - 1)
  have hw0_ne : w0 ≠ 0 := pow_ne_zero e0 hp43.ne_zero
  have hw1_ne : w1 ≠ 0 := mul_ne_zero hw0_ne (pow_ne_zero e1 hp1.ne_zero)
  have hw2_ne : w2 ≠ 0 := mul_ne_zero hw1_ne (pow_ne_zero e2 hp2.ne_zero)
  have hw3_ne : w3 ≠ 0 := mul_ne_zero hw2_ne (pow_ne_zero e3 hp3.ne_zero)
  have hw4_ne : w4 ≠ 0 := mul_ne_zero hw3_ne (pow_ne_zero e4 hp4.ne_zero)
  have hw_ne : w ≠ 0 := mul_ne_zero hw4_ne (pow_ne_zero e5 hp5.ne_zero)
  have hE_lt : sigma 1 n - 2 * n < 6 * sigma 1 w := by
    have h1 : sigma 1 n = 3 * sigma 1 d3 + 6 * sigma 1 w := by
      rw [hsig_n, hsig_3a, hsig_d3]
      ring
    have hw_pos : 0 < sigma 1 w := sigma_pos_of_ne_zero hw_ne
    omega
  have h6_dvd_E : 6 ∣ (sigma 1 n - 2 * n) := by
    have h2_sig : 2 ∣ sigma 1 n := by
      rw [hsig_n]
      exact ⟨sigma 1 (3 ^ a) * 3 * sigma 1 w, by ring⟩
    have h3_sig : 3 ∣ sigma 1 n := by
      rw [hsig_n]
      exact ⟨sigma 1 (3 ^ a) * 2 * sigma 1 w, by ring⟩
    have h3_n : 3 ∣ 2 * n := ⟨2 * d3, by linarith⟩
    have h2_n : 2 ∣ 2 * n := dvd_mul_right 2 n
    have h2_E : 2 ∣ (sigma 1 n - 2 * n) := Nat.dvd_sub h2_sig h2_n
    have h3_E : 3 ∣ (sigma 1 n - 2 * n) := Nat.dvd_sub h3_sig h3_n
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_E h3_E
  set k := (sigma 1 n - 2 * n) / 6
  have hk_eq : 6 * k = sigma 1 n - 2 * n := Nat.mul_div_cancel' h6_dvd_E
  have hk_le : k ≤ 53 * sigma 1 w := by omega
  -- MultCovered w 53
  have hcov0 : MultCovered w0 53 := by
    have h := multCovered_mul_prime_pow (m := 1) (M := 53) one_ne_zero hp43
      (Nat.coprime_one_left 43) (multCovered_one 53) (by simp) e0
    simpa [w0] using h
  have hsig_w0_ge : 44 ≤ sigma 1 w0 := by
    have h1 : 43 ^ 1 ∣ 43 ^ e0 := Nat.pow_dvd_pow 43 he0_pos
    have h44 : sigma 1 (43 ^ 1) = 44 := by
      rw [sigma_one_apply_prime_pow hp43]
      norm_num
    have hsub : (43 ^ 1).divisors ⊆ w0.divisors := Nat.divisors_subset_of_dvd hw0_ne h1
    rw [← h44, sigma_one_apply, sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hsig_w1_ge : 44 ≤ sigma 1 w1 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_w0_p1.pow_right e1)]
    have hpos : 1 ≤ sigma 1 (p1 ^ e1) := sigma_pos_of_ne_zero (pow_ne_zero e1 hp1.ne_zero)
    exact le_trans (by omega : 44 ≤ 44 * 1) (Nat.mul_le_mul hsig_w0_ge hpos)
  have hsig_w2_ge : 44 ≤ sigma 1 w2 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_w1_p2.pow_right e2)]
    have hpos : 1 ≤ sigma 1 (p2 ^ e2) := sigma_pos_of_ne_zero (pow_ne_zero e2 hp2.ne_zero)
    exact le_trans (by omega : 44 ≤ 44 * 1) (Nat.mul_le_mul hsig_w1_ge hpos)
  have hsig_w3_ge : 44 ≤ sigma 1 w3 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_w2_p3.pow_right e3)]
    have hpos : 1 ≤ sigma 1 (p3 ^ e3) := sigma_pos_of_ne_zero (pow_ne_zero e3 hp3.ne_zero)
    exact le_trans (by omega : 44 ≤ 44 * 1) (Nat.mul_le_mul hsig_w2_ge hpos)
  have hsig_w4_ge : 44 ≤ sigma 1 w4 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_w3_p4.pow_right e4)]
    have hpos : 1 ≤ sigma 1 (p4 ^ e4) := sigma_pos_of_ne_zero (pow_ne_zero e4 hp4.ne_zero)
    exact le_trans (by omega : 44 ≤ 44 * 1) (Nat.mul_le_mul hsig_w3_ge hpos)
  have hcov1 : MultCovered w1 53 :=
    multCovered_mul_prime_pow hw0_ne hp1 hcop_w0_p1 hcov0 (by omega) e1
  have hcov2 : MultCovered w2 53 :=
    multCovered_mul_prime_pow hw1_ne hp2 hcop_w1_p2 hcov1 (by omega) e2
  have hcov3 : MultCovered w3 53 :=
    multCovered_mul_prime_pow hw2_ne hp3 hcop_w2_p3 hcov2 (by omega) e3
  have hcov4 : MultCovered w4 53 :=
    multCovered_mul_prime_pow hw3_ne hp4 hcop_w3_p4 hcov3 (by omega) e4
  have hcov5 : MultCovered w 53 :=
    multCovered_mul_prime_pow hw4_ne hp5 hcop_w4_p5 hcov4 (by omega) e5
  obtain ⟨c, hc_le, hc_sum⟩ := hcov5 k hk_le
  -- Lift c to a subset T of proper divisors of n summing to 6 * k
  let T : Finset ℕ := w.divisors.biUnion (fun d => (subset405List (c d)).toFinset.image (· * d))
  have h405_dvd : 405 ∣ 3 ^ a * 5 := by
    have h34 : 3 ^ 4 ∣ 3 ^ a := Nat.pow_dvd_pow 3 ha4
    have : 405 = 3 ^ 4 * 5 := by norm_num
    rw [this]
    exact Nat.mul_dvd_mul_right h34 5
  have h405_le : 405 ≤ 3 ^ a * 5 := Nat.le_of_dvd (by positivity) h405_dvd
  have hcop_405_w : Nat.Coprime 405 w := by
    have : 405 = 3 ^ 4 * 5 := by norm_num
    rw [this]
    exact Nat.Coprime.mul_left (hcop_3_w.pow_left 4) hcop_5_w
  have hT_sub : T ⊆ n.properDivisors := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨d, hd, hy'⟩ := hy
    rw [Finset.mem_image] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    rw [List.mem_toFinset] at hx
    have hcd : c d ∈ List.range 54 := List.mem_range.mpr (by have := hc_le d hd; omega)
    obtain ⟨_, hok_mem, _⟩ := subset405List_ok (c d) hcd
    obtain ⟨hx_dvd, hx_lt⟩ := hok_mem x hx
    have hd_dvd : d ∣ w := Nat.dvd_of_mem_divisors hd
    have hw_ne : w ≠ 0 := mul_ne_zero hw4_ne (pow_ne_zero e5 hp5.ne_zero)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hw_ne)
    have hd_le : d ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero hw_ne) hd_dvd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact mul_dvd_mul (dvd_trans hx_dvd h405_dvd) hd_dvd
    · rw [hn_eq]
      calc
        x * d < (3 ^ a * 5) * d := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hx_lt h405_le) hd_pos
        _ ≤ (3 ^ a * 5) * w := Nat.mul_le_mul_left _ hd_le
  have hT_disj :
      Set.PairwiseDisjoint (w.divisors : Set ℕ)
        (fun d => (subset405List (c d)).toFinset.image (· * d)) := by
    intro d1 hd1 d2 hd2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_image] at hy1 hy2
    obtain ⟨x1, hx1, rfl⟩ := hy1
    obtain ⟨x2, hx2, heq⟩ := hy2
    rw [List.mem_toFinset] at hx1 hx2
    have h1 := (subset405List_ok (c d1) (List.mem_range.mpr (by have := hc_le d1 hd1; omega))).2.1
      x1 hx1
    have h2 := (subset405List_ok (c d2) (List.mem_range.mpr (by have := hc_le d2 hd2; omega))).2.1
      x2 hx2
    have hd1_w : d1 ∣ w := Nat.dvd_of_mem_divisors hd1
    have hd2_w : d2 ∣ w := Nat.dvd_of_mem_divisors hd2
    have hcop1 : Nat.Coprime x2 d1 :=
      (hcop_405_w.coprime_dvd_left h2.1).coprime_dvd_right hd1_w
    have hcop2 : Nat.Coprime x1 d2 :=
      (hcop_405_w.coprime_dvd_left h1.1).coprime_dvd_right hd2_w
    have hd1_dvd_d2 : d1 ∣ d2 :=
      hcop1.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left d1 x1)
    have hd2_dvd_d1 : d2 ∣ d1 :=
      hcop2.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left d2 x2)
    exact hne (Nat.dvd_antisymm hd1_dvd_d2 hd2_dvd_d1)
  have hT_sum : ∑ y ∈ T, y = sigma 1 n - 2 * n := by
    rw [Finset.sum_biUnion hT_disj]
    have hinner : ∀ d ∈ w.divisors,
        ∑ y ∈ (subset405List (c d)).toFinset.image (· * d), y = 6 * (c d * d) := by
      intro d hd
      have hw_ne : w ≠ 0 := mul_ne_zero hw4_ne (pow_ne_zero e5 hp5.ne_zero)
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (Nat.pos_of_ne_zero hw_ne)
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hd_pos h),
        ← Finset.sum_mul]
      have hok := subset405List_ok (c d) (List.mem_range.mpr (by have := hc_le d hd; omega))
      rw [list_toFinset_sum hok.1, hok.2.2]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hc_sum, hk_eq]
  exact pseudoperfect_of_excess_subset ha hT_sub hT_sum

end OMA.OddWeirdEight43H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  exact OMA.OddWeirdEight43H1.solve
