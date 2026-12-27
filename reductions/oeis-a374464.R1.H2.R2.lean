import OMAReductions.R_oeis_a374464_R1
import Mathlib

-- Reduction oeis-a374464.R1.H2.R2 of step oeis-a374464.R1.H2
-- Credit: @kumagi

/-!
# A parity and separation criterion for OEIS A374464

Write Ω for total prime multiplicity and o for the number of primes with
odd exponent. Each such prime contributes at least one factor of 2 to
the shifted divisor sum. Split the support at a fixed T. The ratio of
the shifted divisor sum of the tail to the tail itself is b/a, where
a is bounded in terms of T and the small valuations, and b ≥ 2^o.

First choose T so that every large prime contributes at most r per
occurrence, with r^(2D) < 2. The parity hypothesis Ω ≤ D(o+1)
then gives a uniform bound on Ω. Next, for any T, a nonempty tail
has b ≥ a+1. With Ω bounded, some tail prime must therefore lie
in a bounded interval above T. Iteration exhausts the support.
-/

namespace OMA.R_oeis_a374464_R1_H2_R2

open Finset Filter OMA.S_oeis_a374464 OMA.R_oeis_a374464_R1
open scoped Topology

/-- A standard consequence of the prime number theorem. -/
def H1 : Prop :=
  ∀ r : ℝ, 1 < r → ∃ T : ℕ, ∀ p : ℕ, p.Prime → T < p →
    (nextPrime p : ℝ) + 1 ≤ r * p

/-- Local bounds on valuations at each fixed finite initial segment.
The bound may depend arbitrarily on the segment. -/
def H2 : Prop :=
  ∀ T : ℕ, ∃ E : ℕ, ∀ n ∈ S, ¬ Squarefree n → ∀ p ≤ T, n.factorization p ≤ E

/-- Total multiplicity controlled by the support of the squarefree kernel
(the primes occurring to odd multiplicity). -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n ∈ S, ¬ Squarefree n →
    (∑ p ∈ n.primeFactors, n.factorization p) ≤
      D * ((n.primeFactors.filter fun p => n.factorization p % 2 = 1).card + 1)

lemma shifted_product (n : ℕ) :
    ArithmeticFunction.sigma 1 (A003961 n) =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (nextPrime p ^ n.factorization p) := by
  unfold A003961
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
  intro p hp q hq hne
  apply Nat.Coprime.pow
  exact (Nat.coprime_primes (nextPrime_prime p) (nextPrime_prime q)).mpr
    (fun h => hne (nextPrime_inj (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) h))

lemma shifted_le (p e : ℕ) :
    ArithmeticFunction.sigma 1 (nextPrime p ^ e) ≤ (nextPrime p + 1)^e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (nextPrime_prime p)]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [geom_sum_succ, pow_succ', add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

lemma shifted_gt {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p^e < ArithmeticFunction.sigma 1 (nextPrime p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (nextPrime_prime p), sum_range_succ]
  exact (Nat.pow_lt_pow_left (prime_lt_nextPrime hp) he.ne').trans_le (Nat.le_add_left _ _)

lemma shifted_even {p e : ℕ} (hp : p.Prime) (he : e % 2 = 1) :
    2 ∣ ArithmeticFunction.sigma 1 (nextPrime p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (nextPrime_prime p)]
  have hq := (nextPrime_prime p).odd_of_ne_two
    (by have := prime_lt_nextPrime hp; have := hp.two_le; omega)
  have h (k : ℕ) : (∑ j ∈ range k, nextPrime p ^ j) % 2 = k % 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hq.pow (n := k))]
      omega
  exact Nat.dvd_of_mod_eq_zero ((h (e+1)).trans (by omega))

lemma parity_bound (n : ℕ) :
    2^(n.primeFactors.filter fun p => n.factorization p % 2 = 1).card ∣
      ArithmeticFunction.sigma 1 (A003961 n) := by
  rw [shifted_product, ← prod_const, prod_filter]
  apply prod_dvd_prod_of_dvd
  intro p hp
  split
  · next h => exact shifted_even (Nat.prime_of_mem_primeFactors hp) h
  · exact one_dvd _

lemma balance {n : ℕ} (hn : n ∈ S) :
    ∃ k : ℕ, 2^(n.primeFactors.filter fun p => n.factorization p % 2 = 1).card ≤ 2^k ∧
      2^n.factorization 2 * ArithmeticFunction.sigma 1 (A003961 n) = 2^k * n := by
  let m := ArithmeticFunction.sigma 1 (A003961 n)
  have hm : m ≠ 0 := by
    unfold m
    rw [shifted_product]
    exact (prod_pos (fun p _ => ArithmeticFunction.sigma_pos 1 _
      (pow_ne_zero _ (nextPrime_prime p).ne_zero))).ne'
  refine ⟨padicValNat 2 m, Nat.pow_le_pow_right (by decide)
    ((padicValNat_dvd_iff_le hm).mp (parity_bound n)), ?_⟩
  have dec (x : ℕ) : 2^padicValNat 2 x * oddPart x = x := by
    simpa [oddPart, Nat.factorization_def _ Nat.prime_two] using
      Nat.ordProj_mul_ordCompl_eq_self x 2
  change 2^n.factorization 2 * m = _
  rw [Nat.factorization_def _ Nat.prime_two]
  calc
    _ = 2^padicValNat 2 n * (2^padicValNat 2 m * oddPart m) := by rw [dec]
    _ = 2^padicValNat 2 m * (2^padicValNat 2 n * oddPart n) := by
      rw [show oddPart n = oddPart m from hn.2, mul_left_comm]
    _ = _ := by rw [dec]

lemma tail_estimate {n : ℕ} {L : Finset ℕ} (hL : L ⊆ n.primeFactors)
    {r : ℝ} (hr : 1 < r) (h : ∀ p ∈ L, (nextPrime p : ℝ) + 1 ≤ r * p) :
    ((∏ p ∈ L, ArithmeticFunction.sigma 1 (nextPrime p ^ n.factorization p) : ℕ) : ℝ) ≤
      r^(∑ p ∈ n.primeFactors, n.factorization p) *
        ((∏ p ∈ L, p^n.factorization p : ℕ) : ℝ) := by
  push_cast
  calc
    _ ≤ ∏ p ∈ L, (r ^ n.factorization p * (p : ℝ)^n.factorization p) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      rw [← mul_pow]
      have hs := shifted_le p (n.factorization p)
      exact le_trans (by exact_mod_cast hs : _ ≤ ((nextPrime p : ℝ) + 1)^n.factorization p)
        (pow_le_pow_left₀ (by positivity) (h p hp) _)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hr.le (sum_le_sum_of_subset hL)) (by positivity)

lemma small_bound (hlocal : H2) (T : ℕ) :
    ∃ B : ℕ, ∀ n ∈ S, ¬ Squarefree n →
      2^n.factorization 2 * (∏ p ∈ n.primeFactors with p ≤ T,
        ArithmeticFunction.sigma 1 (nextPrime p ^ n.factorization p)) ≤ B := by
  obtain ⟨E,hE⟩ := hlocal (max 2 T)
  refine ⟨2^E * ∏ p ∈ range (T+1), (nextPrime p + 1)^E, ?_⟩
  intro n hn hns
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hE n hn hns 2 (le_max_left _ _)))
  calc
    _ ≤ ∏ p ∈ n.primeFactors with p ≤ T, (nextPrime p + 1)^E := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      exact (shifted_le _ _).trans (Nat.pow_le_pow_right (by omega)
        (hE n hn hns p ((mem_filter.mp hp).2.trans (le_max_right _ _))))
    _ ≤ _ := prod_le_prod_of_subset_of_one_le
      (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2))
      (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.one_le_pow _ _ (by omega))


/-- A nonempty tail forces a strict integer jump, even if neither
the numerator nor denominator is in lowest terms. -/
lemma tail_ratio (hlocal : H2) (T : ℕ) :
    ∃ B : ℕ, ∀ n ∈ S, ¬ Squarefree n →
      ∃ a b : ℕ, a ≤ B ∧
        2^(n.primeFactors.filter fun p => n.factorization p % 2 = 1).card ≤ b ∧
        ((∃ p ∈ n.primeFactors, T < p) → a < b) ∧
        ∀ r : ℝ, 1 < r → (∀ p ∈ n.primeFactors, T < p → (nextPrime p : ℝ) + 1 ≤ r*p) →
          (b : ℝ) ≤ a * r^(∑ p ∈ n.primeFactors, n.factorization p) := by
  obtain ⟨B,hB⟩ := small_bound hlocal T
  refine ⟨B, ?_⟩
  intro n hn hns
  let F (p : ℕ) := ArithmeticFunction.sigma 1 (nextPrime p ^ n.factorization p)
  let G (p : ℕ) := p^n.factorization p
  let J := n.primeFactors.filter (fun p => p ≤ T)
  let L := n.primeFactors.filter (fun p => ¬p ≤ T)
  have hG (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < G p :=
    Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have hF (p : ℕ) (hp : p ∈ n.primeFactors) : G p < F p :=
    shifted_gt (Nat.prime_of_mem_primeFactors hp)
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.1.ne'
        (Nat.dvd_of_mem_primeFactors hp))
  have hL : L ⊆ n.primeFactors := filter_subset _ _
  have hJ : J ⊆ n.primeFactors := filter_subset _ _
  have hpos : 0 < ∏ p ∈ L, G p := prod_pos (fun p hp => hG p (hL hp))
  obtain ⟨k,hk,heq⟩ := balance hn
  let a := 2^n.factorization 2 * ∏ p ∈ J, F p
  let b := 2^k * ∏ p ∈ J, G p
  have eq : a * (∏ p ∈ L, F p) = b * (∏ p ∈ L, G p) := by
    have splitProd (f : ℕ → ℕ) :
        (∏ p ∈ J, f p) * (∏ p ∈ L, f p) = ∏ p ∈ n.primeFactors, f p :=
      prod_filter_mul_prod_filter_not _ _ _
    unfold a b
    rw [mul_assoc, mul_assoc (2^k), splitProd, splitProd,
      show (∏ p ∈ n.primeFactors, F p) = _ from (shifted_product n).symm,
      show (∏ p ∈ n.primeFactors, G p) = n from (Nat.prod_primeFactors_pow_factorization hn.1.ne').symm]
    exact heq
  refine ⟨a,b,hB n hn hns,hk.trans (Nat.le_mul_of_pos_right _
    (prod_pos (fun p hp => hG p (hJ hp)))),?_,?_⟩
  · rintro ⟨p,hp,hpT⟩
    have ha : 0 < a := Nat.mul_pos (by positivity)
      (prod_pos (fun q hq => (hG q (hJ hq)).trans (hF q (hJ hq))))
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ L, G q)
    rw [← eq]
    exact Nat.mul_lt_mul_of_pos_left (prod_lt_prod (fun q hq => hG q (hL hq))
      (fun q hq => (hF q (hL hq)).le) ⟨p,mem_filter.mpr ⟨hp,not_le.mpr hpT⟩,hF p hp⟩) ha
  · intro r hr h
    have htail := tail_estimate hL hr
      (fun p hp => h p (hL hp) (lt_of_not_ge (mem_filter.mp hp).2))
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (↑(∏ p ∈ L, G p) : ℝ) by exact_mod_cast hpos)
    rw [← Nat.cast_mul, ← eq, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left htail (by positivity)

lemma near_one (m : ℕ) {c : ℝ} (hc : 1 < c) : ∃ r : ℝ, 1 < r ∧ r^m < c := by
  have h : Tendsto (fun x : ℝ => x^m) (𝓝[>] 1) (𝓝 (1^m)) :=
    (continuousAt_id.pow m).mono_left nhdsWithin_le_nhds
  rw [one_pow] at h
  exact ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)) (a := 1))).and
    (h.eventually (gt_mem_nhds hc))).exists

lemma squeeze_odd {o D B m : ℕ} {r : ℝ} (hr : 1 < r) (hsmall : r^(2*D) < 2)
    (hm : m ≤ D*(o+1)) (h : (2 : ℝ)^o ≤ B * r^m) :
    o ≤ B^2 * 2 := by
  have hsq : ((2 : ℝ)^o)^2 ≤ (B : ℝ)^2 * 2^(o+1) := by
    calc
      _ ≤ ((B : ℝ) * r^m)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = (B : ℝ)^2 * r^(2*m) := by rw [mul_pow, ← pow_mul, Nat.mul_comm m 2]
      _ ≤ (B : ℝ)^2 * r^(2*D*(o+1)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply pow_le_pow_right₀ hr.le
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hm
      _ ≤ _ := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall.le _) (by positivity)
  have hd : (2 : ℝ)^o ≤ (B : ℝ)^2 * 2 := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2^o by positivity)
    rw [pow_succ (2 : ℝ) o, sq ((2 : ℝ)^o)] at hsq
    linarith only [hsq]
  exact (Nat.lt_two_pow_self (n := o)).le.trans (by exact_mod_cast hd)

/-- Parity density implies a uniform multiplicity bound without any
a priori upper bound on the primes. -/
lemma bounded_mass (gaps : H1) (hl : H2) (density : H3) :
    ∃ M : ℕ, ∀ n ∈ S, ¬ Squarefree n → (∑ p ∈ n.primeFactors, n.factorization p) ≤ M := by
  obtain ⟨D,hD⟩ := density
  obtain ⟨r,hr,hsmall⟩ := near_one (2*D) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨T,hT⟩ := gaps r hr
  obtain ⟨B,hB⟩ := tail_ratio hl T
  refine ⟨D*(B^2*2+1), ?_⟩
  intro n hn hns
  obtain ⟨a,b,ha,hb,_,hest⟩ := hB n hn hns
  have hc := hest r hr (fun p hp => hT p (Nat.prime_of_mem_primeFactors hp))
  have he : (2 : ℝ)^(n.primeFactors.filter fun p => n.factorization p % 2 = 1).card ≤
      B * r^(∑ p ∈ n.primeFactors, n.factorization p) := by
    have hr0 : 0 < r := by linarith
    exact (show _ ≤ (b : ℝ) by exact_mod_cast hb).trans
      (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)))
  exact (hD n hn hns).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (squeeze_odd hr hsmall (hD n hn hns) he) _))

/-- At any fixed threshold a nonempty tail must meet a bounded
interval immediately above the threshold. -/
lemma no_escape (gaps : H1) (hl : H2) {M : ℕ}
    (hM : ∀ n ∈ S, ¬ Squarefree n → (∑ p ∈ n.primeFactors, n.factorization p) ≤ M)
    (T : ℕ) :
    ∃ U : ℕ, T ≤ U ∧ ∀ n ∈ S, ¬ Squarefree n →
      (∃ p ∈ n.primeFactors, T < p) → ∃ p ∈ n.primeFactors, T < p ∧ p ≤ U := by
  obtain ⟨B,hB⟩ := tail_ratio hl T
  have hpos : (0 : ℝ) < B+1 := by positivity
  obtain ⟨r,hr,hsmall⟩ := near_one M
    (show (1 : ℝ) < 1 + 1 / (B+1 : ℝ) by simpa using one_div_pos.mpr hpos)
  obtain ⟨V,hV⟩ := gaps r hr
  refine ⟨max T V, le_max_left _ _, ?_⟩
  intro n hn hns hex
  obtain ⟨a,b,ha,_,hjump,hest⟩ := hB n hn hns
  by_contra! hfar
  have h1 := hest r hr (fun p hp hpt => hV p (Nat.prime_of_mem_primeFactors hp)
    (lt_of_le_of_lt (le_max_right _ _) (hfar p hp hpt)))
  have h2 : (b : ℝ) ≤ a * r^M := h1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le (hM n hn hns)) (by positivity))
  have h3 : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b from hjump hex)
  have h4 : ((B : ℝ)+1) * (r^M-1) < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hpos]
    linarith
  have h5 : (a : ℝ) * (r^M-1) ≤ ((B : ℝ)+1) * (r^M-1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show a ≤ B+1 by omega))
      (sub_nonneg.mpr (one_le_pow₀ hr.le))
  linarith

lemma exhaust (gaps : H1) (hl : H2) {M : ℕ}
    (hM : ∀ n ∈ S, ¬ Squarefree n → (∑ p ∈ n.primeFactors, n.factorization p) ≤ M)
    (k T : ℕ) :
    ∃ U : ℕ, ∀ n ∈ S, ¬ Squarefree n →
      (n.primeFactors.filter (fun p => T < p)).card ≤ k → ∀ p ∈ n.primeFactors, p ≤ U := by
  induction k generalizing T with
  | zero =>
    refine ⟨T, ?_⟩
    intro n _ _ hc p hp
    by_contra! ht
    have hpos := card_pos.mpr (show (n.primeFactors.filter (fun q => T < q)).Nonempty from
      ⟨p,mem_filter.mpr ⟨hp,ht⟩⟩)
    omega
  | succ k ih =>
    obtain ⟨V,hTV,hV⟩ := no_escape gaps hl hM T
    obtain ⟨U,hU⟩ := ih V
    refine ⟨max T U, ?_⟩
    intro n hn hns hc p hp
    by_cases ht : p ≤ T
    · exact ht.trans (le_max_left _ _)
    obtain ⟨q,hq,hqt,hqv⟩ := hV n hn hns ⟨p,hp,lt_of_not_ge ht⟩
    have hsub : n.primeFactors.filter (fun x => V < x) ⊂
        n.primeFactors.filter (fun x => T < x) := by
      rw [ssubset_iff_of_subset (by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hTV.trans_lt (mem_filter.mp hx).2⟩)]
      exact ⟨q,mem_filter.mpr ⟨hq,hqt⟩,fun h => (not_lt.mpr hqv) (mem_filter.mp h).2⟩
    have := card_lt_card hsub
    exact (hU n hn hns (by omega) p hp).trans (le_max_right _ _)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a374464_R1.H2 := by
  intro gaps hl density
  obtain ⟨M,hM⟩ := bounded_mass gaps hl density
  obtain ⟨B,hB⟩ := exhaust gaps hl hM M 0
  refine ⟨B, ?_⟩
  intro n hn hns
  apply hB n hn hns
  calc
    _ ≤ n.primeFactors.card := card_filter_le _ _
    _ = ∑ _p ∈ n.primeFactors, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors, n.factorization p := by
      apply sum_le_sum
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.1.ne'
        (Nat.dvd_of_mem_primeFactors hp)
    _ ≤ M := hM n hn hns

end OMA.R_oeis_a374464_R1_H2_R2
