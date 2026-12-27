import OMAReductions.R_oeis_a067803_R1_H2_R2

/-!
# A067803: a shifted divisor-sum equation with a twice-square neighbour

Credit: @para1lel. We use @pRizz #135533 for the initial parity split
and local divisor sums, and @ilpoli desk note #1997017 for the restriction
on primes modulo 8. The reciprocal approximations are adapted from our
A072868 argument (#270769), with a different separation identity here.

Suppose σ(n) = n + σ(k), k = n+1 = 2t². The even length of the dyadic
geometric sum forces 3 to divide σ(k). Hence no factor of σ(n) can be
divisible by 3. This constrains all exponents of n and forces n ≡ 7
modulo 24. A prime congruent to 7 modulo 24 occurs to odd exponent,
so 8 divides σ(n) and σ(k) ≡ 9 modulo 24.

For r = Ω(n), s = ω(k), a = v₂(k), we bound n explicitly in terms of
r,s,a alone. Take a simultaneous gap (L,U] among the primes of n and k
and the local divisor sums of k. The small primes of n give a fraction
A/B with A odd approximating u = n/σ(n). On the k side we keep the
2-part exact, omit large primes, and replace p^e/σ(p^e) by (p−1)/p
when only the local sum is large. This gives X/Y with X even and Y odd
approximating v = k/σ(k). The identity u(1+v)−v = −1/σ(n) forces
|A(Y+X)−BX| < 1 if n ≥ U, contradicting oddness.

There remain two uniform exclusions, separated by whether a prime
congruent to 2 modulo 3 divides n. Each is finite at fixed r,s,a.
-/

namespace OMA.R_oeis_a067803_R1_H2_R2_H2_R1
open Finset ArithmeticFunction

-- The component and even-length sum arguments adapt @pRizz #135533, R1.H2.R2.
private lemma tc_component_dvd {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (∑ i ∈ range (m.factorization p + 1), p ^ i) ∣ sigma 1 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (Nat.mem_primeFactors.mp hp).2.2]
  simp only [mul_one]
  exact dvd_prod_of_mem _ hp

private lemma tc_even_length (p k : ℕ) : p + 1 ∣ ∑ i ∈ range (2 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    apply dvd_add ih
    rw [pow_succ, ← mul_one_add, add_comm 1]
    exact dvd_mul_left _ _

private lemma tc_three_dvd {m p : ℕ} (hp : p ∈ m.primeFactors) (hp2 : p % 3 = 2)
    (ho : Odd (m.factorization p)) : 3 ∣ sigma 1 m := by
  obtain ⟨k, hk⟩ := ho
  refine (show 3 ∣ p + 1 by omega).trans (dvd_trans ?_ (tc_component_dvd hp))
  rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  exact tc_even_length p (k + 1)

private lemma three_constraints {n s : ℕ} (hn : n % 4 = 3) (hs : n + 1 = 2 * s ^ 2)
    (h3 : ¬ 3 ∣ n) (he : sigma 1 n = sigma 1 (n + 1) + n) :
    n % 3 = 1 ∧ sigma 1 n % 3 = 1 ∧ ∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧ (p % 3 = 1 → n.factorization p % 3 ≠ 2) := by
  have hnext : 3 ∣ sigma 1 (n + 1) := by
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hsq : s ^ 2 ≠ 0 := pow_ne_zero _ hs0
    rw [hs]
    refine tc_three_dvd (p := 2) (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_right .., mul_ne_zero (by decide) hsq⟩) rfl ?_
    rw [Nat.factorization_mul (by decide) hsq, Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]
    exact ⟨s.factorization 2, by omega⟩
  have hsig : ¬ 3 ∣ sigma 1 n := by omega
  have heven (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p % 3 = 2) : Even (n.factorization p) := by
    by_contra hodd
    exact hsig (tc_three_dvd hp hp2 (Nat.not_even_iff_odd.mp hodd))
  have hn3 : n % 3 = 1 := by
    have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) ≡
        ∏ _p ∈ n.primeFactors, 1 [MOD 3] := by
      apply Nat.ModEq.prod
      intro p hp
      have hnp : ¬ 3 ∣ p := fun hd => h3 (hd.trans (Nat.dvd_of_mem_primeFactors hp))
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h2
      · simpa only [one_pow] using (show p ≡ 1 [MOD 3] from h1).pow (n.factorization p)
      · obtain ⟨k, hk⟩ := heven p hp h2
        have hsq : p ^ 2 ≡ 1 [MOD 3] := ((show p ≡ 2 [MOD 3] from h2).pow 2).trans rfl
        rw [hk, ← two_mul, pow_mul]
        simpa only [one_pow] using hsq.pow k
    rw [← Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega), prod_const_one] at hprod
    exact hprod
  refine ⟨hn3, by omega, fun p hp => ⟨heven p hp, ?_⟩⟩
  intro hp1 hbad
  have hsum : (∑ i ∈ range (n.factorization p + 1), p ^ i) ≡
      ∑ i ∈ range (n.factorization p + 1), 1 ^ i [MOD 3] :=
    Nat.ModEq.sum fun i _ => (show p ≡ 1 [MOD 3] from hp1).pow i
  simp only [one_pow, sum_const, card_range, Nat.nsmul_eq_mul, mul_one, Nat.ModEq] at hsum
  exact hsig (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) (tc_component_dvd hp))

-- The observation that 2 is a square at all these primes is from
-- @ilpoli #1997017. See also @MBimrose #249145 for the ZMod criterion.
private lemma residues {n s : ℕ} (hn : n % 4 = 3) (hs : n+1 = 2*s^2)
    (h3 : ¬ 3 ∣ n) (he : sigma 1 n = sigma 1 (n+1)+n) (hse : Even s) :
    n%24 = 7 ∧ sigma 1 (n+1)%24 = 9 ∧
    (∀ p ∈ n.primeFactors, (p%24 = 1 ∨ p%24 = 7) ∧ n.factorization p % 3 ≠ 2 ∨
      (p%24 = 17 ∨ p%24 = 23) ∧ Even (n.factorization p)) ∧
    ∃ p ∈ n.primeFactors, p%24 = 7 ∧ Odd (n.factorization p) ∧ p+1 ∣ sigma 1 n := by
  obtain ⟨hn3,hσ3,hpow⟩ := three_constraints hn hs h3 he
  have hn8 : n%8 = 7 := by
    obtain ⟨t,ht⟩ := hse
    rw [ht,← two_mul, mul_pow] at hs
    omega
  have hres (p : ℕ) (hp : p ∈ n.primeFactors) : p%8 = 1 ∨ p%8 = 7 := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hp2 : p ≠ 2 := by rintro rfl;omega
    apply (ZMod.exists_sq_eq_two_iff hp2).mp
    have h : 2*(s:ZMod p)^2 = 1 := by
      have hr := congrArg (Nat.cast : ℕ → ZMod p) hs
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ p).mpr hd,Nat.cast_one,zero_add,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hr
      exact hr.symm
    exact ⟨2*s, by linear_combination -2*h⟩
  have hex : ∃ p ∈ n.primeFactors, p%8 = 7 ∧ Odd (n.factorization p) := by
    by_contra! h
    have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) ≡
        ∏ _p ∈ n.primeFactors, 1 [MOD 8] := by
      apply Nat.ModEq.prod
      intro p hp
      rcases hres p hp with h1 | h7
      · simpa only [one_pow] using (show p ≡ 1 [MOD 8] from h1).pow (n.factorization p)
      have hev : Even (n.factorization p) := by simpa using h p hp h7
      obtain ⟨i,hi⟩ := hev
      have hsq : p^2 ≡ 1 [MOD 8] := ((show p ≡ 7 [MOD 8] from h7).pow 2).trans rfl
      rw [hi,← two_mul,pow_mul]
      simpa only [one_pow] using hsq.pow i
    rw [← Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega), prod_const_one] at hprod
    have : n%8 = 1 := hprod
    omega
  obtain ⟨p,hp,h7,hodd⟩ := hex
  have hd : p+1 ∣ sigma 1 n := by
    obtain ⟨i,hi⟩ := hodd
    apply dvd_trans _ (tc_component_dvd hp)
    rw [hi,show 2*i+1+1=2*(i+1) by omega]
    exact tc_even_length p (i+1)
  have h8 := (show 8 ∣ p+1 by omega).trans hd
  have hclass (q : ℕ) (hq : q ∈ n.primeFactors) :
      (q%24 = 1 ∨ q%24 = 7) ∧ n.factorization q % 3 ≠ 2 ∨
      (q%24 = 17 ∨ q%24 = 23) ∧ Even (n.factorization q) := by
    have := hres q hq
    have hq3 : ¬ 3 ∣ q := fun hh => h3 (hh.trans (Nat.dvd_of_mem_primeFactors hq))
    rcases (show q%3 = 1 ∨ q%3 = 2 by omega) with h1|h2
    · exact Or.inl ⟨by omega,(hpow q hq).2 h1⟩
    · exact Or.inr ⟨by omega,(hpow q hq).1 h2⟩
  have hh := ((hclass p hp).resolve_right fun h => (Nat.not_even_iff_odd.mpr hodd) h.2).1
  exact ⟨by omega,by omega,hclass,p,hp,by omega,hodd,hd⟩

private lemma sg_gap (f : ℕ → ℕ) (hf : id ≤ f) (n a : ℕ) (s : Finset ℕ)
    (hs : s.card ≤ n) :
    ∃ L, a ≤ L ∧ L ≤ f^[n] a ∧ ∀ p ∈ s, p ≤ L ∨ f L < p := by
  induction n generalizing a s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact ⟨a, le_rfl, le_rfl, by simp [h]⟩
  | succ n ih =>
    by_cases h : ∀ p ∈ s, p ≤ a ∨ f a < p
    · exact ⟨a, le_rfl, Function.id_le_iterate_of_id_le hf _ a, h⟩
    push Not at h
    obtain ⟨p, hp, -, hpa⟩ := h
    have hs' : (s.erase p).card ≤ n := by rw [card_erase_of_mem hp]; omega
    obtain ⟨L, hl, hu, hg⟩ := ih (f a) (s.erase p) hs'
    refine ⟨L, le_trans (hf a) hl, ?_, ?_⟩
    · rwa [Function.iterate_succ_apply]
    · intro q hq
      by_cases he : q = p
      · rw [he]
        exact Or.inl (hpa.trans hl)
      exact hg q (mem_erase.mpr ⟨he, hq⟩)


-- Adapted from the prime gap argument for A072868 by @para1lel.
private lemma kc_sigma {r : ℕ} (hr : 0 < r) :
    r ≤ sigma 1 r ∧ (1 < r → r < sigma 1 r) := by
  rw [sigma_one_apply, ← add_sum_erase _ _ (Nat.mem_divisors_self r hr.ne')]
  refine ⟨Nat.le_add_right .., fun h => Nat.lt_add_of_pos_right ?_⟩
  have hone : 1 ∈ r.divisors.erase r := mem_erase.mpr ⟨h.ne, Nat.one_mem_divisors.mpr hr.ne'⟩
  exact single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hone

private lemma kc_ratio {r : ℕ} (hr : 0 < r) : (r : ℚ) / sigma 1 r ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast (kc_sigma hr).1) (by positivity)

private lemma kc_block {p U : ℕ} (hp : p.Prime) (hU : 0 < U) (h : U < p) (e : ℕ) :
    1 - (↑(p ^ e) : ℚ) / sigma 1 (p ^ e) ≤ 1 / (U : ℚ) := by
  have hg : (sigma 1 (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ e * p - 1 := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    push_cast
    exact geom_sum_mul _ _
  have hsp : 0 < sigma 1 (p ^ e) := sigma_pos_iff.mpr (pow_pos hp.pos e)
  have hpp := hp.pos
  calc
    _ ≤ 1 / (p : ℚ) := by
      field_simp
      push_cast
      linarith only [hg]
    _ ≤ 1 / (U : ℚ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.le)

private lemma kc_rough {r U : ℕ} (hr : 0 < r) (hU : 0 < U)
    (gap : ∀ p ∈ r.primeFactors, U < p) :
    1 - (r : ℚ) / sigma 1 r ≤ (r.primeFactorsList.length : ℚ) / U := by
  induction r using Nat.recOnPrimePow with
  | zero => exact False.elim (lt_irrefl _ hr)
  | one => simp
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha := Nat.pos_of_mul_pos_left hr
    have hpn := pow_pos hp.pos n
    have hlarge := gap p (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') _, hr.ne'⟩)
    have hi := ih ha (fun q hq => gap q (Nat.primeFactors_mono (dvd_mul_left ..) hr.ne' hq))
    have hcop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left n
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul,
      ← div_mul_div_comm, (Nat.perm_primeFactorsList_mul hpn.ne' ha.ne').length_eq,
      List.length_append, hp.primeFactorsList_pow, List.length_replicate, Nat.cast_add, add_div]
    have hb : 1 - (↑(p ^ n) : ℚ) / sigma 1 (p ^ n) ≤ (n : ℚ) / U :=
      (kc_block hp hU hlarge n).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity))
    exact (show 1 - (↑(p ^ n) : ℚ) / sigma 1 (p ^ n) * (a / (sigma 1 a : ℚ)) ≤
        (1 - (↑(p ^ n) : ℚ) / sigma 1 (p ^ n)) + (1 - (a : ℚ) / sigma 1 a) by
      linarith only [mul_nonneg (sub_nonneg.mpr (kc_ratio hpn))
        (sub_nonneg.mpr (kc_ratio ha))]).trans (add_le_add hb hi)

private lemma kc_split {k L U : ℕ} (hk : 0 < k)
    (gap : ∀ p ∈ k.primeFactors, p ≤ L ∨ U < p) :
    ∃ K R : ℕ, K * R = k ∧ (∀ p ∈ K.primeFactors, p ≤ L) ∧
      (∀ p ∈ R.primeFactors, U < p) := by
  have filtered (g : ℕ → Bool) {p : ℕ} (h : p ∈ (k.primeFactorsList.filter g).prod.primeFactors) :
      p ∈ k.primeFactors ∧ g p = true := by
    have hp := Nat.primeFactorsList_unique (l := k.primeFactorsList.filter g) rfl
      (fun _ hq => Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hq))
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, ← hp.mem_iff, List.mem_filter] at h
    exact ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h.1, h.2⟩
  let f := fun p : ℕ => decide (p ≤ L)
  refine ⟨(k.primeFactorsList.filter f).prod, (k.primeFactorsList.filter fun p => !f p).prod,
    ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← List.prod_append, (List.filter_append_perm f k.primeFactorsList).prod_eq,
      Nat.prod_primeFactorsList hk.ne']
  · exact of_decide_eq_true (filtered f hp).2
  · obtain ⟨hm, hf⟩ := filtered (fun p => !f p) hp
    exact (gap p hm).resolve_left (by simpa [f] using hf)

private lemma odd_cut {n N L U : ℕ} (hn : 0 < n) (ho : Odd n) (hl : 2 ≤ L) (hu : L ≤ U)
    (hc : n.primeFactorsList.length ≤ N)
    (gap : ∀ p ∈ n.primeFactors, p ≤ L ∨ U < p) :
    ∃ A B : ℕ, 0 < A ∧ A ≤ L^N ∧ Odd A ∧ 0 < B ∧ A ≤ B ∧ B ≤ L^(2*N) ∧
      |(A:ℚ)/B - (n:ℚ)/sigma 1 n| ≤ (N:ℚ)/U := by
  obtain ⟨A, R, har, small, large⟩ := kc_split hn gap
  have hL : 0 < L := by omega
  have hU := hL.trans_le hu
  have hpos : 0 < A * R := har.symm ▸ hn
  have hA := Nat.pos_of_mul_pos_right hpos
  have hR := Nat.pos_of_mul_pos_left hpos
  have hlen {d : ℕ} (hd : d ∣ n) : d.primeFactorsList.length ≤ N :=
    (Nat.primeFactorsList_sublist_of_dvd hd hn.ne').length_le.trans hc
  have had : A ∣ n := ⟨R, har.symm⟩
  have ha_bound : A ≤ L ^ N := calc
    A = A.primeFactorsList.prod := (Nat.prod_primeFactorsList hA.ne').symm
    _ ≤ L ^ A.primeFactorsList.length := List.prod_le_pow_card _ _
      (fun p hp => small p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))
    _ ≤ L ^ N := Nat.pow_le_pow_right hL (hlen had)
  refine ⟨A, sigma 1 A, hA, ha_bound, ho.of_dvd_nat had, sigma_pos_iff.mpr hA,
    (kc_sigma hA).1, ?_, ?_⟩
  · have hsub : A.divisors ⊆ Ioc 0 A := by
      intro d hd
      have hdA := (Nat.mem_divisors.mp hd).1
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hdA hA, Nat.le_of_dvd hA hdA⟩
    have hcard : A.divisors.card ≤ A := by simpa using card_le_card hsub
    rw [sigma_one_apply, two_mul, pow_add]
    calc
      _ ≤ ∑ _d ∈ A.divisors, A := sum_le_sum fun _ hd => (mem_Ioc.mp (hsub hd)).2
      _ = A.divisors.card * A := by rw [sum_const, smul_eq_mul]
      _ ≤ L ^ N * L ^ N := Nat.mul_le_mul (hcard.trans ha_bound) ha_bound
  have hcop : A.Coprime R := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpr
    exact (large p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hR.ne'⟩)).not_ge
      ((small p (Nat.mem_primeFactors.mpr ⟨hp, hpa, hA.ne'⟩)).trans hu)
  have hrat : (n : ℚ) / sigma 1 n = (A : ℚ) / sigma 1 A * ((R : ℚ) / sigma 1 R) := by
    rw [← har, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul,
      div_mul_div_comm]
  have hrlen : R.primeFactorsList.length ≤ N := hlen (har ▸ dvd_mul_left R A)
  rw [hrat]
  calc
    _ = (A : ℚ) / sigma 1 A * (1 - (R : ℚ) / sigma 1 R) := by
      rw [mul_sub, mul_one, abs_of_nonneg]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) (kc_ratio hR))
    _ ≤ 1 - (R : ℚ) / sigma 1 R :=
      mul_le_of_le_one_left (sub_nonneg.mpr (kc_ratio hR)) (kc_ratio hA)
    _ ≤ (N : ℚ) / U := (kc_rough hR hU large).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hrlen) (by positivity))

private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


private lemma strong_k {k N L U : ℕ} (hk : 0 < k) (hl : 2 ≤ L) (hu : L ≤ U)
    (hs : Odd (sigma 1 k)) (hc : k.primeFactors.card ≤ N) (h2 : sigma 1 (2^k.factorization 2) ≤ L)
    (gap : ∀ p ∈ k.primeFactors, p ≤ L ∨ U < p)
    (gapS : ∀ p ∈ k.primeFactors, sigma 1 (p^k.factorization p) ≤ L ∨ U < sigma 1 (p^k.factorization p)) :
    ∃ K S W : ℕ, 0 < K ∧ K ≤ L^N ∧ 0 < S ∧ S ≤ L^N ∧ Odd S ∧ Odd W ∧ k ∣ K*W ∧
      |(K:ℚ)/S - (k:ℚ)/sigma 1 k| ≤ (N:ℚ)/U := by
  have hL : 0 < L := by omega
  have hU := hL.trans_le hu
  have hsprod : (∏ p ∈ k.primeFactors, sigma 1 (p^k.factorization p)) = sigma 1 k :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hk.ne').symm
  let P (a b n : ℕ) : Prop := 0 < a ∧ 0 < b ∧ a ≤ b ∧
    ∃ X Y W : ℕ, 0 < X ∧ 0 < Y ∧ X ≤ Y ∧ Y ≤ L^n ∧ Odd Y ∧ Odd W ∧ a ∣ X*W ∧
      |(X:ℚ)/Y - (a:ℚ)/b| ≤ (n:ℚ)/U
  have hmul {a b c d r s : ℕ} (h : P a b r) (h' : P c d s) : P (a*c) (b*d) (r+s) := by
    obtain ⟨ha, hb, hab, x, y, w, hx, hy, hxy, hyl, hoy, how, hdv, he⟩ := h
    obtain ⟨hc', hd, hcd, x', y', w', hx', hy', hxy', hyl', hoy', how', hdv', he'⟩ := h'
    refine ⟨Nat.mul_pos ha hc', Nat.mul_pos hb hd, Nat.mul_le_mul hab hcd, x*x', y*y', w*w',
      Nat.mul_pos hx hx', Nat.mul_pos hy hy', Nat.mul_le_mul hxy hxy', ?_, hoy.mul hoy',
      how.mul how', ?_, ?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul hyl hyl'
    · rw [mul_mul_mul_comm x x' w w']
      exact mul_dvd_mul hdv hdv'
    · simp only [Nat.cast_mul, mul_div_mul_comm, Nat.cast_add, add_div]
      exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hab))
        (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hxy')) he he'
  have hblock (p : ℕ) (h : p ∈ k.primeFactors) :
      P (p^k.factorization p) (sigma 1 (p^k.factorization p)) 1 := by
    have hp := Nat.prime_of_mem_primeFactors h
    have hp0 := hp.pos
    have hpow := pow_pos hp0 (k.factorization p)
    obtain ⟨hsp, ha, he⟩ := mc_block_ratio (i := k.factorization p) hp
    refine ⟨hpow, hsp, ha, ?_⟩
    rw [pow_one, Nat.cast_one]
    rcases gapS p h with hsl | hus
    · have hodd : Odd (sigma 1 (p^k.factorization p)) := by
        apply hs.of_dvd_nat
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^k.factorization q)) h
      refine ⟨p^k.factorization p, sigma 1 (p^k.factorization p), 1, hpow, hsp, ha, hsl,
        hodd, odd_one, dvd_mul_right _ _, ?_⟩
      rw [sub_self, abs_zero]
      positivity
    have hop : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left
      (by rintro rfl; exact hus.not_ge (h2.trans hu)))
    have how : Odd (p^k.factorization p) := hop.pow
    rcases gap p h with hpl | hup
    · refine ⟨p-1, p, p^k.factorization p, Nat.sub_pos_of_lt hp.one_lt, hp0, Nat.sub_le _ _,
        hpl, hop, how, dvd_mul_left _ _, ?_⟩
      rw [abs_sub_comm, he, abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast hus.le.trans (Nat.le_mul_of_pos_left _ hp0)
    · have hle : ((p^k.factorization p : ℕ) : ℚ) / sigma 1 (p^k.factorization p) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
      refine ⟨1, 1, p^k.factorization p, Nat.one_pos, Nat.one_pos, le_rfl, hL, odd_one, how,
        dvd_mul_left _ _, ?_⟩
      · rw [Nat.cast_one, div_one, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hdiff : (1 : ℚ) - ((p-1 : ℕ) : ℚ) / p = 1 / p := by
          rw [Nat.cast_sub hp0, Nat.cast_one]
          field_simp
          ring
        have hn : (0 : ℚ) ≤ 1 / ((p : ℚ) * sigma 1 (p^k.factorization p)) := by positivity
        exact le_trans (by linarith only [he, hdiff, hn] : _ ≤ (1:ℚ)/p)
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hup.le))
  have hall : ∀ s ⊆ k.primeFactors, P (∏ p ∈ s, p^k.factorization p)
      (∏ p ∈ s, sigma 1 (p^k.factorization p)) s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [prod_empty, prod_empty, card_empty]
      exact ⟨Nat.one_pos, Nat.one_pos, le_rfl, 1, 1, 1, by simp⟩
    | @insert p t hpt ih =>
      intro hsub
      rw [prod_insert hpt, prod_insert hpt, card_insert_of_notMem hpt, add_comm]
      exact hmul (hblock p (hsub (mem_insert_self _ _)))
        (ih (fun q hq => hsub (mem_insert_of_mem hq)))
  have h := hall k.primeFactors (Subset.refl _)
  have hkprod : (∏ p ∈ k.primeFactors, p^k.factorization p) = k :=
    Nat.prod_factorization_pow_eq_self hk.ne'
  rw [hkprod, hsprod] at h
  obtain ⟨_, _, _, K, S, W, hK, hS, hKS, hsl, hoS, hoW, hdv, he⟩ := h
  have hSN := hsl.trans (Nat.pow_le_pow_right hL hc)
  exact ⟨K, S, W, hK, hKS.trans hSN, hS, hSN, hoS, hoW, hdv,
    he.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))⟩

/-- The shifted equation contributes a small inhomogeneous term. The
cross product is odd, so even this error cannot be arbitrarily small. -/
private lemma shifted_separation {A B X Y U r s : ℕ} {u v : ℚ}
    (haB : A ≤ B) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hp : |u*(1+v)-v| ≤ 1/(U:ℚ))
    (ha : Odd A) (hb : 0 < B) (hx : Even X) (hy : 0 < Y) (hyo : Odd Y)
    (hu' : 0 < U) (hab : |(A:ℚ)/B-u| ≤ (r:ℚ)/U) (hxy : |(X:ℚ)/Y-v| ≤ (s:ℚ)/U)
    (hden : (2*r+s+1)*B*Y < U) : False := by
  have b : (0:ℚ) < B := by exact_mod_cast hb
  have y : (0:ℚ) < Y := by exact_mod_cast hy
  have hU : (0:ℚ) < U := by exact_mod_cast hu'
  have hab' : (A:ℚ)/B ≤ 1 := (div_le_one b).mpr (by exact_mod_cast haB)
  have hsmall : |(A:ℚ)/B*(1+(X:ℚ)/Y)-(X:ℚ)/Y| ≤ (2*(r:ℚ)+s+1)/U := by
    rw [show (A:ℚ)/B*(1+(X:ℚ)/Y)-(X:ℚ)/Y = ((A:ℚ)/B-u)*(1+v) +
        ((A:ℚ)/B-1)*((X:ℚ)/Y-v) + (u*(1+v)-v) by ring]
    apply le_trans (abs_add_le _ _)
    apply le_trans (add_le_add (abs_add_le _ _) hp)
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 1+v by linarith),
      abs_of_nonpos (sub_nonpos.mpr hab')]
    have h₁ := mul_le_mul hab (show 1+v ≤ 2 by linarith) (by linarith) (by positivity)
    have h₂ := mul_le_mul (show -((A:ℚ)/B-1) ≤ 1 by linarith [show 0 ≤ (A:ℚ)/B by positivity]) hxy
      (abs_nonneg _) (by norm_num)
    rw [add_div,add_div,mul_div_assoc]
    linarith only [h₁,h₂]
  have hlt : |(A:ℚ)*(Y+X)-B*X| < 1 := by
    rw [show (A:ℚ)*(Y+X)-B*X = ((A:ℚ)/B*(1+(X:ℚ)/Y)-(X:ℚ)/Y)*(B*Y) by field_simp,
      abs_mul,abs_of_pos (mul_pos b y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsmall (by positivity))
    have h : (2*(r:ℚ)+s+1)*B*Y < U := by exact_mod_cast hden
    field_simp
    linarith only [h]
  have h := abs_lt.mp hlt
  have hl : A*(Y+X)< B*X+1 := by exact_mod_cast (show (A:ℚ)*(Y+X) < B*X+1 by linarith only [h.2])
  have hr : B*X < A*(Y+X)+1 := by exact_mod_cast (show (B:ℚ)*X < A*(Y+X)+1 by linarith only [h.1])
  have he : A*(Y+X) = B*X := by omega
  exact (Nat.not_even_iff_odd.mpr (ha.mul (hyo.add_even hx))) (he.symm ▸ hx.mul_left B)

private lemma shift_bound {n k : ℕ} (hn : 0 < n) (ho : Odd n) (hkn : k = n+1)
    (hs : Odd (sigma 1 k)) (he : sigma 1 n = sigma 1 k + n) :
    let r := n.primeFactorsList.length
    let s := k.primeFactors.card
    let f := fun x : ℕ => x+1+(2*r+s+1)*x^(2*r+s)
    n < f^[r+2*s+1] (2+sigma 1 (2^k.factorization 2)) := by
  intro r s f
  have hk : 0 < k := by omega
  have heven : Even k := hkn.symm ▸ ho.add_one
  have hb := (kc_sigma hk).1
  have hpos : 0 < sigma 1 k := hk.trans_le hb
  have hnpos : 0 < sigma 1 n := by omega
  let T := n.primeFactors ∪ (k.primeFactors ∪ k.primeFactors.image (fun p => sigma 1 (p^k.factorization p)))
  have ht : T.card ≤ r+2*s := by
    unfold T
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le n.primeFactorsList)
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
  have hf : id ≤ f := fun x => (Nat.le_succ x).trans (Nat.le_add_right _ _)
  obtain ⟨L,hl₀,hmax,hg⟩ := sg_gap f hf _ (2+sigma 1 (2^k.factorization 2)) _ ht
  let U := f L
  have hl : 2 ≤ L := by omega
  have hu : L ≤ U := hf L
  have hU : 0 < U := by omega
  have hmono : Monotone f := by intro a b hab;unfold f;gcongr
  rw [Function.iterate_succ_apply']
  apply lt_of_lt_of_le _ (hmono hmax)
  by_contra! hlarge
  obtain ⟨A,B,_,_,ha,hb',hab,hbl,haerr⟩ := odd_cut hn ho hl hu (le_refl r)
    (fun p hp => hg p (mem_union_left _ hp))
  obtain ⟨X,Y,W,_,_,hy,hyl,hyo,hw,hd,hxerr⟩ := strong_k hk hl hu hs (le_refl s) (by omega)
    (fun p hp => hg p (mem_union_right _ (mem_union_left _ hp)))
    (fun p hp => hg _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hp))))
  have hx : Even X := by
    have h := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven).trans hd)
    exact (Nat.even_mul.mp h).resolve_right (Nat.not_even_iff_odd.mpr hw)
  have hden : (2*r+s+1)*B*Y < U := by
    rw [mul_assoc (2*r+s+1)]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul hbl hyl))
    rw [← pow_add]
    exact Nat.lt_add_of_pos_left (Nat.succ_pos L)
  have hv : (k:ℚ)/sigma 1 k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
  apply shifted_separation hab (by positivity) hv _ ha hb' hx hy hyo hU haerr hxerr hden
  have hid : (n:ℚ)/sigma 1 n*(1+(k:ℚ)/sigma 1 k)-(k:ℚ)/sigma 1 k = -(1/(sigma 1 n:ℚ)) := by
    have hh : (sigma 1 n:ℚ) = sigma 1 k + (n:ℚ) := by exact_mod_cast he
    have hsucc : (k:ℚ) = n+1 := by exact_mod_cast hkn
    field_simp
    rw [hh,hsucc];ring
  rw [hid,abs_neg,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast (show U ≤ sigma 1 n from le_trans hlarge (kc_sigma hn).1))

def H1 : Prop :=
  ∀ r s a t : ℕ, Even t → 0 < t →
    let k := 2*t^2
    let n := k-1
    let f := fun x : ℕ => x+1+(2*r+s+1)*x^(2*r+s)
    n.primeFactorsList.length = r → k.primeFactors.card = s → k.factorization 2 = a →
    n < f^[r+2*s+1] (2+sigma 1 (2^a)) → n%24 = 7 → sigma 1 k % 24 = 9 →
    (∀ p ∈ n.primeFactors, (p%24 = 1 ∨ p%24 = 7) ∧ n.factorization p % 3 ≠ 2) →
    (∃ p ∈ n.primeFactors, p%24 = 7 ∧ Odd (n.factorization p) ∧ p+1 ∣ sigma 1 n) →
    sigma 1 n ≠ sigma 1 k + n

def H2 : Prop :=
  ∀ r s a t : ℕ, Even t → 0 < t →
    let k := 2*t^2
    let n := k-1
    let f := fun x : ℕ => x+1+(2*r+s+1)*x^(2*r+s)
    n.primeFactorsList.length = r → k.primeFactors.card = s → k.factorization 2 = a →
    n < f^[r+2*s+1] (2+sigma 1 (2^a)) → n%24 = 7 → sigma 1 k % 24 = 9 →
    (∃ p ∈ n.primeFactors, (p%24 = 17 ∨ p%24 = 23) ∧ Even (n.factorization p)) →
    (∀ p ∈ n.primeFactors, (p%24 = 1 ∨ p%24 = 7) ∧ n.factorization p % 3 ≠ 2 ∨
      (p%24 = 17 ∨ p%24 = 23) ∧ Even (n.factorization p)) →
    (∃ p ∈ n.primeFactors, p%24 = 7 ∧ Odd (n.factorization p) ∧ p+1 ∣ sigma 1 n) →
    sigma 1 n ≠ sigma 1 k + n

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1_H2_R2.H2 := by
  intro h₁ h₂ n t _ hn ht hnext h3 _ _ _ hσ _ he
  have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl;simp at hnext)
  obtain ⟨h7,h9,hc,hp⟩ := residues hn hnext h3 he ht
  have hb := shift_bound (by omega : 0 < n) (Nat.odd_iff.mpr (by omega))
    (k := n+1) rfl (Nat.odd_iff.mpr (by omega)) he
  by_cases h : ∃ p ∈ n.primeFactors, (p%24 = 17 ∨ p%24 = 23) ∧ Even (n.factorization p)
  · have hh := h₂ n.primeFactorsList.length (n+1).primeFactors.card ((n+1).factorization 2) t ht htpos
    dsimp only at hh
    rw [← hnext,Nat.add_sub_cancel] at hh
    exact hh rfl rfl rfl hb h7 h9 h hc hp he
  · have hh := h₁ n.primeFactorsList.length (n+1).primeFactors.card ((n+1).factorization 2) t ht htpos
    dsimp only at hh
    rw [← hnext,Nat.add_sub_cancel] at hh
    exact hh rfl rfl rfl hb h7 h9 (fun p hpn => (hc p hpn).resolve_right fun hq => h ⟨p,hpn,hq⟩) hp he

end OMA.R_oeis_a067803_R1_H2_R2_H2_R1

