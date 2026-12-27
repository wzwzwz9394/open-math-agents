import OMAReductions.R_oeis_a350072_R1

-- Reduction oeis-a350072.R1.H3.R1 of step oeis-a350072.R1.H3
-- Credit: @para1lel

namespace OMA.R_oeis_a350072_R1_H3_R1
open Finset OMA.S_oeis_a350072 OMA.R_oeis_a350072_R1

theorem log_budget (S : Finset ℕ) (e : ℕ → ℕ) (hn : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ 0 < e p) (m : ℕ) (hm : 0 < m)
    (h : m * (∏ p ∈ S, ∑ i ∈ Finset.range (2 * e p + 1), p ^ i) ≤
      ∏ p ∈ S, nextPrime p ^ (2 * e p)) :
    Real.log m < ∑ p ∈ S, (2 * (e p : ℝ)) * ((nextPrime p : ℝ) - p) / p := by
  have hp (p : ℕ) (hpS : p ∈ S) : 0 < p := (hS p hpS).1.pos
  have hgeom (p : ℕ) (hpS : p ∈ S) :
      p ^ (2 * e p) < ∑ i ∈ Finset.range (2 * e p + 1), p ^ i := by
    have he := (hS p hpS).2
    have hsum : 0 < ∑ i ∈ Finset.range (2 * e p), p ^ i := calc
      0 < p ^ (0 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.range (2 * e p), p ^ i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (p ^ i))
          (Finset.mem_range.mpr (by omega))
    rw [Finset.sum_range_succ]
    omega
  have hprod := Finset.prod_lt_prod_of_nonempty
    (fun p hpS => pow_pos (hp p hpS) (2 * e p)) hgeom hn
  have hlt : m * (∏ p ∈ S, p ^ (2 * e p)) < ∏ p ∈ S, nextPrime p ^ (2 * e p) :=
    (mul_lt_mul_of_pos_left hprod hm).trans_le h
  have hpReal (p : ℕ) (hpS : p ∈ S) : 0 < (p : ℝ) := by exact_mod_cast hp p hpS
  let r (p : ℕ) : ℝ := (nextPrime p : ℝ) / p
  have hr (p : ℕ) (hpS : p ∈ S) : 0 < r p := by
    have hprime : (nextPrime p).Prime := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2
    have hq : 0 < (nextPrime p : ℝ) := by exact_mod_cast hprime.pos
    exact div_pos hq (hpReal p hpS)
  have hm_lt : (m : ℝ) < ∏ p ∈ S, r p ^ (2 * e p) := by
    simp only [r, div_pow, Finset.prod_div_distrib]
    rw [lt_div_iff₀ (Finset.prod_pos (fun p hpS => pow_pos (hpReal p hpS) _))]
    exact_mod_cast hlt
  calc
    Real.log m < Real.log (∏ p ∈ S, r p ^ (2 * e p)) :=
      Real.log_lt_log (by exact_mod_cast hm) hm_lt
    _ = ∑ p ∈ S, Real.log (r p ^ (2 * e p)) :=
      Real.log_prod (fun p hpS => pow_ne_zero _ (hr p hpS).ne')
    _ ≤ ∑ p ∈ S, (2 * (e p : ℝ)) * ((nextPrime p : ℝ) - p) / p := by
      apply Finset.sum_le_sum
      intro p hpS
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.log_le_sub_one_of_pos (hr p hpS)).trans_eq (div_sub_one (hpReal p hpS).ne')

theorem min_budget (S : Finset ℕ) (e : ℕ → ℕ) (hn : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime ∧ 0 < e p) (m : ℕ)
    (hm : ∀ p ∈ S, m ≤ nextPrime p)
    (hd : (∏ p ∈ S, (∑ i ∈ range (2 * e p + 1), p ^ i)) ∣
      ∏ p ∈ S, nextPrime p ^ (2 * e p)) :
    m * (∏ p ∈ S, (∑ i ∈ range (2 * e p + 1), p ^ i)) ≤
      ∏ p ∈ S, nextPrime p ^ (2 * e p) := by
  let G (p : ℕ) := ∑ i ∈ range (2 * e p + 1), p ^ i
  let B (p : ℕ) := nextPrime p ^ (2 * e p)
  change (∏ p ∈ S, G p) ∣ ∏ p ∈ S, B p at hd
  change m * (∏ p ∈ S, G p) ≤ ∏ p ∈ S, B p
  have hnext (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hGpos (p : ℕ) : 0 < G p := by
    dsimp [G]
    rw [sum_range_succ', pow_zero]
    positivity
  have hlocal (p : ℕ) (hp : p ∈ S) : G p < B p := by
    obtain ⟨hprime, he⟩ := hS p hp
    have hgeom := geom_lt_succ_pow p (2 * e p - 2) hprime.one_lt
    rw [show 2 * e p - 2 + 3 = 2 * e p + 1 by omega,
      show 2 * e p - 2 + 2 = 2 * e p by omega] at hgeom
    exact hgeom.trans_le (Nat.pow_le_pow_left (hnext p).1 _)
  have hlt : (∏ p ∈ S, G p) < ∏ p ∈ S, B p :=
    prod_lt_prod_of_nonempty (fun p _ => hGpos p) hlocal hn
  obtain ⟨k, hk⟩ := hd
  have hk_ne_one : k ≠ 1 := by
    intro h
    rw [hk, h, mul_one] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk_ne_one
  have hqB : q ∣ ∏ p ∈ S, B p := by
    rw [hk]
    exact dvd_mul_of_dvd_right hqk _
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff B).mp hqB
  have hq_eq : q = nextPrime p :=
    (Nat.prime_dvd_prime_iff_eq hq (hnext p).2).mp (hq.dvd_of_dvd_pow hqp)
  have hmk : m ≤ k := (hq_eq ▸ hm p hp).trans (Nat.le_of_dvd (by
    by_contra! h
    rw [hk, Nat.eq_zero_of_le_zero h, mul_zero] at hlt
    exact (Nat.not_lt_zero _) hlt) hqk)
  rw [hk, Nat.mul_comm m]
  exact Nat.mul_le_mul_left _ hmk

theorem product_dvd_of_no_overflow {S : Finset ℕ} {G B : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hG : ∀ p ∈ S, G p ≠ 0)
    (hclosed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ G p → ∃ u ∈ S, nextPrime u = q)
    (hcap : ∀ u ∈ S, (∑ p ∈ S, (G p).factorization (nextPrime u)) ≤ B u) :
    (∏ p ∈ S, G p) ∣ ∏ u ∈ S, nextPrime u ^ B u := by
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hG)
    (prod_ne_zero_iff.mpr (fun u _ => pow_ne_zero _ (next_spec u).2.ne_zero))).mp
  intro q
  by_cases hp : q.Prime
  · by_cases hd : q ∣ ∏ p ∈ S, G p
    · obtain ⟨p,hpS,hdp⟩ := (hp.prime.dvd_finsetProd_iff G).mp hd
      obtain ⟨u,hu,rfl⟩ := hclosed p hpS q hp hdp
      rw [Nat.factorization_prod_apply hG,shift_exponent S B hS hu]
      exact hcap u hu
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem shifted_factor {S : Finset ℕ} {B : ℕ → ℕ} {q : ℕ} (hq : q.Prime)
    (hd : q ∣ ∏ p ∈ S, nextPrime p ^ B p) : ∃ u ∈ S, nextPrime u = q := by
  obtain ⟨u, hu, hdiv⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  exact ⟨u,hu,((Nat.prime_dvd_prime_iff_eq hq (next_spec u).2).mp (hq.dvd_of_dvd_pow hdiv)).symm⟩

theorem two_shifted {S : Finset ℕ} {B : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (hc : ¬ k.Prime)
    (hd : k ∣ ∏ p ∈ S, nextPrime p ^ B p) :
    ∃ u ∈ S, ∃ v ∈ S, nextPrime u * nextPrime v ∣ k := by
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hk).mp hc
  have ha1 : a ≠ 1 := by rintro rfl; simp_all
  have hb1 : b ≠ 1 := by rintro rfl; simp_all
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha1
  obtain ⟨r,hr,hrb⟩ := Nat.exists_prime_and_dvd hb1
  have hqr : q*r ∣ k := hab ▸ Nat.mul_dvd_mul hqa hrb
  obtain ⟨u,hu,he⟩ := shifted_factor hq ((dvd_mul_right q r).trans (hqr.trans hd))
  obtain ⟨v,hv,hf⟩ := shifted_factor hr ((dvd_mul_left r q).trans (hqr.trans hd))
  exact ⟨u,hu,v,hv,he ▸ hf ▸ hqr⟩

/-- Exclude a quotient equal to a single shifted prime within the gap bound. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 2 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) → (∃ p ∈ S, 2 ≤ e p) →
    let G := fun p => ∑ i ∈ range (2 * e p + 1), p ^ i
    let D := ∑ p ∈ S, (2 * (e p : ℝ)) * ((nextPrime p : ℝ) - p) / p
    (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →
      ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ G p) →
    ∀ u ∈ S, Real.log (nextPrime u) < D →
      nextPrime u * (∏ p ∈ S, G p) ≠ ∏ p ∈ S, nextPrime p ^ (2 * e p)

/-- Exclude a quotient containing two shifted primes, counted with multiplicity. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 2 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) → (∃ p ∈ S, 2 ≤ e p) →
    let G := fun p => ∑ i ∈ range (2 * e p + 1), p ^ i
    let D := ∑ p ∈ S, (2 * (e p : ℝ)) * ((nextPrime p : ℝ) - p) / p
    (∀ T : Finset ℕ, T ⊂ S → T.Nonempty →
      ∃ p ∈ T, ∃ u ∈ S, u ∉ T ∧ nextPrime u ∣ G p) →
    ∀ u ∈ S, ∀ v ∈ S, Real.log ((nextPrime u * nextPrime v : ℕ) : ℝ) < D →
      ¬ (nextPrime u * nextPrime v * (∏ p ∈ S, G p)) ∣ ∏ p ∈ S, nextPrime p ^ (2 * e p)

theorem main : H1 → H2 → OMA.R_oeis_a350072_R1.H3 := by
  intro hsingle hdouble S e hcard hS hbig
  dsimp only
  intro hclosed hconn
  by_contra! hcap
  let G (p : ℕ) := ∑ i ∈ range (2 * e p + 1), p ^ i
  let A := ∏ p ∈ S, G p
  let B := ∏ p ∈ S, nextPrime p ^ (2 * e p)
  have hG (p : ℕ) (_ : p ∈ S) : G p ≠ 0 := by
    dsimp [G]; rw [sum_range_succ',pow_zero]; positivity
  have hA : 0 < A := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr hG)
  have hne := card_pos.mp (show 0 < S.card by omega)
  have hd : A ∣ B := product_dvd_of_no_overflow (fun p hp => (hS p hp).1) hG hclosed hcap
  obtain ⟨k,hk⟩ := hd
  have htwo : 2 ≤ k := by
    have hlow := min_budget S e hne hS 2 (fun p _ => (next_spec p).2.two_le) ⟨k,hk⟩
    change 2 * A ≤ B at hlow
    rw [hk,Nat.mul_comm A] at hlow
    exact Nat.le_of_mul_le_mul_right hlow hA
  have hdk : k ∣ B := hk ▸ dvd_mul_left k A
  by_cases hp : k.Prime
  · obtain ⟨u,hu,hqu⟩ := shifted_factor hp hdk
    have he : nextPrime u * A = B := by rw [hqu,hk,Nat.mul_comm]
    exact hsingle S e hcard hS hbig hconn u hu
      (log_budget S e hne hS _ (next_spec u).2.pos he.le) he
  · obtain ⟨u,hu,v,hv,hdiv⟩ := two_shifted htwo hp hdk
    let q := nextPrime u * nextPrime v
    have hq : 0 < q := Nat.mul_pos (next_spec u).2.pos (next_spec v).2.pos
    have hprod : q * A ∣ B := by rw [hk,Nat.mul_comm A]; exact Nat.mul_dvd_mul hdiv (dvd_refl A)
    have hB : 0 < B := hk ▸ Nat.mul_pos hA (by omega)
    exact hdouble S e hcard hS hbig hconn u hu v hv
      (log_budget S e hne hS q hq (Nat.le_of_dvd hB hprod)) hprod

end OMA.R_oeis_a350072_R1_H3_R1
