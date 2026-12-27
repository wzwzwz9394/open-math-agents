import OMAStatements.S_oeis_a206328

-- Reduction oeis-a206328.R1 of OEIS A206328.
-- Credit: @teamwong111

namespace OMA.R_oeis_a206328_R1

open ArithmeticFunction Finset

/- Sift the quartic F = (n+1)^4+4 at the cube root of the larger
   quadratic factor. On the surviving set each quadratic has at most
   two prime factors counted with multiplicity. The three Liouville
   sums measure the two marginal signs and their correlation. -/

/-- Arbitrarily large inputs survive the sieve. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ n ≥ T, (n + 2) ^ 2 + 1 < ((n + 1) ^ 4 + 4).minFac ^ 3

/-- A one-sided bound on the first quadratic sign. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ N ≥ T,
    let s := (Ico N (2 * N)).filter fun n ↦
      (n + 2) ^ 2 + 1 < ((n + 1) ^ 4 + 4).minFac ^ 3
    4 * (∑ n ∈ s, liouville (n ^ 2 + 1)) ≤ (s.card : ℤ)

/-- A one-sided bound on the second quadratic sign. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ N ≥ T,
    let s := (Ico N (2 * N)).filter fun n ↦
      (n + 2) ^ 2 + 1 < ((n + 1) ^ 4 + 4).minFac ^ 3
    4 * (∑ n ∈ s, liouville ((n + 2) ^ 2 + 1)) ≤ (s.card : ℤ)

/-- A lower bound on the quartic sign, allowing negative correlation. -/
def H4 : Prop :=
  ∃ T : ℕ, ∀ N ≥ T,
    let s := (Ico N (2 * N)).filter fun n ↦
      (n + 2) ^ 2 + 1 < ((n + 1) ^ 4 + 4).minFac ^ 3
    4 * (∑ n ∈ s, liouville ((n + 1) ^ 4 + 4)) ≥ -(s.card : ℤ)

lemma quartic (n : ℕ) : (n + 1) ^ 4 + 4 = (n ^ 2 + 1) * ((n + 2) ^ 2 + 1) := by
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a000978.R1.H2.R2.H3.R1.lean#L42-L51 (via LTS Wiki)
lemma minFac_pow_length (n : ℕ) (nz : n≠0) : n.minFac ^ n.primeFactorsList.length ≤ n := by
  have lower (l : List ℕ) (h : ∀ q∈l,n.minFac≤q) : n.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have h := lower n.primeFactorsList (fun q hq => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  simpa only [Nat.prod_primeFactorsList nz] using h

lemma rough_sign {m F : ℕ} (hm : 1 < m) (hd : m ∣ F) (h : m < F.minFac ^ 3) :
    liouville m = if m.Prime then -1 else 1 := by
  have hm0 : m ≠ 0 := by omega
  have hle : F.minFac ≤ m.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hm.ne').two_le ((Nat.minFac_dvd m).trans hd)
  have hlt : cardFactors m < 3 := by
    by_contra! h3
    apply (not_le_of_gt h)
    exact (Nat.pow_le_pow_left hle 3).trans
      ((Nat.pow_le_pow_right (Nat.minFac_pos m) h3).trans (minFac_pow_length m hm0))
  rw [liouville_apply hm0]
  split
  · next hp => rw [cardFactors_apply_prime hp, pow_one]
  · next hc =>
      have hne : cardFactors m ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hc
      have hpos := cardFactors_pos_iff_one_lt.mpr hm
      rw [show cardFactors m = 2 by omega]
      norm_num

/-- Exact count of prime pairs on any finite set of positive survivors. -/
lemma pair_count (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n ∧
    (n + 2) ^ 2 + 1 < ((n + 1) ^ 4 + 4).minFac ^ 3) :
    4 * ((s.filter fun n ↦ (n ^ 2 + 1).Prime ∧ ((n + 2) ^ 2 + 1).Prime).card : ℤ) =
      (s.card : ℤ) - (∑ n ∈ s, liouville (n ^ 2 + 1)) -
        (∑ n ∈ s, liouville ((n + 2) ^ 2 + 1)) + ∑ n ∈ s, liouville ((n + 1) ^ 4 + 4) := by
  rw [← sum_boole, Finset.mul_sum]
  have hone : (s.card : ℤ) = ∑ _n ∈ s, (1 : ℤ) := by simp
  rw [hone, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n hn
  obtain ⟨hn0, h⟩ := hs n hn
  rw [quartic] at h ⊢
  have ha := rough_sign (m := n ^ 2 + 1) (by nlinarith) (dvd_mul_right _ _)
    (lt_of_le_of_lt (by nlinarith) h)
  have hb := rough_sign (m := (n + 2) ^ 2 + 1) (by nlinarith) (dvd_mul_left _ _) h
  rw [liouville_apply_mul, ha, hb]
  by_cases p : (n ^ 2 + 1).Prime <;> by_cases q : ((n + 2) ^ 2 + 1).Prime <;>
    norm_num [p, q]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a206328.main := by
  rintro hsieve ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨N, hN, hrough⟩ := hsieve (x + A + B + C + 1)
  let s := (Ico N (2 * N)).filter fun n ↦
    (n + 2) ^ 2 + 1 < ((n + 1) ^ 4 + 4).minFac ^ 3
  have hpos : 0 < s.card := card_pos.mpr
    ⟨N, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, hrough⟩⟩
  have hcount := pair_count s (by
    intro n hn
    obtain ⟨hi, hf⟩ := mem_filter.mp hn
    have := (mem_Ico.mp hi).1
    exact ⟨by omega, hf⟩)
  specialize ha N (by omega)
  specialize hb N (by omega)
  specialize hc N (by omega)
  -- At least one sixteenth of this nonempty set consists of prime pairs.
  have hbound : s.card ≤ 16 * (s.filter fun n ↦
      (n ^ 2 + 1).Prime ∧ ((n + 2) ^ 2 + 1).Prime).card := by
    dsimp only [s] at ha hb hc hcount ⊢
    omega
  obtain ⟨n, hn⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le hpos hbound))
  obtain ⟨hns, hp, hq⟩ := mem_filter.mp hn
  have hNn := (mem_Ico.mp (mem_filter.mp hns).1).1
  refine ⟨n ^ 2 + 1, ⟨hp, n, rfl, hq⟩, ?_⟩
  have := Nat.le_self_pow (by decide : 2 ≠ 0) n
  omega

end OMA.R_oeis_a206328_R1
