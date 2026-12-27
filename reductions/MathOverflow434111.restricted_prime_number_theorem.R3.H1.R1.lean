import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R3

-- Reduction MathOverflow434111.restricted_prime_number_theorem.R3.H1.R1 of step MathOverflow434111.restricted_prime_number_theorem.R3.H1
-- Credit: @sbkoth

/-
Reduces the even-cutoff restricted prime-number theorem
`piRestricted (2 * k) ~ (2 * k) / (2 * Real.log (2 * k))` by:
1. Proving the exact parity theorem: `S k = ∑ i < k, nth Nat.Prime i` is even for every odd `k`,
   and `S k ≥ 5 > 2` for every `k ≥ 2`, so `S k` is composite for all odd `k ≥ 3`.
   Hence `S 1 = 2` is the unique prime at an odd index, giving
   `piRestricted (2 * k) = 1 + ((Finset.Icc 1 k).filter (fun m => Nat.Prime (S (2 * m)))).card`
   for all `k ≥ 1`, connecting directly to Meštrović's Conjecture 3.3.
2. Proving the asymptotic bridges `(2 * k) / (2 * log (2 * k)) ~ k / log k` and
   `(1 + f k) ~ k / log k` whenever `f k ~ k / log k`.
3. Splitting Meštrović's asymptotic `piEven m ~ m / log m` into its asymmetric
   lower bound (`H1`, prime-producing) and upper bound (`H2`, sieve-type).
-/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1

open Filter Asymptotics MathOverflow434111 Nat

private lemma nth_prime_odd_of_pos {i : ℕ} (hi : 1 ≤ i) : Odd (nth Nat.Prime i) := by
  have hp : Nat.Prime (nth Nat.Prime i) := Nat.prime_nth_prime i
  apply hp.odd_of_ne_two
  intro h2
  have h0 : nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hmono : nth Nat.Prime 0 < nth Nat.Prime i :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  omega

private lemma S_one_eq_two : S 1 = 2 := by
  simp [S, Nat.nth_prime_zero_eq_two]

private lemma S_gt_two_of_two_le {k : ℕ} (hk : 2 ≤ k) : 2 < S k := by
  have hsub : Finset.range 2 ⊆ Finset.range k := Finset.range_mono hk
  have hle : S 2 ≤ S k := Finset.sum_le_sum_of_subset hsub
  have hS2 : S 2 = 5 := by
    simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  omega

private lemma even_S_of_odd {k : ℕ} (hk : Odd k) : Even (S k) := by
  rcases hk with ⟨j, rfl⟩
  unfold S
  have hsplit : Finset.range (2 * j + 1) = insert 0 (Finset.Ico 1 (2 * j + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  rw [Nat.nth_prime_zero_eq_two]
  apply Even.add (by decide)
  rw [Nat.even_iff]
  have hmod :
      (∑ i ∈ Finset.Ico 1 (2 * j + 1), nth Nat.Prime i) % 2 =
        (∑ _i ∈ Finset.Ico 1 (2 * j + 1), 1) % 2 := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact Nat.odd_iff.mp (nth_prime_odd_of_pos hi1)
  rw [hmod]
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

private lemma not_prime_S_of_odd_of_two_le {k : ℕ} (hk : Odd k) (h2 : 2 ≤ k) :
    ¬ Nat.Prime (S k) := by
  intro hp
  have hev : Even (S k) := even_S_of_odd hk
  have hgt : 2 < S k := S_gt_two_of_two_le h2
  have htwo : 2 = S k := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hev.two_dvd
  omega

private theorem piRestricted_two_mul {k : ℕ} (hk : 1 ≤ k) :
    piRestricted (2 * k) =
      1 + ((Finset.Icc 1 k).filter (fun m => Nat.Prime (S (2 * m)))).card := by
  unfold piRestricted
  set A := (Finset.Icc 1 (2 * k)).filter (fun j => Nat.Prime (S j))
  set B := (Finset.Icc 1 k).filter (fun m => Nat.Prime (S (2 * m)))
  have hA : A = insert 1 (B.image (fun m => 2 * m)) := by
    ext j
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjp⟩
      by_cases h1 : j = 1
      · exact Or.inl h1
      · right
        have hev : Even j := by
          rcases Nat.even_or_odd j with he | ho
          · exact he
          · exact absurd hjp (not_prime_S_of_odd_of_two_le ho (by omega))
        rcases hev with ⟨m, rfl⟩
        refine ⟨m, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
        simpa [two_mul] using hjp
    · rintro (rfl | ⟨m, ⟨⟨hm1, hm2⟩, hmp⟩, rfl⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [S_one_eq_two]
        exact Nat.prime_two
      · exact ⟨⟨by omega, by omega⟩, hmp⟩
  have hnotmem : (1 : ℕ) ∉ B.image (fun m => 2 * m) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro m _ hm
    omega
  rw [hA, Finset.card_insert_of_notMem hnotmem]
  have hcard : (B.image (fun m => 2 * m)).card = B.card :=
    Finset.card_image_of_injective B (fun a b h => by omega)
  omega

private lemma rhs_isEquivalent :
    (fun k : ℕ => ((2 * k : ℕ) : ℝ) / (2 * Real.log (2 * k : ℕ))) ~[atTop]
      (fun k : ℕ => (k : ℝ) / Real.log (k : ℝ)) := by
  have hlog :
      (fun k : ℕ => Real.log (2 * k : ℕ)) ~[atTop] (fun k : ℕ => Real.log (k : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have hEq : ∀ᶠ k : ℕ in atTop,
          Real.log (2 * k : ℕ) / Real.log (k : ℝ) =
            1 + Real.log 2 / Real.log (k : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with k hk
        have hkpos : (0 : ℝ) < k := by positivity
        have hlogpos : Real.log (k : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast hk))
        push_cast
        rw [Real.log_mul (by norm_num) (ne_of_gt hkpos)]
        field_simp [hlogpos]
        ring
      refine Filter.Tendsto.congr' (hEq.mono fun k h => h.symm) ?_
      have hlogTop : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hzero : Tendsto (fun k : ℕ => Real.log 2 / Real.log (k : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlogTop
      simpa using hzero.const_add (1 : ℝ)
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      exact ne_of_gt (Real.log_pos (by exact_mod_cast hk))
  have hmain :
      (fun k : ℕ => (k : ℝ) / Real.log (2 * k : ℕ)) ~[atTop]
        (fun k : ℕ => (k : ℝ) / Real.log (k : ℝ)) :=
    Asymptotics.IsEquivalent.refl.div hlog
  refine hmain.congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k _
  push_cast
  ring

private lemma tendsto_div_log_atTop :
    Tendsto (fun k : ℕ => (k : ℝ) / Real.log (k : ℝ)) atTop atTop := by
  have ho : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x) := by
    simpa using isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
  have hinv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := ho.tendsto_div_nhds_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  have hreal : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have hinvpos : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos
    exact (hinvpos.inv_tendsto_nhdsGT_zero).congr fun x => by
      simp [inv_div]
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- Asymptotic lower bound on Meštrović's even-index prime count (prime-producing). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    (1 - ε) * ((m : ℝ) / Real.log (m : ℝ)) ≤
      (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ)

/-- Asymptotic upper bound on Meštrović's even-index prime count (sieve-type). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card : ℝ) ≤
      (1 + ε) * ((m : ℝ) / Real.log (m : ℝ))

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3.H1 := by
  intro hlo hhi
  let piE : ℕ → ℕ := fun m => ((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card
  have hEven : (fun m : ℕ => (piE m : ℝ)) ~[atTop]
      (fun m : ℕ => (m : ℝ) / Real.log (m : ℝ)) := by
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hlo c hc, hhi c hc, Filter.eventually_ge_atTop 2] with m hm_lo hm_hi hm2
    have hpos : 0 < (m : ℝ) / Real.log (m : ℝ) :=
      div_pos (by positivity) (Real.log_pos (by exact_mod_cast hm2))
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hpos]
    rw [abs_le]
    constructor <;> linarith
  have hOne : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) / Real.log (k : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · exact tendsto_const_nhds.div_atTop tendsto_div_log_atTop
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk hzero
      have hpos : 0 < (k : ℝ) / Real.log (k : ℝ) :=
        div_pos (by positivity) (Real.log_pos (by exact_mod_cast hk))
      exact absurd hzero (ne_of_gt hpos)
  have hPlusOne : (fun k : ℕ => (1 : ℝ) + (piE k : ℝ)) ~[atTop]
      (fun k : ℕ => (k : ℝ) / Real.log (k : ℝ)) := by
    have hsum := hOne.add hEven
    refine hsum.congr_left fun k => ?_
    simp only [Pi.sub_apply]
    ring
  have hLeft : (fun k : ℕ => (piRestricted (2 * k) : ℝ)) ~[atTop]
      (fun k : ℕ => (k : ℝ) / Real.log (k : ℝ)) := by
    refine hPlusOne.congr_left ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have := piRestricted_two_mul hk
    exact_mod_cast this.symm
  exact hLeft.trans rhs_isEquivalent.symm

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1
