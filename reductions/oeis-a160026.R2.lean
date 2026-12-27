import OMAStatements.S_oeis_a160026

-- Reduction oeis-a160026.R2 of A160026
-- Credit: @teamwong111

/-!
For prime inputs in [X, 2X], write n = p^4 + 83602. Apply Vaughan's
identity to Λ(n) with both cutoffs U = X^(1/5), taking X = 2^(5t).
The two estimates below concern disjoint ranges of the Möbius variable.
The factor t normalizes both sums to the scale X / log X.

Even a lower bound on the total Λ-weight would initially count higher
prime powers. Congruences force their exponents to be at least five,
which makes their total weight negligible on this scale.
-/

namespace OMA.R_oeis_a160026_R2

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius

/-- Type I. The small-divisor part has positive lower mean. The two
divisibility tests use moduli d and dm at most X^(2/5). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
    c * 2^(5*t) ≤ (t : ℝ) *
      ∑ p ∈ Icc (2^(5*t)) (2^(5*t+1)) with Nat.Prime p,
        let n := p^4 + 83602
        (∑ d ∈ n.divisors with d ≤ 2^t, (μ d : ℝ) * Real.log (n / d : ℕ)) -
        (∑ d ∈ n.divisors with d ≤ 2^t, (μ d : ℝ) *
          ∑ m ∈ (n / d).divisors with m ≤ 2^t, Λ m)

/-- Type II. Only a one-sided estimate on arbitrarily large blocks
is needed when both divisor variables exceed X^(1/5). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop,
    -ε * 2^(5*t) ≤ (t : ℝ) *
      ∑ p ∈ Icc (2^(5*t)) (2^(5*t+1)) with Nat.Prime p,
        let n := p^4 + 83602
        ∑ d ∈ n.divisors with 2^t < d, (μ d : ℝ) *
          ∑ m ∈ (n / d).divisors with 2^t < m, Λ m

/-- Apply Möbius inversion to the part of Λ above the cutoff, then split
the Möbius variable at the same cutoff. -/
lemma vaughan (n U : ℕ) (hn : U < n) :
    Λ n = (∑ d ∈ n.divisors with d ≤ U, (μ d : ℝ) * Real.log (n / d : ℕ)) -
      (∑ d ∈ n.divisors with d ≤ U, (μ d : ℝ) * ∑ m ∈ (n / d).divisors with m ≤ U, Λ m) +
      (∑ d ∈ n.divisors with U < d, (μ d : ℝ) * ∑ m ∈ (n / d).divisors with U < m, Λ m) := by
  let g (k : ℕ) := ∑ m ∈ k.divisors with U < m, Λ m
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => if U < m then Λ m else 0) (g := g)).mp
      (fun k _ => (sum_filter (fun m => U < m) (fun m => Λ m)).symm) n
      (lt_of_le_of_lt (Nat.zero_le _) hn)
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (μ d : ℝ) * g k), if_pos hn] at h
  have split_sum (k : ℕ) (F : ℕ → ℝ) :
      (∑ d ∈ k.divisors with d ≤ U, F d) + (∑ d ∈ k.divisors with U < d, F d) =
        ∑ d ∈ k.divisors, F d := by
    simpa only [not_le] using sum_filter_add_sum_filter_not k.divisors (· ≤ U) F
  rw [← h, ← split_sum n, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro d _
  rw [← mul_sub, ← vonMangoldt_sum, ← split_sum (n / d), add_sub_cancel_left]

/-- The quartic stays below the next power of two on this block. -/
lemma quartic_bound (t p : ℕ) (ht : 1 ≤ t) (hp : p ≤ 2 ^ (5*t+1)) :
    p^4+83602 < 2^(20*t+5) := by
  have h := Nat.pow_le_pow_left hp 4
  rw [← pow_mul, show (5*t+1)*4 = 20*t+4 by omega] at h
  have h' : 2^17 ≤ (2 : ℕ)^(20*t+4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 20*t+5 = 20*t+4+1 by omega, pow_succ (2 : ℕ) (20*t+4)]
  omega

/-- Squares are excluded modulo four, cubes modulo seven. -/
lemma quartic_not_small_power (p q : ℕ) (hp : ¬ 7 ∣ p) :
    q^2 ≠ p^4+83602 ∧ q^3 ≠ p^4+83602 := by
  have hs : ∀ a b : Fin 4, b.val^2 % 4 ≠ (a.val^4+83602) % 4 := by decide +kernel
  have hc : ∀ a b : Fin 7, a.val ≠ 0 → b.val^3 % 7 ≠ (a.val^4+83602) % 7 := by
    decide +kernel
  constructor
  · intro h
    have hq : q % 4 ≡ q [MOD 4] := Nat.mod_mod q 4
    have ha : p % 4 ≡ p [MOD 4] := Nat.mod_mod p 4
    exact hs ⟨p % 4, by omega⟩ ⟨q % 4, by omega⟩
      ((hq.pow 2).trans (h.symm ▸ ((ha.pow 4).add_right 83602).symm :
        q^2 ≡ (p % 4)^4 + 83602 [MOD 4]))
  · intro h
    have hq : q % 7 ≡ q [MOD 7] := Nat.mod_mod q 7
    have ha : p % 7 ≡ p [MOD 7] := Nat.mod_mod p 7
    exact hc ⟨p % 7, by omega⟩ ⟨q % 7, by omega⟩ (mt Nat.dvd_of_mod_eq_zero hp)
      ((hq.pow 3).trans (h.symm ▸ ((ha.pow 4).add_right 83602).symm :
        q^3 ≡ (p % 7)^4 + 83602 [MOD 7]))

/-- Every nonprime prime power in the block has exponent at least five.
Count possible bases and exponents, using injectivity of the quartic. -/
lemma power_count (t : ℕ) (ht : 1 ≤ t) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 7 < p ∧ p ≤ 2 ^ (5*t+1) ∧ IsPrimePow (p^4+83602) ∧
      ¬ (p^4+83602).Prime ∧ ¬ 7 ∣ p) :
    S.card ≤ (2 ^ (4*t+2)) * (20*t+6) := by
  let T := range (2 ^ (4*t+2)) ×ˢ range (20*t+6)
  have hsub : S.image (fun p => p^4+83602) ⊆ T.image (fun z => z.1 ^ z.2) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    obtain ⟨_, hle, hpow, hnp, h7⟩ := hS p hp
    obtain ⟨q, k, hq, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpow
    have hk5 : 5 ≤ k := by
      by_contra! h
      interval_cases k
      · rw [pow_one] at heq
        exact hnp (heq ▸ hq)
      · exact (quartic_not_small_power p q h7).1 heq
      · exact (quartic_not_small_power p q h7).2 heq
      · rw [show 4 = 2*2 by decide, pow_mul] at heq
        exact (quartic_not_small_power p (q^2) h7).1 heq
    have hub : q^k < 2^(20*t+5) := heq ▸ quartic_bound t p ht hle
    have hbase : q < 2 ^ (4*t+2) := by
      by_contra! h
      apply (not_le.mpr hub)
      calc
        (2 : ℕ)^(20*t+5) ≤ 2^((4*t+2)*5) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^(4*t+2))^5 := pow_mul _ _ _
        _ ≤ q^5 := Nat.pow_le_pow_left h _
        _ ≤ q^k := Nat.pow_le_pow_right hq.pos hk5
    have hexp : k < 20*t+6 := by
      by_contra! h
      exact (not_le.mpr hub) ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 20*t+5 ≤ k by omega)).trans (Nat.pow_le_pow_left hq.two_le k))
    exact mem_image.mpr ⟨(q,k), mem_product.mpr ⟨mem_range.mpr hbase, mem_range.mpr hexp⟩, heq⟩
  have hinj : Function.Injective (fun p : ℕ => p^4+83602) := by
    intro a b h
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) (Nat.add_right_cancel h)
  calc
    S.card = (S.image (fun p => p^4+83602)).card := (card_image_of_injective S hinj).symm
    _ ≤ (T.image (fun z => z.1 ^ z.2)).card := card_le_card hsub
    _ ≤ T.card := card_image_le
    _ = _ := by simp only [T, card_product, card_range]

/-- Bound the normalized weight of a set of prime inputs on which
every quartic value is composite. -/
lemma composite_bound (t : ℕ) (ht : 1 ≤ t) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 7 < p ∧ p ≤ 2^(5*t+1) ∧ ¬ (p^4+83602).Prime) :
    (t : ℝ) * (∑ p ∈ S, Λ (p^4+83602)) ≤
      2600 * (t : ℝ)^3 * 2^(4*t) := by
  classical
  let T := S.filter (fun p => IsPrimePow (p^4+83602))
  have hcard : T.card ≤ 2^(4*t+2) * (20*t+6) := by
    apply power_count t ht
    intro p hp
    obtain ⟨hmem, hpow⟩ := mem_filter.mp hp
    obtain ⟨hpr, h7, hle, hnp⟩ := hS p hmem
    refine ⟨h7, hle, hpow, hnp, ?_⟩
    intro hd
    rcases (Nat.dvd_prime hpr).mp hd with h | h <;> omega
  have hsingle (p : ℕ) (hp : p ∈ T) : Λ (p^4+83602) ≤ 20*(t : ℝ)+5 := by
    have hb := quartic_bound t p ht (hS p (mem_filter.mp hp).1).2.2.1
    calc
      _ ≤ Real.log ((p^4+83602 : ℕ) : ℝ) := vonMangoldt_le_log
      _ ≤ Real.log ((2 : ℝ)^(20*t+5)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hb.le)
      _ = ((20*t+5 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ ((20*t+5 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ = _ := by push_cast; ring
  have heq : (∑ p ∈ T, Λ (p^4+83602)) = ∑ p ∈ S, Λ (p^4+83602) :=
    sum_filter_of_ne (fun p _ h => vonMangoldt_ne_zero_iff.mp h)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [← heq]
  calc
    _ ≤ (t : ℝ) * ∑ _p ∈ T, (20*(t : ℝ)+5) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hsingle) (by positivity)
    _ = (t : ℝ) * (T.card * (20*(t : ℝ)+5)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (t : ℝ) * (2^(4*t+2) * (26*(t : ℝ)) * (25*(t : ℝ))) := by
      have hcast : (T.card : ℝ) ≤ 2^(4*t+2) * (20*(t : ℝ)+6) := by exact_mod_cast hcard
      have hcast' : (T.card : ℝ) ≤ 2^(4*t+2) * (26*(t : ℝ)) :=
        hcast.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      gcongr
      linarith
    _ = _ := by rw [pow_add]; ring

/-- A cubic in t is dominated by the remaining exponential factor. -/
lemma small_error (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, 2600 * (t : ℝ)^3 * 2^(4*t) < c * 2^(5*t) := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < c/2600 by positivity))]
    with t h
  have h' : (t : ℝ)^3 < c/2600 * 2^t := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^t)).mp h
  calc
    _ < 2600 * (c/2600 * 2^t) * 2^(4*t) := by gcongr
    _ = _ := by rw [show 5*t = t + 4*t by omega, pow_add]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160026.main := by
  rintro ⟨c, hc, hI⟩ hII
  apply Set.infinite_of_forall_exists_gt
  intro B
  have hc' : 0 < c / 2 := by positivity
  obtain ⟨t, hlarge, hsmall, herr, ht⟩ :=
    ((hII (c / 2) hc').and_eventually
      (hI.and ((small_error (c / 2) hc').and (eventually_ge_atTop (B+8))))).exists
  let S := (Icc (2^(5*t)) (2^(5*t+1))).filter Nat.Prime
  have hmem (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 2^(5*t) ≤ p ∧ p ≤ 2^(5*t+1) :=
    ⟨(mem_filter.mp hp).2, mem_Icc.mp (mem_filter.mp hp).1⟩
  have hlb : c / 2 * 2^(5*t) ≤ (t : ℝ) * ∑ p ∈ S, Λ (p^4+83602) := by
    have hsum := sum_congr (s₁ := S) (s₂ := S) rfl
      (fun p hp => vaughan (p^4+83602) (2^t) (by
        have hle : 2^t ≤ p := (Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega : t ≤ 5*t)).trans (hmem p hp).2.1
        have hpow : p ≤ p^4 := Nat.le_self_pow (by decide) p
        omega))
    rw [hsum, sum_add_distrib, mul_add]
    rw [show c / 2 * 2^(5*t) = c * 2^(5*t) + -(c / 2) * 2^(5*t) by ring]
    exact add_le_add hsmall hlarge
  have hX : B+7 < 2^(5*t) := lt_of_le_of_lt (by omega : B+7 ≤ 5*t) Nat.lt_two_pow_self
  by_contra h
  apply (not_lt.mpr hlb)
  refine lt_of_le_of_lt (composite_bound t (by omega) S ?_) herr
  intro p hp
  obtain ⟨hpr, hlo, hhi⟩ := hmem p hp
  refine ⟨hpr, by omega, hhi, ?_⟩
  intro hq
  apply h
  refine ⟨p, ⟨hpr, ?_⟩, by omega⟩
  rwa [Nat.add_assoc, show (17 : ℕ)^4 + 3^4 = 83602 by decide]

end OMA.R_oeis_a160026_R2
