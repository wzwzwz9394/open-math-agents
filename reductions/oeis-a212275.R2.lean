import OMAStatements.S_oeis_a212275

-- Reduction oeis-a212275.R2 of A212275: Least k such that 4*n*k+1 is a prime of the form m^2+1, or 0 if no such k exists.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
Write Q(t) = (2nt)² + 1 and X = D⁴. The short part of the centered
Möbius sum is controlled by complete periods with total error at most D³.
H1 concerns only residue counts. H2 asks for cancellation over large divisors.
The two bounds give a total von Mangoldt weight above X/8, while all
proper prime powers together would contribute at most X/8.
-/

namespace OMA.R_oeis_a212275_R2
open Finset ArithmeticFunction

/-- A lower bound at arbitrarily large cutoffs using only root counts in complete
residue systems. The count at d is the number of roots of the quadratic mod d. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ B : ℕ, ∃ D : ℕ, B ≤ D ∧
    (1 : ℝ) / 2 ≤ ∑ d ∈ Icc 1 D,
      (moebius d : ℝ) * (Real.log D - Real.log d) *
        (((Icc 1 d).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ) / d

/-- One-sided cancellation for the complementary divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ D : ℕ, B ≤ D →
    -((D : ℝ) ^ 4 / 4) ≤
      ∑ t ∈ Icc 1 (D ^ 4), ∑ d ∈ ((2 * n * t) ^ 2 + 1).divisors with D < d,
        (moebius d : ℝ) * (Real.log D - Real.log d)

/-- Centering the logarithm at any cutoff leaves the full sum unchanged. -/
lemma center (q D : ℕ) (hq : 1 < q) :
    vonMangoldt q = ∑ d ∈ q.divisors, (moebius d : ℝ) * (Real.log D - Real.log d) := by
  have hz : (∑ d ∈ q.divisors, moebius d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hq.ne']
  have hz' : (∑ d ∈ q.divisors, (moebius d : ℝ)) = 0 := by exact_mod_cast hz
  have hlog := sum_moebius_mul_log_eq (n := q)
  simp only [log_apply] at hlog
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz', zero_mul, hlog, sub_neg_eq_add, zero_add]

/-- Exchange the summations for d ≤ D so each modulus can be counted by periods. -/
lemma divisor_split (n D : ℕ) (hn : 0 < n) :
    (∑ t ∈ Icc 1 (D ^ 4), vonMangoldt ((2 * n * t) ^ 2 + 1)) =
    (∑ d ∈ Icc 1 D, (moebius d : ℝ) * (Real.log D - Real.log d) *
      (((Icc 1 (D ^ 4)).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ)) +
    ∑ t ∈ Icc 1 (D ^ 4), ∑ d ∈ ((2 * n * t) ^ 2 + 1).divisors with D < d,
      (moebius d : ℝ) * (Real.log D - Real.log d) := by
  let w := fun d : ℕ => (moebius d : ℝ) * (Real.log D - Real.log d)
  have hswap : ∀ d : ℕ, w d * (((Icc 1 (D ^ 4)).filter
      (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ) =
      ∑ t ∈ Icc 1 (D ^ 4), if d ∣ (2 * n * t) ^ 2 + 1 then w d else 0 := by
    intro d
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  change _ = (∑ d ∈ Icc 1 D, w d * _) + _
  simp_rw [hswap]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro t ht
  have ht' : 0 < t := (mem_Icc.mp ht).1
  let q := (2 * n * t) ^ 2 + 1
  have hq : 1 < q := Nat.lt_add_of_pos_left (by positivity)
  have he : (Icc 1 D).filter (fun d => d ∣ q) = q.divisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    have hp : d ∣ q → 0 < d := fun h => Nat.pos_of_dvd_of_pos h (by omega)
    omega
  rw [center q D hq, ← sum_filter, he]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not q.divisors (fun d => d ≤ D) w).symm

/-- Removing a complete period preserves the discrepancy in the root count. -/
lemma period_error (n d X : ℕ) (hd : 0 < d) :
    |(((Icc 1 X).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ) -
      (X : ℝ) * (((Icc 1 d).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ) / d| ≤
      (d : ℝ) := by
  let C (x : ℕ) : ℝ := ((Icc 1 x).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card
  let f (t : ℕ) : ℝ := if d ∣ (2 * n * t) ^ 2 + 1 then 1 else 0
  have hper (t : ℕ) : f (d + t) = f t := by
    have h : d + t ≡ t [MOD d] := Nat.add_modEq_left
    have he := (((h.mul_left (2 * n)).pow 2).add_right 1).dvd_iff (dvd_refl d)
    simp only [f, he]
  have hc (x : ℕ) : C x = ∑ t ∈ Ico 1 (x + 1), f t := by
    rw [Ico_add_one_right_eq_Icc]
    exact natCast_card_filter _ _
  have hstep (x : ℕ) : C (x + d) = C d + C x := by
    rw [hc (x + d), hc d, hc x, add_right_comm x d 1, add_comm d 1,
      ← sum_Ico_consecutive f (show 1 ≤ 1 + d by omega) (show 1 + d ≤ x + 1 + d by omega),
      ← sum_Ico_add f 1 (x + 1) d]
    simp only [hper]
  have hbound (x : ℕ) : C x ≤ x := by
    unfold C
    exact_mod_cast (card_filter_le (Icc 1 x) (fun t => d ∣ (2 * n * t) ^ 2 + 1)).trans
      (by simp)
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  change |C X - (X : ℝ) * C d / d| ≤ (d : ℝ)
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hx : d ≤ X
    · have hcx : C X = C d + C (X - d) := by
        simpa only [Nat.sub_add_cancel hx] using hstep (X - d)
      have herr : C X - (X : ℝ) * C d / d = C (X - d) - ((X - d : ℕ) : ℝ) * C d / d := by
        rw [hcx, Nat.cast_sub hx]
        field_simp
        ring
      rw [herr]
      exact ih (X - d) (by omega)
    · have hxd : (X : ℝ) ≤ d := by exact_mod_cast (le_of_not_ge hx)
      have hzero (x : ℕ) : 0 ≤ C x := by unfold C; positivity
      have hnonneg : 0 ≤ (X : ℝ) * C d / d :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hzero d)) hpos.le
      have hmean : (X : ℝ) * C d / d ≤ X :=
        (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left (hbound d) (Nat.cast_nonneg _))
      exact abs_le.mpr ⟨by linarith [hzero X], by linarith [hbound X]⟩

/-- At positive arguments, a composite prime power one above a square
has exponent at least three. -/
private lemma power_exponent (x p k : ℕ) (hx : 0 < x) (hp : Nat.Prime p) (hk : 0 < k)
    (he : p ^ k = x ^ 2 + 1) (hc : ¬ Nat.Prime (x ^ 2 + 1)) : 3 ≤ k := by
  by_contra h
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact hc (by rw [← he, pow_one]; exact hp)
  · have hxp : x < p := by
      by_contra! hle
      have hsq := Nat.pow_le_pow_left hle 2
      omega
    have hsq := Nat.pow_le_pow_left (show x + 1 ≤ p from hxp) 2
    nlinarith

/-- If prime values are absent, all nonzero contributions inject into the
divisors of one product of prime powers (allowing composite bases as well). -/
lemma sparse_powers (n D : ℕ) (hn : 0 < n) (hD : 4 * n ^ 2 + 1 ≤ D) (hbig : 1000000 ≤ D)
    (hc : ∀ t ∈ Icc 1 (D ^ 4), ¬ Nat.Prime ((2 * n * t) ^ 2 + 1)) :
    (∑ t ∈ Icc 1 (D ^ 4), vonMangoldt ((2 * n * t) ^ 2 + 1)) ≤ (D : ℝ) ^ 4 / 8 := by
  classical
  have hpos : 0 < D := by omega
  let q := fun t : ℕ ↦ (2 * n * t) ^ 2 + 1
  let s := (Icc 1 (D ^ 4)).filter (fun t ↦ vonMangoldt (q t) ≠ 0)
  let f := fun p : ℕ ↦ p ^ Nat.log p (D ^ 9)
  let M := ∏ p ∈ Icc 1 (D ^ 3), f p
  have hM : 0 < M := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact pow_pos (show 0 < p from (mem_Icc.mp hp).1) _
  have hinj : Function.Injective q := by
    intro t u he
    exact Nat.mul_left_cancel (show 0 < 2 * n by positivity)
      (Nat.pow_left_injective two_ne_zero (Nat.add_right_cancel he))
  have hsub : s.image q ⊆ M.divisors := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    obtain ⟨ht, hz⟩ := mem_filter.mp ht
    obtain ⟨p, k, hp, hk, he⟩ :=
      (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hz)
    have htpos : 0 < t := (mem_Icc.mp ht).1
    have hk3 := power_exponent (2 * n * t) p k (by positivity) hp hk he (hc t ht)
    have hq : p ^ k ≤ D ^ 9 := by
      calc
        p ^ k = (2 * n * t) ^ 2 + 1 := he
        _ ≤ (4 * n ^ 2 + 1) * t ^ 2 := by nlinarith [show 0 < t ^ 2 by positivity]
        _ ≤ D * (D ^ 4) ^ 2 := Nat.mul_le_mul hD (Nat.pow_le_pow_left (mem_Icc.mp ht).2 _)
        _ = D ^ 9 := by ring
    have hp3 : p ≤ D ^ 3 := by
      apply (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
      calc
        p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
        _ ≤ D ^ 9 := hq
        _ = (D ^ 3) ^ 3 := by ring
    refine Nat.mem_divisors.mpr ⟨?_, hM.ne'⟩
    rw [← he]
    exact dvd_trans (pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hq))
      (dvd_prod_of_mem f (mem_Icc.mpr ⟨hp.pos, hp3⟩))
  have hupper : M ≤ (D ^ 9) ^ (D ^ 3) := by
    calc
      M ≤ ∏ _p ∈ Icc 1 (D ^ 3), D ^ 9 :=
        Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
          (fun p _ ↦ Nat.pow_log_le_self p (by positivity))
      _ = (D ^ 9) ^ (D ^ 3) := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hlog : 9 * Real.log D ≤ (D : ℝ) / 8 := by
    have hb : (1000000 : ℝ) ≤ D := by exact_mod_cast hbig
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < (D : ℝ) / 144 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < (144 : ℝ) by norm_num)
    linarith
  calc
    (∑ t ∈ Icc 1 (D ^ 4), vonMangoldt (q t)) = ∑ t ∈ s, vonMangoldt (q t) := by
      unfold s
      exact (sum_filter_of_ne (fun _ _ h ↦ h)).symm
    _ = ∑ v ∈ s.image q, vonMangoldt v := (sum_image hinj.injOn).symm
    _ ≤ ∑ v ∈ M.divisors, vonMangoldt v :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ vonMangoldt_nonneg)
    _ = Real.log M := vonMangoldt_sum
    _ ≤ Real.log (((D : ℝ) ^ 9) ^ (D ^ 3)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hupper)
    _ = (D : ℝ) ^ 3 * (9 * Real.log D) := by rw [Real.log_pow, Real.log_pow]; norm_num
    _ ≤ (D : ℝ) ^ 3 * ((D : ℝ) / 8) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (D : ℝ) ^ 4 / 8 := by ring

/-- The discrepancy summed over all short moduli is at most D³.
The root count bound by d suffices with this choice of observation length. -/
lemma short_lower (n D : ℕ) (hD : 8 < D)
    (h : (1 : ℝ) / 2 ≤ ∑ d ∈ Icc 1 D,
      (moebius d : ℝ) * (Real.log D - Real.log d) *
        (((Icc 1 d).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ) / d) :
    3 * (D : ℝ) ^ 4 / 8 <
      ∑ d ∈ Icc 1 D, (moebius d : ℝ) * (Real.log D - Real.log d) *
        (((Icc 1 (D ^ 4)).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card : ℝ) := by
  let w (d : ℕ) := (moebius d : ℝ) * (Real.log D - Real.log d)
  let c (d X : ℕ) : ℝ := ((Icc 1 X).filter (fun t => d ∣ (2 * n * t) ^ 2 + 1)).card
  have hD' : (8 : ℝ) < D := by exact_mod_cast hD
  have hw (d : ℕ) (hd : d ∈ Icc 1 D) : |w d| ≤ D := by
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have hp : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hle : (d : ℝ) ≤ D := by exact_mod_cast hd2
    have hm : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    have hnonneg := sub_nonneg.mpr (Real.log_le_log (by linarith : (0 : ℝ) < d) hle)
    unfold w
    rw [abs_mul, abs_of_nonneg hnonneg]
    refine (mul_le_mul_of_nonneg_right hm hnonneg).trans ?_
    linarith [Real.log_nonneg hp, Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < D)]
  have he : (D : ℝ) ^ 4 * (∑ d ∈ Icc 1 D, w d * c d d / d) -
      (∑ d ∈ Icc 1 D, w d * c d (D ^ 4)) ≤ (D : ℝ) ^ 3 := by
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _d ∈ Icc 1 D, (D : ℝ) * D := by
        refine sum_le_sum ?_
        intro d hd
        have hcnt : |c d (D ^ 4) - (D : ℝ) ^ 4 * c d d / d| ≤ (D : ℝ) := by
          have hp := period_error n d (D ^ 4) (mem_Icc.mp hd).1
          rw [Nat.cast_pow] at hp
          exact hp.trans (by exact_mod_cast (mem_Icc.mp hd).2)
        rw [show (D : ℝ) ^ 4 * (w d * c d d / d) - w d * c d (D ^ 4) =
          -(w d * (c d (D ^ 4) - (D : ℝ) ^ 4 * c d d / d)) by ring]
        apply le_trans (le_abs_self _)
        rw [abs_neg, abs_mul]
        exact mul_le_mul (hw d hd) hcnt (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (D : ℝ) ^ 3 := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  change (1 : ℝ) / 2 ≤ ∑ d ∈ Icc 1 D, w d * c d d / d at h
  change _ < ∑ d ∈ Icc 1 D, w d * c d (D ^ 4)
  have hsmall := mul_lt_mul_of_pos_right hD' (by positivity : 0 < (D : ℝ) ^ 3)
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (D : ℝ) ^ 4)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212275.main := by
  intro h₁ h₂ n hn
  obtain ⟨B, hB⟩ := h₂ n hn
  obtain ⟨D, hD, hs⟩ := h₁ n hn (B + (4 * n ^ 2 + 1) + 1000000)
  have ht := hB D (by omega)
  have hl := short_lower n D (by omega) hs
  by_contra h
  have hc : ∀ t ∈ Icc 1 (D ^ 4), ¬ Nat.Prime ((2 * n * t) ^ 2 + 1) := by
    intro t hmem hp
    have ht' : 0 < t := (mem_Icc.mp hmem).1
    have he : 4 * n * (n * t ^ 2) + 1 = (2 * n * t) ^ 2 + 1 := by ring
    exact h ⟨n * t ^ 2, 2 * n * t, by positivity, he, he.symm ▸ hp⟩
  have hu := sparse_powers n D hn (by omega) (by omega) hc
  rw [divisor_split n D hn] at hu
  linarith

end OMA.R_oeis_a212275_R2
