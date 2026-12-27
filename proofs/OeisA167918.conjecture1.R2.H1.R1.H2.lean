import OMAReductions.R_OeisA167918_conjecture1_R2_H1_R1

/-! # Removing prime powers from the four-form correlation -/

section

open Finset ArithmeticFunction

namespace OMA.FourFormPowers

/-- Prime powers with exponent at least two. -/
def IsProperPrimePower (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n

theorem isProperPrimePower_iff {n : ℕ} : IsProperPrimePower n ↔ IsPrimePow n ∧ ¬n.Prime := by
  constructor
  · rintro ⟨p, k, hp, hk, rfl⟩
    exact ⟨(isPrimePow_nat_iff _).mpr ⟨p, k, hp, by omega, rfl⟩, Nat.Prime.not_prime_pow hk⟩
  · rintro ⟨hpow, hn⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk' : k ≠ 1 := by
      intro heq
      exact hn (by simpa [heq] using hp)
    exact ⟨p, k, hp, by omega, rfl⟩

/-- The dyadic interval for the four affine forms. -/
def dyadicIndices (m : ℕ) : Finset ℕ := Ico (2 ^ m) (2 ^ (m + 1))

@[simp] theorem mem_dyadicIndices {m t : ℕ} :
    t ∈ dyadicIndices m ↔ 2 ^ m ≤ t ∧ t < 2 ^ (m + 1) :=
  mem_Ico

/-- At least one of the four forms is a proper prime power. -/
def hasProperPrimePower (t : ℕ) : Prop :=
  IsProperPrimePower (6 * t + 5) ∨ IsProperPrimePower (6 * t + 7) ∨
    IsProperPrimePower (12 * t + 7) ∨ IsProperPrimePower (12 * t + 17)

/-- The indices in the dyadic interval with a proper prime power among the four forms. -/
noncomputable def properPrimePowerIndices (m : ℕ) : Finset ℕ := by
  classical
  exact (dyadicIndices m).filter hasProperPrimePower

@[simp] theorem mem_properPrimePowerIndices {m t : ℕ} :
    t ∈ properPrimePowerIndices m ↔ t ∈ dyadicIndices m ∧ hasProperPrimePower t := by
  classical
  exact mem_filter

private theorem affine_lt {m t a b : ℕ} (ht : t ∈ dyadicIndices m)
    (ha : a ≤ 12) (hb : b ≤ 17) : a * t + b < 2 ^ (m + 6) := by
  have htop := (mem_Ico.mp ht).2
  have hpos : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow m 2 (by decide)
  rw [pow_succ] at htop
  calc
    a * t + b ≤ 12 * t + 17 := Nat.add_le_add (Nat.mul_le_mul_right t ha) hb
    _ < 2 ^ (m + 6) := by
      rw [pow_add]
      norm_num
      omega

open scoped Classical in
private theorem card_filter_affine_le (m a b : ℕ) (ha : 0 < a) (ha' : a ≤ 12)
    (hb : b ≤ 17) :
    ((dyadicIndices m).filter (fun t => IsProperPrimePower (a * t + b))).card ≤
      2 ^ (m / 2 + 4) * (m + 6) := by
  classical
  let pairs := range (2 ^ (m / 2 + 4)) ×ˢ range (m + 6)
  let value : ℕ × ℕ → ℕ := fun pk => pk.1 ^ pk.2
  calc
    _ ≤ (pairs.image value).card := by
      refine card_le_card_of_injOn (fun t => a * t + b) ?_ ?_
      · intro t ht
        obtain ⟨ht, p, k, hp, hk, heq⟩ := mem_filter.mp ht
        have hval : p ^ k < 2 ^ (m + 6) := by
          rw [heq]
          exact affine_lt ht ha' hb
        have hk' : k < m + 6 := by
          by_contra! h
          have hpow : (2 : ℕ) ^ (m + 6) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
          exact (hpow.trans (Nat.pow_le_pow_left hp.two_le k)).not_gt hval
        have hp' : p < 2 ^ (m / 2 + 4) := by
          by_contra! h
          have hlower : (2 : ℕ) ^ (m + 6) ≤ (2 ^ (m / 2 + 4)) ^ 2 := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hsquare : (2 ^ (m / 2 + 4)) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
          have hupper : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
          exact (hlower.trans (hsquare.trans hupper)).not_gt hval
        exact mem_image.mpr ⟨(p, k), mem_product.mpr
          ⟨mem_range.mpr hp', mem_range.mpr hk'⟩, heq⟩
      · intro s _ t _ h
        exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs, card_product]

/-- At most `64 * (m + 6) * 2^(m / 2)` dyadic indices have a proper prime power. -/
theorem card_properPrimePowerIndices_le (m : ℕ) :
    (properPrimePowerIndices m).card ≤ 64 * (m + 6) * 2 ^ (m / 2) := by
  classical
  have h₁ := card_filter_affine_le m 6 5 (by decide) (by decide) (by decide)
  have h₂ := card_filter_affine_le m 6 7 (by decide) (by decide) (by decide)
  have h₃ := card_filter_affine_le m 12 7 (by decide) (by decide) (by decide)
  have h₄ := card_filter_affine_le m 12 17 (by decide) (by decide) (by decide)
  calc
    (properPrimePowerIndices m).card ≤ 4 * (2 ^ (m / 2 + 4) * (m + 6)) := by
      let s₁ := (dyadicIndices m).filter fun t => IsProperPrimePower (6 * t + 5)
      let s₂ := (dyadicIndices m).filter fun t => IsProperPrimePower (6 * t + 7)
      let s₃ := (dyadicIndices m).filter fun t => IsProperPrimePower (12 * t + 7)
      let s₄ := (dyadicIndices m).filter fun t => IsProperPrimePower (12 * t + 17)
      have hunion : properPrimePowerIndices m = s₁ ∪ s₂ ∪ s₃ ∪ s₄ := by
        ext t
        simp only [s₁, s₂, s₃, s₄, mem_properPrimePowerIndices, hasProperPrimePower,
          mem_union, mem_filter]
        tauto
      rw [hunion]
      refine (card_union_le _ _).trans ?_
      have hfirst := card_union_le s₁ s₂
      have hnext := card_union_le (s₁ ∪ s₂) s₃
      change s₁.card ≤ _ at h₁
      change s₂.card ≤ _ at h₂
      change s₃.card ≤ _ at h₃
      change s₄.card ≤ _ at h₄
      omega
    _ = _ := by rw [pow_add]; norm_num; ring

/-- Any real weight bounded above by a nonnegative constant has a corresponding bound on
its sum over the proper-prime-power indices. -/
theorem sum_properPrimePowerIndices_le (m : ℕ) (weight : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hweight : ∀ t ∈ properPrimePowerIndices m, weight t ≤ B) :
    ∑ t ∈ properPrimePowerIndices m, weight t ≤
      (↑(64 * (m + 6) * 2 ^ (m / 2) : ℕ) : ℝ) * B := by
  calc
    _ ≤ ∑ _t ∈ properPrimePowerIndices m, B := sum_le_sum hweight
    _ = (↑(properPrimePowerIndices m).card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_properPrimePowerIndices_le m) hB

/-- All four affine forms are prime at this index. -/
def allFourPrime (t : ℕ) : Prop :=
  (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime

/-- The simultaneous prime indices in the dyadic interval. -/
noncomputable def primeIndices (m : ℕ) : Finset ℕ := by
  classical
  exact (dyadicIndices m).filter allFourPrime

@[simp] theorem mem_primeIndices {m t : ℕ} :
    t ∈ primeIndices m ↔ t ∈ dyadicIndices m ∧ allFourPrime t := by
  classical
  exact mem_filter

/-- The product of the four von Mangoldt weights. -/
noncomputable def fourMangoldtWeight (t : ℕ) : ℝ :=
  Λ (6 * t + 5) * Λ (6 * t + 7) * Λ (12 * t + 7) * Λ (12 * t + 17)

/-- The product of the logarithms of the four affine forms. -/
noncomputable def fourLogWeight (t : ℕ) : ℝ :=
  Real.log (↑(6 * t + 5 : ℕ) : ℝ) * Real.log (↑(6 * t + 7 : ℕ) : ℝ) *
    Real.log (↑(12 * t + 7 : ℕ) : ℝ) * Real.log (↑(12 * t + 17 : ℕ) : ℝ)

private theorem IsProperPrimePower.not_prime {n : ℕ} (h : IsProperPrimePower n) : ¬n.Prime :=
  (isProperPrimePower_iff.mp h).2

private theorem prime_of_mangoldt_ne_zero {n : ℕ} (hn : Λ n ≠ 0)
    (hproper : ¬IsProperPrimePower n) : n.Prime := by
  by_contra hp
  exact hproper (isProperPrimePower_iff.mpr ⟨vonMangoldt_ne_zero_iff.mp hn, hp⟩)

private theorem fourMangoldtWeight_eq_zero {t : ℕ} (hp : ¬allFourPrime t)
    (hb : ¬hasProperPrimePower t) : fourMangoldtWeight t = 0 := by
  by_contra hn
  simp only [hasProperPrimePower, not_or] at hb
  have hfactor (n : ℕ) (hzero : Λ n = 0 → fourMangoldtWeight t = 0)
      (hproper : ¬IsProperPrimePower n) : n.Prime :=
    prime_of_mangoldt_ne_zero (fun hz => hn (hzero hz)) hproper
  apply hp
  refine ⟨hfactor _ ?_ hb.1, hfactor _ ?_ hb.2.1, hfactor _ ?_ hb.2.2.1,
    hfactor _ ?_ hb.2.2.2⟩ <;>
    intro hz <;> simp [fourMangoldtWeight, hz]

/-- The simultaneous von Mangoldt sum splits into the prime log-weight sum and the sum
carried by indices with at least one proper prime power. -/
theorem sum_fourMangoldtWeight_eq (m : ℕ) :
    ∑ t ∈ dyadicIndices m, fourMangoldtWeight t =
      (∑ t ∈ primeIndices m, fourLogWeight t) +
        ∑ t ∈ properPrimePowerIndices m, fourMangoldtWeight t := by
  classical
  simp only [primeIndices, properPrimePowerIndices, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hp : allFourPrime t
  · have ⟨h₁, h₂, h₃, h₄⟩ := hp
    have hb : ¬hasProperPrimePower t := by
      rintro (h | h | h | h)
      exacts [h.not_prime h₁, h.not_prime h₂, h.not_prime h₃, h.not_prime h₄]
    simp [hp, hb, fourMangoldtWeight, fourLogWeight, vonMangoldt_apply_prime, h₁, h₂, h₃, h₄]
  · by_cases hb : hasProperPrimePower t
    · simp [hp, hb]
    · simp [hp, hb, fourMangoldtWeight_eq_zero hp hb]

private theorem mangoldt_affine_le {m t a b : ℕ} (ht : t ∈ dyadicIndices m)
    (ha : a ≤ 12) (hb : b ≤ 17) (hb' : 0 < b) :
    Λ (a * t + b) ≤ (↑(m + 6 : ℕ) : ℝ) * Real.log 2 := by
  refine vonMangoldt_le_log.trans ?_
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast (show 0 < a * t + b by omega))
    (by exact_mod_cast (affine_lt ht ha hb).le)

/-- Explicit error bound for the proper-prime-power part of the simultaneous von Mangoldt sum. -/
theorem sum_properPrimePower_fourMangoldtWeight_le (m : ℕ) :
    ∑ t ∈ properPrimePowerIndices m, fourMangoldtWeight t ≤
      (↑(64 * (m + 6) * 2 ^ (m / 2) : ℕ) : ℝ) *
        ((↑(m + 6 : ℕ) : ℝ) * Real.log 2) ^ 4 := by
  apply sum_properPrimePowerIndices_le m _ (by positivity)
  intro t ht
  have h := (mem_properPrimePowerIndices.mp ht).1
  let B : ℝ := (↑(m + 6 : ℕ) : ℝ) * Real.log 2
  have hB : 0 ≤ B := by positivity
  have h₁ : Λ (6 * t + 5) ≤ B := mangoldt_affine_le h (by decide) (by decide) (by decide)
  have h₂ : Λ (6 * t + 7) ≤ B := mangoldt_affine_le h (by decide) (by decide) (by decide)
  have h₃ : Λ (12 * t + 7) ≤ B := mangoldt_affine_le h (by decide) (by decide) (by decide)
  have h₄ : Λ (12 * t + 17) ≤ B := mangoldt_affine_le h (by decide) (by decide) (by decide)
  change fourMangoldtWeight t ≤ B ^ 4
  calc
    _ ≤ B * B * B * B := by
      unfold fourMangoldtWeight
      have h₁₂ := mul_le_mul h₁ h₂ vonMangoldt_nonneg hB
      have h₁₂₃ := mul_le_mul h₁₂ h₃ vonMangoldt_nonneg (mul_nonneg hB hB)
      exact mul_le_mul h₁₂₃ h₄ vonMangoldt_nonneg (mul_nonneg (mul_nonneg hB hB) hB)
    _ = _ := by ring

/-- Subtracting the explicit prime-power error from the von Mangoldt sum gives a lower bound
for the simultaneous prime log-weight sum. -/
theorem sum_fourMangoldtWeight_sub_error_le (m : ℕ) :
    (∑ t ∈ dyadicIndices m, fourMangoldtWeight t) -
        (↑(64 * (m + 6) * 2 ^ (m / 2) : ℕ) : ℝ) *
          ((↑(m + 6 : ℕ) : ℝ) * Real.log 2) ^ 4 ≤
      ∑ t ∈ primeIndices m, fourLogWeight t := by
  rw [sum_fourMangoldtWeight_eq]
  exact sub_le_iff_le_add.mpr (add_le_add (le_refl _) (sum_properPrimePower_fourMangoldtWeight_le m))

end OMA.FourFormPowers
end

section

/- # Absorbing the explicit four-form prime-power remainder -/

open Filter

namespace OMA.FourFormDecay

theorem decay (k : ℕ) : ∃ D : ℕ, ∀ m ≥ D,
    k * 64 * (m+6)^5 * 2^(m/2) ≤ 2^m := by
  let A : ℕ := (k+1)*64*9^5
  have hA : 0 < (A : ℝ) := by dsimp [A]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ) < 2)
  have hev := hlim.eventually_lt_const (inv_pos.mpr hA)
  obtain ⟨B,hB⟩ := eventually_atTop.1 hev
  refine ⟨2*(B+1), fun m hm => ?_⟩
  let n := m/2
  have hn : B ≤ n := by dsimp [n]; omega
  have hlarge : m+6 ≤ 9*n := by dsimp [n]; omega
  have h := hB n hn
  have h' : (A : ℝ) * (n : ℝ)^5 ≤ (2 : ℝ)^n := by
    rw [div_lt_iff₀ (by positivity), ← div_eq_inv_mul, lt_div_iff₀ hA] at h
    linarith
  have hnat : A*n^5 ≤ 2^n := by exact_mod_cast h'
  have hs : k*64*(m+6)^5 ≤ A*n^5 := calc
    _ ≤ (k+1)*64*(9*n)^5 := by gcongr; omega
    _ = _ := by dsimp [A]; ring
  calc
    _ ≤ 2^n * 2^n := Nat.mul_le_mul_right _ (hs.trans hnat)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)

end OMA.FourFormDecay
end

section

/- # Prime-power removal for four simultaneous prime forms -/

namespace OMA.FourFormRemoval
open OMA.FourFormPowers Finset

private theorem weight_le {m t : ℕ} (hm : 1 ≤ m) (ht : t ∈ dyadicIndices m) :
    fourLogWeight t ≤ (8*(m:ℝ))^4 := by
  have htop := (mem_Ico.mp ht).2
  rw [pow_succ] at htop
  have bound (a b : ℕ) (ha : a ≤ 12) (hb : b ≤ 17) (hpos : 0 < b) :
      Real.log ((a*t+b : ℕ) : ℝ) ≤ 8*(m:ℝ) := by
    have hpow : 1 ≤ (2 : ℕ)^m := Nat.one_le_pow _ _ (by decide)
    have h : a*t+b ≤ 2^(m+6) := by
      have h' := Nat.mul_le_mul_right t ha
      rw [pow_add]; norm_num; omega
    have hlog := Real.log_le_log (show 0 < ((a*t+b : ℕ) : ℝ) by positivity)
      (show ((a*t+b : ℕ) : ℝ) ≤ (2:ℝ)^(m+6) by exact_mod_cast h)
    rw [Real.log_pow] at hlog
    have h₁ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h₂ : (1:ℝ) ≤ m := by exact_mod_cast hm
    push_cast at hlog ⊢
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sub_nonneg.mpr h₁)]
  calc
    fourLogWeight t ≤ (8*(m:ℝ))*(8*m)*(8*m)*(8*m) := by
      unfold fourLogWeight
      gcongr <;> apply bound <;> decide
    _ = _ := by ring

theorem removal (k : ℕ) : ∃ B : ℕ, ∀ m ≥ B,
    (k:ℝ)*(∑ t ∈ dyadicIndices m, fourMangoldtWeight t) ≤
    (k*(8*m)^4*(primeIndices m).card : ℕ) + (2:ℝ)^m := by
  obtain ⟨D,hD⟩ := OMA.FourFormDecay.decay k
  refine ⟨max 1 D, fun m hm => ?_⟩
  have hm1 := (le_max_left 1 D).trans hm
  have he := sum_fourMangoldtWeight_sub_error_le m
  have hw : (∑ t ∈ primeIndices m, fourLogWeight t) ≤
      ((primeIndices m).card : ℝ)*(8*(m:ℝ))^4 := by
    calc
      _ ≤ ∑ _t ∈ primeIndices m, (8*(m:ℝ))^4 := by
        apply sum_le_sum; intro t ht
        apply weight_le hm1
        classical
        exact (mem_filter.mp ht).1
      _ = _ := by simp
  have hdec := hD m ((le_max_right 1 D).trans hm)
  have hsmall : (k:ℝ)*64*((m:ℝ)+6)^5*(2:ℝ)^(m/2) ≤ (2:ℝ)^m := by exact_mod_cast hdec
  have hlog : ((m:ℝ)+6)*Real.log 2 ≤ (m:ℝ)+6 := by
    have h : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)+6 by positivity) (sub_nonneg.mpr h)]
  push_cast at he ⊢
  have hcalc := mul_le_mul_of_nonneg_left (he.trans hw) (show 0 ≤ (k:ℝ) by positivity)
  have hp := pow_le_pow_left₀ (show 0 ≤ ((m:ℝ)+6)*Real.log 2 by positivity) hlog 4
  have hc := mul_le_mul_of_nonneg_left hp (show 0 ≤ (k:ℝ)*64*(m+6)*(2:ℝ)^(m/2) by positivity)
  linarith only [hcalc, hc, hsmall]

end OMA.FourFormRemoval
end

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R2_H1_R1.H2 := by
  intro k
  obtain ⟨B,hB⟩ := OMA.FourFormRemoval.removal k
  refine ⟨B, fun m hm => ?_⟩
  let good := ((Finset.Ico (2^m) (2^(m+1))).filter fun t : ℕ =>
    (6*t+5).Prime ∧ (6*t+7).Prime ∧ (12*t+7).Prime ∧ (12*t+17).Prime)
  have heq : OMA.FourFormPowers.primeIndices m = good := by
    ext t
    simp [OMA.FourFormPowers.primeIndices, OMA.FourFormPowers.dyadicIndices,
      OMA.FourFormPowers.allFourPrime, good]
  have h := hB m hm
  rw [heq] at h
  exact h
