import OMAReductions.R_mo_514729_R3
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- Proof of mo-514729.R3.H1: classical concavity of the Shannon entropy of
-- Binomial(n + 1, p) on [0, 1] (Shepp-Olkin / Mateev).
-- For m = n + 1 >= 1, mass (fun k => k + 2) p n i equals binP m (m - i) p.
-- Splitting H m p = m * h1 p - E[log C(m, K)], the second derivative on (0, 1)
-- equals -m / (p (1 - p)) + m (m - 1) E[log(C(m, K+1)^2 / (C(m, K+2) C(m, K)))] <= 0
-- by log x <= x - 1 and the inverse-binomial expectation identities.

open scoped BigOperators

namespace Mo514729H1

noncomputable def binP (m k : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)

noncomputable def h1 (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

noncomputable def binExp (m : ℕ) (f : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), binP m k p * f k

noncomputable def binH (m : ℕ) (p : ℝ) : ℝ :=
  -(∑ k ∈ Finset.range (m + 1), binP m k p * Real.log (binP m k p))

lemma mass_eq_binP (n i : ℕ) (p : ℝ) :
    OMA.S_mo_514729.mass (fun k => k + 2) p n i =
      if i ≤ n + 1 then binP (n + 1) (n + 1 - i) p else 0 := by
  induction n generalizing i with
  | zero =>
    unfold OMA.S_mo_514729.mass binP
    rcases i with _ | _ | i
    · simp
    · simp
    · simp
  | succ n ih =>
    unfold OMA.S_mo_514729.mass
    have hoff : (n + 1 + 2) - (n + 2) = 1 := by omega
    simp only [hoff, ih]
    rcases i with _ | i
    · simp [binP, pow_succ]
      ring
    · by_cases hi : i ≤ n
      · have h1 : i + 1 < n + 2 := by omega
        have h2 : i + 1 ≤ n + 1 := by omega
        have h3 : 1 ≤ i + 1 ∧ i + 1 < n + 3 := by omega
        have h4 : i ≤ n + 1 := by omega
        have h5 : i + 1 ≤ n + 2 := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel]
        unfold binP
        have hch : Nat.choose (n + 2) (n + 1 - i) =
            Nat.choose (n + 1) (n - i) + Nat.choose (n + 1) (n + 1 - i) := by
          have he : n + 1 - i = (n - i) + 1 := by omega
          rw [he, Nat.choose_succ_succ]
        have hs0 : n + 2 - (i + 1) = n + 1 - i := by omega
        have hs1 : n + 2 - (n - i + 1) = i + 1 := by omega
        have hs4 : n + 1 - (i + 1) = n - i := by omega
        have hs2 : n + 1 - (n - i) = i + 1 := by omega
        have hs3 : n + 1 - (n - i + 1) = i := by omega
        have hp1 : n + 1 - i = n - i + 1 := by omega
        simp only [true_and, ↓reduceIte]
        rw [show n + 1 + 1 = n + 2 by omega, hs0, hch, Nat.cast_add, hp1, hs1, hs4, hs2, hs3,
            pow_succ p (n - i), pow_succ (1 - p) i]
        ring
      · by_cases heq : i = n + 1
        · subst heq
          simp [binP, pow_succ]
          ring
        · have h1 : ¬ (i + 1 < n + 2) := by omega
          have h2 : ¬ (i + 1 < n + 3) := by omega
          have h3 : ¬ (i + 1 ≤ n + 2) := by omega
          simp [h1, h2, h3]

lemma entropy_eq_binH (n : ℕ) (p : ℝ) :
    OMA.S_mo_514729.entropy (fun k => k + 2) n p = binH (n + 1) p := by
  unfold OMA.S_mo_514729.entropy binH
  congr 1
  have hsum :
      ∑ i ∈ Finset.range (n + 2),
          OMA.S_mo_514729.mass (fun k => k + 2) p n i *
            Real.log (OMA.S_mo_514729.mass (fun k => k + 2) p n i) =
      ∑ i ∈ Finset.range (n + 2),
          binP (n + 1) (n + 1 - i) p * Real.log (binP (n + 1) (n + 1 - i) p) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ n + 1 := by have := Finset.mem_range.mp hi; omega
    simp [mass_eq_binP n i p, hle]
  rw [hsum]
  exact Finset.sum_range_reflect (fun k => binP (n + 1) k p * Real.log (binP (n + 1) k p)) (n + 2)

lemma sum_binP (m : ℕ) (p : ℝ) : ∑ k ∈ Finset.range (m + 1), binP m k p = 1 := by
  have h := add_pow p (1 - p) m
  have he : p + (1 - p) = 1 := by ring
  rw [he, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  unfold binP
  ring

lemma sum_mul_binP (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binP m k p * (k : ℝ) = (m : ℝ) * p := by
  cases m with
  | zero => simp [binP]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hfact : ∀ k ∈ Finset.range (m + 1),
        binP (m + 1) (k + 1) p * ((k + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * p * binP m k p := by
      intro k _
      unfold binP
      have hch : Nat.choose (m + 1) (k + 1) * (k + 1) = (m + 1) * Nat.choose m k := by
        exact (Nat.add_one_mul_choose_eq m k).symm.trans (by ring)
      have hchR : (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hch
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, pow_succ p k]
      linear_combination hchR * (p ^ k * p * (1 - p) ^ (m - k))
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, sum_binP]
    ring

lemma sum_sub_binP (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binP m k p * ((m - k : ℕ) : ℝ) = (m : ℝ) * (1 - p) := by
  have h : ∀ k ∈ Finset.range (m + 1),
      ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
    intro k hk
    exact Nat.cast_sub (by have := Finset.mem_range.mp hk; omega)
  calc
    ∑ k ∈ Finset.range (m + 1), binP m k p * ((m - k : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (m + 1), (binP m k p * (m : ℝ) - binP m k p * (k : ℝ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [h k hk]; ring
    _ = (∑ k ∈ Finset.range (m + 1), binP m k p) * (m : ℝ) -
          ∑ k ∈ Finset.range (m + 1), binP m k p * (k : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = (m : ℝ) * (1 - p) := by
          rw [sum_binP, sum_mul_binP]; ring

lemma binH_eq_split (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binH m p = (m : ℝ) * h1 p - binExp m (fun k => Real.log (Nat.choose m k : ℝ)) p := by
  obtain ⟨h0, h1p⟩ := hp
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · unfold binH binExp h1 binP
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, sub_zero, one_pow,
      mul_one, Real.log_one, Real.log_zero, mul_zero]
    rw [Finset.sum_range_succ']
    simp [zero_pow (Nat.succ_ne_zero _)]
  · rcases eq_or_lt_of_le h1p with rfl | hlt1
    · unfold binH binExp h1 binP
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, sub_self, Nat.sub_self,
        pow_zero, Real.log_one, mul_zero, Real.log_zero, add_zero]
      have hL : ∑ k ∈ Finset.range m,
          (Nat.choose m k : ℝ) * (0 : ℝ) ^ (m - k) * Real.log ((Nat.choose m k : ℝ) * (0 : ℝ) ^ (m - k)) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp [zero_pow (show m - k ≠ 0 by have := Finset.mem_range.mp hk; omega)]
      have hR : ∑ k ∈ Finset.range m,
          (Nat.choose m k : ℝ) * (0 : ℝ) ^ (m - k) * Real.log (Nat.choose m k : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp [zero_pow (show m - k ≠ 0 by have := Finset.mem_range.mp hk; omega)]
      rw [hL, hR]; ring
    · have hqpos : 0 < 1 - p := by linarith
      unfold binH binExp h1
      have hterm : ∀ k ∈ Finset.range (m + 1),
          binP m k p * Real.log (binP m k p) =
            binP m k p * Real.log (Nat.choose m k : ℝ) +
            binP m k p * (k : ℝ) * Real.log p +
            binP m k p * ((m - k : ℕ) : ℝ) * Real.log (1 - p) := by
        intro k hk
        have hle : k ≤ m := by have := Finset.mem_range.mp hk; omega
        have hcpos : (0 : ℝ) < (Nat.choose m k : ℝ) := by
          exact_mod_cast Nat.choose_pos hle
        have hpk : 0 < p ^ k := pow_pos hpos k
        have hqk : 0 < (1 - p) ^ (m - k) := pow_pos hqpos (m - k)
        unfold binP
        rw [Real.log_mul (mul_pos hcpos hpk).ne' hqk.ne',
            Real.log_mul hcpos.ne' hpk.ne', Real.log_pow, Real.log_pow]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, sum_mul_binP, sum_sub_binP]
      ring

lemma hasDerivAt_binP (d k : ℕ) (p : ℝ) :
    HasDerivAt (binP (d + 1) k)
      ((d + 1 : ℝ) * ((if 1 ≤ k then binP d (k - 1) p else 0) -
        (if k ≤ d then binP d k p else 0))) p := by
  have hd1 : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * p ^ (k - 1)) p :=
    hasDerivAt_pow k p
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (d + 1 - k))
      (((d + 1 - k : ℕ) : ℝ) * (1 - p) ^ (d + 1 - k - 1) * (-1)) p := by
    have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) p :=
      ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
    exact (hasDerivAt_pow (d + 1 - k) (1 - p)).comp p hs
  have hmul : HasDerivAt (fun x : ℝ => (Nat.choose (d + 1) k : ℝ) * (x ^ k * (1 - x) ^ (d + 1 - k)))
      ((Nat.choose (d + 1) k : ℝ) *
        ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ (d + 1 - k) +
          p ^ k * (((d + 1 - k : ℕ) : ℝ) * (1 - p) ^ (d + 1 - k - 1) * (-1)))) p :=
    (hd1.fun_mul hd2).const_mul (Nat.choose (d + 1) k : ℝ)
  have hfun : binP (d + 1) k = fun x : ℝ => (Nat.choose (d + 1) k : ℝ) * (x ^ k * (1 - x) ^ (d + 1 - k)) := by
    funext x; unfold binP; ring
  rw [hfun]
  apply hmul.congr_deriv
  have ht1 : (Nat.choose (d + 1) k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (d + 1 - k) =
      (d + 1 : ℝ) * (if 1 ≤ k then (Nat.choose d (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (d - (k - 1)) else 0) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
      have hch : Nat.choose (d + 1) (k + 1) * (k + 1) = (d + 1) * Nat.choose d k :=
        (Nat.add_one_mul_choose_eq d k).symm.trans (by ring)
      have hchR : (Nat.choose (d + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((d + 1 : ℕ) : ℝ) * (Nat.choose d k : ℝ) := by exact_mod_cast hch
      rw [show d + 1 - (k + 1) = d - k by omega]
      push_cast at hchR ⊢
      linear_combination hchR * (p ^ k * (1 - p) ^ (d - k))
  have ht2 : (Nat.choose (d + 1) k : ℝ) * p ^ k *
        (((d + 1 - k : ℕ) : ℝ) * (1 - p) ^ (d + 1 - k - 1) * (-1)) =
      -((d + 1 : ℝ) * (if k ≤ d then (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) else 0)) := by
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte]
      have hsub : d + 1 - k - 1 = d - k := by omega
      have hch : Nat.choose (d + 1) k * (d + 1 - k) = (d + 1) * Nat.choose d k := by
        have h1 := Nat.choose_succ_right_eq (d + 1) k
        have h2 := Nat.add_one_mul_choose_eq d k
        exact h1.symm.trans h2.symm
      have hchR : (Nat.choose (d + 1) k : ℝ) * ((d + 1 - k : ℕ) : ℝ) =
          ((d + 1 : ℕ) : ℝ) * (Nat.choose d k : ℝ) := by exact_mod_cast hch
      rw [hsub]
      push_cast at hchR ⊢
      linear_combination -(hchR * (p ^ k * (1 - p) ^ (d - k)))
    · have hgt : d + 1 - k = 0 := by omega
      simp [hkd, hgt]
  symm
  calc
    (d + 1 : ℝ) * ((if 1 ≤ k then binP d (k - 1) p else 0) - (if k ≤ d then binP d k p else 0))
        = (d + 1 : ℝ) * (if 1 ≤ k then (Nat.choose d (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (d - (k - 1)) else 0) +
          -((d + 1 : ℝ) * (if k ≤ d then (Nat.choose d k : ℝ) * p ^ k * (1 - p) ^ (d - k) else 0)) := by
            unfold binP; ring
    _ = (Nat.choose (d + 1) k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (d + 1 - k) +
          (Nat.choose (d + 1) k : ℝ) * p ^ k * (((d + 1 - k : ℕ) : ℝ) * (1 - p) ^ (d + 1 - k - 1) * (-1)) := by
            rw [ht1, ht2]
    _ = (Nat.choose (d + 1) k : ℝ) * ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ (d + 1 - k) +
          p ^ k * (((d + 1 - k : ℕ) : ℝ) * (1 - p) ^ (d + 1 - k - 1) * (-1))) := by ring

lemma hasDerivAt_binExp (d : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (binExp (d + 1) f)
      ((d + 1 : ℝ) * binExp d (fun k => f (k + 1) - f k) p) p := by
  unfold binExp
  have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.range (d + 2), binP (d + 1) k x * f k)
      (∑ k ∈ Finset.range (d + 2),
        (d + 1 : ℝ) * ((if 1 ≤ k then binP d (k - 1) p else 0) -
          (if k ≤ d then binP d k p else 0)) * f k) p := by
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_binP d k p).mul_const (f k)
  convert hsum using 1
  have hsum_eq : ∑ k ∈ Finset.range (d + 2),
      (d + 1 : ℝ) * ((if 1 ≤ k then binP d (k - 1) p else 0) -
        (if k ≤ d then binP d k p else 0)) * f k =
      (d + 1 : ℝ) * (∑ k ∈ Finset.range (d + 2), (if 1 ≤ k then binP d (k - 1) p else 0) * f k -
        ∑ k ∈ Finset.range (d + 2), (if k ≤ d then binP d k p else 0) * f k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  have hs1 : ∑ k ∈ Finset.range (d + 2),
      (if 1 ≤ k then binP d (k - 1) p else 0) * f k =
      ∑ k ∈ Finset.range (d + 1), binP d k p * f (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero, le_add_iff_nonneg_left,
      zero_le, Nat.add_sub_cancel]
  have hs2 : ∑ k ∈ Finset.range (d + 2),
      (if k ≤ d then binP d k p else 0) * f k =
      ∑ k ∈ Finset.range (d + 1), binP d k p * f k := by
    rw [Finset.sum_range_succ]
    simp only [show ¬ (d + 1 ≤ d) by omega, ↓reduceIte, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ d := by have := Finset.mem_range.mp hk; omega
    simp [hle]
  rw [hsum_eq, hs1, hs2, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _; ring

lemma hasDerivAt_h1 {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt h1 (-Real.log p + Real.log (1 - p)) p := by
  have hpos : p ≠ 0 := hp.1.ne'
  have hqpos : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have d1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log p + 1) p :=
    ((hasDerivAt_id p).fun_mul (Real.hasDerivAt_log hpos)).congr_deriv (by
      simp only [id_eq]; field_simp [hpos])
  have d2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
    have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) p :=
      ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
    have dl := (Real.hasDerivAt_log hqpos).comp p hs
    exact (hs.fun_mul dl).congr_deriv (by
      simp only [Function.comp_apply]; field_simp [hqpos]; ring)
  have hfun : h1 = fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := rfl
  rw [hfun]
  exact (d1.fun_neg.fun_sub d2).congr_deriv (by ring)

lemma hasDerivAt_h1_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => -Real.log x + Real.log (1 - x)) (-(1 / p + 1 / (1 - p))) p := by
  have hpos : p ≠ 0 := hp.1.ne'
  have hqpos : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have d1 := (Real.hasDerivAt_log hpos).fun_neg
  have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
  have d2 := (Real.hasDerivAt_log hqpos).comp p hs
  exact (d1.fun_add d2).congr_deriv (by field_simp [hpos, hqpos]; ring)

lemma second_diff_bound (r k : ℕ) (hk : k ≤ r) :
    -(Real.log (Nat.choose (r + 2) (k + 2) : ℝ) -
      2 * Real.log (Nat.choose (r + 2) (k + 1) : ℝ) +
      Real.log (Nat.choose (r + 2) k : ℝ)) ≤
      1 / ((k + 1 : ℕ) : ℝ) + 1 / ((r + 1 - k : ℕ) : ℝ) := by
  have hc0 : (0 : ℝ) < Nat.choose (r + 2) k := by exact_mod_cast Nat.choose_pos (by omega)
  have hc1 : (0 : ℝ) < Nat.choose (r + 2) (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < Nat.choose (r + 2) (k + 2) := by exact_mod_cast Nat.choose_pos (by omega)
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hr1 : (0 : ℝ) < (r + 1 - k : ℕ) := by
    have : 0 < r + 1 - k := by omega
    exact_mod_cast this
  have hratio1 : (Nat.choose (r + 2) (k + 1) : ℝ) / (Nat.choose (r + 2) k : ℝ) =
      ((r + 2 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_eq_div_iff hc0.ne' hk1.ne']
    have h := Nat.choose_succ_right_eq (r + 2) k
    have hR : (Nat.choose (r + 2) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose (r + 2) k : ℝ) * ((r + 2 - k : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hratio2 : (Nat.choose (r + 2) (k + 1) : ℝ) / (Nat.choose (r + 2) (k + 2) : ℝ) =
      ((k + 2 : ℕ) : ℝ) / ((r + 1 - k : ℕ) : ℝ) := by
    rw [div_eq_div_iff hc2.ne' hr1.ne']
    have h := Nat.choose_succ_right_eq (r + 2) (k + 1)
    rw [show r + 2 - (k + 1) = r + 1 - k by omega] at h
    have hR : (Nat.choose (r + 2) (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) =
        (Nat.choose (r + 2) (k + 1) : ℝ) * ((r + 1 - k : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hrew :
      -(Real.log (Nat.choose (r + 2) (k + 2) : ℝ) -
        2 * Real.log (Nat.choose (r + 2) (k + 1) : ℝ) +
        Real.log (Nat.choose (r + 2) k : ℝ)) =
      Real.log ((Nat.choose (r + 2) (k + 1) : ℝ) / (Nat.choose (r + 2) k : ℝ)) +
      Real.log ((Nat.choose (r + 2) (k + 1) : ℝ) / (Nat.choose (r + 2) (k + 2) : ℝ)) := by
    rw [Real.log_div hc1.ne' hc0.ne', Real.log_div hc1.ne' hc2.ne']
    ring
  rw [hrew, hratio1, hratio2]
  have hp1 : 0 < ((r + 2 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    exact div_pos (by exact_mod_cast (show 0 < r + 2 - k by omega)) hk1
  have hp2 : 0 < ((k + 2 : ℕ) : ℝ) / ((r + 1 - k : ℕ) : ℝ) := by
    exact div_pos (by exact_mod_cast (show 0 < k + 2 by omega)) hr1
  have hbound :
      ((r + 2 - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) / ((r + 1 - k : ℕ) : ℝ)) =
      (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        (((r + 2 - k : ℕ) : ℝ) / ((r + 1 - k : ℕ) : ℝ)) := by ring
  rw [← Real.log_mul hp1.ne' hp2.ne', hbound,
      Real.log_mul (div_pos (by positivity) hk1).ne'
        (div_pos (by exact_mod_cast (show 0 < r + 2 - k by omega)) hr1).ne']
  have hl1 := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < (k + 2 : ℕ) by positivity) hk1)
  have hl2 := Real.log_le_sub_one_of_pos
    (div_pos (by exact_mod_cast (show 0 < r + 2 - k by omega) : (0 : ℝ) < (r + 2 - k : ℕ)) hr1)
  have he1 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
    field_simp [hk1.ne']
    push_cast
    ring
  have he2 : ((r + 2 - k : ℕ) : ℝ) / ((r + 1 - k : ℕ) : ℝ) - 1 = 1 / ((r + 1 - k : ℕ) : ℝ) := by
    field_simp [hr1.ne']
    have : r + 2 - k = (r + 1 - k) + 1 := by omega
    rw [this]; push_cast; ring
  linarith

lemma sum_inv_left (r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r + 1), binP r k p / ((k + 1 : ℕ) : ℝ) ≤ 1 / p := by
  have hpos : 0 < p := hp.1
  have hqnn : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  have hterm : ∀ k ∈ Finset.range (r + 1),
      ((r + 1 : ℕ) : ℝ) * (binP r k p / ((k + 1 : ℕ) : ℝ)) = binP (r + 1) (k + 1) p / p := by
    intro k _
    unfold binP
    have hch : Nat.choose (r + 1) (k + 1) * (k + 1) = (r + 1) * Nat.choose r k :=
      (Nat.add_one_mul_choose_eq r k).symm.trans (by ring)
    have hchR : (Nat.choose (r + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) := by exact_mod_cast hch
    have hsub : r + 1 - (k + 1) = r - k := by omega
    rw [hsub, pow_succ p k]
    have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      ((r + 1 : ℕ) : ℝ) * (((Nat.choose r k : ℝ) * p ^ k * (1 - p) ^ (r - k)) / ((k + 1 : ℕ) : ℝ))
          = (((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ)) * p ^ k * (1 - p) ^ (r - k) / ((k + 1 : ℕ) : ℝ) := by ring
      _ = ((Nat.choose (r + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * p ^ k * (1 - p) ^ (r - k) / ((k + 1 : ℕ) : ℝ) := by
            rw [← hchR]
      _ = (Nat.choose (r + 1) (k + 1) : ℝ) * p ^ k * (1 - p) ^ (r - k) := by field_simp [hk1ne]
      _ = (Nat.choose (r + 1) (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (r - k) / p := by field_simp [hpos.ne']
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hle : ∑ k ∈ Finset.range (r + 1), binP (r + 1) (k + 1) p ≤ 1 := by
    have hsum := sum_binP (r + 1) p
    rw [Finset.sum_range_succ'] at hsum
    have h0 : 0 ≤ binP (r + 1) 0 p := by
      unfold binP
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      exact pow_nonneg hqnn _
    linarith
  exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le) |>.trans_eq (by ring)

lemma sum_inv_right (r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((r + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r + 1), binP r k p / ((r + 1 - k : ℕ) : ℝ) ≤
      1 / (1 - p) := by
  have hpos : 0 ≤ p := hp.1.le
  have hqpos : 0 < 1 - p := sub_pos.mpr hp.2
  have hterm : ∀ k ∈ Finset.range (r + 1),
      ((r + 1 : ℕ) : ℝ) * (binP r k p / ((r + 1 - k : ℕ) : ℝ)) = binP (r + 1) k p / (1 - p) := by
    intro k hk
    have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
    unfold binP
    have hch : Nat.choose (r + 1) k * (r + 1 - k) = (r + 1) * Nat.choose r k := by
      have h1 := Nat.choose_succ_right_eq (r + 1) k
      have h2 := Nat.add_one_mul_choose_eq r k
      exact h1.symm.trans h2.symm
    have hchR : (Nat.choose (r + 1) k : ℝ) * ((r + 1 - k : ℕ) : ℝ) =
        ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) := by exact_mod_cast hch
    have hsub : r + 1 - k = (r - k) + 1 := by omega
    have hrne : ((r + 1 - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r + 1 - k ≠ 0 by omega)
    calc
      ((r + 1 : ℕ) : ℝ) * (((Nat.choose r k : ℝ) * p ^ k * (1 - p) ^ (r - k)) / ((r + 1 - k : ℕ) : ℝ))
          = (((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ)) * p ^ k * (1 - p) ^ (r - k) / ((r + 1 - k : ℕ) : ℝ) := by ring
      _ = ((Nat.choose (r + 1) k : ℝ) * ((r + 1 - k : ℕ) : ℝ)) * p ^ k * (1 - p) ^ (r - k) / ((r + 1 - k : ℕ) : ℝ) := by
            rw [← hchR]
      _ = (Nat.choose (r + 1) k : ℝ) * p ^ k * (1 - p) ^ (r - k) := by field_simp [hrne]
      _ = (Nat.choose (r + 1) k : ℝ) * p ^ k * (1 - p) ^ (r + 1 - k) / (1 - p) := by
            rw [hsub, pow_succ (1 - p) (r - k)]; field_simp [hqpos.ne']
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hle : ∑ k ∈ Finset.range (r + 1), binP (r + 1) k p ≤ 1 := by
    have hsum := sum_binP (r + 1) p
    rw [Finset.sum_range_succ] at hsum
    have h0 : 0 ≤ binP (r + 1) (r + 1) p := by
      unfold binP
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      exact pow_nonneg hpos _
    linarith
  exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hqpos.le) |>.trans_eq (by ring)

lemma continuous_h1 : Continuous h1 := by
  have he : h1 = fun p : ℝ => Real.negMulLog p + Real.negMulLog (1 - p) := by
    funext p; unfold h1 Real.negMulLog; ring
  rw [he]
  exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

lemma continuousOn_binH (m : ℕ) : ContinuousOn (binH m) (Set.Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun p : ℝ =>
      (m : ℝ) * h1 p - binExp m (fun k => Real.log (Nat.choose m k : ℝ)) p) := by
    apply Continuous.sub
    · exact continuous_const.mul continuous_h1
    · unfold binExp
      apply continuous_finsetSum
      intro k _
      unfold binP
      fun_prop
  exact hc.continuousOn.congr (fun p hp => binH_eq_split m hp)

lemma concaveOn_binH_one : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (binH 1) := by
  have heq : Set.EqOn (binH 1) h1 (Set.Icc (0 : ℝ) 1) := by
    intro p hp
    rw [binH_eq_split 1 hp]
    unfold binExp
    simp [Finset.sum_range_succ, binP]
  apply ConcaveOn.congr _ heq.symm
  apply concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) 1)
  · exact continuous_h1.continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    exact (hasDerivAt_h1 hp).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hd : ∀ᶠ x in nhds p, deriv h1 x = -Real.log x + Real.log (1 - x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (hasDerivAt_h1 hx).deriv
    exact ((hasDerivAt_h1_deriv hp).congr_of_eventuallyEq hd).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hd : ∀ᶠ x in nhds p, deriv h1 x = -Real.log x + Real.log (1 - x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (hasDerivAt_h1 hx).deriv
    change deriv (deriv h1) p ≤ 0
    rw [((hasDerivAt_h1_deriv hp).congr_of_eventuallyEq hd).deriv]
    have h1p : 0 < 1 / p := div_pos one_pos hp.1
    have h2p : 0 < 1 / (1 - p) := div_pos one_pos (sub_pos.mpr hp.2)
    linarith

lemma concaveOn_binH_ge2 (r : ℕ) : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (binH (r + 2)) := by
  let f : ℕ → ℝ := fun k => Real.log (Nat.choose (r + 2) k : ℝ)
  let g : ℝ → ℝ := fun p => ((r + 2 : ℕ) : ℝ) * h1 p - binExp (r + 2) f p
  let g' : ℝ → ℝ := fun p => ((r + 2 : ℕ) : ℝ) * (-Real.log p + Real.log (1 - p)) -
    ((r + 2 : ℕ) : ℝ) * binExp (r + 1) (fun k => f (k + 1) - f k) p
  let g'' : ℝ → ℝ := fun p => ((r + 2 : ℕ) : ℝ) * (-(1 / p + 1 / (1 - p))) -
    ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) *
      binExp r (fun k => (f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) p)
  have heq : Set.EqOn (binH (r + 2)) g (Set.Icc (0 : ℝ) 1) := by
    intro p hp; exact binH_eq_split (r + 2) hp
  have hdg : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' p) p := by
    intro p hp
    have d1 := (hasDerivAt_h1 hp).const_mul ((r + 2 : ℕ) : ℝ)
    have d2 := hasDerivAt_binExp (r + 1) f p
    exact (d1.fun_sub d2).congr_deriv (by
      dsimp only [g']; push_cast; ring)
  have hdg' : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' p) p := by
    intro p hp
    have d1 := (hasDerivAt_h1_deriv hp).const_mul ((r + 2 : ℕ) : ℝ)
    have d2 := (hasDerivAt_binExp r (fun k => f (k + 1) - f k) p).const_mul ((r + 2 : ℕ) : ℝ)
    exact (d1.fun_sub d2).congr_deriv (by
      dsimp only [g'']; push_cast; ring)
  apply ConcaveOn.congr _ heq.symm
  apply concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) 1)
  · exact (continuousOn_binH (r + 2)).congr heq.symm
  · intro p hp
    rw [interior_Icc] at hp
    exact (hdg p hp).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hd : ∀ᶠ x in nhds p, deriv g x = g' x := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (hdg x hx).deriv
    exact ((hdg' p hp).congr_of_eventuallyEq hd).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hd : ∀ᶠ x in nhds p, deriv g x = g' x := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
      exact (hdg x hx).deriv
    change deriv (deriv g) p ≤ 0
    rw [((hdg' p hp).congr_of_eventuallyEq hd).deriv]
    dsimp only [g'']
    have hnn : ∀ k, 0 ≤ binP r k p := fun k => by
      unfold binP
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1.le _))
        (pow_nonneg (sub_pos.mpr hp.2).le _)
    have hstep :
        -binExp r (fun k => (f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) p ≤
        (∑ k ∈ Finset.range (r + 1), binP r k p / ((k + 1 : ℕ) : ℝ)) +
        (∑ k ∈ Finset.range (r + 1), binP r k p / ((r + 1 - k : ℕ) : ℝ)) := by
      unfold binExp
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
      have hb := second_diff_bound r k hkr
      have hrew : -(binP r k p * ((f (k + 2) - f (k + 1)) - (f (k + 1) - f k))) =
          binP r k p * -(f (k + 2) - 2 * f (k + 1) + f k) := by ring
      rw [hrew]
      have hm := mul_le_mul_of_nonneg_left hb (hnn k)
      have he : binP r k p * (1 / ((k + 1 : ℕ) : ℝ) + 1 / ((r + 1 - k : ℕ) : ℝ)) =
          binP r k p / ((k + 1 : ℕ) : ℝ) + binP r k p / ((r + 1 - k : ℕ) : ℝ) := by ring
      exact hm.trans_eq he
    have hL := sum_inv_left r hp
    have hR := sum_inv_right r hp
    have hr1pos : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
    have hr2pos : (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by positivity
    have hmain :
        -((r + 1 : ℕ) : ℝ) * binExp r (fun k => (f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) p ≤
        1 / p + 1 / (1 - p) := by
      have hm := mul_le_mul_of_nonneg_left hstep hr1pos
      linarith
    have hfin := mul_le_mul_of_nonneg_left
      (show -(1 / p + 1 / (1 - p)) -
          ((r + 1 : ℕ) : ℝ) * binExp r (fun k => (f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) p ≤ 0
        by linarith) hr2pos
    linarith

end Mo514729H1

theorem OMA.solution : OMA.R_mo_514729_R3.H1 := by
  intro n
  have he : OMA.S_mo_514729.entropy (fun k => k + 2) n = Mo514729H1.binH (n + 1) := by
    funext p
    exact Mo514729H1.entropy_eq_binH n p
  rw [he]
  cases n with
  | zero => exact Mo514729H1.concaveOn_binH_one
  | succ r => exact Mo514729H1.concaveOn_binH_ge2 r
