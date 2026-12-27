import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

-- Credit: @Pampasgras

/-! Cesaro-smoothing reduction for the prime-modulus non-principal Dirichlet
character sum lower bound (OeisA236511.conjecture.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2).

For prime r > 750 with r = 1 mod 30, 0 < a < r, and B/3 <= N < 27*B
(where B = 2^((r+8)/10) >= 2^75), let H = N / 100 and M = N - H.
Unconditionally proved in this reduction:
1. Monotonicity of psi(n; r, a) implies H * psi(N; r, a) >= sum_{n=M}^{N-1} psi(n; r, a).
2. Exact Cesaro identity: sum_{n=1}^{K-1} psi(n, chi) = K * psi_1(K, chi)
   for every Dirichlet character chi mod r.
3. Dirichlet character orthogonality mod r converts the averaged inequality into
   a lower bound on Re(sum_{chi != 1} chi(a^-1) psi(N, chi)) in terms of:
   - the short-interval Chebyshev sum psi(N) - psi(M) <= (1/40) N (H2), and
   - the uniform per-character Cesaro bound ||psi_1(K, chi)|| <= K / (25000 * r) (H3).
4. The 9 small primes 271 <= r <= 750 with r = 1 mod 30 are separated into H1. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem char_orthogonality_ap {r a n : ℕ} [NeZero r] (hcop : Nat.Coprime a r) :
    (r.totient : ℝ) *
      ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ZMod r) = (a : ZMod r)), Λ k =
    (∑ k ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (k : ZMod r) * (Λ k : ℂ)).re +
    (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
      χ (a : ZMod r)⁻¹ * ∑ k ∈ Icc 1 n, χ (k : ZMod r) * (Λ k : ℂ)).re := by
  have hu : IsUnit (a : ZMod r) := (ZMod.isUnit_iff_coprime a r).mpr hcop
  have hu_inv : IsUnit (a : ZMod r)⁻¹ := by
    have hmul : (a : ZMod r) * (a : ZMod r)⁻¹ = 1 := ZMod.mul_inv_of_unit (a : ZMod r) hu
    exact ⟨⟨(a : ZMod r)⁻¹, (a : ZMod r), by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩
  have hC :
      (r.totient : ℂ) *
        ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ZMod r) = (a : ZMod r)), (Λ k : ℂ) =
      ∑ χ : DirichletCharacter ℂ r,
        χ (a : ZMod r)⁻¹ * ∑ k ∈ Icc 1 n, χ (k : ZMod r) * (Λ k : ℂ) := by
    calc
      (r.totient : ℂ) *
          ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ZMod r) = (a : ZMod r)), (Λ k : ℂ)
        = ∑ k ∈ Icc 1 n,
            (if (a : ZMod r) = (k : ZMod r) then (r.totient : ℂ) else 0) * (Λ k : ℂ) := by
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun k _ => ?_
            by_cases heq : (k : ZMod r) = (a : ZMod r)
            · rw [if_pos heq, if_pos heq.symm]
            · rw [if_neg heq, if_neg (Ne.symm heq), zero_mul]
      _ = ∑ k ∈ Icc 1 n,
            (∑ χ : DirichletCharacter ℂ r, χ (a : ZMod r)⁻¹ * χ (k : ZMod r)) * (Λ k : ℂ) := by
            refine sum_congr rfl fun k _ => ?_
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (k : ZMod r)]
      _ = ∑ k ∈ Icc 1 n, ∑ χ : DirichletCharacter ℂ r,
            χ (a : ZMod r)⁻¹ * (χ (k : ZMod r) * (Λ k : ℂ)) := by
            refine sum_congr rfl fun k _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun χ _ => by ring
      _ = ∑ χ : DirichletCharacter ℂ r, ∑ k ∈ Icc 1 n,
            χ (a : ZMod r)⁻¹ * (χ (k : ZMod r) * (Λ k : ℂ)) := sum_comm
      _ = ∑ χ : DirichletCharacter ℂ r,
            χ (a : ZMod r)⁻¹ * ∑ k ∈ Icc 1 n, χ (k : ZMod r) * (Λ k : ℂ) := by
            refine sum_congr rfl fun χ _ => (mul_sum _ _ _).symm
  have hsplit :
      (∑ χ : DirichletCharacter ℂ r,
        χ (a : ZMod r)⁻¹ * ∑ k ∈ Icc 1 n, χ (k : ZMod r) * (Λ k : ℂ)) =
      (∑ k ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (k : ZMod r) * (Λ k : ℂ)) +
      (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
        χ (a : ZMod r)⁻¹ * ∑ k ∈ Icc 1 n, χ (k : ZMod r) * (Λ k : ℂ)) := by
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ r))]
    congr 1
    · rw [MulChar.one_apply hu_inv, one_mul]
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext χ; simp [and_comm]
  rw [hsplit] at hC
  have hre := congrArg Complex.re hC
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.add_re] at hre
  simpa only [Complex.ofReal_re] using hre

private theorem sum_prefix_eq_cesaro {K : ℕ} (hK : 1 ≤ K) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 (K - 1), ∑ k ∈ Icc 1 n, f k =
    (K : ℂ) * ∑ k ∈ Icc 1 K, f k * (((1 - (k : ℝ) / (K : ℝ)) : ℝ) : ℂ) := by
  have hKpos : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hswap :
      ∑ n ∈ Icc 1 (K - 1), ∑ k ∈ Icc 1 n, f k =
      ∑ k ∈ Icc 1 K, ∑ _n ∈ Icc k (K - 1), f k := by
    have h1 :
        ∑ n ∈ Icc 1 (K - 1), ∑ k ∈ Icc 1 n, f k =
        ∑ n ∈ Icc 1 (K - 1), ∑ k ∈ Icc 1 K, if k ≤ n then f k else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hnK : n ≤ K := by have := (mem_Icc.mp hn).2; omega
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [mem_Icc, mem_filter]; omega
    rw [h1, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [mem_Icc, mem_filter]; omega
  rw [hswap, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkK : k ≤ K := (mem_Icc.mp hk).2
  simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : K - 1 + 1 - k = K - k := by omega
  rw [hcard]
  have hreal : ((K - k : ℕ) : ℝ) = (K : ℝ) * (1 - (k : ℝ) / (K : ℝ)) := by
    rw [Nat.cast_sub hkK]
    field_simp [hKpos]
  have hcomplex : ((K - k : ℕ) : ℂ) = (K : ℂ) * (((1 - (k : ℝ) / (K : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hcomplex]
  ring

private theorem sum_range_eq_cesaro_sub {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Icc M (N - 1), ∑ k ∈ Icc 1 n, f k =
    (N : ℂ) * ∑ k ∈ Icc 1 N, f k * (((1 - (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) -
    (M : ℂ) * ∑ k ∈ Icc 1 M, f k * (((1 - (k : ℝ) / (M : ℝ)) : ℝ) : ℂ) := by
  have hN : 1 ≤ N := hM.trans hMN
  rw [← sum_prefix_eq_cesaro hN f, ← sum_prefix_eq_cesaro hM f]
  have hsplit : Icc 1 (N - 1) = Icc 1 (M - 1) ∪ Icc M (N - 1) := by
    ext n; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (M - 1)) (Icc M (N - 1)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [mem_Icc] at hn1 hn2; omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left]

private theorem principal_psi_ge {r M n : ℕ} (hMn : M ≤ n) :
    (∑ k ∈ Icc 1 M, (1 : DirichletCharacter ℂ r) (k : ZMod r) * (Λ k : ℂ)).re ≤
    (∑ k ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (k : ZMod r) * (Λ k : ℂ)).re := by
  rw [Complex.re_sum, Complex.re_sum]
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hMn) fun k _ _ => ?_
  by_cases hu : IsUnit (k : ZMod r)
  · rw [MulChar.one_apply hu, one_mul, Complex.ofReal_re]; exact vonMangoldt_nonneg
  · rw [MulChar.map_nonunit _ hu, zero_mul, Complex.zero_re]

private theorem principal_psi_diff_le {r M N : ℕ} (hMN : M ≤ N) :
    (∑ k ∈ Icc 1 N, (1 : DirichletCharacter ℂ r) (k : ZMod r) * (Λ k : ℂ)).re -
    (∑ k ∈ Icc 1 M, (1 : DirichletCharacter ℂ r) (k : ZMod r) * (Λ k : ℂ)).re ≤
    ∑ k ∈ Icc (M + 1) N, Λ k := by
  rw [Complex.re_sum, Complex.re_sum]
  have hsplit : Icc 1 N = Icc 1 M ∪ Icc (M + 1) N := by
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [mem_Icc] at hk1 hk2; omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left]
  refine sum_le_sum fun k _ => ?_
  by_cases hu : IsUnit (k : ZMod r)
  · rw [MulChar.one_apply hu, one_mul, Complex.ofReal_re]
  · rw [MulChar.map_nonunit _ hu, zero_mul, Complex.zero_re]; exact vonMangoldt_nonneg

/-- Small prime moduli 271 <= r <= 750 with r = 1 mod 30 (9 primes). -/
def H1 : Prop := ∀ r : ℕ, 271 ≤ r → r ≤ 750 → r.Prime → r % 30 = 1 →
  ∀ a : ℕ, 0 < a → a < r →
  ∀ N : ℕ, 2 ^ ((r + 8) / 10) / 3 ≤ N → N < 27 * 2 ^ ((r + 8) / 10) →
    -(7 / 200 : ℝ) * N ≤
      (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
        χ (a : ZMod r)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re

/-- Elementary short-interval Chebyshev upper bound (independent of r, a, and characters). -/
def H2 : Prop := ∀ N : ℕ, 2 ^ 73 ≤ N →
  ∑ n ∈ Finset.Icc (N - N / 100 + 1) N, ArithmeticFunction.vonMangoldt n ≤ (1 / 40 : ℝ) * N

/-- Uniform Cesaro-smoothed bound for a single non-principal character mod prime r > 750. -/
def H3 : Prop := ∀ r : ℕ, 750 < r → r.Prime → r % 30 = 1 →
  ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
  ∀ K : ℕ, 2 ^ ((r + 8) / 10) / 4 ≤ K → K < 27 * 2 ^ ((r + 8) / 10) →
    ‖∑ n ∈ Finset.Icc 1 K, χ (n : ZMod r) *
        ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (K : ℝ)) : ℝ) : ℂ)‖ ≤
      (K : ℝ) / (25000 * (r : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 r hr271 hpr hr30 a ha0 har N hNlo hNhi
  by_cases hr750 : r ≤ 750
  · exact h1 r hr271 hr750 hpr hr30 a ha0 har N hNlo hNhi
  · push Not at hr750
    have : NeZero r := ⟨hpr.ne_zero⟩
    have hcop : Nat.Coprime a r :=
      (hpr.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd ha0 hd; omega).symm
    set k := (r + 8) / 10
    have hk75 : 75 ≤ k := by omega
    have h2k75 : 2 ^ 75 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk75
    have hN73 : 2 ^ 73 ≤ N := by
      have : 4 * 2 ^ 73 = 2 ^ 75 := by ring
      omega
    set H := N / 100
    set M := N - H
    have hH_pos : 1 ≤ H := by
      have : 100 ≤ 2 ^ 73 := by decide
      omega
    have hMN : M ≤ N := Nat.sub_le N H
    have hM_lo : 2 ^ k / 4 ≤ M := by
      have : 100 * (2 ^ k / 3) ≤ 100 * N := Nat.mul_le_mul_left 100 hNlo
      omega
    have hM_hi : M < 27 * 2 ^ k := lt_of_le_of_lt hMN hNhi
    have hM1 : 1 ≤ M := by
      have : 4 ≤ 2 ^ 75 := by decide
      omega
    have hN_lo4 : 2 ^ k / 4 ≤ N := le_trans (Nat.div_le_div_left (by decide) (by decide)) hNlo
    -- Step 1: Averaged monotonicity of psi(n; r, a) over n in [M, N - 1]
    have hmono :
        ∑ n ∈ Icc M (N - 1),
          (r.totient : ℝ) *
            ∑ j ∈ (Icc 1 n).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j ≤
        (H : ℝ) * ((r.totient : ℝ) *
          ∑ j ∈ (Icc 1 N).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j) := by
      have hcardH : (Icc M (N - 1)).card = H := by
        simp only [Nat.card_Icc]; omega
      calc
        ∑ n ∈ Icc M (N - 1),
            (r.totient : ℝ) *
              ∑ j ∈ (Icc 1 n).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j
          ≤ ∑ _n ∈ Icc M (N - 1),
              (r.totient : ℝ) *
                ∑ j ∈ (Icc 1 N).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j := by
            refine sum_le_sum fun n hn => ?_
            have hnN : n ≤ N := by have := (mem_Icc.mp hn).2; omega
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg
              (filter_subset_filter _ (Icc_subset_Icc_right hnN))
              (fun _ _ _ => vonMangoldt_nonneg)
        _ = ((Icc M (N - 1)).card : ℝ) * ((r.totient : ℝ) *
              ∑ j ∈ (Icc 1 N).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j) := by
            rw [sum_const, nsmul_eq_mul]
        _ = (H : ℝ) * ((r.totient : ℝ) *
              ∑ j ∈ (Icc 1 N).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j) := by
            rw [hcardH]
    -- Step 2: Expand both sides via char_orthogonality_ap
    rw [char_orthogonality_ap hcop] at hmono
    have hlhs_eq :
        ∑ n ∈ Icc M (N - 1),
          (r.totient : ℝ) *
            ∑ j ∈ (Icc 1 n).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j =
        (∑ n ∈ Icc M (N - 1),
          (∑ j ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re) +
        (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
          χ (a : ZMod r)⁻¹ *
            ∑ n ∈ Icc M (N - 1), ∑ j ∈ Icc 1 n, χ (j : ZMod r) * (Λ j : ℂ)).re := by
      have h1' :
          ∑ n ∈ Icc M (N - 1),
            (r.totient : ℝ) *
              ∑ j ∈ (Icc 1 n).filter (fun j : ℕ => (j : ZMod r) = (a : ZMod r)), Λ j =
          ∑ n ∈ Icc M (N - 1),
            ((∑ j ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re +
             (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
               χ (a : ZMod r)⁻¹ * ∑ j ∈ Icc 1 n, χ (j : ZMod r) * (Λ j : ℂ)).re) :=
        sum_congr rfl fun n _ => char_orthogonality_ap hcop
      rw [h1', sum_add_distrib]
      congr 1
      rw [← Complex.re_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun χ _ => (mul_sum _ _ _).symm
    rw [hlhs_eq] at hmono
    -- Step 3: Lower bound principal average by H * psi(M, 1)
    have hprin_ge :
        (H : ℝ) * (∑ j ∈ Icc 1 M, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re ≤
        ∑ n ∈ Icc M (N - 1),
          (∑ j ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re := by
      have hcardH : (Icc M (N - 1)).card = H := by simp only [Nat.card_Icc]; omega
      calc
        (H : ℝ) * (∑ j ∈ Icc 1 M, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re
          = ∑ _n ∈ Icc M (N - 1),
              (∑ j ∈ Icc 1 M, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re := by
            rw [sum_const, nsmul_eq_mul, hcardH]
        _ ≤ ∑ n ∈ Icc M (N - 1),
              (∑ j ∈ Icc 1 n, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re :=
            sum_le_sum fun n hn => principal_psi_ge (mem_Icc.mp hn).1
    -- Step 4: Bound averaged non-principal sum via Cesaro identity + H3
    have hchar_bound :
        ‖∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
          χ (a : ZMod r)⁻¹ *
            ∑ n ∈ Icc M (N - 1), ∑ j ∈ Icc 1 n, χ (j : ZMod r) * (Λ j : ℂ)‖ ≤
        (N : ℝ) ^ 2 / 12500 := by
      have hcardr : (({1}ᶜ : Finset (DirichletCharacter ℂ r)).card : ℝ) ≤ (r : ℝ) := by
        have hc : ({1}ᶜ : Finset (DirichletCharacter ℂ r)).card ≤ r := by
          calc ({1}ᶜ : Finset (DirichletCharacter ℂ r)).card
              ≤ Fintype.card (DirichletCharacter ℂ r) := Finset.card_le_univ _
            _ = Nat.card (DirichletCharacter ℂ r) := (Nat.card_eq_fintype_card).symm
            _ = r.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
            _ ≤ r := Nat.totient_le r
        exact_mod_cast hc
      have hterm : ∀ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
          ‖χ (a : ZMod r)⁻¹ *
            ∑ n ∈ Icc M (N - 1), ∑ j ∈ Icc 1 n, χ (j : ZMod r) * (Λ j : ℂ)‖ ≤
          (N : ℝ) ^ 2 / (12500 * (r : ℝ)) := by
        intro χ hχ
        have hχne : χ ≠ 1 := by simpa using hχ
        rw [norm_mul, sum_range_eq_cesaro_sub hM1 hMN (fun j => χ (j : ZMod r) * (Λ j : ℂ))]
        have h1' : ‖χ (a : ZMod r)⁻¹‖ ≤ 1 := χ.norm_le_one _
        have hrew : ∀ K : ℕ,
            ∑ j ∈ Icc 1 K, (χ (j : ZMod r) * (Λ j : ℂ)) * (((1 - (j : ℝ) / (K : ℝ)) : ℝ) : ℂ) =
            ∑ j ∈ Icc 1 K, χ (j : ZMod r) * ((Λ j * (1 - (j : ℝ) / (K : ℝ)) : ℝ) : ℂ) := by
          intro K
          refine sum_congr rfl fun j _ => by push_cast; ring
        rw [hrew N, hrew M]
        have hN_ces := h3 r hr750 hpr hr30 χ hχne N hN_lo4 hNhi
        have hM_ces := h3 r hr750 hpr hr30 χ hχne M hM_lo hM_hi
        have hsub :
            ‖(N : ℂ) * (∑ j ∈ Icc 1 N, χ (j : ZMod r) * ((Λ j * (1 - (j : ℝ) / (N : ℝ)) : ℝ) : ℂ)) -
             (M : ℂ) * (∑ j ∈ Icc 1 M, χ (j : ZMod r) * ((Λ j * (1 - (j : ℝ) / (M : ℝ)) : ℝ) : ℂ))‖ ≤
            (N : ℝ) ^ 2 / (12500 * (r : ℝ)) := by
          have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hpr.pos
          calc
            ‖(N : ℂ) * _ - (M : ℂ) * _‖
              ≤ ‖(N : ℂ) * _‖ + ‖(M : ℂ) * _‖ := norm_sub_le _ _
            _ = (N : ℝ) * ‖∑ j ∈ Icc 1 N, χ (j : ZMod r) * ((Λ j * (1 - (j : ℝ) / (N : ℝ)) : ℝ) : ℂ)‖ +
                (M : ℝ) * ‖∑ j ∈ Icc 1 M, χ (j : ZMod r) * ((Λ j * (1 - (j : ℝ) / (M : ℝ)) : ℝ) : ℂ)‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
            _ ≤ (N : ℝ) * ((N : ℝ) / (25000 * (r : ℝ))) + (M : ℝ) * ((M : ℝ) / (25000 * (r : ℝ))) := by
                  gcongr
            _ ≤ (N : ℝ) * ((N : ℝ) / (25000 * (r : ℝ))) + (N : ℝ) * ((N : ℝ) / (25000 * (r : ℝ))) := by
                  gcongr
            _ = (N : ℝ) ^ 2 / (12500 * (r : ℝ)) := by ring
        calc
          ‖χ (a : ZMod r)⁻¹‖ * ‖(N : ℂ) * _ - (M : ℂ) * _‖
            ≤ 1 * ((N : ℝ) ^ 2 / (12500 * (r : ℝ))) :=
              mul_le_mul h1' hsub (norm_nonneg _) zero_le_one
          _ = (N : ℝ) ^ 2 / (12500 * (r : ℝ)) := one_mul _
      calc
        ‖∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)), _‖
          ≤ ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
              ‖χ (a : ZMod r)⁻¹ * ∑ n ∈ Icc M (N - 1), ∑ j ∈ Icc 1 n, χ (j : ZMod r) * (Λ j : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)), ((N : ℝ) ^ 2 / (12500 * (r : ℝ))) :=
            sum_le_sum hterm
        _ = (({1}ᶜ : Finset (DirichletCharacter ℂ r)).card : ℝ) * ((N : ℝ) ^ 2 / (12500 * (r : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) * ((N : ℝ) ^ 2 / (12500 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hcardr (by positivity)
        _ = (N : ℝ) ^ 2 / 12500 := by
            have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
            field_simp [hr0]
    have hchar_re_ge :
        -(N : ℝ) ^ 2 / 12500 ≤
        (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
          χ (a : ZMod r)⁻¹ *
            ∑ n ∈ Icc M (N - 1), ∑ j ∈ Icc 1 n, χ (j : ZMod r) * (Λ j : ℂ)).re := by
      have habs := (Complex.abs_re_le_norm _).trans hchar_bound
      linarith [(abs_le.mp habs).1]
    -- Step 5: Combine everything and divide by H > 0
    have hshort :
        (∑ j ∈ Icc 1 N, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re -
        (∑ j ∈ Icc 1 M, (1 : DirichletCharacter ℂ r) (j : ZMod r) * (Λ j : ℂ)).re ≤
        (1 / 40 : ℝ) * (N : ℝ) :=
      (principal_psi_diff_le hMN).trans (h2 N hN73)
    have hH_ge : (N : ℝ) / 101 ≤ (H : ℝ) := by
      have h101 : N ≤ 101 * H := by
        have h10000 : 10000 ≤ N := le_trans (by decide : 10000 ≤ 2 ^ 73) hN73
        omega
      have h101r : (N : ℝ) ≤ 101 * (H : ℝ) := by exact_mod_cast h101
      linarith
    have hH_pos_r : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
    have hcomb :
        (H : ℝ) * (-(7 / 200 : ℝ) * (N : ℝ)) ≤
        (H : ℝ) * (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
          χ (a : ZMod r)⁻¹ * ∑ j ∈ Icc 1 N, χ (j : ZMod r) * (Λ j : ℂ)).re := by
      have hN_err : (N : ℝ) ^ 2 / 12500 ≤ (H : ℝ) * ((1 / 100 : ℝ) * (N : ℝ)) := by
        have hN_pos : (0 : ℝ) ≤ (N : ℝ) := by positivity
        nlinarith
      nlinarith
    have hfinal := le_of_mul_le_mul_left hcomb hH_pos_r
    refine hfinal.trans_eq ?_
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext χ; simp

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
