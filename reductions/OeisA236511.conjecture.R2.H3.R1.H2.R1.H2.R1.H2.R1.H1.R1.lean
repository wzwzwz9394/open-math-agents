import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @Pampasgras
/- Reduction of OeisA236511.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.
For the 9 primes 271 <= r <= 750 with r % 30 = 1, expresses 4*(r-1)*psi(N; 5*r, c)
via Dirichlet character orthogonality mod 5*r, bounds the principal character term by
psi(N), and partitions the non-principal characters by exact conductor d in {5, r, 5*r}
using DirichletCharacter.changeLevel and DirichletCharacter.factorsThrough_gcd.
Proves unconditionally that replacing imprimitive characters of conductor 5 or r by
their primitive characters changes each sum by at most log N (total error at most
(r + 3) * log N <= (1/1000) * N), splitting the (12/100)*N budget into three
independent primitive-character upper bounds:
  H1: fixed modulus 5 (conductor 5, only 3 characters, independent of r and c)
  H2: prime modulus r (conductor r, 9 primes 271 <= r <= 750, all non-principal primitive)
  H3: primitive characters of exact conductor 5*r (DirichletCharacter.IsPrimitive). -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

private theorem log_two_le_seven_tenths : Real.log 2 ≤ (7 / 10 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.exp (7 / 10 : ℝ) ^ 10 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2 : ℝ) ^ 10 < Real.exp 1 ^ 7 := by
    have hpow : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 10 < (2.7182818283 : ℝ) ^ 7 by norm_num]
  by_contra hlt
  push Not at hlt
  have h4 : Real.exp (7 / 10 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hlt.le 10
  linarith

private theorem sum_log_prime_powers_le (p N : ℕ) (hp : p.Prime) (hN : 1 ≤ N) :
    ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Real.log_pow]
  have hle : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N := pow_pos hp_pos _
  exact Real.log_le_log hpos (by exact_mod_cast hle)

private theorem dvd_five_mul_prime {r d : ℕ} (hr : r.Prime) (hd : d ∣ 5 * r) :
    d = 1 ∨ d = 5 ∨ d = r ∨ d = 5 * r := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hr).mp hb with rfl | rfl <;> simp

private theorem factorsThrough_of_conductor_eq {m d : ℕ} {χ : DirichletCharacter ℂ m}
    (h : χ.conductor = d) : χ.FactorsThrough d := h ▸ χ.factorsThrough_conductor

private theorem totient_five_mul {r : ℕ} (hr : r.Prime) (hr30 : r % 30 = 1) :
    (5 * r).totient = 4 * (r - 1) := by
  have hr2 := hr.two_le
  have hcop : Nat.Coprime 5 r := (Nat.coprime_of_lt_prime (by decide) (by omega) hr).symm
  rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime hr]

private theorem principal_term_re_le (m N : ℕ) (c : ZMod m) (hc : IsUnit c) :
    (((1 : DirichletCharacter ℂ m) c⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ m) n *
        (ArithmeticFunction.vonMangoldt n : ℂ))).re ≤
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
  have hcinv : IsUnit c⁻¹ := isUnit_iff_exists_inv.mpr ⟨c, (mul_comm c⁻¹ c).trans (ZMod.mul_inv_of_unit c hc)⟩
  rw [MulChar.one_apply hcinv, one_mul, Complex.re_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  by_cases hu : IsUnit (n : ZMod m)
  · rw [MulChar.one_apply hu, Complex.one_re, one_mul]
  · rw [MulChar.map_nonunit _ hu, Complex.zero_re, zero_mul]
    exact ArithmeticFunction.vonMangoldt_nonneg

private theorem changeLevel_inv_eq {d m c : ℕ} [NeZero m] [NeZero d] (hm : d ∣ m)
    (hc : Nat.Coprime c m) (χ₀ : DirichletCharacter ℂ d) :
    (DirichletCharacter.changeLevel hm χ₀) (c : ZMod m)⁻¹ = χ₀ (c : ZMod d)⁻¹ := by
  have hcd : Nat.Coprime c d := hc.coprime_dvd_right hm
  have hum : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hc
  have hud : IsUnit (c : ZMod d) := (ZMod.isUnit_iff_coprime c d).mpr hcd
  have hm_eq : (DirichletCharacter.changeLevel hm χ₀) (c : ZMod m) = χ₀ (c : ZMod d) := by
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hm (ZMod.unitOfCoprime c hc)
    simpa [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hm] using h
  have hcm : (DirichletCharacter.changeLevel hm χ₀) (c : ZMod m) ≠ 0 := by
    rw [hm_eq]
    have hnorm : ‖χ₀ (c : ZMod d)‖ = 1 := by
      simpa using χ₀.unit_norm_eq_one hud.unit
    intro hz
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hmul_m : (DirichletCharacter.changeLevel hm χ₀) (c : ZMod m) *
      (DirichletCharacter.changeLevel hm χ₀) (c : ZMod m)⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hum, map_one]
  have hmul_d : χ₀ (c : ZMod d) * χ₀ (c : ZMod d)⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hud, map_one]
  apply mul_left_cancel₀ hcm
  rw [hmul_m, hm_eq, hmul_d]

private theorem changeLevel_psi_diff_le {d q m c N : ℕ}
    (hd : d.Prime) (hq : q.Prime) (hm_eq : m = d * q) (hm : d ∣ m) (hN : 1 ≤ N)
    (hc_cop : Nat.Coprime c m) (χ₀ : DirichletCharacter ℂ d) :
    ‖(DirichletCharacter.changeLevel hm χ₀) (c : ZMod m)⁻¹ *
        (∑ n ∈ Finset.Icc 1 N, (DirichletCharacter.changeLevel hm χ₀) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)) -
      χ₀ (c : ZMod d)⁻¹ *
        (∑ n ∈ Finset.Icc 1 N, χ₀ n * (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤
      Real.log (N : ℝ) := by
  have : NeZero m := ⟨by rw [hm_eq]; exact mul_ne_zero hd.ne_zero hq.ne_zero⟩
  have : NeZero d := ⟨hd.ne_zero⟩
  rw [changeLevel_inv_eq hm hc_cop χ₀, ← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
  have hcinv_norm : ‖χ₀ (c : ZMod d)⁻¹‖ ≤ 1 := χ₀.norm_le_one _
  have hsum_bound : ‖∑ n ∈ Finset.Icc 1 N,
      ((DirichletCharacter.changeLevel hm χ₀) n * (ArithmeticFunction.vonMangoldt n : ℂ) -
        χ₀ n * (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤ Real.log (N : ℝ) := by
    have hstep1 : ‖∑ n ∈ Finset.Icc 1 N,
        ((DirichletCharacter.changeLevel hm χ₀) n * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ₀ n * (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤
        ∑ n ∈ Finset.Icc 1 N,
          ‖((DirichletCharacter.changeLevel hm χ₀) n - χ₀ n) *
            (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
      calc ‖∑ n ∈ Finset.Icc 1 N,
            ((DirichletCharacter.changeLevel hm χ₀) n * (ArithmeticFunction.vonMangoldt n : ℂ) -
              χ₀ n * (ArithmeticFunction.vonMangoldt n : ℂ))‖
          = ‖∑ n ∈ Finset.Icc 1 N,
              ((DirichletCharacter.changeLevel hm χ₀) n - χ₀ n) *
                (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
            congr 1; apply Finset.sum_congr rfl; intro n _; ring
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
              ‖((DirichletCharacter.changeLevel hm χ₀) n - χ₀ n) *
                (ArithmeticFunction.vonMangoldt n : ℂ)‖ := norm_sum_le _ _
    set Sq := (Finset.Icc 1 (Nat.log q N)).image (fun k => q ^ k)
    have hstep2 : ∑ n ∈ Finset.Icc 1 N,
          ‖((DirichletCharacter.changeLevel hm χ₀) n - χ₀ n) *
            (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => q ∣ n ∧ IsPrimePow n),
          ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      by_cases hpp : IsPrimePow n
      · by_cases hqn : q ∣ n
        · rw [if_pos ⟨hqn, hpp⟩]
          have hnu : ¬ IsUnit (n : ZMod m) := by
            rw [ZMod.isUnit_iff_coprime, hm_eq]
            intro hcop
            have hqcop : Nat.Coprime n q := hcop.coprime_dvd_right (dvd_mul_left q d)
            exact hq.not_dvd_one (hqcop ▸ Nat.dvd_gcd hqn (dvd_refl q))
          rw [MulChar.map_nonunit _ hnu, zero_sub, norm_neg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ₀.norm_le_one _)
        · rw [if_neg (fun h => hqn h.1)]
          by_cases hdn : d ∣ n
          · have hnu_m : ¬ IsUnit (n : ZMod m) := by
              rw [ZMod.isUnit_iff_coprime]
              intro hcop
              have hdcop : Nat.Coprime n d := hcop.coprime_dvd_right hm
              exact hd.not_dvd_one (hdcop ▸ Nat.dvd_gcd hdn (dvd_refl d))
            have hnu_d : ¬ IsUnit (n : ZMod d) := by
              rw [ZMod.isUnit_iff_coprime]
              intro hcop
              exact hd.not_dvd_one (hcop ▸ Nat.dvd_gcd hdn (dvd_refl d))
            rw [MulChar.map_nonunit _ hnu_m, MulChar.map_nonunit _ hnu_d, sub_self, norm_zero, zero_mul]
          · have hcop_m : Nat.Coprime n m := by
              rw [hm_eq]
              exact (hd.coprime_iff_not_dvd.mpr hdn).symm.mul_right
                (hq.coprime_iff_not_dvd.mpr hqn).symm
            have heq := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hm (ZMod.unitOfCoprime n hcop_m)
            have heq' : (DirichletCharacter.changeLevel hm χ₀) (n : ZMod m) = χ₀ (n : ZMod d) := by
              simpa [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hm] using heq
            rw [heq', sub_self, norm_zero, zero_mul]
      · rw [if_neg (fun h => hpp h.2), ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
    have hsub : (Finset.Icc 1 N).filter (fun n => q ∣ n ∧ IsPrimePow n) ⊆ Sq := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨_, hnN⟩, hqn, hpp⟩ := hn
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqn
      have hpq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst hpq
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hq.one_lt hnN⟩, rfl⟩
    have hstep3 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => q ∣ n ∧ IsPrimePow n),
          ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
      have hinj : Set.InjOn (fun k => q ^ k) (Finset.Icc 1 (Nat.log q N)) :=
        fun a _ b _ h => Nat.pow_right_injective hq.two_le h
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => q ∣ n ∧ IsPrimePow n),
            ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ Sq, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n)
              hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = ∑ k ∈ Finset.Icc 1 (Nat.log q N), ArithmeticFunction.vonMangoldt (q ^ k) :=
            Finset.sum_image hinj
        _ = ∑ _k ∈ Finset.Icc 1 (Nat.log q N), Real.log (q : ℝ) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
                ArithmeticFunction.vonMangoldt_apply_prime hq]
        _ ≤ Real.log (N : ℝ) := sum_log_prime_powers_le q N hq hN
    linarith
  calc ‖χ₀ (c : ZMod d)⁻¹‖ *
        ‖∑ n ∈ Finset.Icc 1 N,
          ((DirichletCharacter.changeLevel hm χ₀) n * (ArithmeticFunction.vonMangoldt n : ℂ) -
            χ₀ n * (ArithmeticFunction.vonMangoldt n : ℂ))‖
      ≤ 1 * Real.log (N : ℝ) :=
        mul_le_mul hcinv_norm hsum_bound (norm_nonneg _) zero_le_one
    _ = Real.log (N : ℝ) := one_mul _

private theorem exp_error_margin_small (k : ℕ) (hk : 27 ≤ k) :
    700 * (10 * k + 4) * 7 * (k + 4) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 700 * (10 * (m + 1) + 4) * 7 * (m + 5) ≤
        2 * (700 * (10 * m + 4) * 7 * (m + 4)) := by nlinarith
    calc 700 * (10 * (m + 1) + 4) * 7 * (m + 5)
        ≤ 2 * (700 * (10 * m + 4) * 7 * (m + 4)) := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

/-- Fixed modulus 5 non-principal Dirichlet character sum upper bound (independent of r and c). -/
def H1 : Prop := ∀ N : ℕ, 2 ^ 24 ≤ N →
  (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
    χ (3 : ZMod 5)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
    (9 / 1000 : ℝ) * N

/-- Prime modulus r non-principal (hence primitive) Dirichlet character sum upper bound for 271 <= r <= 750. -/
def H2 : Prop := ∀ r : ℕ, 271 ≤ r → r ≤ 750 → r.Prime → r % 30 = 1 →
  ∀ a : ℕ, 0 < a → a < r →
  ∀ N : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ N → N ≤ 14 * 2 ^ ((r + 8) / 10) →
    (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
      χ (a : ZMod r)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
      (4 / 100 : ℝ) * N

/-- Primitive Dirichlet character sum upper bound for exact conductor 5*r with 271 <= r <= 750. -/
def H3 : Prop := ∀ r : ℕ, 271 ≤ r → r ≤ 750 → r.Prime → r % 30 = 1 →
  ∀ c : ℕ, c < 5 * r → c % 5 = 3 → 0 < c % r →
  ∀ N : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ N → N ≤ 14 * 2 ^ ((r + 8) / 10) →
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (5 * r))).filter
        DirichletCharacter.IsPrimitive,
      χ (c : ZMod (5 * r))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
      (7 / 100 : ℝ) * N

theorem main : H1 → H2 → H3 → OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 r hr271 hr750 hr hr30 c hclt hc5 hcr N hNlo hNhi
  have h5p : Nat.Prime 5 := by decide
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hphi : (5 * r).totient = 4 * (r - 1) := totient_five_mul hr hr30
  have hcop5r : Nat.Coprime 5 r := (Nat.coprime_of_lt_prime (by decide) (by omega) hr).symm
  have hc_cop : Nat.Coprime c (5 * r) := by
    have h5 : Nat.Coprime c 5 := by
      rw [Nat.coprime_comm]
      exact (h5p.coprime_iff_not_dvd).mpr (by omega)
    have hr' : Nat.Coprime c r := by
      rw [Nat.coprime_comm]
      exact hr.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
    exact h5.mul_right hr'
  have hc_unit : IsUnit (c : ZMod (5 * r)) := (ZMod.isUnit_iff_coprime c (5 * r)).mpr hc_cop
  set k := (r + 8) / 10
  have hk27 : 27 ≤ k := by omega
  have h2k27 : 2 ^ 27 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk27
  have hN24 : 2 ^ 24 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  -- Character orthogonality mod 5*r
  let F : DirichletCharacter ℂ (5 * r) → ℂ := fun χ =>
    χ (c : ZMod (5 * r))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  have horth : ((5 * r).totient : ℝ) *
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n =
      (∑ χ : DirichletCharacter ℂ (5 * r), F χ).re := by
    have hC : ((5 * r).totient : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
          (ArithmeticFunction.vonMangoldt n : ℂ) =
        ∑ χ : DirichletCharacter ℂ (5 * r), F χ := by
      calc ((5 * r).totient : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              (ArithmeticFunction.vonMangoldt n : ℂ)
          = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              ((5 * r).totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
            rw [Finset.mul_sum]
        _ = ∑ n ∈ Finset.Icc 1 N,
              (if (c : ZMod (5 * r)) = (n : ZMod (5 * r)) then ((5 * r).totient : ℂ) else 0) *
                (ArithmeticFunction.vonMangoldt n : ℂ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro n _
            have hiff : n % (5 * r) = c ↔ (c : ZMod (5 * r)) = (n : ZMod (5 * r)) := by
              rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hclt, eq_comm]
            by_cases h1' : n % (5 * r) = c
            · rw [if_pos h1', if_pos (hiff.mp h1')]
            · rw [if_neg h1', if_neg (mt hiff.mpr h1'), zero_mul]
        _ = ∑ n ∈ Finset.Icc 1 N,
              (∑ χ : DirichletCharacter ℂ (5 * r), χ (c : ZMod (5 * r))⁻¹ * χ n) *
                (ArithmeticFunction.vonMangoldt n : ℂ) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc_unit (n : ZMod (5 * r))]
        _ = ∑ n ∈ Finset.Icc 1 N,
              ∑ χ : DirichletCharacter ℂ (5 * r),
                χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro χ _
            ring
        _ = ∑ χ : DirichletCharacter ℂ (5 * r),
              ∑ n ∈ Finset.Icc 1 N,
                χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
            Finset.sum_comm
        _ = ∑ χ : DirichletCharacter ℂ (5 * r), F χ := by
            apply Finset.sum_congr rfl
            intro χ _
            dsimp only [F]
            rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [← hre]
    simp [Complex.mul_re, Complex.re_sum]
  -- Partition {1}ᶜ by exact conductor d ∈ {5, r, 5*r}
  set C5 : Finset (DirichletCharacter ℂ (5 * r)) :=
    Finset.univ.filter (fun χ => χ.conductor = 5)
  set Cr : Finset (DirichletCharacter ℂ (5 * r)) :=
    Finset.univ.filter (fun χ => χ.conductor = r)
  set Cprim : Finset (DirichletCharacter ℂ (5 * r)) :=
    Finset.univ.filter DirichletCharacter.IsPrimitive
  have hdisj5r : Disjoint C5 Cr := by
    rw [Finset.disjoint_filter]; intro χ _ h5 hr'; omega
  have hdisj5p : Disjoint C5 Cprim := by
    rw [Finset.disjoint_filter]; intro χ _ h5 hp
    rw [DirichletCharacter.isPrimitive_def] at hp; omega
  have hdisjrp : Disjoint Cr Cprim := by
    rw [Finset.disjoint_filter]; intro χ _ hr' hp
    rw [DirichletCharacter.isPrimitive_def] at hp; omega
  have hunion : ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))) = (C5 ∪ Cr) ∪ Cprim := by
    ext χ
    simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, C5, Cr, Cprim, DirichletCharacter.isPrimitive_def]
    constructor
    · intro hne
      have hc1 : χ.conductor ≠ 1 := fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      rcases dvd_five_mul_prime hr χ.conductor_dvd_level with h | h | h | h
      · exact absurd h hc1
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · intro h heq
      have hc1 : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
      rcases h with (h | h) | h <;> omega
  have hC5_eq : C5 = ({1}ᶜ : Finset (DirichletCharacter ℂ 5)).image
      (DirichletCharacter.changeLevel (dvd_mul_right 5 r)) := by
    ext χ
    simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro hcond
      have hft : χ.FactorsThrough 5 := factorsThrough_of_conductor_eq hcond
      obtain ⟨_, χ₅, rfl⟩ := hft
      refine ⟨χ₅, ?_, rfl⟩
      intro h1'
      rw [h1', DirichletCharacter.changeLevel_one, DirichletCharacter.conductor_one] at hcond
      omega
    · rintro ⟨χ₅, hne5, rfl⟩
      set χ' := DirichletCharacter.changeLevel (dvd_mul_right 5 r) χ₅
      have hne : χ' ≠ 1 := fun h => hne5 ((DirichletCharacter.changeLevel_eq_one_iff _).mp h)
      have hc1 : χ'.conductor ≠ 1 :=
        fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      have hle5 : χ'.conductor ≤ 5 :=
        Nat.sInf_le (DirichletCharacter.changeLevel_factorsThrough χ₅ (dvd_mul_right 5 r))
      rcases dvd_five_mul_prime hr χ'.conductor_dvd_level with h | h | h | h <;> omega
  have hCr_eq : Cr = ({1}ᶜ : Finset (DirichletCharacter ℂ r)).image
      (DirichletCharacter.changeLevel (dvd_mul_left r 5)) := by
    ext χ
    simp only [Cr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro hcond
      have hft : χ.FactorsThrough r := factorsThrough_of_conductor_eq hcond
      obtain ⟨_, χᵣ, rfl⟩ := hft
      refine ⟨χᵣ, ?_, rfl⟩
      intro h1'
      rw [h1', DirichletCharacter.changeLevel_one, DirichletCharacter.conductor_one] at hcond
      omega
    · rintro ⟨χᵣ, hner, rfl⟩
      set χ' := DirichletCharacter.changeLevel (dvd_mul_left r 5) χᵣ
      have hne : χ' ≠ 1 := fun h => hner ((DirichletCharacter.changeLevel_eq_one_iff _).mp h)
      have hc1 : χ'.conductor ≠ 1 :=
        fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
      have hler : χ'.conductor ≤ r :=
        Nat.sInf_le (DirichletCharacter.changeLevel_factorsThrough χᵣ (dvd_mul_left r 5))
      have hc5' : χ'.conductor ≠ 5 := by
        intro hc5eq
        have hft5 : χ'.FactorsThrough 5 := factorsThrough_of_conductor_eq hc5eq
        obtain ⟨_, χ₅, hEq⟩ := hft5
        have hgcd := DirichletCharacter.factorsThrough_gcd χ₅ χᵣ hEq.symm
        rw [hcop5r.gcd_eq_one, DirichletCharacter.factorsThrough_one_iff] at hgcd
        rw [hgcd, DirichletCharacter.changeLevel_one] at hEq
        exact hne hEq
      rcases dvd_five_mul_prime hr χ'.conductor_dvd_level with h | h | h | h <;> omega
  have hsum_split : (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))), F χ).re =
      (∑ χ ∈ C5, F χ).re + (∑ χ ∈ Cr, F χ).re + (∑ χ ∈ Cprim, F χ).re := by
    rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj5p, hdisjrp⟩),
      Finset.sum_union hdisj5r, Complex.add_re, Complex.add_re]
  -- Upper bound on C5 via H1 + imprimitive error
  have hC5_le : (∑ χ ∈ C5, F χ).re ≤ (9 / 1000 : ℝ) * N + 4 * Real.log (N : ℝ) := by
    rw [hC5_eq, Finset.sum_image (fun _ _ _ _ h => DirichletCharacter.changeLevel_injective _ h)]
    have hc5_cast : (c : ZMod 5) = (3 : ZMod 5) := by
      change (c : ZMod 5) = ((3 : ℕ) : ZMod 5)
      rw [ZMod.natCast_eq_natCast_iff']; simpa using hc5
    let G5 : DirichletCharacter ℂ 5 → ℂ := fun χ₅ =>
      χ₅ (c : ZMod 5)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ₅ n * (ArithmeticFunction.vonMangoldt n : ℂ)
    have hdiff5 : ‖∑ χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
        (F (DirichletCharacter.changeLevel (dvd_mul_right 5 r) χ₅) - G5 χ₅)‖ ≤
        4 * Real.log (N : ℝ) := by
      have hcard5 : ({1}ᶜ : Finset (DirichletCharacter ℂ 5)).card ≤ 4 := by
        calc ({1}ᶜ : Finset (DirichletCharacter ℂ 5)).card
            ≤ Fintype.card (DirichletCharacter ℂ 5) := Finset.card_le_univ _
          _ = Nat.card (DirichletCharacter ℂ 5) := (Nat.card_eq_fintype_card).symm
          _ = (5 : ℕ).totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 5
          _ = 4 := by decide
      calc ‖∑ χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
            (F (DirichletCharacter.changeLevel (dvd_mul_right 5 r) χ₅) - G5 χ₅)‖
          ≤ ∑ χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
              ‖F (DirichletCharacter.changeLevel (dvd_mul_right 5 r) χ₅) - G5 χ₅‖ := norm_sum_le _ _
        _ ≤ ∑ _χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)), Real.log (N : ℝ) := by
            apply Finset.sum_le_sum
            intro χ₅ _
            exact changeLevel_psi_diff_le h5p hr rfl (dvd_mul_right 5 r) hN1 hc_cop χ₅
        _ = (({1}ᶜ : Finset (DirichletCharacter ℂ 5)).card : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * Real.log (N : ℝ) := by
            have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
            have hcast : (({1}ᶜ : Finset (DirichletCharacter ℂ 5)).card : ℝ) ≤ 4 := by exact_mod_cast hcard5
            exact mul_le_mul_of_nonneg_right hcast hlog0
    have hre_diff : |(∑ χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
        F (DirichletCharacter.changeLevel (dvd_mul_right 5 r) χ₅)).re -
        (∑ χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)), G5 χ₅).re| ≤ 4 * Real.log (N : ℝ) := by
      rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
      exact (Complex.abs_re_le_norm _).trans hdiff5
    have hG5_le : (∑ χ₅ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)), G5 χ₅).re ≤ (9 / 1000 : ℝ) * N := by
      have hh1 := h1 N hN24
      simp only [G5, hc5_cast]
      convert hh1
    linarith [(abs_le.mp hre_diff).2]
  -- Upper bound on Cr via H2 + imprimitive error
  have hCr_le : (∑ χ ∈ Cr, F χ).re ≤ (4 / 100 : ℝ) * N + ((r - 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
    rw [hCr_eq, Finset.sum_image (fun _ _ _ _ h => DirichletCharacter.changeLevel_injective _ h)]
    have hcr_cast : (c : ZMod r) = ((c % r : ℕ) : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff']; simp
    let Gr : DirichletCharacter ℂ r → ℂ := fun χᵣ =>
      χᵣ (c : ZMod r)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χᵣ n * (ArithmeticFunction.vonMangoldt n : ℂ)
    have hdiffr : ‖∑ χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
        (F (DirichletCharacter.changeLevel (dvd_mul_left r 5) χᵣ) - Gr χᵣ)‖ ≤
        ((r - 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
      have hcardr : ({1}ᶜ : Finset (DirichletCharacter ℂ r)).card ≤ r - 1 := by
        calc ({1}ᶜ : Finset (DirichletCharacter ℂ r)).card
            ≤ Fintype.card (DirichletCharacter ℂ r) := Finset.card_le_univ _
          _ = Nat.card (DirichletCharacter ℂ r) := (Nat.card_eq_fintype_card).symm
          _ = r.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
          _ = r - 1 := Nat.totient_prime hr
      calc ‖∑ χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
            (F (DirichletCharacter.changeLevel (dvd_mul_left r 5) χᵣ) - Gr χᵣ)‖
          ≤ ∑ χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
              ‖F (DirichletCharacter.changeLevel (dvd_mul_left r 5) χᵣ) - Gr χᵣ‖ := norm_sum_le _ _
        _ ≤ ∑ _χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)), Real.log (N : ℝ) := by
            apply Finset.sum_le_sum
            intro χᵣ _
            exact changeLevel_psi_diff_le hr h5p (mul_comm 5 r) (dvd_mul_left r 5) hN1 hc_cop χᵣ
        _ = (({1}ᶜ : Finset (DirichletCharacter ℂ r)).card : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((r - 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
            have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
            have hcast : (({1}ᶜ : Finset (DirichletCharacter ℂ r)).card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
              exact_mod_cast hcardr
            exact mul_le_mul_of_nonneg_right hcast hlog0
    have hre_diff : |(∑ χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)),
        F (DirichletCharacter.changeLevel (dvd_mul_left r 5) χᵣ)).re -
        (∑ χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)), Gr χᵣ).re| ≤
        ((r - 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
      rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
      exact (Complex.abs_re_le_norm _).trans hdiffr
    have hGr_le : (∑ χᵣ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ r)), Gr χᵣ).re ≤ (4 / 100 : ℝ) * N := by
      have hh2 := h2 r hr271 hr750 hr hr30 (c % r) hcr (Nat.mod_lt c hr.pos) N hNlo hNhi
      simp only [Gr, hcr_cast]
      convert hh2
    linarith [(abs_le.mp hre_diff).2]
  -- Upper bound on Cprim via H3
  have hCprim_le : (∑ χ ∈ Cprim, F χ).re ≤ (7 / 100 : ℝ) * N := by
    have hh3 := h3 r hr271 hr750 hr hr30 c hclt hc5 hcr N hNlo hNhi
    convert hh3
  -- Bound total imprimitive error (r + 3) * log N <= (1 / 1000) * N
  have herr : (4 + ((r - 1 : ℕ) : ℝ)) * Real.log (N : ℝ) ≤ (1 / 1000 : ℝ) * N := by
    have hlogN_le : Real.log (N : ℝ) ≤ (7 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ) := by
      have hNlt : N < 2 ^ (k + 4) := by
        have : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
        omega
      calc Real.log (N : ℝ) ≤ Real.log ((2 ^ (k + 4) : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hNlt.le)
        _ = ((k + 4 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ ((k + 4 : ℕ) : ℝ) * (7 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left log_two_le_seven_tenths (Nat.cast_nonneg _)
        _ = (7 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ) := mul_comm _ _
    have hnat_bound : 100 * (4 + (r - 1)) * 7 * (k + 4) ≤ N := by
      have hrk : 4 + (r - 1) ≤ 10 * k + 4 := by omega
      have h7N : 2 ^ k ≤ 7 * N := by omega
      have hexp := exp_error_margin_small k hk27
      have hmul : 700 * (4 + (r - 1)) * 7 * (k + 4) ≤ 700 * (10 * k + 4) * 7 * (k + 4) := by
        have h1' : 700 * (4 + (r - 1)) ≤ 700 * (10 * k + 4) := Nat.mul_le_mul_left 700 hrk
        exact Nat.mul_le_mul_right (k + 4) (Nat.mul_le_mul_right 7 h1')
      have hij : 7 * (100 * (4 + (r - 1)) * 7 * (k + 4)) = 700 * (4 + (r - 1)) * 7 * (k + 4) := by ring
      omega
    have hreal_bound : ((100 * (4 + (r - 1)) * 7 * (k + 4) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hnat_bound
    calc (4 + ((r - 1 : ℕ) : ℝ)) * Real.log (N : ℝ)
        ≤ (4 + ((r - 1 : ℕ) : ℝ)) * ((7 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogN_le (by positivity)
      _ = (1 / 1000 : ℝ) * ((100 * (4 + (r - 1)) * 7 * (k + 4) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (1 / 1000 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hreal_bound (by norm_num)
  -- Combine orthogonality + principal term + non-principal conductor split
  have hphi_cast : ((5 * r).totient : ℝ) = ((4 * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hphi
  rw [hphi_cast, Fintype.sum_eq_add_sum_compl 1, Complex.add_re] at horth
  have hprin := principal_term_re_le (5 * r) N (c : ZMod (5 * r)) hc_unit
  have hnonp_le : (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))), F χ).re ≤ (12 / 100 : ℝ) * N := by
    rw [hsum_split]
    linarith
  have hnonp_le' : (∑ i ∈ ({1} : Finset (DirichletCharacter ℂ (5 * r)))ᶜ, F i).re ≤ (12 / 100 : ℝ) * N := by
    convert hnonp_le
  linarith

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
