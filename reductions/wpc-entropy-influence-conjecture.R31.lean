import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Sharp Complex `MDE-1` Shift-Peeling Ceiling (`1.54 I` / `3.38 I`) & Quantitative Gross-LSI (`g''(q) ≤ -4/3`) (`R31`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the sharp
Shift-Peeling / `MDE` gap reduction `H2`, using `H1`'s unconditional `3.38 I(f)` complex
Shift-Peeling ceiling proved purely with finite sums (zero `MeasureTheory` and zero integrals)
in `R31.H1`:

* `H1` (**Exact Sharp Complex Shift-Peeling Ceiling `MDE-1` & Quantitative Gross-LSI Corollary**,
  proved unconditionally in `R31.H1`):
  - For every `q ∈ [0, 1]` with `s := 2 √(q - q^2)`:
    - `4/3 q^2 - 4 q ≤ negMulLog(1 + s) + negMulLog(1 - s)` (equivalently
      `ψ(2 √(q (1 - q))) ≤ 2 q - (2/3) q^2` from `g''(q) ≤ -4/3`),
    - `E_1(q) := h_2(2 q - 2 q^2) - (1/2) h_2(4 q - 4 q^2) ≤ 1.54 q`,
    - `M_1(q) := 2 h_2(q) - (1/2) h_2(4 q - 4 q^2) ≤ 3.38 q`.
  - For every `n : ℕ` and every `L^2`-unit complex function `f : (Fin n → Bool) → ℂ`
    (`E_x[‖f x‖^2] = 1`), writing `s_z(x) := f(x) · conj(f(x ∆ z))` and
    `I_i(f) := ∑_{S ∋ i} |f̂(S)|^2`:
    - `H(E_z[p_{s_z}]) ≤ E_z[H(s_z)] + ∑_i E_1(I_i(f))` (so `E_z(f) ≤ 1.54 I(f)`),
    - `2 H(f) ≤ E_z[H(s_z)] + ∑_i M_1(I_i(f))` (so `2 H(f) - E_z[H(s_z)] ≤ 3.38 I(f)`).
* `H2` (**Sharpened Shift-Peeling / `MDE` Reduction**):
  there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
  satisfies `E_z[H_full(f · f_z)] - H_full(f) ≤ C · totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
set `g x := (sgn (f x) : ℂ)` (an `L^2`-unit function with `P g S = fourier f S ^ 2` and
`P (g · star (g_z)) S = fourier (f ∆ f_z) S ^ 2`). Applying `H1`'s sharp complex Shift-Peeling
ceiling gives `2 H_full(f) ≤ E_z[H_full(f · f_z)] + ∑_i M_1(I_i(f)) ≤ E_z[H_full(f · f_z)] + 3.38 I(f)`.
Adding `H2`'s `E_z[H_full(f · f_z)] - H_full(f) ≤ C I(f)` yields `H_full(f) ≤ (C + 3.38) I(f)`,
and dividing by `log 2 > 0` proves `spectralEntropy f ≤ ((C + 3.38) / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R31

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped symmDiff

private lemma sgn_symmDiff (a b : Bool) : sgn (a ∆ b) = sgn a * sgn b := by
  have h : a ∆ b = xor a b := by cases a <;> cases b <;> decide
  rw [h]; cases a <;> cases b <;> norm_num [sgn]

private lemma fourier_sq_eq_complex {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
      (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2 = fourier f S ^ 2 := by
  have hsum : (∑ x : Fin n → Bool, (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)) =
      ((∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, hpow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]

private lemma avg_sgn_norm_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖(sgn (f x) : ℂ)‖ ^ 2 = 1 := by
  have h1 : ∀ x : Fin n → Bool, ‖(sgn (f x) : ℂ)‖ ^ 2 = 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    cases f x <;> norm_num [sgn]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

private lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have hprod : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) =
        if x = y then (2 : ℝ) ^ n else 0 := fun x y => by
    have h1 : ∀ S : Finset (Fin n),
        (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) = ∏ i ∈ S, (sgn (x i) * sgn (y i)) :=
      fun S => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    rw [show ∑ S : Finset (Fin n), ∏ i ∈ S, (sgn (x i) * sgn (y i)) =
        ∏ i : Fin n, (1 + sgn (x i) * sgn (y i)) by
      rw [Finset.prod_one_add, Finset.powerset_univ]]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl]
      have h2 : ∀ i : Fin n, 1 + sgn (x i) * sgn (x i) = 2 := fun i => by
        cases x i <;> norm_num [sgn]
      simp [h2]
    · rw [if_neg hxy]
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hxi : x i <;> cases hyi : y i <;> simp_all [sgn]
  have hexp : ∀ S : Finset (Fin n), fourier f S ^ 2 =
      ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) := fun S => by
    unfold S_wpc_entropy_influence_conjecture.fourier
    simp only [one_div, inv_pow, mul_pow]
    congr 1; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsw : ∑ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * ∑ S : Finset (Fin n),
          ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hsw]; simp_rw [hprod]
  have hdiag : ∀ x : Fin n → Bool,
      ∑ y : Fin n → Bool, sgn (f x) * sgn (f y) * (if x = y then (2 : ℝ) ^ n else 0) =
        (2 : ℝ) ^ n := fun x => by
    have hite : ∀ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * (if x = y then (2 : ℝ) ^ n else 0) =
          if y = x then (2 : ℝ) ^ n else 0 := fun y => by
      by_cases hyx : y = x
      · subst hyx; simp only [ite_true]; cases f y <;> norm_num [sgn]
      · simp [hyx, Ne.symm hyx]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

/-- **Hypothesis 1 (Exact Sharp Complex Shift-Peeling Ceiling `MDE-1` & Quantitative Gross-LSI
Corollary, proved unconditionally in `R31.H1`)**:
1. On `[0, 1]` with `s := 2 √(q - q^2)`: `4/3 q^2 - 4 q ≤ L(1 + s) + L(1 - s)` (from
   `g''(q) ≤ -4/3`), `E_1(q) ≤ 1.54 q`, and `M_1(q) ≤ 3.38 q`.
2. For every `L^2`-unit complex function `f : (Fin n → Bool) → ℂ`,
   `H(E_z[p_{s_z}]) ≤ E_z[H(s_z)] + ∑_i E_1(I_i(f))` and
   `2 H(f) ≤ E_z[H(s_z)] + ∑_i M_1(I_i(f))`. -/
def H1 : Prop :=
  let L := negMulLog
  let h q := L q + L (1 - q)
  let E q := h (2 * q - 2 * q ^ 2) - h (4 * q - 4 * q ^ 2) / 2
  let C q := 2 * h q - h (4 * q - 4 * q ^ 2) / 2
  (∀ q, 0 ≤ q → q ≤ 1 →
    let s := 2 * √(q - q ^ 2)
    4 / 3 * q ^ 2 - 4 * q ≤ L (1 + s) + L (1 - s) ∧ E q ≤ 1.54 * q ∧ C q ≤ 3.38 * q) ∧
  ∀ n (f : (Fin n → Bool) → ℂ),
    let A (g : (Fin n → Bool) → ℝ) := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
    let P (g : (Fin n → Bool) → ℂ) S := ‖(2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2
    let H g := ∑ S, L (P g S)
    A (‖f ·‖ ^ 2) = 1 →
    let s z := f * star ∘ f ∘ (· ∆ z)
    let j i := ∑ S with i ∈ S, P f S
    ∑ S, L (A fun z => P (s z) S) ≤ A (H ∘ s) + ∑ i, E (j i) ∧
    2 * H f ≤ A (H ∘ s) + ∑ i, C (j i)

/-- **Hypothesis 2 (Sharpened Shift-Peeling / `MDE` Reduction)**:
there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
satisfies `E_z[H_full(f · f_z)] - H_full(f) ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool,
      ∑ S : Finset (Fin n), negMulLog (fourier (f ∆ (f ∘ (· ∆ z))) S ^ 2) -
    ∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2) ≤
    C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(K + 3.38) / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : (K + 3.38) / log 2 * totalInfluence f * log 2 = (K + 3.38) * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  let g : (Fin n → Bool) → ℂ := fun x => ↑(sgn (f x))
  have hmde := h1.2 n g (avg_sgn_norm_sq f)
  have hHg : (∑ S : Finset (Fin n), negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
      g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2)) =
      ∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [g]; rw [fourier_sq_eq_complex]
  have hshift : ∀ z : Fin n → Bool,
      (∑ S : Finset (Fin n), negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        (g * star ∘ g ∘ (· ∆ z)) x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2)) =
      ∑ S : Finset (Fin n), negMulLog (fourier (f ∆ (f ∘ (· ∆ z))) S ^ 2) := fun z => by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hpt : ∀ x : Fin n → Bool,
        (g * star ∘ g ∘ (· ∆ z)) x = (sgn ((f ∆ (f ∘ (· ∆ z))) x) : ℂ) := fun x => by
      simp only [Pi.mul_apply, Function.comp_apply, g, Pi.symmDiff_apply, Complex.star_def,
        Complex.conj_ofReal, sgn_symmDiff, Complex.ofReal_mul]
    simp_rw [hpt, fourier_sq_eq_complex]
  have hji_eq : ∀ i : Fin n,
      (∑ S : Finset (Fin n) with i ∈ S,
        ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool, g x * ∏ j ∈ S, (sgn (x j) : ℂ)‖ ^ 2) =
      ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2 := fun i => by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [g]; rw [fourier_sq_eq_complex]
  have hsum_C : ∑ i : Fin n,
      (2 * (negMulLog (∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2) +
            negMulLog (1 - ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2)) -
        (negMulLog (4 * (∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2) -
            4 * (∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2) ^ 2) +
          negMulLog (1 - (4 * (∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2) -
            4 * (∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2) ^ 2))) / 2) ≤
      3.38 * totalInfluence f := by
    have htot : ∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2 =
        totalInfluence f := by
      unfold totalInfluence
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; simp
    rw [← htot, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1_le : ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2 ≤ 1 := by
      rw [← parseval_bool f]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _
    exact (h1.1 _ h0 h1_le).2.2
  have hmde2 := hmde.2
  dsimp only [Function.comp_apply] at hmde2
  simp_rw [hHg, hshift, hji_eq] at hmde2
  linarith [hK n f, hsum_C]

end OMA.R_wpc_entropy_influence_conjecture_R31
