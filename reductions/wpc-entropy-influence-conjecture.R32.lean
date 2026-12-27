import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Real Disk `20 M^2`, Sharpened Discrete-Only `S^1` Polar–Mehler (`≤ 21 I` / `22 I`), 6-Line `{0} ∪ S^1` Disk Bridge, & `{0} ∪ S^1` / `{-1, 0, +1}` Polar–Mehler (`≤ 35 I` / `29 I`) (`R32`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the universal
`S^1` Discrete Master Squaring Factorial-Quotient remainder bound `H2`, using `H1`'s unconditional
Phase-63 pure finite-sum Polar–Mehler and `{0} ∪ S^1` Disk Bridge package proved in `R32.H1` (with
zero `MeasureTheory` and zero integrals):

* `H1` (**Sharpened Discrete-Only Polar–Mehler & 6-Line `{0} ∪ S^1` Disk Bridge Package**, proved
  unconditionally in `R32.H1`):
  1. **Real disk `20 ‖f‖^2` energy squaring (`2B.1`)**:
     for every real-valued `f : (Fin n → Bool) → ℂ` (`im ∘ f = 0`),
     `∑ S, |S|^2 P(f^2, S) ≤ 20 ‖f‖^2 ∑ S, |S|^2 P(f, S)`.
  2. **Sharpened discrete-only `S^1` Polar–Mehler (`3A`)**:
     for every `S^1`-valued `f : (Fin n → Bool) → ℂ` (`∀ x, ‖f x‖ = 1`),
     `∑ S, |S| log(|S| + 1) (P(f^2, S) / 4 - P(f, S)) ≤ 21 I(f)` and
     `∑ S, log(|S|!) (P(f^2, S) / 4 - P(f, S)) ≤ 22 I(f)`.
  3. **6-line universal `{0} ∪ S^1` lazy-walk disk bridge (`2A`) & pure `O(I)` Polar–Mehler
     (`2B.3`)**:
     for every `{0} ∪ S^1`-valued `f : (Fin n → Bool) → ℂ` (`∀ x, f x = 0 ∨ ‖f x‖ = 1`), writing
     `Q g x := (3 g x + ∑ j, g (F x j) / n) / 4`, `D g x := ∑ j, ‖g x - g (F x j)‖^2`, and
     `w x := 1 - ‖f x‖`:
     - exact `L^1` boundary identity `∑ x, |n w x - ∑ j, w (F x j)| = 2 ∑ x, w x D f x`,
     - discrete lazy-walk bridge `∑_{r=1}^{2n} A(‖Q^r w‖ D(Q^r f) - w D f) / r ≤ 8 √2 I(f)`,
     - pure `O(I)` `{0} ∪ S^1` Polar–Mehler `M(f) ≤ 35 I(f)`,
     - real `{-1, 0, +1}` Polar–Mehler `im ∘ f = 0 → M(f) ≤ 29 I(f)`.
* `H2` (**Universal `S^1` Discrete Master Squaring Factorial-Quotient Reduction**):
  there exists a universal constant `C` such that every `S^1`-valued `g : (Fin n → Bool) → ℂ`
  (`∀ x, ‖g x‖ = 1`) satisfies
  `(H(g) - H(g^2) / 4) - ∑ S, log(|S|!) (P(g^2, S) / 4 - P(g, S)) ≤ C · I(g)`.

## Proof outline
Given `H1` and `H2` (with constant `C`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
set `g x := (sgn (f x) : ℂ)`. Then `‖g x‖ = 1` for all `x` and `g ^ 2 = 1`, so `P (g ^ 2) ∅ = 1`
and `P (g ^ 2) S = 0` for every `S ≠ ∅`, whence `H (g ^ 2) = 0`. Combining `H2` with `H1`'s
factorial Polar–Mehler bound `∑ S, log(|S|!) (P(g^2, S) / 4 - P(g, S)) ≤ 22 I(g)` gives
`H(g) ≤ (C + 22) I(g)`. Since `P g S = fourier f S ^ 2`, dividing by `log 2 > 0` yields
`spectralEntropy f ≤ ((C + 22) / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R32

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open Complex (im)
open scoped Nat

private lemma fourier_sq_eq_complex {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
      (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2 = fourier f S ^ 2 := by
  have hsum : (∑ x : Fin n → Bool, (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)) =
      ((∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, hpow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]

private lemma norm_sgn_eq_one {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ‖(sgn (f x) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  cases f x <;> norm_num [sgn]

private lemma sgn_sq_eq_one {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ((fun y => (sgn (f y) : ℂ)) ^ 2) x = 1 := by
  simp only [Pi.pow_apply]
  norm_cast
  cases f x <;> norm_num [sgn]

private lemma sum_chi_eq_zero_of_ne_empty {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ ∅) :
    ∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (x i) : ℂ) = 0 := by
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x j (!(x j))
  have hflip_invol : Function.Involutive flip := fun x => by
    ext i; by_cases hi : i = j <;> simp [flip, hi]
  have hneg : ∀ x : Fin n → Bool,
      ∏ i ∈ S, (sgn (flip x i) : ℂ) = -(∏ i ∈ S, (sgn (x i) : ℂ)) := fun x => by
    rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj]
    have hj_val : (sgn (flip x j) : ℂ) = -(sgn (x j) : ℂ) := by
      simp only [flip, Function.update_self]
      cases x j <;> norm_num [sgn]
    have hrest : ∏ i ∈ S.erase j, (sgn (flip x i) : ℂ) = ∏ i ∈ S.erase j, (sgn (x i) : ℂ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [flip, (Finset.mem_erase.mp hi).1]
    rw [hj_val, hrest, neg_mul]
  have hsum_eq : ∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (flip x i) : ℂ) =
      ∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (x i) : ℂ) :=
    Equiv.sum_comp hflip_invol.toPerm (fun x => ∏ i ∈ S, (sgn (x i) : ℂ))
  have hsum_neg : ∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (flip x i) : ℂ) =
      -(∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (x i) : ℂ)) := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  have heq : ∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (x i) : ℂ) =
      -(∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (x i) : ℂ)) := hsum_eq.symm.trans hsum_neg
  have hdouble : (2 : ℂ) * ∑ x : Fin n → Bool, ∏ i ∈ S, (sgn (x i) : ℂ) = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr heq
  exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)

private lemma entropy_one_eq_zero {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n),
      negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        ((fun y => (sgn (f y) : ℂ)) ^ 2) x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2) = 0 := by
  refine Finset.sum_eq_zero fun S _ => ?_
  have hsq : ∀ x : Fin n → Bool,
      ((fun y => (sgn (f y) : ℂ)) ^ 2) x * ∏ i ∈ S, (sgn (x i) : ℂ) =
        ∏ i ∈ S, (sgn (x i) : ℂ) := fun x => by
    rw [sgn_sq_eq_one f x, one_mul]
  simp_rw [hsq]
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      inv_pow]
    have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    rw [inv_mul_cancel₀ h2, norm_one, one_pow, negMulLog_one]
  · rw [sum_chi_eq_zero_of_ne_empty hS, mul_zero, norm_zero, zero_pow (by norm_num),
      negMulLog_zero]

/-- **Hypothesis 1 (Sharpened Discrete-Only Polar–Mehler & 6-Line `{0} ∪ S^1` Disk Bridge Package,
proved unconditionally in `R32.H1`)**:
1. Real disk `20 ‖f‖^2` energy squaring (`im ∘ f = 0 → ∑ S, #S^2 P(f^2, S) ≤ 20 ‖f‖^2 ∑ S, #S^2 P(f, S)`),
2. Sharpened discrete-only `S^1` Polar–Mehler (`M(f) ≤ 21 I(f)` and factorial gap `≤ 22 I(f)`),
3. 6-line universal `{0} ∪ S^1` lazy-walk disk bridge (`∑ |n w - ∑ w_j| = 2 ∑ w D f` and
   `∑_{r=1}^{2n} A(‖Q^r w‖ D(Q^r f) - w D f) / r ≤ 8 √2 I(f)`),
4. Pure `O(I)` `{0} ∪ S^1` (`M(f) ≤ 35 I(f)`) and real `{-1, 0, +1}` (`M(f) ≤ 29 I(f)`) Polar–Mehler. -/
def H1 : Prop :=
  ∀ n,
    let B := Fin n → Bool
    let F x i := update x i (x i)ᶜ
    let A (g : B → ℝ) := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
    let P (g : B → ℂ) S := ‖(2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2
    let I g := ∑ S, (#S : ℝ) * P g S
    let M g := ∑ S, (#S : ℝ) * log (#S + 1) * (P (g ^ 2) S / 4 - P g S)
    ∀ f : B → ℂ,
      (im ∘ f = 0 → ∑ S, (#S : ℝ) ^ 2 * P (f ^ 2) S ≤ 20 * ‖f‖ ^ 2 * ∑ S, (#S : ℝ) ^ 2 * P f S) ∧
      ((∀ x, ‖f x‖ = 1) →
        M f ≤ 21 * I f ∧ ∑ S, log ((#S)! : ℝ) * (P (f ^ 2) S / 4 - P f S) ≤ 22 * I f) ∧
      ((∀ x, f x = 0 ∨ ‖f x‖ = 1) →
        let Q (g : B → ℂ) x := (3 * g x + ∑ j, g (F x j) / (n : ℂ)) / 4
        let D g x := ∑ j, ‖g x - g (F x j)‖ ^ 2
        let w x := 1 - ‖f x‖
        ∑ x, |(n : ℝ) * w x - ∑ j, w (F x j)| = 2 * ∑ x, w x * D f x ∧
        ∑ r ∈ Icc 1 (2 * n), A (norm ∘ Q^[r] ((↑) ∘ w) * D (Q^[r] f) - w * D f) / (r : ℝ) ≤
          8 * √2 * I f ∧
        M f ≤ 35 * I f ∧
        (im ∘ f = 0 → M f ≤ 29 * I f))

/-- **Hypothesis 2 (Universal `S^1` Discrete Master Squaring Factorial-Quotient Reduction)**:
there exists a universal constant `C` such that every `S^1`-valued `g : (Fin n → Bool) → ℂ`
satisfies `(H(g) - H(g^2) / 4) - ∑ S, log(|S|!) (P(g^2, S) / 4 - P(g, S)) ≤ C · I(g)`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (g : (Fin n → Bool) → ℂ),
    let P (h : (Fin n → Bool) → ℂ) S := ‖(2⁻¹ ^ n : ℂ) * ∑ x, h x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2
    let H h := ∑ S, negMulLog (P h S)
    let I h := ∑ S, (#S : ℝ) * P h S
    (∀ x, ‖g x‖ = 1) →
    (H g - H (g ^ 2) / 4) - ∑ S, log ((#S)! : ℝ) * (P (g ^ 2) S / 4 - P g S) ≤ C * I g

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(K + 22) / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : (K + 22) / log 2 * totalInfluence f * log 2 = (K + 22) * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  let g : (Fin n → Bool) → ℂ := fun x => ↑(sgn (f x))
  have hg_norm : ∀ x : Fin n → Bool, ‖g x‖ = 1 := norm_sgn_eq_one f
  have hfact := ((h1 n g).2.1 hg_norm).2
  have hrem := hK n g hg_norm
  have hH_sq : ∑ S : Finset (Fin n),
      negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        (g ^ 2) x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2) = 0 := entropy_one_eq_zero f
  have hHg : ∑ S : Finset (Fin n),
      negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2) =
      ∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [g]; rw [fourier_sq_eq_complex]
  have hIg : ∑ S : Finset (Fin n),
      (#S : ℝ) * ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2 = totalInfluence f := by
    unfold totalInfluence
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [g]; rw [fourier_sq_eq_complex]
  dsimp only at hfact hrem
  rw [hH_sq, hHg, hIg] at hrem
  rw [hIg] at hfact
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R32
