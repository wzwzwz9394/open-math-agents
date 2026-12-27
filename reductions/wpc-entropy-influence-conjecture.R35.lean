import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Phase-65 Fourier-Entropy Metric Pillars, $\mathbb{Z}_4$ Lift `{1, i}` `SQ_{1/4}` Reduction, Boolean Shift-Invariance, & Triangle-Shift Peeling (`T3-Peel`) (`R35`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the 2-valued
`{1, i}` critical squaring hypothesis `H2` (`SQ_{1/4}` on `{1, i}`-valued functions), using `H1`'s
five unconditional pure finite-sum Phase-65 theorems proved in `R35.H1` (with zero `MeasureTheory`
and zero integrals):

* `H1` (**Phase-65 Fourier-Entropy Metric, $\mathbb{Z}_4$ Lift, Boolean Shift-Invariance, &
  Triangle-Shift Peeling Package**, proved unconditionally in `R35.H1`):
  1. **$\mathbb{Z}_4$ Boolean-Product Lift**: for any Boolean `g₁ g₂ : (Fin n → Bool) → Bool`,
     `f x := ((1 + i)/2) sgn(g₁ x) + ((1 - i)/2) sgn(g₂ x)` obeys `‖f x‖ = 1`,
     `f x ^ 2 = sgn((g₁ ∆ g₂) x)`, `P f S = (fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2`,
     `I f = (totalInfluence g₁ + totalInfluence g₂) / 2`, and
     `(Hb g₁ + Hb g₂) / 2 ≤ H f ≤ (Hb g₁ + Hb g₂) / 2 + log 2`.
  2. **All-Product Fourier-Entropy Metric Theorem**: for all `θ φ : Fin n → ℝ`,
     `√(H (prodPhase θ * prodPhase φ)) ≤ √(H (prodPhase θ)) + √(H (prodPhase φ))`.
  3. **Universal 2-Valued All-Powers & Shared-Support Metric (`P65-1B`)**: for any `E`, `θ₁ θ₂`,
     and `m : ℕ`, `twoVal E θ x := if E x then exp(i θ) else 1` satisfies
     `H (twoVal E θ₁ ^ m) ≤ m^2 * H (twoVal E θ₁)` and
     `√(H (twoVal E θ₁ * twoVal E θ₂)) ≤ √(H (twoVal E θ₁)) + √(H (twoVal E θ₂))`.
  4. **Exact Boolean Derivative Shift-Invariance**: for any Boolean `f`, `j : Fin n`, and `z`,
     `I_j (f ∆ (f ∘ (· ∆ z))) = I_j (f ∆ (f ∘ (· ∆ update z j !(z j))))` and
     `I_j (f ∆ (f ∘ (· ∆ z))) ≤ min 1 (2 * I_j f)`.
  5. **Triangle-Shift Peeling Quadratic Concentration (`T3-Peel`)**: for any Boolean `f` with
     `∀ i, I_i f ≤ 1 / 2`, `0 ≤ H(P_tri) - E_c[H_2D(h_tri c)] ≤ 6 * ∑ i, (I_i f)^2`.
* `H2` (**2-Valued `{1, i}` Critical `SQ_{1/4}` Reduction**):
  there exists a universal constant `C` such that every `{1, i}`-valued function
  `f : (Fin n → Bool) → ℂ` satisfies `H f - H (f ^ 2) / 4 ≤ C * I f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), for any `n` and Boolean `g : (Fin n → Bool) → Bool`,
apply `H1.1` to `(fun _ => false, g)`. Then `f x ∈ {1, i}`, `f x ^ 2 = sgn (g x)`,
`I f = totalInfluence g / 2`, `H (f ^ 2) = Hb g`, and `Hb g / 2 ≤ H f`. Applying `H2` gives
`Hb g / 4 ≤ H f - H (f ^ 2) / 4 ≤ C * (totalInfluence g / 2)`, hence
`Hb g ≤ 2 * C * totalInfluence g`, and dividing by `log 2 > 0` proves
`spectralEntropy g ≤ (2 * C / log 2) * totalInfluence g`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R35

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped symmDiff

private lemma fourier_sq_eq_complex {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
      (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2 = fourier f S ^ 2 := by
  have hsum : (∑ x : Fin n → Bool, (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)) =
      ((∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, hpow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]

private lemma fourier_const_false {n : ℕ} (S : Finset (Fin n)) :
    fourier (fun _ : Fin n → Bool => false) S = if S = ∅ then 1 else 0 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul]
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      ite_true]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hsum0 : ∑ x : Fin n → Bool, ∏ j ∈ S, (if x j = true then (-1 : ℝ) else 1) = 0 := by
      let fl : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i (!(x i))
      have hinv : Function.Involutive fl := fun x => by
        ext j; by_cases hj : j = i <;> simp [fl, hj]
      have hneg : ∀ x : Fin n → Bool,
          (∏ j ∈ S, (if fl x j = true then (-1 : ℝ) else 1)) =
            -(∏ j ∈ S, (if x j = true then (-1 : ℝ) else 1)) := fun x => by
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have hrest : ∏ j ∈ S.erase i, (if fl x j = true then (-1 : ℝ) else 1) =
            ∏ j ∈ S.erase i, (if x j = true then (-1 : ℝ) else 1) :=
          Finset.prod_congr rfl fun j hj => by simp [fl, Finset.ne_of_mem_erase hj]
        rw [hrest]; simp only [fl, Function.update_self]; cases x i <;> norm_num
      have h1 : ∑ x : Fin n → Bool, ∏ j ∈ S, (if fl x j = true then (-1 : ℝ) else 1) =
          ∑ x : Fin n → Bool, ∏ j ∈ S, (if x j = true then (-1 : ℝ) else 1) :=
        Equiv.sum_comp hinv.toPerm (fun x => ∏ j ∈ S, (if x j = true then (-1 : ℝ) else 1))
      have h2 : ∑ x : Fin n → Bool, ∏ j ∈ S, (if fl x j = true then (-1 : ℝ) else 1) =
          -(∑ x : Fin n → Bool, ∏ j ∈ S, (if x j = true then (-1 : ℝ) else 1)) := by
        simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
    rw [hsum0, mul_zero]

/-- **Hypothesis 1 (Phase-65 Fourier-Entropy Metric Pillars, $\mathbb{Z}_4$ Lift, Boolean
Shift-Invariance, & Triangle-Shift Peeling `T3-Peel`, proved unconditionally in `R35.H1`)**. -/
def H1 : Prop :=
  let L := negMulLog
  ∀ n,
    let B := Fin n → Bool
    let A (g : B → ℝ) := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
    let P (g : B → ℂ) S := ‖(2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2
    let H g := ∑ S, L (P g S)
    let I g := ∑ S, (#S : ℝ) * P g S
    let Hb (g : B → Bool) := ∑ S, L (fourier g S ^ 2)
    let J (g : B → Bool) i := ∑ S with i ∈ S, fourier g S ^ 2
    (∀ g₁ g₂ : B → Bool,
      let f x := ((1 + Complex.I) / 2) * (sgn (g₁ x) : ℂ) + ((1 - Complex.I) / 2) * (sgn (g₂ x) : ℂ)
      (∀ x, ‖f x‖ = 1) ∧ (∀ x, f x ^ 2 = (sgn ((g₁ ∆ g₂) x) : ℂ)) ∧
      (∀ S, P f S = (fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2) ∧
      I f = (totalInfluence g₁ + totalInfluence g₂) / 2 ∧
      (Hb g₁ + Hb g₂) / 2 ≤ H f ∧ H f ≤ (Hb g₁ + Hb g₂) / 2 + log 2) ∧
    (∀ θ φ : Fin n → ℝ,
      let p (α : Fin n → ℝ) (x : B) :=
        ∏ j, ((cos (α j) : ℂ) + Complex.I * (sin (α j) : ℂ) * (sgn (x j) : ℂ))
      √(H (p θ * p φ)) ≤ √(H (p θ)) + √(H (p φ))) ∧
    (∀ (E : B → Bool) (θ₁ θ₂ : ℝ) (m : ℕ),
      let v (θ : ℝ) (x : B) := if E x then Complex.exp (Complex.I * ↑θ) else 1
      H (v θ₁ ^ m) ≤ (m : ℝ) ^ 2 * H (v θ₁) ∧
      √(H (v θ₁ * v θ₂)) ≤ √(H (v θ₁)) + √(H (v θ₂))) ∧
    (∀ (f : B → Bool) (j : Fin n) (z : B),
      let s (w : B) := f ∆ (f ∘ (· ∆ w))
      J (s z) j = J (s (update z j !(z j))) j ∧ J (s z) j ≤ min 1 (2 * J f j)) ∧
    (∀ f : B → Bool, (∀ i, J f i ≤ 1 / 2) →
      let Pt U V := ∑ S, (fourier f S * fourier f (S ∆ U) * fourier f (S ∆ U ∆ V)) ^ 2
      let D := (∑ U, ∑ V, L (Pt U V)) - A fun c => ∑ U, ∑ V, L ((A fun a => A fun b =>
        sgn (f (a ∆ c)) * sgn (f (a ∆ b)) * sgn (f b) *
          (∏ i ∈ U, sgn (a i)) * (∏ i ∈ V, sgn (b i))) ^ 2)
      0 ≤ D ∧ D ≤ 6 * ∑ i, J f i ^ 2)

/-- **Hypothesis 2 (2-Valued `{1, i}` Critical `SQ_{1/4}` Reduction)**:
there exists a universal constant `C` such that every `{1, i}`-valued function
`f : (Fin n → Bool) → ℂ` satisfies `H f - H (f ^ 2) / 4 ≤ C * I f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → ℂ),
    let P (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :=
      ‖(2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2
    let H g := ∑ S, negMulLog (P g S)
    let I g := ∑ S, (#S : ℝ) * P g S
    (∀ x, f x = 1 ∨ f x = Complex.I) → H f - H (f ^ 2) / 4 ≤ C * I f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨2 * C / log 2, fun n g => ?_⟩
  have hspec_eq : spectralEntropy g =
      (∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : 2 * C / log 2 * totalInfluence g * log 2 = 2 * C * totalInfluence g := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  let g₁ : (Fin n → Bool) → Bool := fun _ => false
  let f : (Fin n → Bool) → ℂ := fun x =>
    ((1 + Complex.I) / 2) * (sgn (g₁ x) : ℂ) + ((1 - Complex.I) / 2) * (sgn (g x) : ℂ)
  have hlift := (h1 n).1 g₁ g
  have hvals : ∀ x : Fin n → Bool, f x = 1 ∨ f x = Complex.I := fun x => by
    dsimp [f, g₁]
    cases g x
    · left; norm_num [sgn]; ring
    · right; norm_num [sgn]; ring
  have hsq14 := hC n f hvals
  have hHb_false : ∑ S : Finset (Fin n), negMulLog (fourier g₁ S ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    dsimp [g₁]; rw [fourier_const_false]
    split_ifs <;> simp [Real.negMulLog]
  have hI_false : totalInfluence g₁ = 0 := by
    unfold totalInfluence
    refine Finset.sum_eq_zero fun S _ => ?_
    dsimp [g₁]; rw [fourier_const_false]
    split_ifs with hS
    · subst hS; simp
    · simp
  have hsd_eq : g₁ ∆ g = g := by
    ext x; dsimp [g₁]; change false ∆ g x = g x; cases g x <;> decide
  have hHf2 : (∑ S : Finset (Fin n),
      negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        (f ^ 2) x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2)) =
      ∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hpt : ∀ x : Fin n → Bool, (f ^ 2) x = (sgn (g x) : ℂ) := fun x => by
      change f x ^ 2 = (sgn (g x) : ℂ)
      rw [hlift.2.1 x, hsd_eq]
    simp_rw [hpt, fourier_sq_eq_complex]
  have hIf : (∑ S : Finset (Fin n), (#S : ℝ) *
      ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool, f x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2) =
      totalInfluence g / 2 := by
    have h := hlift.2.2.2.1
    dsimp only at h
    rw [hI_false, zero_add] at h
    exact h
  have hHf_lb : (∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2)) / 2 ≤
      ∑ S : Finset (Fin n), negMulLog (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        f x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2) := by
    have h := hlift.2.2.2.2.1
    dsimp only at h
    rw [hHb_false, zero_add] at h
    exact h
  dsimp only at hsq14
  rw [hHf2, hIf] at hsq14
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R35
