import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: 3-Point Coboundary (`H2-1`), Exact Spectral Rank-1 Collapse (`T3-1` & `T3-1A`), Dyadic `Bin(n, q)` Impossibility, & Exact `∑_i I(W_i; W_{-i}) = TC + Δ_Han` Decomposition (`R33`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the exact
`TC + Δ_Han` decomposition bound `H2`, using `H1`'s unconditional pure finite-sum spectral,
coboundary, and information-theoretic theorem package proved in `R33.H1` (with zero
`MeasureTheory` and zero integrals):

* `H1` (**Unconditional 3-Point Coboundary, Spectral Rank-1 Collapse, Dyadic `Bin(n, q)`
  Impossibility, & `TC + Han` Identity Package**, proved in `R33.H1`):
  1. **Exact 3-Point Coboundary Identity (`H2-1`)**:
     for every Boolean `f : (Fin n → Bool) → Bool`,
     `T_3[h](a, b) = ∑ S, (c f S * c f (S ∆ a) * c f (S ∆ a ∆ b)) ^ 2` and `∑ a, ∑ b, t a b = 1`.
  2. **Phase-64C 8-Line Exact Spectral Rank-1 Collapse (`T3-1`)**:
     for every strictly positive probability distribution `p : Finset (Fin n) → ℝ` and every
     orthogonal matrix `O` (`O * Oᵀ = 1`, `Oᵀ * O = 1`) obeying `Z`-symmetry
     `√(p S) * O S U = √(p (S ∆ U)) * O (S ∆ U) U`, the matrix
     `K S₁ S₂ := √(p S₁) * O S₁ (S₁ ∆ S₂)` is real symmetric (`Kᵀ = K`), has unit Frobenius
     norm `∑ S₁, ∑ S₂, K S₁ S₂ ^ 2 = 1`, obeys `Tr(K^3) ≤ 1`, and equality `Tr(K^3) = 1` forces
     `∃ f : (Fin n → Bool) → Bool, ∀ S, fourier f S ^ 2 = p S`.
  3. **4-Line Dyadic `Bin(n, q)` Impossibility & Full-Interval Spectral Refutation (`T3-1A`)**:
     for every `n ≥ 1` and `q ∈ (0, 1) \ {1 / 2}`, no Boolean function has Fourier spectrum
     `Bin(n, q)`, and consequently every `O ∈ O(2^n) ∩ Z(Bin(n, q))` obeys `Tr(K^3) < 1` strictly.
  4. **Exact `∑_i I(W_i; W_{-i}) = TC(W) + Δ_Han(W)` Identity & Han Nonnegativity (`1A`)**:
     for every probability distribution `p : (Fin n → Bool) → ℝ`, `v ≤ e` (`0 ≤ Δ_Han`) and
     `∑ i, ∑ x, p x * log (p x / m i (x i) / (p x + p (F x i))) = ∑ i, h (m i ⊤) - v`.
* `H2` (**Exact `TC + Δ_Han` Decomposition Reduction**):
  there exists a universal constant `C` such that for every `n` and Boolean
  `f : (Fin n → Bool) → Bool`, with `p` the Fourier-squared distribution on `Fin n → Bool`,
  both `(∑ i, h (m i ⊤) - ∑ i, I(W_i; W_{-i})) ≤ C · I(f)` and `Δ_Han(W) = e - v ≤ C · I(f)`.

## Proof outline
Given `H1` and `H2` (with constant `C`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
define `p x := fourier f (Finset.univ.filter fun i => x i = true) ^ 2`. By Parseval and the
canonical bijection `(Fin n → Bool) ≃ Finset (Fin n)`, `p` is a probability distribution with
Shannon entropy `e = ∑ S, negMulLog (fourier f S ^ 2)`. Applying `H1`'s exact `TC + Han`
identity turns the first inequality of `H2` into `v ≤ C · totalInfluence f`; adding the second
inequality `e - v ≤ C · totalInfluence f` cancels `v` identically to give
`e ≤ 2 · C · totalInfluence f`. Dividing by `log 2 > 0` yields
`spectralEntropy f ≤ (2 * C / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R33

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped Nat symmDiff Matrix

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

private lemma sum_bool_filter_eq_sum_finset {n : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ x : Fin n → Bool, g (Finset.univ.filter fun i => x i = true) =
      ∑ S : Finset (Fin n), g S := by
  refine Finset.sum_bij (fun x _ => Finset.univ.filter fun i => x i = true)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ hxy
    ext i
    have hi : i ∈ Finset.univ.filter (fun j => x j = true) ↔
        i ∈ Finset.univ.filter (fun j => y j = true) := by rw [hxy]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro S _
    refine ⟨fun i => decide (i ∈ S), Finset.mem_univ _, ?_⟩
    ext i; simp

/-- **Hypothesis 1 (Unconditional 3-Point Coboundary, Spectral Rank-1 Collapse, Dyadic
`Bin(n, q)` Impossibility, & `TC + Han` Identity Package, proved in `R33.H1`)**:
1. Exact 3-point coboundary identity (`H2-1`) and unit total sum.
2. Phase-64C 8-line exact spectral rank-1 collapse (`T3-1`): for every strictly positive
   distribution `p` and orthogonal `O` obeying `Z`-symmetry, `K S₁ S₂ := √(p S₁) * O S₁ (S₁ ∆ S₂)`
   satisfies `Kᵀ = K`, `‖K‖_F^2 = 1`, `Tr(K^3) ≤ 1`, and `Tr(K^3) = 1 → ∃ f, ∀ S, fourier f S ^ 2 = p S`.
3. 4-line dyadic `Bin(n, q)` impossibility and strict full-interval spectral refutation (`T3-1A`).
4. Exact `∑_i I(W_i; W_{-i}) = TC(W) + Δ_Han(W)` identity with `0 ≤ Δ_Han(W)` (`1A`). -/
def H1 : Prop :=
  let L := negMulLog
  let l := log
  let h q := L q + L (1 - q)
  ∀ n,
    let B := Fin n → Bool
    let c (f : B → Bool) := fourier f
    let F x i := update x i (x i)ᶜ
    (∀ f,
      let u z := c (f ∆ (f ∘ (· ∆ z)))
      let t a b := ∑ S, (c f S * c f (S ∆ a) * c f (S ∆ a ∆ b)) ^ 2
      (∀ a b, (∑ y, ∑ z, u y a * u z b * u (y ∆ z) (a ∆ b) * ∏ i ∈ a, sgn (z i)) / 4 ^ n = t a b) ∧
      ∑ a, ∑ b, t a b = 1) ∧
    (∀ (p : Finset (Fin n) → ℝ) (O : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ),
      (∀ S, 0 < p S) → ∑ S, p S = 1 → O * Oᵀ = 1 → Oᵀ * O = 1 →
      (∀ S U, √(p S) * O S U = √(p (S ∆ U)) * O (S ∆ U) U) →
      let K : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := fun S₁ S₂ => √(p S₁) * O S₁ (S₁ ∆ S₂)
      Kᵀ = K ∧ ∑ S₁, ∑ S₂, K S₁ S₂ ^ 2 = 1 ∧
      ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ ≤ 1 ∧
      (∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ = 1 → ∃ f : B → Bool, ∀ S, c f S ^ 2 = p S)) ∧
    (1 ≤ n → ∀ q, 0 < q → q < 1 → q ≠ 1 / 2 →
      (¬ ∃ f : B → Bool, ∀ S, c f S ^ 2 = q ^ #S * (1 - q) ^ (n - #S)) ∧
      ∀ O : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ,
        let p (S : Finset (Fin n)) := q ^ #S * (1 - q) ^ (n - #S)
        O * Oᵀ = 1 → Oᵀ * O = 1 →
        (∀ S U, √(p S) * O S U = √(p (S ∆ U)) * O (S ∆ U) U) →
        let K S₁ S₂ := √(p S₁) * O S₁ (S₁ ∆ S₂)
        ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ < 1) ∧
    (∀ p : B → ℝ, 0 ≤ p → ∑ x, p x = 1 →
      let m i b := ∑ y with y i = b, p y
      let e := ∑ x, L (p x)
      let v := ∑ i, (e - ∑ x, L (p x + p (F x i)) / 2)
      v ≤ e ∧ ∑ i, ∑ x, p x * l (p x / m i (x i) / (p x + p (F x i))) = ∑ i, h (m i ⊤) - v)

/-- **Hypothesis 2 (Exact `TC + Δ_Han` Decomposition Reduction)**:
there exists a universal constant `C` such that for every `n` and Boolean
`f : (Fin n → Bool) → Bool`, with `p` the Fourier-squared probability distribution on
`Fin n → Bool`, both `∑ i, h (m i ⊤) - ∑ i, I(W_i; W_{-i}) ≤ C · totalInfluence f` and
`Δ_Han(W) = e - v ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let F (x : Fin n → Bool) (i : Fin n) := update x i (x i)ᶜ
    let h q := negMulLog q + negMulLog (1 - q)
    let p (x : Fin n → Bool) := fourier f (Finset.univ.filter fun i => x i = true) ^ 2
    let m i b := ∑ y with y i = b, p y
    let e := ∑ x, negMulLog (p x)
    let v := ∑ i, (e - ∑ x, negMulLog (p x + p (F x i)) / 2)
    (∑ i, h (m i ⊤) - ∑ i, ∑ x, p x * log (p x / m i (x i) / (p x + p (F x i)))) ≤
      C * totalInfluence f ∧
    e - v ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨2 * C / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : 2 * C / log 2 * totalInfluence f * log 2 = 2 * C * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  let p : (Fin n → Bool) → ℝ :=
    fun x => fourier f (Finset.univ.filter fun i => x i = true) ^ 2
  have hp0 : 0 ≤ p := fun x => sq_nonneg _
  have hp1 : ∑ x : Fin n → Bool, p x = 1 := by
    dsimp [p]
    rw [sum_bool_filter_eq_sum_finset (fun S => fourier f S ^ 2)]
    exact parseval_bool f
  have htc := ((h1 n).2.2.2 p hp0 hp1).2
  have hbound := hC n f
  have he_eq : ∑ x : Fin n → Bool, negMulLog (p x) =
      ∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2) :=
    sum_bool_filter_eq_sum_finset (fun S => negMulLog (fourier f S ^ 2))
  dsimp only at htc hbound
  linarith [htc, hbound.1, hbound.2, he_eq]

end OMA.R_wpc_entropy_influence_conjecture_R33
