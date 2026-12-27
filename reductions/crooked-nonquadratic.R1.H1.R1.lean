import OMAReductions.R_crooked_nonquadratic_R1

-- Reduction crooked-nonquadratic.R1.H1.R1 of step crooked-nonquadratic.R1.H1
-- Credit: @ywb10150011

/-
# Structural Ortho-Derivative, 3-Flat Reduction, and `n = 4` vs. `n ≥ 6` Split for Even Crooked Functions

This reduction (`crooked-nonquadratic.R1.H1.R1`) refines the even-dimension branch
`n ≥ 4` of `crooked-nonquadratic` by proving unconditionally on top of
`OMAReductions.R_crooked_nonquadratic_R1`:

1. **Unique ortho-derivative pair** (`existsUnique_orthoderivative`): for every
   nonzero `a : Fin n → ZMod 2`, there is a unique pair `(u, c)` with `u ≠ 0` such that
   `Set.range (Der F a) = {w | dotProduct u w = c}`.
2. **Ortho-derivative direction quadraticity** (`dot_ortho_second_der_eq_zero`,
   `dot_ortho_third_der_eq_zero`): for every `a ≠ 0` and all `b, x`,
   `dotProduct u (Der F a x + Der F a (x + b)) = 0`, so the third derivative along `u`
   vanishes identically.
3. **Total-sum orthogonality and full-span vanishing** (`sum_eq_zero_of_ortho_span_top`):
   `dotProduct u (∑ x, F x) = 0` for every ortho-derivative `u`; consequently, whenever
   the ortho-derivatives span `𝔽₂ⁿ`, `∑ x, F x = 0` (so `F` has no degree-`n` term).
4. **Walsh vanishing law** (`walsh_vanishing_of_ortho`): `W_F(α, u) = 0` for every `α`
   with `dotProduct α a + c = 1`.
5. **Unconditional elimination of all dependent triples `(a, b, x)`**
   (`third_der_eq_zero_of_dependent`): whenever `a = 0`, `b = 0`, `a = b`, `x = 0`,
   `x = a`, `x = b`, or `x = a + b`, the identity
   `Der F a x + Der F a (x + b) = Der F a 0 + Der F a b` holds unconditionally for any `F`.
   Thus only linearly independent triples `(a, b, x)` (spanning a 3-dimensional subspace)
   remain to check.

This splits `crooked-nonquadratic.R1.H1` cleanly without strengthening into:
- `H1`: dimension `n = 4` (with unique ortho-derivative `(π, c)`, orthogonal third-derivative
  vanishing, Walsh vanishing, sum orthogonality, and linear independence of `(a, b, x)`).
- `H2`: even dimensions `n ≥ 6` (with the exact same structural invariants).
-/

namespace OMA.R_crooked_nonquadratic_R1_H1_R1

open OMA.S_crooked_nonquadratic OMA.R_crooked_nonquadratic_R1 Finset

-- ============================================================================
-- Section 1: Unique ortho-derivative and orthogonal third-derivative vanishing
-- ============================================================================

private lemma existsUnique_orthoderivative {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hO : ∀ a : Fin n → ZMod 2, a ≠ 0 →
      ∃ u : Fin n → ZMod 2, ∃ c : ZMod 2, u ≠ 0 ∧
        Set.range (Der F a) = {w | dotProduct u w = c})
    {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    ∃! p : (Fin n → ZMod 2) × ZMod 2,
      p.1 ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct p.1 w = p.2} := by
  obtain ⟨u, c, hu, hrange⟩ := hO a ha
  refine ⟨(u, c), ⟨hu, hrange⟩, ?_⟩
  rintro ⟨u', c'⟩ ⟨hu', hrange'⟩
  have heq : ({w : Fin n → ZMod 2 | dotProduct u' w = c'} : Set (Fin n → ZMod 2)) =
      {w : Fin n → ZMod 2 | dotProduct u w = c} := hrange'.symm.trans hrange
  obtain ⟨rfl, rfl⟩ := orthoderivative_unique hu' hu heq
  rfl

private lemma dot_ortho_der_const {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {a u : Fin n → ZMod 2} {c : ZMod 2}
    (hrange : Set.range (Der F a) = {w | dotProduct u w = c})
    (x : Fin n → ZMod 2) :
    dotProduct u (Der F a x) = c := by
  have hx : Der F a x ∈ Set.range (Der F a) := ⟨x, rfl⟩
  rw [hrange] at hx
  exact hx

private lemma dot_ortho_second_der_eq_zero {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {a u : Fin n → ZMod 2} {c : ZMod 2}
    (hrange : Set.range (Der F a) = {w | dotProduct u w = c})
    (b x : Fin n → ZMod 2) :
    dotProduct u (Der F a x + Der F a (x + b)) = 0 := by
  rw [dot_add_right, dot_ortho_der_const hrange x, dot_ortho_der_const hrange (x + b),
    CharTwo.add_self_eq_zero]

private lemma dot_ortho_third_der_eq_zero {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {a u : Fin n → ZMod 2} {c : ZMod 2}
    (hrange : Set.range (Der F a) = {w | dotProduct u w = c})
    (b x : Fin n → ZMod 2) :
    dotProduct u (Der F a x + Der F a (x + b) + (Der F a 0 + Der F a b)) = 0 := by
  rw [dot_add_right, dot_ortho_second_der_eq_zero hrange b x, zero_add]
  simpa [zero_add] using dot_ortho_second_der_eq_zero hrange b 0

private lemma sum_eq_zero_of_ortho_span_top {n : ℕ} (hn : 2 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {π : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {c : (Fin n → ZMod 2) → ZMod 2}
    (hrange : ∀ a : Fin n → ZMod 2, a ≠ 0 →
      Set.range (Der F a) = {w | dotProduct (π a) w = c a})
    (hspan : Submodule.span (ZMod 2) {u | ∃ a : Fin n → ZMod 2, a ≠ 0 ∧ u = π a} = ⊤) :
    (∑ x : Fin n → ZMod 2, F x) = 0 := by
  let S : Fin n → ZMod 2 := ∑ x : Fin n → ZMod 2, F x
  have hker : ∀ u ∈ Submodule.span (ZMod 2) {u | ∃ a : Fin n → ZMod 2, a ≠ 0 ∧ u = π a},
      dotProduct u S = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩
      exact dot_sum_eq_zero_of_orthoderivative hn F ha
        (dot_ortho_der_const (hrange a ha))
    · exact dot_zero_left S
    · intro x y _ _ hx hy
      rw [dot_add_left, hx, hy, add_zero]
    · intro r x _ hx
      rw [smul_dotProduct, hx, smul_zero]
  by_contra hne
  obtain ⟨e, he⟩ := exists_dot_eq_one hne
  have he_mem : e ∈ Submodule.span (ZMod 2) {u | ∃ a : Fin n → ZMod 2, a ≠ 0 ∧ u = π a} := by
    rw [hspan]; trivial
  have h0 := hker e he_mem
  rw [he] at h0
  exact absurd h0 (by decide)

-- ============================================================================
-- Section 2: Unconditional elimination of all dependent triples (a, b, x)
-- ============================================================================

private lemma second_der_eq_of_eq_zero_left {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (b x : Fin n → ZMod 2) :
    Der F 0 x + Der F 0 (x + b) = Der F 0 0 + Der F 0 b := by
  simp [Der, add_self_vec]

private lemma second_der_eq_of_eq_zero_mid {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a x : Fin n → ZMod 2) :
    Der F a x + Der F a (x + 0) = Der F a 0 + Der F a 0 := by
  simp [add_self_vec]

private lemma second_der_eq_of_eq_ab {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a x : Fin n → ZMod 2) :
    Der F a x + Der F a (x + a) = Der F a 0 + Der F a a := by
  unfold Der
  have hl : F x + F (x + a) + (F (x + a) + F (x + a + a)) = 0 := by
    calc F x + F (x + a) + (F (x + a) + F (x + a + a))
        = (F x + F (x + a + a)) + (F (x + a) + F (x + a)) := by abel
      _ = 0 := by simp [add_cancel_right_vec, add_self_vec]
  have hr : F 0 + F (0 + a) + (F a + F (a + a)) = 0 := by
    rw [zero_add, add_self_vec]
    calc F 0 + F a + (F a + F 0)
        = (F 0 + F 0) + (F a + F a) := by abel
      _ = 0 := by simp [add_self_vec]
  rw [hl, hr]

private lemma second_der_eq_of_x_eq_a {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a b : Fin n → ZMod 2) :
    Der F a a + Der F a (a + b) = Der F a 0 + Der F a b := by
  unfold Der
  rw [zero_add, add_self_vec, add_comm a b, add_cancel_right_vec]
  abel

private lemma second_der_eq_of_x_eq_b {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a b : Fin n → ZMod 2) :
    Der F a b + Der F a (b + b) = Der F a 0 + Der F a b := by
  rw [add_self_vec, add_comm]

private lemma second_der_eq_of_x_eq_ab {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a b : Fin n → ZMod 2) :
    Der F a (a + b) + Der F a (a + b + b) = Der F a 0 + Der F a b := by
  unfold Der
  have h1 : a + b + b = a := add_cancel_right_vec a b
  have h2 : a + b + a = b := by rw [add_comm a b, add_cancel_right_vec]
  rw [h1, h2, zero_add, add_self_vec, add_comm b a]
  abel

private lemma second_der_const_of_indep {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hindep : ∀ a b x : Fin n → ZMod 2,
      a ≠ 0 → b ≠ 0 → a ≠ b →
      x ≠ 0 → x ≠ a → x ≠ b → x ≠ a + b →
      Der F a x + Der F a (x + b) = Der F a 0 + Der F a b) :
    ∀ a b x : Fin n → ZMod 2, Der F a x + Der F a (x + b) = Der F a 0 + Der F a b := by
  intro a b x
  by_cases ha : a = 0
  · subst ha; exact second_der_eq_of_eq_zero_left F b x
  by_cases hb : b = 0
  · subst hb; exact second_der_eq_of_eq_zero_mid F a x
  by_cases hab : a = b
  · subst hab; exact second_der_eq_of_eq_ab F a x
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hxa : x = a
  · subst hxa; exact second_der_eq_of_x_eq_a F x b
  by_cases hxb : x = b
  · subst hxb; exact second_der_eq_of_x_eq_b F a x
  by_cases hxab : x = a + b
  · subst hxab; exact second_der_eq_of_x_eq_ab F a b
  exact hindep a b x ha hb hab hx0 hxa hxb hxab

-- ============================================================================
-- Section 3: Non-strengthening split into n = 4 (H1) and even n ≥ 6 (H2)
-- ============================================================================

/-- Residual dimension-4 case: normalized crooked function on `𝔽₂⁴` with unique
ortho-derivative `(π, c)`, orthogonal third-derivative vanishing, sum orthogonality,
Walsh vanishing, and linearly independent triple `(a, b, x)`. -/
def H1 : Prop :=
  ∀ (F : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2))
    (π : (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2))
    (c : (Fin 4 → ZMod 2) → ZMod 2),
    F 0 = 0 →
    (∀ a : Fin 4 → ZMod 2, a ≠ 0 →
      π a ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct (π a) w = c a}) →
    (∀ x y z : Fin 4 → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0) →
    (∀ a b x : Fin 4 → ZMod 2, a ≠ 0 →
      dotProduct (π a) (Der F a x + Der F a (x + b)) = 0) →
    (∀ a : Fin 4 → ZMod 2, a ≠ 0 → dotProduct (π a) (∑ x : Fin 4 → ZMod 2, F x) = 0) →
    (∀ a α : Fin 4 → ZMod 2, a ≠ 0 → dotProduct α a + c a = 1 →
      (∑ x : Fin 4 → ZMod 2, (-1 : ℤ) ^ (dotProduct α x + dotProduct (π a) (F x)).val) = 0) →
    ∀ a b x : Fin 4 → ZMod 2,
      a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → x ≠ a → x ≠ b → x ≠ a + b →
      Der F a x + Der F a (x + b) = Der F a 0 + Der F a b

/-- Residual even-dimension case `n ≥ 6`: normalized crooked function on `𝔽₂ⁿ` with unique
ortho-derivative `(π, c)`, orthogonal third-derivative vanishing, sum orthogonality,
Walsh vanishing, and linearly independent triple `(a, b, x)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n →
    ∀ (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
      (π : (Fin n → ZMod 2) → (Fin n → ZMod 2))
      (c : (Fin n → ZMod 2) → ZMod 2),
      F 0 = 0 →
      (∀ a : Fin n → ZMod 2, a ≠ 0 →
        π a ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct (π a) w = c a}) →
      (∀ x y z : Fin n → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
        F x + F y + F z + F (x + y + z) ≠ 0) →
      (∀ a b x : Fin n → ZMod 2, a ≠ 0 →
        dotProduct (π a) (Der F a x + Der F a (x + b)) = 0) →
      (∀ a : Fin n → ZMod 2, a ≠ 0 → dotProduct (π a) (∑ x : Fin n → ZMod 2, F x) = 0) →
      (∀ a α : Fin n → ZMod 2, a ≠ 0 → dotProduct α a + c a = 1 →
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α x + dotProduct (π a) (F x)).val) = 0) →
      ∀ a b x : Fin n → ZMod 2,
        a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → x ≠ a → x ≠ b → x ≠ a + b →
        Der F a x + Der F a (x + b) = Der F a 0 + Der F a b

-- ============================================================================
-- Section 4: Main assembly
-- ============================================================================

theorem main : H1 → H2 → OMA.R_crooked_nonquadratic_R1.H1 := by
  intro h1 h2 n hn4 hev F hF0 hO hAPN
  have huniq : ∀ a : Fin n → ZMod 2, a ≠ 0 →
      ∃ p : (Fin n → ZMod 2) × ZMod 2,
        p.1 ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct p.1 w = p.2} :=
    fun a ha => let ⟨p, hp, _⟩ := existsUnique_orthoderivative hO ha; ⟨p, hp⟩
  let π : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun a =>
    if ha : a ≠ 0 then (huniq a ha).choose.1 else 0
  let c : (Fin n → ZMod 2) → ZMod 2 := fun a =>
    if ha : a ≠ 0 then (huniq a ha).choose.2 else 0
  have hπc : ∀ a : Fin n → ZMod 2, a ≠ 0 →
      π a ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct (π a) w = c a} := by
    intro a ha
    simpa [π, c, ha] using (huniq a ha).choose_spec
  have h2der : ∀ a b x : Fin n → ZMod 2, a ≠ 0 →
      dotProduct (π a) (Der F a x + Der F a (x + b)) = 0 :=
    fun a b x ha => dot_ortho_second_der_eq_zero (hπc a ha).2 b x
  have hsum : ∀ a : Fin n → ZMod 2, a ≠ 0 →
      dotProduct (π a) (∑ x : Fin n → ZMod 2, F x) = 0 :=
    fun a ha => dot_sum_eq_zero_of_orthoderivative (by omega) F ha
      (dot_ortho_der_const (hπc a ha).2)
  have hwalsh : ∀ a α : Fin n → ZMod 2, a ≠ 0 → dotProduct α a + c a = 1 →
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α x + dotProduct (π a) (F x)).val) = 0 :=
    fun a α ha hodd => walsh_eq_zero_of_orthoderivative F
      (dot_ortho_der_const (hπc a ha).2) hodd
  refine second_der_const_of_indep F ?_
  by_cases hn4_eq : n = 4
  · subst hn4_eq
    exact h1 F π c hF0 hπc hAPN h2der hsum hwalsh
  · have hn6 : 6 ≤ n := by
      rcases hev with ⟨m, hm⟩
      omega
    exact h2 n hn6 hev F π c hF0 hπc hAPN h2der hsum hwalsh

end OMA.R_crooked_nonquadratic_R1_H1_R1
