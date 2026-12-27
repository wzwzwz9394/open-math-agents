import OMAStatements.S_crooked_nonquadratic
import Mathlib

/-!
# Structural reduction for crooked functions and quadraticity

Source: https://arxiv.org/abs/2608.23888
Problem: https://lefttosolve.com/cs/p/crooked-nonquadratic

For `F : 𝔽₂ⁿ → 𝔽₂ⁿ`, we prove unconditionally:
1. **Ortho-derivative hyperplane characterization (`isCrooked_iff_exists_orthoderivative`)**:
   `IsCrooked F` holds iff for every `a ≠ 0` there exist (unique) `u ≠ 0` and
   `c : ZMod 2` such that `Set.range (Der F a) = {w | dotProduct u w = c}`.
2. **Every crooked function is APN (`card_der_fiber_of_isCrooked`,
   `four_sum_ne_zero_of_isCrooked`)**: every nonempty fiber of `Der F a` (`a ≠ 0`)
   has size exactly `2`, hence `F x + F y + F z + F (x + y + z) ≠ 0` for all
   pairwise distinct `x, y, z`.
3. **Walsh vanishing and zero-sum orthogonality (`walsh_eq_zero_of_orthoderivative`,
   `dot_sum_eq_zero_of_orthoderivative`)**: for every `a ≠ 0` with ortho-derivative
   `(u, c)`, `W_F(α, u) = 0` whenever `α ⬝ᵥ a + c = 1`, and for `n ≥ 2`,
   `u ⬝ᵥ (∑ x, F x) = 0`.
4. **Third-derivative characterization of quadraticity (`isQuadratic_iff_second_der_const`)**:
   `IsQuadratic F` holds iff `Der F a x + Der F a (x + b) = Der F a 0 + Der F a b`
   for all `a, b, x` (every second derivative is constant).
5. **Complete unconditional proof for all `n ≤ 3` (`isQuadratic_of_le_two`,
   `isQuadratic_of_isCrooked_three`)**: every function on `𝔽₂ⁿ` (`n ≤ 2`) is
   quadratic, and every crooked function on `𝔽₂³` is APN, hence satisfies
   `∑ x, F x = 0`, which forces all third derivatives on `𝔽₂³` to vanish.

This reduces `crooked-nonquadratic` equivalently (with converse `necessary`
proved) to two disjoint open hypotheses for normalized crooked functions
(`F 0 = 0`) carrying the APN / 2-plane and ortho-derivative constraints:
- `H1`: even dimensions `n ≥ 4`.
- `H2`: odd dimensions `n ≥ 5`.
-/

namespace OMA.R_crooked_nonquadratic_R1

open OMA.S_crooked_nonquadratic Finset

/-! ### Section 1: Basic arithmetic and linear algebra on `𝔽₂ⁿ` -/

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_eq_zero_or_one z).resolve_left hz

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

lemma add_self_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma add_cancel_left_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, add_self_vec, zero_add]

lemma add_cancel_right_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_vec, add_zero]

lemma sub_eq_add_vec {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  funext i
  exact CharTwo.sub_eq_add (x i) (y i)

lemma add_eq_zero_iff_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [add_self_vec, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact add_self_vec x

lemma card_vec (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp

lemma dot_comm {n : ℕ} (a b : Fin n → ZMod 2) : dotProduct a b = dotProduct b a :=
  dotProduct_comm a b

lemma dot_zero_left {n : ℕ} (b : Fin n → ZMod 2) : dotProduct 0 b = 0 :=
  zero_dotProduct b

lemma dot_zero_right {n : ℕ} (a : Fin n → ZMod 2) : dotProduct a 0 = 0 :=
  dotProduct_zero a

lemma dot_add_left {n : ℕ} (a₁ a₂ b : Fin n → ZMod 2) :
    dotProduct (a₁ + a₂) b = dotProduct a₁ b + dotProduct a₂ b :=
  add_dotProduct a₁ a₂ b

lemma dot_add_right {n : ℕ} (a b₁ b₂ : Fin n → ZMod 2) :
    dotProduct a (b₁ + b₂) = dotProduct a b₁ + dotProduct a b₂ :=
  dotProduct_add a b₁ b₂

lemma chi_one : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide

lemma chi_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  fin_cases x <;> fin_cases y <;> decide

lemma exists_dot_eq_one {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    ∃ e : Fin n → ZMod 2, dotProduct e x = 1 := by
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i, hi⟩
  have hxi : x i = 1 := zmod2_eq_one_of_ne_zero hi
  refine ⟨Pi.single i (1 : ZMod 2), ?_⟩
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same, hxi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

lemma card_hyperplane {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ZMod 2} (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)).card = 2 ^ (n - 1) := by
  rcases exists_dot_eq_one hδ with ⟨e, he⟩
  let S0 := Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
  let S1 := Finset.univ.filter (fun b : Fin n → ZMod 2 => ¬ dotProduct b δ = 0)
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun b _ => b + e) ?_ ?_ ?_
    · intro b hb
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [dot_add_left, hb, he, zero_add]
      decide
    · intro b₁ _ b₂ _ h
      have := congrArg (fun u => u + e) h
      simpa [add_cancel_right_vec] using this
    · intro b hb
      refine ⟨b + e, ?_, add_cancel_right_vec b e⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hb1 : dotProduct b δ = 1 := zmod2_eq_one_of_ne_zero hb
      rw [dot_add_left, hb1, he]
      decide
  have hunion : S0.card + S1.card = 2 ^ n := by
    have h := card_filter_add_not (Finset.univ : Finset (Fin n → ZMod 2))
      (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
    rw [Finset.card_univ, card_vec] at h
    exact h
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  change S0.card = 2 ^ (n - 1)
  omega

lemma card_hyperplane_coset {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ZMod 2} (hu : u ≠ 0) (c : ZMod 2) :
    (Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct u w = c)).card = 2 ^ (n - 1) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · have heq : Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct u w = 0) =
        Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct w u = 0) := by
      ext w; simp [dot_comm]
    rw [heq]
    exact card_hyperplane hn hu
  · rcases exists_dot_eq_one hu with ⟨e, he⟩
    have he' : dotProduct u e = 1 := by rw [dot_comm]; exact he
    let S0 := Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct u w = 0)
    let S1 := Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct u w = 1)
    have hbij : S1.card = S0.card := by
      refine Finset.card_bij (fun w _ => w + e) ?_ ?_ ?_
      · intro w hw
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [dot_add_right, hw, he']; decide
      · intro w₁ _ w₂ _ h
        have := congrArg (fun t => t + e) h
        simpa [add_cancel_right_vec] using this
      · intro w hw
        refine ⟨w + e, ?_, add_cancel_right_vec w e⟩
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [dot_add_right, hw, he', zero_add]
    change S1.card = 2 ^ (n - 1)
    rw [hbij]
    have heq : S0 = Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct w u = 0) := by
      ext w; simp [S0, dot_comm]
    rw [heq]
    exact card_hyperplane hn hu

lemma linear_map_eq_dotProduct {n : ℕ} (ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ u : Fin n → ZMod 2, ∀ w : Fin n → ZMod 2, ψ w = dotProduct u w := by
  let u : Fin n → ZMod 2 := fun i => ψ (Pi.single i (1 : ZMod 2))
  refine ⟨u, ?_⟩
  intro w
  have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ZMod 2) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  conv_lhs => rw [hw]
  rw [map_sum]
  unfold dotProduct
  congr 1; funext i
  rw [map_smul, smul_eq_mul, mul_comm]

/-! ### Section 2: Ortho-derivative hyperplane characterization of crookedness -/

/-- A function `F : 𝔽₂ⁿ → 𝔽₂ⁿ` is crooked iff for every `a ≠ 0` there exist `u ≠ 0` and
`c : ZMod 2` such that `Set.range (Der F a) = {w | dotProduct u w = c}`. -/
theorem isCrooked_iff_exists_orthoderivative {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsCrooked F ↔ ∀ a : Fin n → ZMod 2, a ≠ 0 →
      ∃ u : Fin n → ZMod 2, ∃ c : ZMod 2, u ≠ 0 ∧
        Set.range (Der F a) = {w | dotProduct u w = c} := by
  constructor
  · intro hC a ha
    rcases hC a ha with ⟨H, v, hdim, hrange⟩
    have hqdim : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) = 1 := by
      have hsum := Submodule.finrank_quotient_add_finrank H
      have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
      omega
    have heq_equiv : Nonempty (((Fin n → ZMod 2) ⧸ H) ≃ₗ[ZMod 2] ZMod 2) := by
      have h1 : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) = Module.finrank (ZMod 2) (ZMod 2) := by
        rw [hqdim, Module.finrank_self]
      exact ⟨LinearEquiv.ofFinrankEq _ _ h1⟩
    rcases heq_equiv with ⟨eQ⟩
    let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := eQ.toLinearMap.comp H.mkQ
    rcases linear_map_eq_dotProduct ψ with ⟨u, hu_eq⟩
    have hker : ∀ w : Fin n → ZMod 2, w ∈ H ↔ dotProduct u w = 0 := by
      intro w
      rw [← hu_eq w]
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff eQ eQ.injective]
      exact (Submodule.Quotient.mk_eq_zero H).symm
    have hu0 : u ≠ 0 := by
      intro hu_zero
      have htop : H = ⊤ := by
        rw [eq_top_iff]
        intro w _
        rw [hker w, hu_zero, dot_zero_left]
      rw [htop, finrank_top] at hdim
      have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
      omega
    refine ⟨u, dotProduct u v, hu0, ?_⟩
    rw [hrange]
    ext w
    simp only [Set.mem_ofPred_eq, hker, sub_eq_add_vec, dot_add_right]
    constructor
    · intro h
      have := congrArg (· + dotProduct u v) h
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
      exact this
    · intro h
      rw [h, CharTwo.add_self_eq_zero]
  · intro hO a ha
    rcases hO a ha with ⟨u, c, hu0, hrange⟩
    let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => dotProduct u w
        map_add' := fun x y => dot_add_right u x y
        map_smul' := fun r x => by
          rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp }
    let H : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker φ
    rcases exists_dot_eq_one hu0 with ⟨e, he⟩
    have he' : dotProduct u e = 1 := by rw [dot_comm]; exact he
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      rcases zmod2_eq_zero_or_one z with rfl | rfl
      · exact ⟨0, by simp [φ]⟩
      · exact ⟨e, by simpa [φ] using he'⟩
    have hdim : Module.finrank (ZMod 2) H + 1 = n := by
      have hsum := Submodule.finrank_quotient_add_finrank H
      have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
      have hq : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) = 1 := by
        rw [LinearEquiv.finrank_eq φ.quotKerEquivRange, hsurj, finrank_top, Module.finrank_self]
      omega
    let v : Fin n → ZMod 2 := if c = 0 then 0 else e
    have hv : dotProduct u v = c := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [v]
      · simp [v, he']
    refine ⟨H, v, hdim, ?_⟩
    rw [hrange]
    ext w
    simp only [Set.mem_ofPred_eq, H, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk,
      sub_eq_add_vec, dot_add_right, hv]
    constructor
    · intro h; rw [h, CharTwo.add_self_eq_zero]
    · intro h
      have := congrArg (· + c) h
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
      exact this

lemma orthoderivative_unique {n : ℕ} {u₁ u₂ : Fin n → ZMod 2} {c₁ c₂ : ZMod 2}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (heq : ({w : Fin n → ZMod 2 | dotProduct u₁ w = c₁} : Set (Fin n → ZMod 2)) =
           {w : Fin n → ZMod 2 | dotProduct u₂ w = c₂}) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  have hmem : ∀ w : Fin n → ZMod 2, dotProduct u₁ w = c₁ ↔ dotProduct u₂ w = c₂ := by
    intro w
    have := Set.ext_iff.mp heq w
    simpa using this
  have hu : u₁ = u₂ := by
    by_contra hne
    have hsum_ne : u₁ + u₂ ≠ 0 := fun h => hne ((add_eq_zero_iff_vec u₁ u₂).mp h)
    -- Pick w₀ with dotProduct u₁ w₀ = c₁
    rcases exists_dot_eq_one hu₁ with ⟨e₁, he₁⟩
    have he₁' : dotProduct u₁ e₁ = 1 := by rw [dot_comm]; exact he₁
    let w₀ : Fin n → ZMod 2 := if c₁ = 0 then 0 else e₁
    have hw₀1 : dotProduct u₁ w₀ = c₁ := by
      rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;> simp [w₀, he₁']
    have hw₀2 : dotProduct u₂ w₀ = c₂ := (hmem w₀).mp hw₀1
    -- Pick d with dotProduct (u₁ + u₂) d = 1
    rcases exists_dot_eq_one hsum_ne with ⟨d, hd⟩
    rw [dot_comm, dot_add_left] at hd
    have hiff := hmem (w₀ + d)
    rw [dot_add_right, dot_add_right, hw₀1, hw₀2] at hiff
    rcases zmod2_eq_zero_or_one (dotProduct u₁ d) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dotProduct u₂ d) with h2 | h2
    · rw [h1, h2] at hd; exact absurd hd (by decide)
    · rw [h1, h2, add_zero] at hiff
      have hbad : c₂ + 1 = c₂ := hiff.mp rfl
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> exact absurd hbad (by decide)
    · rw [h1, h2, add_zero] at hiff
      have hbad : c₁ + 1 = c₁ := hiff.mpr rfl
      rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;> exact absurd hbad (by decide)
    · rw [h1, h2] at hd; exact absurd hd (by decide)
  subst hu
  refine ⟨rfl, ?_⟩
  rcases exists_dot_eq_one hu₁ with ⟨e₁, he₁⟩
  have he₁' : dotProduct u₁ e₁ = 1 := by rw [dot_comm]; exact he₁
  let w₀ : Fin n → ZMod 2 := if c₁ = 0 then 0 else e₁
  have hw₀1 : dotProduct u₁ w₀ = c₁ := by
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;> simp [w₀, he₁']
  exact hw₀1.symm.trans ((hmem w₀).mp hw₀1)

/-! ### Section 3: Every crooked function is APN, Walsh vanishing, and zero-sum orthogonality -/

/-- Every crooked function is APN: for every `a ≠ 0` and every `b`, the derivative equation
`Der F a x = b` has either `0` or `2` solutions. -/
theorem card_der_fiber_of_isCrooked {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hC : IsCrooked F) {a : Fin n → ZMod 2} (ha : a ≠ 0) (b : Fin n → ZMod 2) :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => Der F a x = b)).card = 0 ∨
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => Der F a x = b)).card = 2 := by
  have hn1 : 1 ≤ n := by
    rcases hC a ha with ⟨_, _, hdim, _⟩
    omega
  rcases (isCrooked_iff_exists_orthoderivative F).mp hC a ha with ⟨u, c, hu0, hrange⟩
  let Im := Finset.univ.filter (fun w : Fin n → ZMod 2 => dotProduct u w = c)
  have hIm_card : Im.card = 2 ^ (n - 1) := card_hyperplane_coset hn1 hu0 c
  have hmem_Im : ∀ w : Fin n → ZMod 2, w ∈ Im ↔ w ∈ Set.range (Der F a) := by
    intro w
    rw [hrange]
    simp [Im]
  have hge2 : ∀ w ∈ Im, 2 ≤ (Finset.univ.filter (fun x : Fin n → ZMod 2 => Der F a x = w)).card := by
    intro w hw
    rcases (hmem_Im w).mp hw with ⟨x, hx⟩
    have hx_ne : x ≠ x + a := by
      intro h
      have := congrArg (fun t => x + t) h
      rw [add_self_vec, add_cancel_left_vec] at this
      exact ha this.symm
    have hxa : Der F a (x + a) = w := by
      unfold Der
      rw [add_cancel_right_vec, add_comm]
      exact hx
    have hsub : ({x, x + a} : Finset (Fin n → ZMod 2)) ⊆
        Finset.univ.filter (fun y : Fin n → ZMod 2 => Der F a y = w) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩
    have h2 : ({x, x + a} : Finset (Fin n → ZMod 2)).card = 2 := Finset.card_pair hx_ne
    calc 2 = ({x, x + a} : Finset (Fin n → ZMod 2)).card := h2.symm
      _ ≤ (Finset.univ.filter (fun y : Fin n → ZMod 2 => Der F a y = w)).card :=
          Finset.card_le_card hsub
  have hsum_fibers :
      (∑ w ∈ Im, (Finset.univ.filter (fun x : Fin n → ZMod 2 => Der F a x = w)).card) = 2 ^ n := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → ZMod 2)), Der F a x ∈ Im := by
      intro x _
      exact (hmem_Im (Der F a x)).mpr ⟨x, rfl⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, card_vec] at hpart
    exact hpart.symm
  have hsum_eq :
      (∑ _w ∈ Im, (2 : ℕ)) =
      ∑ w ∈ Im, (Finset.univ.filter (fun x : Fin n → ZMod 2 => Der F a x = w)).card := by
    rw [hsum_fibers, Finset.sum_const, hIm_card, smul_eq_mul, mul_comm]
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have heq2 : ∀ w ∈ Im, (Finset.univ.filter (fun x : Fin n → ZMod 2 => Der F a x = w)).card = 2 := by
    intro w hw
    exact ((Finset.sum_eq_sum_iff_of_le hge2).mp hsum_eq w hw).symm
  by_cases hb : b ∈ Im
  · right; exact heq2 b hb
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hb ((hmem_Im b).mpr ⟨x, hx⟩)

/-- Every crooked function satisfies the APN Sidon / 2-plane property. -/
theorem four_sum_ne_zero_of_isCrooked {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hC : IsCrooked F) {x y z : Fin n → ZMod 2} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    F x + F y + F z + F (x + y + z) ≠ 0 := by
  intro hsum
  let a : Fin n → ZMod 2 := x + y
  let b : Fin n → ZMod 2 := F x + F y
  have ha : a ≠ 0 := fun h => hxy ((add_eq_zero_iff_vec x y).mp h)
  let w : Fin n → ZMod 2 := x + y + z
  let S := Finset.univ.filter (fun u : Fin n → ZMod 2 => Der F a u = b)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold Der; dsimp only [a, b]; rw [add_cancel_left_vec]⟩
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold Der; dsimp only [a, b]
    have hya : y + (x + y) = x := by rw [add_comm x y, add_cancel_left_vec]
    rw [hya, add_comm]⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold Der; dsimp only [a, b]
    have hza : z + (x + y) = w := by simp [w, add_comm]
    rw [hza]
    have h1 : (F x + F y) + (F z + F w) = 0 := by simpa [w, add_assoc] using hsum
    exact ((add_eq_zero_iff_vec (F x + F y) (F z + F w)).mp h1).symm⟩
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold Der; dsimp only [a, b]
    have hwa : w + (x + y) = z := by
      simp only [w]; rw [add_comm (x + y) z, add_assoc, add_self_vec, add_zero]
    rw [hwa, add_comm]
    have h1 : (F x + F y) + (F z + F w) = 0 := by simpa [w, add_assoc] using hsum
    exact ((add_eq_zero_iff_vec (F x + F y) (F z + F w)).mp h1).symm⟩
  have hxw : x ≠ w := by
    intro h
    have h' := congrArg (fun u => x + u) h
    rw [add_self_vec] at h'
    have h'' : x + w = y + z := by simp only [w]; rw [add_assoc, add_cancel_left_vec]
    rw [h''] at h'
    exact hyz ((add_eq_zero_iff_vec y z).mp h'.symm)
  have hyw : y ≠ w := by
    intro h
    have h' := congrArg (fun u => y + u) h
    rw [add_self_vec] at h'
    have h'' : y + w = x + z := by
      simp only [w]; rw [add_comm x y, add_assoc, add_cancel_left_vec]
    rw [h''] at h'
    exact hxz ((add_eq_zero_iff_vec x z).mp h'.symm)
  have hzw : z ≠ w := by
    intro h
    have h' := congrArg (fun u => u + z) h
    rw [add_self_vec] at h'
    have h'' : w + z = x + y := by simp only [w, add_cancel_right_vec]
    rw [h''] at h'
    exact hxy ((add_eq_zero_iff_vec x y).mp h'.symm)
  have hsub : ({x, y, z, w} : Finset (Fin n → ZMod 2)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({x, y, z, w} : Finset (Fin n → ZMod 2)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzw]
    · simp [hyz, hyw]
    · simp [hxy, hxz, hxw]
  have hle := Finset.card_le_card hsub
  rw [hcard4] at hle
  have hF_ab : S.card = 0 ∨ S.card = 2 := card_der_fiber_of_isCrooked hC ha b
  rcases hF_ab with h0 | h2 <;> omega

/-- Linear-structure Walsh vanishing: if `u ⬝ᵥ Der F a x = c` for all `x`, then every Walsh
coefficient `W_F(α, u)` with `α ⬝ᵥ a + c = 1` vanishes. -/
theorem walsh_eq_zero_of_orthoderivative {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    {a u : Fin n → ZMod 2} {c : ZMod 2}
    (hconst : ∀ x : Fin n → ZMod 2, dotProduct u (Der F a x) = c)
    {α : Fin n → ZMod 2} (hodd : dotProduct α a + c = 1) :
    (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α x + dotProduct u (F x)).val) = 0 := by
  have hshift :
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α x + dotProduct u (F x)).val) =
      ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α (x + a) + dotProduct u (F (x + a))).val :=
    (Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)).symm
  have hneg :
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α (x + a) + dotProduct u (F (x + a))).val) =
      -(∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct α x + dotProduct u (F x)).val) := by
    rw [← Finset.sum_neg_distrib]
    congr 1; funext x
    have hfxa : dotProduct u (F (x + a)) = dotProduct u (F x) + c := by
      have h1 := hconst x
      unfold Der at h1
      rw [dot_add_right] at h1
      have h2 := congrArg (dotProduct u (F x) + ·) h1
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h2
      exact h2
    have hexp : dotProduct α (x + a) + dotProduct u (F (x + a)) =
        (dotProduct α x + dotProduct u (F x)) + (dotProduct α a + c) := by
      rw [dot_add_right, hfxa]; ring
    rw [hexp, hodd, chi_add, chi_one]
    ring
  linarith

/-- For `n ≥ 2`, the total sum `∑ x, F x` is orthogonal to every ortho-derivative `u`. -/
theorem dot_sum_eq_zero_of_orthoderivative {n : ℕ} (hn : 2 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) {a u : Fin n → ZMod 2} {c : ZMod 2}
    (ha : a ≠ 0) (hconst : ∀ x : Fin n → ZMod 2, dotProduct u (Der F a x) = c) :
    dotProduct u (∑ x : Fin n → ZMod 2, F x) = 0 := by
  have hdot_sum : dotProduct u (∑ x : Fin n → ZMod 2, F x) =
      ∑ x : Fin n → ZMod 2, dotProduct u (F x) := by
    unfold dotProduct
    calc ∑ i : Fin n, u i * (∑ x : Fin n → ZMod 2, F x) i
        = ∑ i : Fin n, ∑ x : Fin n → ZMod 2, u i * F x i := by
            congr 1; funext i; rw [Finset.sum_apply, Finset.mul_sum]
      _ = ∑ x : Fin n → ZMod 2, ∑ i : Fin n, u i * F x i := Finset.sum_comm
  rw [hdot_sum]
  rcases exists_dot_eq_one ha with ⟨e, he⟩
  let S0 := Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct e x = 0)
  let S1 := Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct e x = 1)
  have hunion : (Finset.univ : Finset (Fin n → ZMod 2)) = S0 ∪ S1 := by
    ext x
    simp only [S0, S1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact zmod2_eq_zero_or_one (dotProduct e x)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1
    exact absurd e1 (by decide)
  have hsum1 : (∑ x ∈ S1, dotProduct u (F x)) = ∑ x ∈ S0, dotProduct u (F (x + a)) := by
    symm
    refine Finset.sum_bij (fun x _ => x + a) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [dot_add_right, hx, he, zero_add]
    · intro x₁ _ x₂ _ h
      have := congrArg (fun t => t + a) h
      simpa [add_cancel_right_vec] using this
    · intro x hx
      refine ⟨x + a, ?_, add_cancel_right_vec x a⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [dot_add_right, hx, he]; decide
    · intro _ _; rfl
  rw [hunion, Finset.sum_union hdisj, hsum1, ← Finset.sum_add_distrib]
  have hpair : ∀ x ∈ S0, dotProduct u (F x) + dotProduct u (F (x + a)) = c := by
    intro x _
    rw [← dot_add_right]
    exact hconst x
  rw [Finset.sum_congr rfl hpair, Finset.sum_const]
  have he0 : e ≠ 0 := by
    intro h; subst h; rw [dot_zero_left] at he; exact absurd he (by decide)
  have hcard : S0.card = 2 ^ (n - 1) := by
    have heq : S0 = Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct x e = 0) := by
      ext x; simp [S0, dot_comm]
    rw [heq]
    exact card_hyperplane (by omega) he0
  rw [hcard]
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hk2 : k = n - 2 := by omega
    rw [hk, hk2, pow_succ, mul_comm]
  rw [hpow, mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, smul_zero]

/-! ### Section 4: Third-derivative characterization of `IsQuadratic` and proof for all `n ≤ 3` -/

/-- `F` is quadratic iff every second derivative `x ↦ Der F a x + Der F a (x + b)` is constant. -/
theorem isQuadratic_iff_second_der_const {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsQuadratic F ↔ ∀ a b x : Fin n → ZMod 2,
      Der F a x + Der F a (x + b) = Der F a 0 + Der F a b := by
  constructor
  · intro hQ a b x
    rcases hQ a with ⟨L, c, hL⟩
    rw [hL x, hL (x + b), hL 0, hL b, map_add, map_zero, zero_add]
    calc (L x + c) + (L x + L b + c)
        = ((L x + L x) + (c + c)) + L b := by abel
      _ = L b := by simp [add_self_vec]
      _ = (c + c) + L b := by simp [add_self_vec]
      _ = c + (L b + c) := by abel
  · intro h2 a
    let Lfun : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => Der F a x + Der F a 0
    have hLadd : ∀ x y : Fin n → ZMod 2, Lfun (x + y) = Lfun x + Lfun y := by
      intro x y
      dsimp only [Lfun]
      have h := h2 a y x
      have h' := congrArg (Der F a x + Der F a 0 + ·) h
      calc Der F a (x + y) + Der F a 0
          = (Der F a x + Der F a 0) + (Der F a x + Der F a (x + y)) := by
              calc Der F a (x + y) + Der F a 0
                  = (Der F a x + Der F a x) + (Der F a 0 + Der F a (x + y)) := by
                      simp [add_self_vec, add_comm]
                _ = (Der F a x + Der F a 0) + (Der F a x + Der F a (x + y)) := by abel
        _ = (Der F a x + Der F a 0) + (Der F a 0 + Der F a y) := by rw [h]
        _ = (Der F a x + Der F a 0) + (Der F a y + Der F a 0) := by rw [add_comm (Der F a 0)]
    have hL0 : Lfun 0 = 0 := by simp [Lfun, add_self_vec]
    let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := Lfun
        map_add' := hLadd
        map_smul' := fun r x => by
          rcases zmod2_eq_zero_or_one r with rfl | rfl
          · simp [hL0]
          · simp }
    refine ⟨L, Der F a 0, ?_⟩
    intro x
    change Der F a x = (Der F a x + Der F a 0) + Der F a 0
    rw [add_cancel_right_vec]

/-- Every function `F : 𝔽₂ⁿ → 𝔽₂ⁿ` with `n ≤ 2` is quadratic (even without assuming crookedness). -/
theorem isQuadratic_of_le_two {n : ℕ} (hn : n ≤ 2)
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : IsQuadratic F := by
  rw [isQuadratic_iff_second_der_const]
  intro a b x
  unfold Der
  by_cases ha : a = 0
  · subst ha; simp [add_self_vec]
  by_cases hb : b = 0
  · subst hb; simp [add_self_vec]
  by_cases hab : a = b
  · subst hab
    have hlhs : F x + F (x + a) + (F (x + a) + F (x + a + a)) = 0 := by
      calc F x + F (x + a) + (F (x + a) + F (x + a + a))
          = (F x + F (x + a + a)) + (F (x + a) + F (x + a)) := by abel
        _ = 0 := by simp [add_cancel_right_vec, add_self_vec]
    have hrhs : F 0 + F (0 + a) + (F a + F (a + a)) = 0 := by
      rw [zero_add, add_self_vec]
      calc F 0 + F a + (F a + F 0)
          = (F 0 + F 0) + (F a + F a) := by abel
        _ = 0 := by simp [add_self_vec]
    rw [hlhs, hrhs]
  -- Now a, b ≠ 0 and a ≠ b, so {0, a, b, a+b} has 4 distinct elements, forcing n = 2 and = univ!
  have hab0 : a + b ≠ 0 := fun h => hab ((add_eq_zero_iff_vec a b).mp h)
  have haba : a + b ≠ a := by
    intro h; have := congrArg (a + ·) h; rw [add_cancel_left_vec, add_self_vec] at this; exact hb this
  have habb : a + b ≠ b := by
    intro h; have := congrArg (· + b) h; rw [add_cancel_right_vec, add_self_vec] at this; exact ha this
  have hcard4 : ({0, a, b, a + b} : Finset (Fin n → ZMod 2)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [habb.symm]
    · simp [hab, haba.symm]
    · simp [Ne.symm ha, Ne.symm hb, hab0.symm]
  have hle_univ : ({0, a, b, a + b} : Finset (Fin n → ZMod 2)).card ≤ 2 ^ n := by
    calc ({0, a, b, a + b} : Finset (Fin n → ZMod 2)).card
        ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  have hn2 : n = 2 := by
    rw [hcard4] at hle_univ
    interval_cases n <;> norm_num at hle_univ
    rfl
  subst hn2
  have huniv0 : ({0, a, b, a + b} : Finset (Fin 2 → ZMod 2)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hcard4, card_vec]; norm_num
  have hunivx : ({x, x + a, x + b, x + b + a} : Finset (Fin 2 → ZMod 2)) = Finset.univ := by
    have himg : ({0, a, b, a + b} : Finset (Fin 2 → ZMod 2)).image (fun y => x + y) =
        {x, x + a, x + b, x + b + a} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨z, rfl | rfl | rfl | rfl, rfl⟩
        · left; simp
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; abel
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, by simp⟩
        · exact ⟨a, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨b, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨a + b, Or.inr (Or.inr (Or.inr rfl)), by abel⟩
    rw [← himg, huniv0]
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by
      have := congrArg (x + ·) h; simpa [add_cancel_left_vec] using this)]
    simp
  have hsum0 : F 0 + F (0 + a) + (F b + F (b + a)) = ∑ y : Fin 2 → ZMod 2, F y := by
    rw [← huniv0, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [zero_add, add_comm b a]; abel
    · simp [habb.symm]
    · simp [hab, haba.symm]
    · simp [Ne.symm ha, Ne.symm hb, hab0.symm]
  have hsumx : F x + F (x + a) + (F (x + b) + F (x + b + a)) = ∑ y : Fin 2 → ZMod 2, F y := by
    have hne1 : x ≠ x + a := fun h => ha (by have := congrArg (x + ·) h; simpa [add_self_vec, add_cancel_left_vec] using this.symm)
    have hne2 : x ≠ x + b := fun h => hb (by have := congrArg (x + ·) h; simpa [add_self_vec, add_cancel_left_vec] using this.symm)
    have hne3 : x ≠ x + b + a := fun h => hab0 (by
      have := congrArg (x + ·) h
      have h' : x + (x + b + a) = a + b := by
        calc x + (x + b + a) = (x + x) + (a + b) := by abel
          _ = a + b := by simp [add_self_vec]
      rw [add_self_vec, h'] at this
      exact this.symm)
    have hne4 : x + a ≠ x + b := fun h => hab (by have := congrArg (x + ·) h; simpa [add_cancel_left_vec] using this)
    have hne5 : x + a ≠ x + b + a := fun h => hb (by
      have := congrArg (fun t => x + t + a) h
      have hl : x + (x + a) + a = 0 := by rw [add_cancel_left_vec, add_self_vec]
      have hr : x + (x + b + a) + a = b := by
        calc x + (x + b + a) + a = (x + x) + b + (a + a) := by abel
          _ = b := by simp [add_self_vec]
      rw [hl, hr] at this
      exact this.symm)
    have hne6 : x + b ≠ x + b + a := fun h => ha (by
      have := congrArg ((x + b) + ·) h
      rw [add_self_vec, add_cancel_left_vec] at this
      exact this.symm)
    rw [← hunivx, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · abel
    · simp [hne6]
    · simp [hne4, hne5]
    · simp [hne1, hne2, hne3]
  rw [hsumx, hsum0]

lemma sum_symmDiff_vec {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (A B : Finset (Fin n → ZMod 2)) :
    (∑ x ∈ A, F x) + (∑ x ∈ B, F x) = ∑ x ∈ symmDiff A B, F x := by
  have hA : ∑ x ∈ A, F x = (∑ x ∈ A \ B, F x) + (∑ x ∈ A ∩ B, F x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ x ∈ B, F x = (∑ x ∈ B \ A, F x) + (∑ x ∈ A ∩ B, F x) := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hSD : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hA, hB, hSD, Finset.sum_union hdisj]
  calc (∑ x ∈ A \ B, F x) + (∑ x ∈ A ∩ B, F x) + ((∑ x ∈ B \ A, F x) + (∑ x ∈ A ∩ B, F x))
      = ((∑ x ∈ A \ B, F x) + (∑ x ∈ B \ A, F x)) +
          ((∑ x ∈ A ∩ B, F x) + (∑ x ∈ A ∩ B, F x)) := by abel
    _ = (∑ x ∈ A \ B, F x) + (∑ x ∈ B \ A, F x) := by rw [add_self_vec, add_zero]

lemma plane_of_hyperplane_three {u : Fin 3 → ZMod 2} (hu : u ≠ 0) :
    ∃ a b : Fin 3 → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0) = {0, a, b, a + b} := by
  let W := Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0)
  have hcard : W.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hu
    have heq : W = Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct x u = 0) := by
      ext x; simp [W, dot_comm]
    rw [heq, h]; norm_num
  have h0 : (0 : Fin 3 → ZMod 2) ∈ W := by simp [W]
  have ha_ex : (W.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0, hcard]; omega
  rcases ha_ex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have haW : a ∈ W := (Finset.mem_erase.mp ha).2
  have hb_ex : ((W.erase 0).erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem h0, hcard]; omega
  rcases hb_ex with ⟨b, hb⟩
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hb' : b ∈ W.erase 0 := (Finset.mem_erase.mp hb).2
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb').1
  have hbW : b ∈ W := (Finset.mem_erase.mp hb').2
  have habW : a + b ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at haW hbW ⊢
    rw [dot_add_right, haW, hbW, zero_add]
  have hab0 : a + b ≠ 0 := fun h => hba.symm ((add_eq_zero_iff_vec a b).mp h)
  have haba : a + b ≠ a := by
    intro h; have := congrArg (a + ·) h; rw [add_cancel_left_vec, add_self_vec] at this; exact hb0 this
  have habb : a + b ≠ b := by
    intro h; have := congrArg (· + b) h; rw [add_cancel_right_vec, add_self_vec] at this; exact ha0 this
  refine ⟨a, b, ha0, hb0, hba.symm, ?_⟩
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
    · simp [habb.symm]
    · simp [hba.symm, haba.symm]
    · simp [ha0.symm, hb0.symm, hab0.symm]

lemma plane_of_symmDiff_three {u v : Fin 3 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ x y z : Fin 3 → ZMod 2, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      symmDiff (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct u w = 0))
               (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct v w = 0)) =
        {x, y, z, x + y + z} := by
  let Wu := Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct u w = 0)
  let Wv := Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct v w = 0)
  have hcu : Wu.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hu
    have heq : Wu = Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct w u = 0) := by
      ext w; simp [Wu, dot_comm]
    rw [heq, h]; norm_num
  have hcv : Wv.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hv
    have heq : Wv = Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct w v = 0) := by
      ext w; simp [Wv, dot_comm]
    rw [heq, h]; norm_num
  have hne_W : Wu ≠ Wv := by
    intro heq
    have huv0 : u + v ≠ 0 := fun h => huv ((add_eq_zero_iff_vec u v).mp h)
    rcases exists_dot_eq_one huv0 with ⟨e, he⟩
    rw [dot_comm, dot_add_left] at he
    have hmem : e ∈ Wu ↔ e ∈ Wv := by rw [heq]
    simp only [Wu, Wv, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases zmod2_eq_zero_or_one (dotProduct u e) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dotProduct v e) with h2 | h2
    · rw [h1, h2] at he; exact absurd he (by decide)
    · have h2' := hmem.mp h1; rw [h2'] at h2; exact absurd h2 (by decide)
    · have h1' := hmem.mpr h2; rw [h1'] at h1; exact absurd h1 (by decide)
    · rw [h1, h2] at he; exact absurd he (by decide)
  have hb_ex : (Wu \ Wv).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne_W (Finset.eq_of_subset_of_card_le h (by omega))
  have hc_ex : (Wv \ Wu).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne_W (Finset.eq_of_subset_of_card_le h (by omega)).symm
  rcases hb_ex with ⟨b, hb⟩
  rcases hc_ex with ⟨c, hc⟩
  have hbu : dotProduct u b = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
  have hbv : dotProduct v b = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h0⟩)
  have hcv_eq : dotProduct v c = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
  have hcu_eq : dotProduct u c = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩)
  have hbij_u : (Wu ∩ Wv).card = (Wu \ Wv).card := by
    refine Finset.card_bij (fun w _ => w + b) ?_ ?_ ?_
    · intro w hw
      have hwu := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
      have hwv := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hwu, hbu, zero_add]
      · intro hmem
        have h0 := (Finset.mem_filter.mp hmem).2
        rw [dot_add_right, hwv, hbv, zero_add] at h0
        exact absurd h0 (by decide)
    · intro w₁ _ w₂ _ h
      have := congrArg (fun t => t + b) h
      simpa [add_cancel_right_vec] using this
    · intro w hw
      refine ⟨w + b, ?_, add_cancel_right_vec w b⟩
      have hwu := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hwv : dotProduct v w = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h0⟩)
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [dot_add_right, hwu, hbu, zero_add]
      · rw [dot_add_right, hwv, hbv]; decide
  have hpart_u : (Wu \ Wv).card + (Wu ∩ Wv).card = Wu.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Wu Wv), Finset.sdiff_union_inter]
  have hpart_v : (Wv \ Wu).card + (Wu ∩ Wv).card = Wv.card := by
    rw [Finset.inter_comm Wu Wv, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Wv Wu),
      Finset.sdiff_union_inter]
  have hinter_card : (Wu ∩ Wv).card = 2 := by omega
  have hsd_card : (symmDiff Wu Wv).card = 4 := by
    have hSD : symmDiff Wu Wv = (Wu \ Wv) ∪ (Wv \ Wu) := rfl
    have hdisj : Disjoint (Wu \ Wv) (Wv \ Wu) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hSD, Finset.card_union_of_disjoint hdisj]
    omega
  have h0in : (0 : Fin 3 → ZMod 2) ∈ Wu ∩ Wv := by simp [Wu, Wv]
  have ha_ex : ((Wu ∩ Wv).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0in, hinter_card]; omega
  rcases ha_ex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have haI : a ∈ Wu ∩ Wv := (Finset.mem_erase.mp ha).2
  have hau : dotProduct u a = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp haI).1).2
  have hav : dotProduct v a = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp haI).2).2
  have hsum_eq : b + (b + a) + c = c + a := by rw [add_cancel_left_vec, add_comm]
  have h1 : b ≠ b + a := by
    intro h; have := congrArg (b + ·) h; rw [add_self_vec, add_cancel_left_vec] at this; exact ha0 this.symm
  have h2 : b ≠ c := by
    intro h; subst h; rw [hbu] at hcu_eq; exact absurd hcu_eq (by decide)
  have h3 : b + a ≠ c := by
    intro h; have := congrArg (dotProduct u) h; rw [dot_add_right, hbu, hau, zero_add, hcu_eq] at this; exact absurd this (by decide)
  have h4 : b ≠ c + a := by
    intro h; have := congrArg (dotProduct u) h; rw [hbu, dot_add_right, hcu_eq, hau, add_zero] at this; exact absurd this (by decide)
  have h5 : b + a ≠ c + a := by
    intro h; have := congrArg (· + a) h; rw [add_cancel_right_vec, add_cancel_right_vec] at this; exact h2 this
  have h6 : c ≠ c + a := by
    intro h; have := congrArg (c + ·) h; rw [add_self_vec, add_cancel_left_vec] at this; exact ha0 this.symm
  refine ⟨b, b + a, c, h1, h2, h3, ?_⟩
  rw [hsum_eq]
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hSD : symmDiff Wu Wv = (Wu \ Wv) ∪ (Wv \ Wu) := rfl
    rw [hSD]
    rcases hw with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ hb
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hbu, hau, zero_add]
      · intro hm
        have h0 := (Finset.mem_filter.mp hm).2
        rw [dot_add_right, hbv, hav, add_zero] at h0
        exact absurd h0 (by decide)
    · exact Finset.mem_union_right _ hc
    · apply Finset.mem_union_right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hcv_eq, hav, zero_add]
      · intro hm
        have h0 := (Finset.mem_filter.mp hm).2
        rw [dot_add_right, hcu_eq, hau, add_zero] at h0
        exact absurd h0 (by decide)
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hsd_card]
    · simp [h6]
    · simp [h3, h5]
    · simp [h1, h2, h4]

lemma sum_nonzero_three :
    (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y ≠ 0), y) = 0 := by
  have hall : (∑ y : Fin 3 → ZMod 2, y) = 0 := by
    funext i
    rw [Finset.sum_apply]
    let ei : Fin 3 → ZMod 2 := Pi.single i (1 : ZMod 2)
    let S1 := Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y i = 1)
    have hcard1 : S1.card = 4 := by
      have hdot : S1 = Finset.univ.filter (fun y : Fin 3 → ZMod 2 => dotProduct ei y = 1) := by
        ext y
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hd : dotProduct ei y = y i := by
          rw [dotProduct, Finset.sum_eq_single i]
          · simp [ei, Pi.single_eq_same]
          · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hd]
      rw [hdot]
      have hei : ei ≠ 0 := by
        intro h; have := congrFun h i; simp [ei, Pi.single_eq_same] at this
      have hc := card_hyperplane_coset (by decide : 1 ≤ 3) hei 1
      simpa using hc
    have hsum1 : (∑ y : Fin 3 → ZMod 2, y i) = ∑ _y ∈ S1, (1 : ZMod 2) := by
      symm; rw [Finset.sum_filter]; congr 1; funext y
      rcases zmod2_eq_zero_or_one (y i) with h | h <;> simp [h]
    rw [hsum1, Finset.sum_const, hcard1]
    change (4 : ℕ) • (1 : ZMod 2) = 0
    decide
  have hsplit : (∑ y : Fin 3 → ZMod 2, y) =
      (0 : Fin 3 → ZMod 2) + ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y ≠ 0), y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2))]
    refine congrArg ((0 : Fin 3 → ZMod 2) + ·) (Finset.sum_congr ?_ (fun _ _ => rfl))
    ext y; simp [Finset.mem_erase]
  rw [hall, zero_add] at hsplit
  exact hsplit.symm

lemma count_hyperplanes_odd_three (x : Fin 3 → ZMod 2) :
    ((Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
      (fun u => dotProduct u x = 0)).card % 2 = 1 := by
  by_cases hx : x = 0
  · subst hx
    have heq : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
        (fun u => dotProduct u 0 = 0) = (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0 := by
      ext u; simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
    decide
  · have hhyp := card_hyperplane (by decide : 1 ≤ 3) hx
    have h0in : (0 : Fin 3 → ZMod 2) ∈
        Finset.univ.filter (fun u : Fin 3 → ZMod 2 => dotProduct u x = 0) := by simp
    have heq : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
        (fun u => dotProduct u x = 0) =
        (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => dotProduct u x = 0)).erase 0 := by
      ext u; simp [Finset.mem_erase, and_comm]
    rw [heq, Finset.card_erase_of_mem h0in, hhyp]
    decide

lemma nsmul_vec_eq_of_mod_two_eq_one {n : ℕ} (k : ℕ) (hk : k % 2 = 1) (v : Fin n → ZMod 2) :
    k • v = v := by
  have hdiv : k = 2 * (k / 2) + 1 := by omega
  rw [hdiv, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, add_self_vec, smul_zero, zero_add]

lemma sum_four_ne_zero_of_isCrooked {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hC : IsCrooked F) {x y z : Fin n → ZMod 2} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ w ∈ ({x, y, z, x + y + z} : Finset (Fin n → ZMod 2)), F w) ≠ 0 := by
  have hxw : x ≠ x + y + z := by
    intro h; have h' := congrArg (x + ·) h; rw [add_self_vec] at h'
    have h'' : x + (x + y + z) = y + z := by rw [add_assoc, add_cancel_left_vec]
    rw [h''] at h'; exact hyz ((add_eq_zero_iff_vec y z).mp h'.symm)
  have hyw : y ≠ x + y + z := by
    intro h; have h' := congrArg (y + ·) h; rw [add_self_vec] at h'
    have h'' : y + (x + y + z) = x + z := by rw [add_comm x y, add_assoc, add_cancel_left_vec]
    rw [h''] at h'; exact hxz ((add_eq_zero_iff_vec x z).mp h'.symm)
  have hzw : z ≠ x + y + z := by
    intro h; have h' := congrArg (· + z) h; rw [add_self_vec, add_cancel_right_vec] at h'
    exact hxy ((add_eq_zero_iff_vec x y).mp h'.symm)
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simpa [add_assoc] using four_sum_ne_zero_of_isCrooked hC hxy hxz hyz
  · simp [hzw]
  · simp [hyz, hyw]
  · simp [hxy, hxz, hxw]

lemma sum_eq_zero_of_isCrooked_three {F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)} (hC : IsCrooked F) :
    (∑ x : Fin 3 → ZMod 2, F x) = 0 := by
  let U : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)
  let W : (Fin 3 → ZMod 2) → Finset (Fin 3 → ZMod 2) :=
    fun u => Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0)
  let s : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun u => ∑ x ∈ W u, F x
  have hs_ne0 : ∀ u ∈ U, s u ∈ U := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    rcases plane_of_hyperplane_three hu0 with ⟨a, b, ha, hb, hab, hW⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∑ x ∈ W u, F x) ≠ 0
    have hW' : W u = {0, a, b, 0 + a + b} := by simpa [zero_add] using hW
    rw [hW']
    exact sum_four_ne_zero_of_isCrooked hC ha.symm hb.symm hab
  have hs_inj : Set.InjOn s (U : Set (Fin 3 → ZMod 2)) := by
    intro u hu v hv huv
    by_contra hne
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    rcases plane_of_symmDiff_three hu0 hv0 hne with ⟨x, y, z, hxy, hxz, hyz, hSD⟩
    have hzero : ∑ w ∈ symmDiff (W u) (W v), F w = 0 := by
      rw [← sum_symmDiff_vec F (W u) (W v)]
      change s u + s v = 0
      rw [huv, add_self_vec]
    rw [hSD] at hzero
    exact sum_four_ne_zero_of_isCrooked hC hxy hxz hyz hzero
  have himg : U.image s = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      exact hs_ne0 u hu
    · rw [Finset.card_image_of_injOn hs_inj]
  have hsum_s_zero : (∑ u ∈ U, s u) = 0 := by
    have himg_sum := Finset.sum_image (f := id) (g := s) (s := U)
      (fun u hu v hv h => hs_inj hu hv h)
    rw [himg] at himg_sum
    simpa using himg_sum.symm.trans sum_nonzero_three
  have hdouble : (∑ u ∈ U, s u) = ∑ x : Fin 3 → ZMod 2, F x := by
    calc ∑ u ∈ U, ∑ x ∈ W u, F x
        = ∑ u ∈ U, ∑ x : Fin 3 → ZMod 2, if dotProduct u x = 0 then F x else 0 := by
            congr 1; funext u; rw [Finset.sum_filter]
      _ = ∑ x : Fin 3 → ZMod 2, ∑ u ∈ U, if dotProduct u x = 0 then F x else 0 := Finset.sum_comm
      _ = ∑ x : Fin 3 → ZMod 2, (U.filter (fun u => dotProduct u x = 0)).card • F x := by
            congr 1; funext x; rw [← Finset.sum_filter, Finset.sum_const]
      _ = ∑ x : Fin 3 → ZMod 2, F x := by
            congr 1; funext x
            exact nsmul_vec_eq_of_mod_two_eq_one _ (count_hyperplanes_odd_three x) (F x)
  rw [← hdouble, hsum_s_zero]

/-- Complete unconditional proof of `crooked-nonquadratic` for `n = 3`. -/
theorem isQuadratic_of_isCrooked_three {F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)}
    (hC : IsCrooked F) : IsQuadratic F := by
  rw [isQuadratic_iff_second_der_const]
  intro a b x
  unfold Der
  by_cases ha : a = 0
  · subst ha; simp [add_self_vec]
  by_cases hb : b = 0
  · subst hb; simp [add_self_vec]
  by_cases hab : a = b
  · subst hab
    have hlhs : F x + F (x + a) + (F (x + a) + F (x + a + a)) = 0 := by
      calc F x + F (x + a) + (F (x + a) + F (x + a + a))
          = (F x + F (x + a + a)) + (F (x + a) + F (x + a)) := by abel
        _ = 0 := by simp [add_cancel_right_vec, add_self_vec]
    have hrhs : F 0 + F (0 + a) + (F a + F (a + a)) = 0 := by
      rw [zero_add, add_self_vec]
      calc F 0 + F a + (F a + F 0)
          = (F 0 + F 0) + (F a + F a) := by abel
        _ = 0 := by simp [add_self_vec]
    rw [hlhs, hrhs]
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hxa : x = a
  · subst hxa
    rw [zero_add, add_self_vec, add_comm x b, add_cancel_right_vec]
    abel
  by_cases hxb : x = b
  · subst hxb
    rw [zero_add, add_self_vec]
    abel
  by_cases hxab : x = a + b
  · subst hxab
    have h1 : a + b + a = b := by rw [add_comm a b, add_cancel_right_vec]
    have h2 : a + b + b = a := add_cancel_right_vec a b
    rw [h1, h2, add_self_vec, zero_add, add_comm b a]
    abel
  -- Otherwise S0 = {0, a, b, a+b} and S1 = S0 + x are disjoint 4-element sets covering 𝔽₂³!
  have hab0 : a + b ≠ 0 := fun h => hab ((add_eq_zero_iff_vec a b).mp h)
  have haba : a + b ≠ a := by
    intro h; have := congrArg (a + ·) h; rw [add_cancel_left_vec, add_self_vec] at this; exact hb this
  have habb : a + b ≠ b := by
    intro h; have := congrArg (· + b) h; rw [add_cancel_right_vec, add_self_vec] at this; exact ha this
  let S0 : Finset (Fin 3 → ZMod 2) := {0, a, b, a + b}
  let S1 : Finset (Fin 3 → ZMod 2) := S0.image (fun y => x + y)
  have hS0_card : S0.card = 4 := by
    dsimp only [S0]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [habb.symm]
    · simp [hab, haba.symm]
    · simp [Ne.symm ha, Ne.symm hb, hab0.symm]
  have hS1_card : S1.card = 4 := by
    dsimp only [S1]
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by
      have := congrArg (x + ·) h; simpa [add_cancel_left_vec] using this), hS0_card]
  have hS0_add : ∀ y ∈ S0, ∀ z ∈ S0, y + z ∈ S0 := by
    have hmid : ∀ u v : Fin 3 → ZMod 2, u + (v + u) = v := fun u v => by
      rw [add_comm v u, add_cancel_left_vec]
    intro y hy z hz
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hy hz ⊢
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
      simp [add_self_vec, hmid, add_comm]
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    rcases Finset.mem_image.mp hy1 with ⟨z, hz0, hxz⟩
    have hxS0 : x ∈ S0 := by
      have : x = y + z := by rw [← hxz, add_cancel_right_vec]
      rw [this]; exact hS0_add y hy0 z hz0
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hxS0
    rcases hxS0 with rfl | rfl | rfl | rfl <;> contradiction
  have hunion : S0 ∪ S1 = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj, hS0_card, hS1_card, card_vec]; norm_num
  have hsumS0 : (∑ y ∈ S0, F y) = F 0 + F (0 + a) + (F b + F (b + a)) := by
    dsimp only [S0]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [zero_add, add_comm b a]; abel
    · simp [habb.symm]
    · simp [hab, haba.symm]
    · simp [Ne.symm ha, Ne.symm hb, hab0.symm]
  have hsumS1 : (∑ y ∈ S1, F y) = F x + F (x + a) + (F (x + b) + F (x + b + a)) := by
    dsimp only [S1]
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => by
      have := congrArg (x + ·) h; simpa [add_cancel_left_vec] using this)]
    dsimp only [S0]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have hadd : x + (a + b) = x + b + a := by abel
      rw [hadd, add_zero]; abel
    · simp [habb.symm]
    · simp [hab, haba.symm]
    · simp [Ne.symm ha, Ne.symm hb, hab0.symm]
  have htot : (∑ y ∈ S0, F y) + (∑ y ∈ S1, F y) = 0 := by
    rw [← Finset.sum_union hdisj, hunion]
    exact sum_eq_zero_of_isCrooked_three hC
  rw [hsumS0, hsumS1] at htot
  exact ((add_eq_zero_iff_vec _ _).mp htot).symm

/-! ### Section 5: Equivalent reduction hypotheses and main theorem -/

/-- Remaining open case 1 (even dimensions `n ≥ 4`): every normalized crooked function
(`F 0 = 0`, APN 2-plane property, ortho-derivative hyperplanes) has constant second derivatives. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    F 0 = 0 →
    (∀ a : Fin n → ZMod 2, a ≠ 0 →
      ∃ u : Fin n → ZMod 2, ∃ c : ZMod 2, u ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct u w = c}) →
    (∀ x y z : Fin n → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0) →
    ∀ a b x : Fin n → ZMod 2, Der F a x + Der F a (x + b) = Der F a 0 + Der F a b

/-- Remaining open case 2 (odd dimensions `n ≥ 5`): every normalized crooked function
(`F 0 = 0`, APN 2-plane property, ortho-derivative hyperplanes) has constant second derivatives. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    F 0 = 0 →
    (∀ a : Fin n → ZMod 2, a ≠ 0 →
      ∃ u : Fin n → ZMod 2, ∃ c : ZMod 2, u ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct u w = c}) →
    (∀ x y z : Fin n → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0) →
    ∀ a b x : Fin n → ZMod 2, Der F a x + Der F a (x + b) = Der F a 0 + Der F a b

theorem main : H1 → H2 → type_of% @OMA.S_crooked_nonquadratic.main := by
  intro h₁ h₂ n F hC
  by_cases hn2 : n ≤ 2
  · exact isQuadratic_of_le_two hn2 F
  by_cases hn3 : n = 3
  · subst hn3
    exact isQuadratic_of_isCrooked_three hC
  have hn4 : 4 ≤ n := by omega
  let G : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => F x + F 0
  have hDer_eq : ∀ a : Fin n → ZMod 2, Der G a = Der F a := by
    intro a; funext x; unfold Der; dsimp only [G]
    calc (F x + F 0) + (F (x + a) + F 0)
        = (F x + F (x + a)) + (F 0 + F 0) := by abel
      _ = F x + F (x + a) := by simp [add_self_vec]
  have hG0 : G 0 = 0 := by simp [G, add_self_vec]
  have hGC : IsCrooked G := by
    intro a ha
    rw [hDer_eq a]
    exact hC a ha
  have hGO := (isCrooked_iff_exists_orthoderivative G).mp hGC
  have hGAPN : ∀ x y z : Fin n → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
      G x + G y + G z + G (x + y + z) ≠ 0 :=
    fun _ _ _ hxy hxz hyz => four_sum_ne_zero_of_isCrooked hGC hxy hxz hyz
  rw [isQuadratic_iff_second_der_const]
  have hGQ : ∀ a b x : Fin n → ZMod 2, Der G a x + Der G a (x + b) = Der G a 0 + Der G a b := by
    rcases Nat.even_or_odd n with hev | hodd
    · exact h₁ n hn4 hev G hG0 hGO hGAPN
    · have hn5 : 5 ≤ n := by rcases hodd with ⟨m, hm⟩; omega
      exact h₂ n hn5 hodd G hG0 hGO hGAPN
  intro a b x
  simpa [hDer_eq a] using hGQ a b x

/-- No strength is lost: the original conjecture implies both `H1` and `H2`. -/
theorem necessary (h : type_of% @OMA.S_crooked_nonquadratic.main) : H1 ∧ H2 := by
  have common : ∀ n : ℕ, ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
      (∀ a : Fin n → ZMod 2, a ≠ 0 →
        ∃ u : Fin n → ZMod 2, ∃ c : ZMod 2, u ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct u w = c}) →
      ∀ a b x : Fin n → ZMod 2, Der F a x + Der F a (x + b) = Der F a 0 + Der F a b := by
    intro n F hO
    have hC : IsCrooked F := (isCrooked_iff_exists_orthoderivative F).mpr hO
    exact (isQuadratic_iff_second_der_const F).mp (h n F hC)
  exact ⟨fun n _ _ F _ hO _ => common n F hO, fun n _ _ F _ hO _ => common n F hO⟩

end OMA.R_crooked_nonquadratic_R1
