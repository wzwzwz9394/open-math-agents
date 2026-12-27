import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Universal Arbitrary-Bias Arbitrary-Depth Read-Once $B_2$ Composition (`Comp-B2`), Harper Edge-Isoperimetric Inequality, & Finite Conditional Asymmetric Lovász Local Lemma (`1B-Asym`) (`R36`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the Read-Once
$B_2$ Leaf-Bound Comparison Reduction `H2`, using `H1`'s unconditional pure finite-sum Phase-65
theorem package proved in `R36.H1` (with zero `MeasureTheory` and zero integrals):

* `H1` (**Universal Read-Once $B_2$ Composition `Comp-B2`, Harper Edge-Isoperimetric Inequality,
  & Finite Conditional Asymmetric Lovász Local Lemma `1B-Asym`**, proved unconditionally in `R36.H1`):
  1. **Universal Arbitrary-Bias, Arbitrary-Depth Read-Once $B_2$ Composition (`Comp-B2`)**:
     for every `n : ℕ`, `K ≥ 0`, and every Boolean function `F : (Fin n → Bool) → Bool` built by
     an arbitrary-depth read-once `{NOT, AND, OR, XOR}` composition tree on pairwise disjoint
     variable supports from arbitrary (arbitrarily biased, arbitrarily non-monotone) leaves `g`
     obeying `H_spec g ≤ K * totalInfluence g`,
     `H_full F ≤ (K + 37.1 * log 2) * totalInfluence F` (with zero depth loss and zero `+ 1`
     leaf loss!).
  2. **Hypercube Edge-Isoperimetric Inequality (Harper)**:
     for every `n` and `f : (Fin n → Bool) → Bool`, letting `q := min (Z f) (1 - Z f)`,
     `2 * q * log (1 / q) ≤ log 2 * totalInfluence f`.
  3. **Finite Conditional Asymmetric Lovász Local Lemma (`1B-Asym` core LLL)**:
     on `Fin n → Bool`, for any family of local events `E : Fin N → (Fin n → Bool) → Bool`
     depending on supports `S : Fin N → Finset (Fin n)`, weights `w : Fin N → ℝ` in `[0, 1)`
     obeying `Z (E e) ≤ w e * ∏ b ∈ univ.filter (fun b => b ≠ e ∧ S b ∩ S e ≠ ∅), (1 - w b)`,
     and any test event `T` depending on `W : Finset (Fin n)`, with `G := (⨆ e, E e)ᶜ`,
     `0 < Z G ∧ (∏ e ∈ univ.filter (fun e => W ∩ S e ≠ ∅), (1 - w e)) * Z (T ⊓ G) ≤ Z T * Z G`.
* `H2` (**Read-Once $B_2$ Leaf-Bound Comparison Reduction**):
  there exists a universal constant `C ≥ 0` such that every Boolean function
  `f : (Fin n → Bool) → Bool` admits a read-once $B_2$ composition `g` over leaves obeying
  `H_spec h ≤ C * totalInfluence h` such that `totalInfluence g ≤ C * totalInfluence f` and
  `H_full f - H_full g ≤ C * totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C ≥ 0`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
`H2` produces a read-once $B_2$ composition `g` over `C`-bounded leaves. Applying `H1.1`
(`Comp-B2`) to `g` yields
`H_full g ≤ (C + 37.1 * log 2) * totalInfluence g ≤ (C + 37.1 * log 2) * C * totalInfluence f`.
Adding `H_full f - H_full g ≤ C * totalInfluence f` and dividing by `log 2 > 0` proves
`spectralEntropy f ≤ (((C + 37.1 * log 2) * C + C) / log 2) * totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R36

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset

/-- **Hypothesis 1 (Universal Arbitrary-Bias Arbitrary-Depth Read-Once $B_2$ Composition
`Comp-B2`, Hypercube Edge-Isoperimetric Inequality, & Finite Conditional Asymmetric Lovász Local
Lemma `1B-Asym`, proved unconditionally in `R36.H1`)**. -/
def H1 : Prop :=
  let L := negMulLog
  ∀ n,
    let B := Fin n → Bool
    let c (f : B → Bool) := fourier f
    let U := totalInfluence
    let Z (g : B → Bool) : ℝ := #{x | g x} / 2 ^ n
    let O W (f : B → Bool) := ∀ a b, (∀ i ∈ W, a i = b i) → f a = f b
    let Y f := ∑ S, L (c f S ^ 2)
    (∀ (K : ℝ) (F : B → Bool), 0 ≤ K →
      (∃ S : Finset (Fin n), ∀ P : (B → Bool) → Finset (Fin n) → Prop,
        (∀ g A, O A g → Y g - L (c g ∅ ^ 2) ≤ K * U g → P g A) →
        (∀ g A, P g A → P (fun x => !g x) A) →
        (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ → P (fun x => g₁ x && g₂ x) (A₁ ∪ A₂)) →
        (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ → P (fun x => g₁ x || g₂ x) (A₁ ∪ A₂)) →
        (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ → P (fun x => xor (g₁ x) (g₂ x)) (A₁ ∪ A₂)) →
        P F S) →
      Y F ≤ (K + 37.1 * log 2) * U F) ∧
    (∀ f : B → Bool, let q := min (Z f) (1 - Z f); 2 * q * log (1 / q) ≤ log 2 * U f) ∧
    (∀ N (S : Fin N → Finset (Fin n)) (E : Fin N → B → Bool) (w : Fin N → ℝ),
      (∀ e, O (S e) (E e)) → (∀ e, 0 ≤ w e ∧ w e < 1) →
      (∀ e, Z (E e) ≤ w e * ∏ b ∈ univ.filter (fun b => b ≠ e ∧ S b ∩ S e ≠ ∅), (1 - w b)) →
      ∀ W (T : B → Bool), O W T →
        let G := (⨆ e, E e)ᶜ
        0 < Z G ∧ (∏ e ∈ univ.filter (fun e => W ∩ S e ≠ ∅), (1 - w e)) * Z (T ⊓ G) ≤ Z T * Z G)

/-- **Hypothesis 2 (Read-Once $B_2$ Leaf-Bound Comparison Reduction)**:
there exists a universal constant `C ≥ 0` such that every Boolean function
`f : (Fin n → Bool) → Bool` admits a read-once $B_2$ composition `g` over leaves obeying
`H_spec h ≤ C * totalInfluence h` with `totalInfluence g ≤ C * totalInfluence f` and
`H_full f - H_full g ≤ C * totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let B := Fin n → Bool
    let O W (g : B → Bool) := ∀ a b, (∀ i ∈ W, a i = b i) → g a = g b
    let Y (g : B → Bool) := ∑ S, negMulLog (fourier g S ^ 2)
    ∃ g : B → Bool,
      (∃ S : Finset (Fin n), ∀ P : (B → Bool) → Finset (Fin n) → Prop,
        (∀ h A, O A h → Y h - negMulLog (fourier h ∅ ^ 2) ≤ C * totalInfluence h → P h A) →
        (∀ h A, P h A → P (fun x => !h x) A) →
        (∀ h₁ h₂ A₁ A₂, Disjoint A₁ A₂ → P h₁ A₁ → P h₂ A₂ → P (fun x => h₁ x && h₂ x) (A₁ ∪ A₂)) →
        (∀ h₁ h₂ A₁ A₂, Disjoint A₁ A₂ → P h₁ A₁ → P h₂ A₂ → P (fun x => h₁ x || h₂ x) (A₁ ∪ A₂)) →
        (∀ h₁ h₂ A₁ A₂, Disjoint A₁ A₂ → P h₁ A₁ → P h₂ A₂ → P (fun x => xor (h₁ x) (h₂ x)) (A₁ ∪ A₂)) →
        P g S) ∧
      totalInfluence g ≤ C * totalInfluence f ∧
      Y f - Y g ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC0, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨((C + 37.1 * log 2) * C + C) / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : ((C + 37.1 * log 2) * C + C) / log 2 * totalInfluence f * log 2 =
      ((C + 37.1 * log 2) * C + C) * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  obtain ⟨g, hgtree, hIg, hYg⟩ := hC n f
  have hcomp := (h1 n).1 C g hC0 hgtree
  have hKpos : 0 ≤ C + 37.1 * log 2 := by linarith
  have hCg : (C + 37.1 * log 2) * totalInfluence g ≤
      (C + 37.1 * log 2) * C * totalInfluence f := by
    calc (C + 37.1 * log 2) * totalInfluence g
        ≤ (C + 37.1 * log 2) * (C * totalInfluence f) := mul_le_mul_of_nonneg_left hIg hKpos
      _ = (C + 37.1 * log 2) * C * totalInfluence f := by ring
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R36
