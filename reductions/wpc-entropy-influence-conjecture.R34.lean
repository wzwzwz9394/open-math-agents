import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: 4-Line Finite Conditional Symmetric Lovász Local Lemma, Non-Monotone Disjoint-OR (`B1.1`), & Non-Monotone Linear-Overlap Exponential-Read $k$-DNF Master FEI Inequality (`1B`) (`R34`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the
Linear-Overlap $k$-DNF Comparison Reduction `H2`, using `H1`'s unconditional pure finite-sum
probabilistic and Fourier-entropy theorem package proved in `R34.H1` (with zero `MeasureTheory`
and zero integrals):

* `H1` (**Unconditional Conditional Symmetric LLL, Non-Monotone Disjoint-OR `B1.1`, &
  Non-Monotone Linear-Overlap Exponential-Read $k$-DNF Master FEI Inequality `1B`**, proved in
  `R34.H1`):
  1. **4-Line Finite Conditional Symmetric Lovász Local Lemma**:
     on `Fin n → Bool`, for any family of local events `E : Fin N → (Fin n → Bool) → Bool`
     depending on supports `S : Fin N → Finset (Fin n)` and any test event `T` depending on `W`,
     if `0 ≤ x < 1` and `Z (E e) ≤ x * (1 - x) ^ (r (S e) - 1)` for all `e`, then with
     `G := (⨆ e, E e)ᶜ`, both `0 < Z G` and `(1 - x) ^ r W * Z (T ⊓ G) ≤ Z T * Z G`.
  2. **Non-Monotone Disjoint-OR Fourier Entropy Inequality (`B1.1`)**:
     when the supports `S a` are pairwise disjoint, `f := ⨆ a, E a` obeys
     `Y f ≤ (2 + log 16) * U f + ∑ a, (Y (E a) - negMulLog (c (E a) ∅ ^ 2)) * ∏ b ≠ a, Z ((E b)ᶜ)`.
  3. **Non-Monotone Linear-Overlap Exponential-Read $k$-DNF Master FEI Inequality (`1B`)**:
     for every `0 < p < 1`, every non-monotone $k$-DNF `f x := ⨆ e, ⨅ v ∈ S e, (x v == t e v)`
     with clause width `k`, pairwise overlap `≤ j`, read-degree `≤ d`, component labeling `q`
     of fiber size `≤ u`, and LLL margin `8 * k * d ≤ 2 ^ (k - j)`,
     `Y f ≤ (2 + 2 * log (16 / p) + (4 / 3) * (2 * log u + 5) * k * d * ((1 + p) / 2) ^ (k - j)) * U f`.
* `H2` (**Linear-Overlap $k$-DNF Comparison Reduction**):
  there exists a universal constant `C ≥ 0` such that every Boolean function
  `f : (Fin n → Bool) → Bool` admits a non-monotone linear-overlap $k$-DNF `g` obeying the
  conditions of `H1` with `1B`-constant `≤ C`, `totalInfluence g ≤ C * totalInfluence f`, and
  `Y f - Y g ≤ C * totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C ≥ 0`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
`H2` produces a comparison $k$-DNF `g` satisfying `H1`'s hypotheses with `1B`-constant `≤ C`.
Applying `H1`'s `1B` inequality to `g` gives `Y g ≤ C * totalInfluence g ≤ C ^ 2 * totalInfluence f`.
Adding `Y f - Y g ≤ C * totalInfluence f` yields `Y f ≤ (C ^ 2 + C) * totalInfluence f`, and
dividing by `log 2 > 0` proves `spectralEntropy f ≤ ((C ^ 2 + C) / log 2) * totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R34

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped Nat symmDiff

/-- **Hypothesis 1 (Unconditional 4-Line Finite Conditional Symmetric LLL, Non-Monotone
Disjoint-OR `B1.1`, & Non-Monotone Linear-Overlap Exponential-Read $k$-DNF Master FEI Inequality
`1B`, proved in `R34.H1`)**. -/
def H1 : Prop :=
  let L := negMulLog
  let l := log
  ∀ n,
    let B := Fin n → Bool
    let c (f : B → Bool) := fourier f
    let U := totalInfluence
    let Z (g : B → Bool) : ℝ := #{x | g x} / 2 ^ n
    let O W (f : B → Bool) := ∀ a b, (∀ i ∈ W, a i = b i) → f a = f b
    let Y f := ∑ S, L (c f S ^ 2)
    ∀ N (S : Fin N → Finset (Fin n)),
      let r A := #{b | A ∩ S b ≠ ∅}
      (∀ (E : Fin N → B → Bool), (∀ e, O (S e) (E e)) →
        (∀ W (T : B → Bool) (x : ℝ), 0 ≤ x → x < 1 → O W T →
          (∀ e, Z (E e) ≤ x * (1 - x) ^ (r (S e) - 1)) →
          let G := (⨆ e, E e)ᶜ
          0 < Z G ∧ (1 - x) ^ r W * Z (T ⊓ G) ≤ Z T * Z G) ∧
        ((∀ a, ∀ b ≠ a, S a ∩ S b = ∅) →
          let f := ⨆ a, E a
          Y f ≤ (2 + l 16) * U f +
            ∑ a, (Y (E a) - L (c (E a) ∅ ^ 2)) * ∏ b ≠ a, Z ((E b)ᶜ))) ∧
      ∀ (k j d u : ℕ) (t : Fin N → B) (q : Fin n → Fin n) (p : ℝ),
        0 < p → p < 1 →
        (∀ e, #(S e) = k ∧ #(image q (S e)) ≤ 1 ∧ ∀ b ≠ e, #(S e ∩ S b) ≤ j) →
        (∀ v, r {v} ≤ d ∧ #{a | q a = v} ≤ u) →
        8 * k * d ≤ 2 ^ (k - j) →
        let f x := ⨆ e, ⨅ v ∈ S e, (x v == t e v)
        Y f ≤ (2 + 2 * l (16 / p) +
          4 / 3 * (2 * l u + 5) * k * d * ((1 + p) / 2) ^ (k - j)) * U f

/-- **Hypothesis 2 (Linear-Overlap $k$-DNF Comparison Reduction)**:
there exists a universal constant `C ≥ 0` such that every Boolean function
`f : (Fin n → Bool) → Bool` admits a non-monotone linear-overlap $k$-DNF `g` obeying `H1`'s
conditions with `1B`-constant `≤ C`, `totalInfluence g ≤ C * totalInfluence f`, and
`Y f - Y g ≤ C * totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∃ (N : ℕ) (S : Fin N → Finset (Fin n)) (k j d u : ℕ)
      (t : Fin N → Fin n → Bool) (q : Fin n → Fin n) (p : ℝ),
      0 < p ∧ p < 1 ∧
      (∀ e, #(S e) = k ∧ #(image q (S e)) ≤ 1 ∧ ∀ b ≠ e, #(S e ∩ S b) ≤ j) ∧
      (∀ v, #{b | {v} ∩ S b ≠ ∅} ≤ d ∧ #{a | q a = v} ≤ u) ∧
      8 * k * d ≤ 2 ^ (k - j) ∧
      (2 + 2 * log (16 / p) + 4 / 3 * (2 * log u + 5) * k * d * ((1 + p) / 2) ^ (k - j)) ≤ C ∧
      let g x := ⨆ e, ⨅ v ∈ S e, (x v == t e v)
      totalInfluence g ≤ C * totalInfluence f ∧
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) -
        (∑ S : Finset (Fin n), negMulLog (fourier g S ^ 2)) ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC0, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(C ^ 2 + C) / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : (C ^ 2 + C) / log 2 * totalInfluence f * log 2 =
      (C ^ 2 + C) * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  obtain ⟨N, S, k, j, d, u, t, q, p, hp0, hp1, hS, hv, hlll, hboundC, hIg, hYg⟩ := hC n f
  let g : (Fin n → Bool) → Bool := fun x => ⨆ e, ⨅ v ∈ S e, (x v == t e v)
  have h1B := (h1 n N S).2 k j d u t q p hp0 hp1 hS hv hlll
  have hUg_nn : 0 ≤ totalInfluence g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hYg_le : ∑ T : Finset (Fin n), negMulLog (fourier g T ^ 2) ≤ C * totalInfluence g :=
    h1B.trans (mul_le_mul_of_nonneg_right hboundC hUg_nn)
  have hCIg : C * totalInfluence g ≤ C ^ 2 * totalInfluence f := by
    calc C * totalInfluence g
        ≤ C * (C * totalInfluence f) := mul_le_mul_of_nonneg_left hIg hC0
      _ = C ^ 2 * totalInfluence f := by ring
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R34
