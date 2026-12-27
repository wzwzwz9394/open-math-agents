-- Credit: @asystemoffields
import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Phase-66 Overlapping $B_2$ Closure (`Peel-Overlap-B2`), `Harper-Coord`, Pointwise 6-Term Conservation Law (`OP6-2A`), Exact `{1, i}` Anatomy (`P66-1A/1B`), & Quadratic Shift Marginal-MI Suppression (`OP1-1B`) (`R37`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the
Overlapping-$B_2$ Leaf-Bound Comparison Reduction `H2`, using `H1`'s five unconditional pure
finite-sum Phase-66 theorems proved in `R37.H1` (with zero `MeasureTheory` and zero integrals):

* `H1` (**Phase-66 Non-Read-Once Overlapping $B_2$, Conservation Law, Exact `{1, i}` Anatomy,
  & Boolean Shift Marginal-MI Package**, proved unconditionally in `R37.H1`):
  1. **`Harper-Coord` (`P66` Lemma 3.1)**: universal constant-1 coordinate-entropy inequality:
     for every Boolean `f : (Fin n → Bool) → Bool` and every coordinate `j : Fin n`,
     `h_2(I_j(f)) ≤ totalInfluence f` (in nats).
  2. **`Peel-Overlap-B2` (`P66` Thm 3.1)**: arbitrary-depth overlapping $B_2$ composition closure:
     for any `K ≥ 0`, any Boolean `F : (Fin n → Bool) → Bool`, and any shared-variable set
     `W : Finset (Fin n)` such that every `W`-restriction `F_z` is a read-once `{NOT, AND, OR, XOR}`
     composition on pairwise disjoint variable supports from arbitrary leaves `g` obeying
     `H_spec g ≤ K * totalInfluence g`,
     `H_full F ≤ (K + 37.1 * log 2 + #W) * totalInfluence F` (in nats; equivalently
     `spectralEntropy F ≤ (K / log 2 + 37.1 + #W / log 2) * totalInfluence F` in bits).
  3. **`OP6-2A` (Exact 3-Line Pointwise Conservation Law)**: for every Boolean `f` and every
     subset `R : Finset (Fin n)`, letting `r z x := f (fun i => if i ∈ R then x i else z i)` and
     `q z i := I_i(r z)`, the exact cancellation of `E_z[q_i log(1/q_i)]` holds:
     `∑_{i∈R} Ent_z(q z i) + E_z[TC(W_R(r z))] + E_z[H_full(r z)] + E_z[∑_{i∈R}(q z i - negMulLog(1 - q z i))] = ∑_{i∈R} negMulLog(I_i(f)) + ∑_{i∈R} I_i(f)`,
     with both `TC(W_R(r z)) ≥ 0` and `Ent_z(q z i) ≥ 0`.
  4. **`P66-1A/1B` (Exact Two-Sided `{1, i}` Equivalence & Unconditional `{1, i}` Marginal +
     Bipartite MI Squaring)**: for every Boolean `g` and `{1, i}`-valued lift
     `f x := ((1 - i)/2) sgn(g x) + (1 + i)/2` (`f^2 = sgn ∘ g`, `I f = totalInfluence g / 2`)
     and every bipartition `R ⊔ Rᶜ`:
     (a) `H_full g / 4 ≤ H_full f - H_full (f^2) / 4 ≤ H_full g / 4 + log 2 * totalInfluence g`
         (dividing by `I f = totalInfluence g / 2` gives exact two-sided ratio equivalence
         `(1/2) (H_full g / I g) ≤ (H_full f - H_full (f^2) / 4) / I f ≤ (1/2) (H_full g / I g) + 2 log 2`);
     (b) unconditional constant-zero Marginal Squaring `H(W_R(f^2)) ≤ 4 * H(W_R(f))`;
     (c) unconditional Bipartite MI Squaring
         `(1/4) I(W_R(f^2); W_{Rᶜ}(f^2)) - I(W_R(f); W_{Rᶜ}(f)) ≤ (2 log 2) * I f`.
  5. **`OP1-1B` (Quadratic Marginal-MI Suppression for Boolean Shifts)**: for every Boolean `f`,
     with `s z := f ∆ (f ∘ (· ∆ z))`, `E_z[I_j(s z)] = 2 I_j(f) (1 - I_j(f))` and
     `∑_j I(U_j; Z) ≤ ∑_j [h_2(2 I_j (1 - I_j)) - (1 - I_j) h_2(min 1 (2 I_j))] ≤ (2 log 2) * totalInfluence f`.
* `H2` (**Overlapping-$B_2$ Leaf-Bound Comparison Reduction**):
  there exists a universal constant `C ≥ 0` such that every Boolean `f : (Fin n → Bool) → Bool`
  admits a Boolean `g` and shared-variable set `W` of size `(#W : ℝ) ≤ C` whose every `W`-restriction
  is a read-once $B_2$ composition over `C`-bounded leaves, with `totalInfluence g ≤ C * totalInfluence f`
  and `H_full f - H_full g ≤ C * totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C ≥ 0`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
`H2` produces `g` and `W` (`#W ≤ C`) whose every `W`-restriction is a read-once $B_2$ composition
over `C`-bounded leaves. Applying `H1`'s `Peel-Overlap-B2` yields
`H_full g ≤ (C + 37.1 * log 2 + #W) * totalInfluence g ≤ (2 * C + 37.1 * log 2) * C * totalInfluence f`.
Adding `H_full f - H_full g ≤ C * totalInfluence f` and dividing by `log 2 > 0` proves
`spectralEntropy f ≤ (((2 * C + 37.1 * log 2) * C + C) / log 2) * totalInfluence f`.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R37

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped symmDiff

/-- **Hypothesis 1 (Phase-66 `Harper-Coord`, `Peel-Overlap-B2`, Pointwise Conservation Law
`OP6-2A`, Exact `{1, i}` Anatomy `P66-1A/1B`, & Boolean Shift Marginal-MI Suppression `OP1-1B`,
proved unconditionally in `R37.H1`)**. -/
def H1 : Prop :=
  let L := negMulLog
  let h q := L q + L (1 - q)
  let l := log 2
  ∀ n,
  let B := Fin n → Bool
  let E := B → Bool
  let F := Finset (Fin n)
  let c (f : E) := fourier f
  let U := totalInfluence
  let A (g : B → ℝ) := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
  let Y f := ∑ S, L (c f S ^ 2)
  let J (f : E) i := ∑ S with i ∈ S, c f S ^ 2
  let O W (f : E) := ∀ a b, (∀ i ∈ W, a i = b i) → f a = f b
  let r (f : E) (R : F) z x := f fun i => if i ∈ R then x i else z i
  let P (g : B → ℂ) S := ‖(2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2
  let H g := ∑ S, L (P g S)
  let I g := ∑ S, (#S : ℝ) * P g S
  let M (g : B → ℂ) (R : F) := ∑ S ∈ R.powerset, L (∑ T ∈ Rᶜ.powerset, P g (S ∪ T))
  (∀ (f : E) j, h (J f j) ≤ U f) ∧
  (∀ K (G : E) (W : F), 0 ≤ K →
    (∀ z, ∃ S, ∀ Q : E → F → Prop,
      (∀ g D, O D g → Y g - L (c g ∅ ^ 2) ≤ K * U g → Q g D) →
      (∀ g D, Q g D → Q (!g ·) D) →
      (∀ a b C D, Disjoint C D → Q a C → Q b D →
        Q (fun x => a x && b x) (C ∪ D) ∧ Q (fun x => a x || b x) (C ∪ D) ∧ Q (fun x => xor (a x) (b x)) (C ∪ D)) →
      Q (r G Wᶜ z) S) →
    Y G ≤ (K + 37.1 * l + #W) * U G) ∧
  (∀ (f : E) R,
    let q z := J (r f R z)
    let e i := L (J f i) - A (L ∘ (q · i))
    let tc z := (∑ i ∈ R, h (q z i)) - Y (r f R z)
    (∑ i ∈ R, e i) + A tc + A (Y ∘ r f R) + A (fun z => ∑ i ∈ R, (q z i - L (1 - q z i))) =
      (∑ i ∈ R, L (J f i)) + ∑ i ∈ R, J f i ∧ (∀ z, 0 ≤ tc z) ∧ (∀ i ∈ R, 0 ≤ e i)) ∧
  (∀ (g : E) R,
    let f x := ((1 - Complex.I) / 2) * (sgn (g x) : ℂ) + (1 + Complex.I) / 2
    let d := H f - H (f ^ 2) / 4
    let mi k := M k R + M k Rᶜ - H k
    I f = U g / 2 ∧ Y g / 4 ≤ d ∧ d ≤ Y g / 4 + l * U g ∧
    M (f ^ 2) R ≤ 4 * M f R ∧ mi (f ^ 2) / 4 - mi f ≤ 2 * l * I f) ∧
  (∀ f : E,
    let t z := J (f ∆ (f ∘ (· ∆ z)))
    let u j := h (2 * J f j * (1 - J f j))
    let v j := u j - (1 - J f j) * h (min 1 (2 * J f j))
    (∀ j, A (t · j) = 2 * J f j * (1 - J f j)) ∧
    (∑ j, (u j - A (h ∘ (t · j)))) ≤ ∑ j, v j ∧ ∑ j, v j ≤ 2 * l * U f)

/-- **Hypothesis 2 (Overlapping-$B_2$ Leaf-Bound Comparison Reduction)**:
there exists a universal constant `C ≥ 0` such that every Boolean function
`f : (Fin n → Bool) → Bool` admits a Boolean function `g` and shared-variable set `W` of size
`#W ≤ C` whose every `W`-restriction is a read-once $B_2$ composition over leaves obeying
`H_spec h ≤ C * totalInfluence h`, with `totalInfluence g ≤ C * totalInfluence f` and
`H_full f - H_full g ≤ C * totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let B := Fin n → Bool
    let F := Finset (Fin n)
    let O W (g : B → Bool) := ∀ a b, (∀ i ∈ W, a i = b i) → g a = g b
    let Y (g : B → Bool) := ∑ S, negMulLog (fourier g S ^ 2)
    ∃ (g : B → Bool) (W : F),
      (#W : ℝ) ≤ C ∧
      (∀ z : B, ∃ S : F, ∀ Q : (B → Bool) → F → Prop,
        (∀ h D, O D h → Y h - negMulLog (fourier h ∅ ^ 2) ≤ C * totalInfluence h → Q h D) →
        (∀ h D, Q h D → Q (!h ·) D) →
        (∀ a b C₁ D₁, Disjoint C₁ D₁ → Q a C₁ → Q b D₁ →
          Q (fun x => a x && b x) (C₁ ∪ D₁) ∧ Q (fun x => a x || b x) (C₁ ∪ D₁) ∧ Q (fun x => xor (a x) (b x)) (C₁ ∪ D₁)) →
        Q (fun x => g fun i => if i ∈ Wᶜ then x i else z i) S) ∧
      totalInfluence g ≤ C * totalInfluence f ∧
      Y f - Y g ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC0, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨((2 * C + 37.1 * log 2) * C + C) / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : ((2 * C + 37.1 * log 2) * C + C) / log 2 * totalInfluence f * log 2 =
      ((2 * C + 37.1 * log 2) * C + C) * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  obtain ⟨g, W, hW, hgtree, hIg, hYg⟩ := hC n f
  have hcomp := (h1 n).2.1 C g W hC0 hgtree
  have hUg_nn : 0 ≤ totalInfluence g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hW_step : (C + 37.1 * log 2 + (#W : ℝ)) * totalInfluence g ≤
      (2 * C + 37.1 * log 2) * totalInfluence g :=
    mul_le_mul_of_nonneg_right (by linarith) hUg_nn
  have hKpos : 0 ≤ 2 * C + 37.1 * log 2 := by linarith
  have hCg : (2 * C + 37.1 * log 2) * totalInfluence g ≤
      (2 * C + 37.1 * log 2) * C * totalInfluence f := by
    calc (2 * C + 37.1 * log 2) * totalInfluence g
        ≤ (2 * C + 37.1 * log 2) * (C * totalInfluence f) := mul_le_mul_of_nonneg_left hIg hKpos
      _ = (2 * C + 37.1 * log 2) * C * totalInfluence f := by ring
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R37
