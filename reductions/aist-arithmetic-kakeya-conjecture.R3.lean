import OMAStatements.S_aist_arithmetic_kakeya_conjecture

/-!
# Arithmetic Kakeya via exclusion of constant entropy profiles

Use the projections X + j D, where D = X - Y. Up to a nonzero scalar
these have the permitted rational slopes -j/(j+1). A progression
a + d i changes the initial value to X + a D and the step to d D,
leaving the entropy of the step unchanged.

H1 is a variable-tolerance finite van der Waerden statement. A finite
subcover of a compact interval gives the colors and a common length.
H2 concerns just one level c at a time. It rules out arbitrarily long
progressions whose marginal entropies, normalized by step entropy,
stay arbitrarily close to c. Length and precision can depend on c.
In particular it does not require finding a high-entropy marginal
among profiles which already oscillate. The uniformity over all
samples and all possible low levels is recovered below.

See also @IvanWest33's R1 for general entropy calculus.
-/

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R3

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture

private theorem nonneg {n : ℕ} (w f : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) : 0 ≤ entropy w f := by
  unfold entropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun z _ => ?_
  let s := Finset.univ.filter (fun i => f i = z)
  have lo : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
  have hi : (∑ i ∈ s, w i) ≤ 1 := by
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hw i)
  exact mul_nonpos_of_nonneg_of_nonpos lo (Real.log_nonpos lo hi)

private theorem scale {n : ℕ} (w f : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    entropy w (fun i => c * f i) = entropy w f := by
  unfold entropy
  apply congrArg Neg.neg
  symm
  refine Finset.sum_bij (fun z _ => c * z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hc h
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨f i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, rfl⟩
  · intro z _
    simp only [mul_right_inj' hc]

private theorem line {n : ℕ} (w x y : Fin n → ℝ) (j : ℕ) :
    entropy w (fun i => x i + (j : ℝ) * (x i - y i)) =
    entropy w (fun i => x i + ((-(j : ℚ) / (j + 1) : ℚ) : ℝ) * y i) := by
  have h : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [← scale w (fun i => x i + ((-(j : ℚ) / (j + 1) : ℚ) : ℝ) * y i) _ h]
  congr 1
  funext i
  push_cast
  field_simp <;> ring

def H1 : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ (L : ℝ → ℕ) (δ : ℝ → ℝ),
    (∀ c ∈ Set.Icc 0 B, 0 < δ c) →
    ∃ N : ℕ, ∀ f : ℕ → ℝ, (∀ j ≤ N, f j ∈ Set.Icc 0 B) →
      ∃ c ∈ Set.Icc 0 B, ∃ a d : ℕ, 0 < d ∧
        ∀ i ≤ L c, a + d * i ≤ N ∧ |f (a + d * i) - c| < δ c

def H2 : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < 1 →
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (w A D : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        0 < entropy w D → ∃ i : ℕ, i ≤ L ∧
          δ ≤ |entropy w (fun j => A j + (i : ℝ) * D j) / entropy w D - c|

theorem main : H1 → H2 → type_of% @OMA.S_aist_arithmetic_kakeya_conjecture.main := by
  intro ramsey exclude ε hε
  let B := 1 / (1 + ε)
  have pos : 0 < 1 + ε := by linarith
  have lo : 0 ≤ B := by unfold B; positivity
  have hi : B < 1 := (div_lt_one pos).mpr (by linarith)
  have localData (c : ℝ) : ∃ L : ℕ, ∃ δ : ℝ, c ∈ Set.Icc 0 B →
      0 < δ ∧ ∀ (n : ℕ) (w A D : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        0 < entropy w D → ∃ i : ℕ, i ≤ L ∧
          δ ≤ |entropy w (fun j => A j + (i : ℝ) * D j) / entropy w D - c| := by
    by_cases h : c ∈ Set.Icc 0 B
    · obtain ⟨L, δ, hδ⟩ := exclude c h.1 (lt_of_le_of_lt h.2 hi)
      exact ⟨L, δ, fun _ => hδ⟩
    · exact ⟨0, 1, fun hc => (h hc).elim⟩
  choose L δ hδ using localData
  obtain ⟨N, hN⟩ := ramsey B lo L δ (fun c hc => (hδ c hc).1)
  let slope := fun j : ℕ => -(j : ℚ) / (j + 1)
  let S := (Finset.range (N + 1)).image slope
  have mem (j : ℕ) (hj : j ≤ N) : slope j ∈ S :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨S, ⟨_, mem 0 (Nat.zero_le _)⟩, ?_, ?_⟩
  · intro h
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
    have hne : (j : ℚ) + 1 ≠ 0 := by positivity
    unfold slope at e
    have absurdity := (div_eq_iff hne).mp e
    linarith
  · intro n w x y hw hs
    let D := fun i => x i - y i
    let Z := fun (j : ℕ) (i : Fin n) => x i + (j : ℝ) * D i
    by_contra noneGood
    have bad (j : ℕ) (hj : j ≤ N) : (1 + ε) * entropy w (Z j) < entropy w D := by
      change (1 + ε) * entropy w (fun i => x i + (j : ℝ) * (x i - y i)) < _
      rw [line w x y j]
      exact lt_of_not_ge (fun h => noneGood ⟨_, mem j hj, h⟩)
    have hd : 0 < entropy w D :=
      lt_of_le_of_lt (mul_nonneg pos.le (nonneg w (Z 0) hw hs)) (bad 0 (Nat.zero_le _))
    let f := fun j => entropy w (Z j) / entropy w D
    have bounded (j : ℕ) (hj : j ≤ N) : f j ∈ Set.Icc 0 B := by
      refine ⟨div_nonneg (nonneg w (Z j) hw hs) hd.le, ?_⟩
      exact (div_le_div_iff₀ hd pos).mpr (by linarith [bad j hj])
    obtain ⟨c, hc, a, d, hd', flat⟩ := hN f bounded
    let E := fun j => (d : ℝ) * D j
    have eq : entropy w E = entropy w D := scale w D _ (by positivity : (d : ℝ) ≠ 0)
    obtain ⟨i, hi', away⟩ := (hδ c hc).2 n w (Z a) E hw hs (by rw [eq]; exact hd)
    have reindex : (fun j => Z a j + (i : ℝ) * E j) = Z (a + d * i) := by
      funext j
      dsimp [Z, E]
      push_cast
      ring
    rw [reindex, eq] at away
    exact (not_lt_of_ge away) (flat i hi').2

end OMA.R_aist_arithmetic_kakeya_conjecture_R3
