import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology BigOperators

private noncomputable def phaseFactor {d : ℕ} (φ : Space d → ℝ) (y : Space (d + 1))
    (u : Space d) : ℂ :=
  (Real.fourierChar (-⟪y, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ)

private noncomputable def extension {d : ℕ} (φ : Space d → ℝ) (g : Space d → ℂ)
    (x : Space (d + 1)) : ℂ :=
  ∫ u in univ, phaseFactor φ x u * g u

private noncomputable def capRadius (ν : ℝ) : ℝ := min (1 / 8) (ν / 16)

private noncomputable def frequencyRadius (ν b : ℝ) (k : ℕ) : ℝ :=
  capRadius ν / 4 + b * (Real.sqrt (1 / 2)) ^ k

private def cube (m k : ℕ) : Set (Space m) :=
  {x | ∀ i : Fin m, ‖x i‖ ≤ (2 : ℝ) ^ k}

private def Admissible {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let a := capRadius ν
  let Ω := ball c₁ a ∪ ball c₂ a
  let D := fderiv ℝ φ
  let Δ := ‖D c₁ - D c₂‖
  ContDiffOn ℝ (5 * d : ℕ) φ Ω ∧
    (∀ u ∈ Ω, ‖D u‖ ≤ 2) ∧
    (∀ u ∈ Ω, ‖fderiv ℝ D u - (show Space d →L[ℝ] Space d →L[ℝ] ℝ from innerSL ℝ)‖ ≤ (1 : ℝ) / 100) ∧
    (∀ j : ℕ, 3 ≤ j → j ≤ 5 * d → ∀ u ∈ Ω, ‖iteratedFDeriv ℝ j φ u‖ ≤ (1 : ℝ) / 100) ∧
    ν ≤ Δ ∧ Δ ≤ 2 ∧
    (∀ u ∈ ball c₁ a, ∀ v ∈ ball c₂ a,
      Δ / 2 ≤ ‖D u - D v‖ ∧ ‖D u - D v‖ ≤ 2 * Δ)

private def CubeBound (d : ℕ) (ν s b : ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : Space d → ℝ) (c₁ c₂ : Space d), Admissible ν φ c₁ c₂ →
    ∀ g₁ g₂ : Space d → ℂ,
      MemLp g₁ 2 volume → MemLp g₂ 2 volume →
      Function.support g₁ ⊆ closedBall c₁ (frequencyRadius ν b k) →
      Function.support g₂ ⊆ closedBall c₂ (frequencyRadius ν b k) →
      eLpNorm (fun x => extension φ g₁ x * extension φ g₂ x)
        (ENNReal.ofReal s) (volume.restrict (cube (d + 1) k)) ≤
        ENNReal.ofReal B * (eLpNorm g₁ 2 volume * eLpNorm g₂ 2 volume)

private def PairGeometry {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let D := fderiv ℝ φ
  let a := capRadius ν
  let Δ := ‖D c₁ - D c₂‖
  (∀ c ∈ ({c₁, c₂} : Set (Space d)), ∀ u ∈ ball c a, ∀ v ∈ ball c a,
    ‖(D u - D v) - innerSL ℝ (u - v)‖ ≤ (1 / 100 : ℝ) * ‖u - v‖) ∧
  (∀ u ∈ ball c₁ a, ∀ v ∈ ball c₂ a,
    ‖(D u - D v) - (D c₁ - D c₂)‖ ≤ Δ / 4)

private def TransversalFibers {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let D := fderiv ℝ φ
  let a := capRadius ν
  ∀ z u v η : Space d, u ∈ ball c₁ a → v ∈ ball c₁ a → η ∈ ball c₂ a →
    z - u ∈ ball c₂ a → z - v ∈ ball c₂ a →
    φ u + φ (z - u) = φ v + φ (z - v) → ∀ t : ℝ,
      (1 / 10 : ℝ) * ‖u - v‖ ≤ ‖(D u - D v) - t • (D u - D η)‖

private noncomputable def productNorm {d : ℕ} (s : ℝ) (k : ℕ) (φ : Space d → ℝ)
    (g h : Space d → ℂ) (y : Space (d + 1)) : ℝ≥0∞ :=
  eLpNorm (fun x => extension φ g (x + y) * extension φ h (x + y))
    (ENNReal.ofReal s) (volume.restrict (cube (d + 1) k))

private noncomputable def inputCost {d : ℕ} (g h : Space d → ℂ) : ℝ≥0∞ :=
  eLpNorm g 2 volume * eLpNorm h 2 volume

private noncomputable def tableEnergy {d m : ℕ} (f : Fin m → Space d → ℂ) : ℝ :=
  ∑ i, (eLpNorm (f i) 2 volume).toReal ^ 2

private lemma table_cost_le {d m : ℕ} {f₁ f₂ : Fin m → Space d → ℂ}
    {g₁ g₂ : Space d → ℂ} {a : ℝ}
    (hf₁ : ∀ i, MemLp (f₁ i) 2 volume) (hf₂ : ∀ i, MemLp (f₂ i) 2 volume)
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (he₁ : tableEnergy f₁ ≤ (a * (eLpNorm g₁ 2 volume).toReal) ^ 2)
    (he₂ : tableEnergy f₂ ≤ (a * (eLpNorm g₂ 2 volume).toReal) ^ 2) :
    (∑ i, inputCost (f₁ i) (f₂ i)) ≤ ENNReal.ofReal (a ^ 2) * inputCost g₁ g₂ := by
  have hfinite (i : Fin m) : inputCost (f₁ i) (f₂ i) ≠ ⊤ :=
    (ENNReal.mul_lt_top (hf₁ i).2 (hf₂ i).2).ne
  have hsum : (∑ i, inputCost (f₁ i) (f₂ i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => hfinite i)
  have hf : ENNReal.ofReal (a ^ 2) * inputCost g₁ g₂ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hg₁.2.ne hg₂.2.ne)
  rw [← ENNReal.toReal_le_toReal hsum hf, ENNReal.toReal_sum (fun i _ => hfinite i)]
  simp only [inputCost, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg a)]
  apply le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ tableEnergy f₁ * tableEnergy f₂ :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ (a * (eLpNorm g₁ 2 volume).toReal) ^ 2 *
          (a * (eLpNorm g₂ 2 volume).toReal) ^ 2 :=
      mul_le_mul he₁ he₂ (by unfold tableEnergy; positivity) (sq_nonneg _)
    _ = _ := by ring

private lemma cubic_error_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (1 + C * ε) ^ 3 ≤ 1 + (C * (4 + 3 * C + C ^ 2)) * ε := by
  have h₁ : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε (sub_nonneg.mpr hε₁)]
  have h₂ : ε ^ 3 ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right h₁ hε]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg C),
    mul_le_mul_of_nonneg_left h₂ (pow_nonneg hC 3), mul_nonneg hC hε]

private def CapInput {d : ℕ} (c : Space d) (r : ℝ) (g : Space d → ℂ) : Prop :=
  MemLp g 2 volume ∧ Function.support g ⊆ closedBall c r

private lemma decayParameter {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) (N : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ k : ℕ, η ^ k / (θ ^ k) ^ N = θ ^ k := by
  let t : ℝ := (N : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  let θ := η ^ t⁻¹
  have hθ : 0 < θ := Real.rpow_pos_of_pos hη _
  have hθ₁ : θ < 1 := Real.rpow_lt_one hη.le hη₁ (inv_pos.mpr ht)
  have hr : θ ^ (N + 1) = η := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    change (η ^ t⁻¹) ^ t = η
    rw [← Real.rpow_mul hη.le, inv_mul_cancel₀ ht.ne', Real.rpow_one]
  refine ⟨θ, hθ, hθ₁, fun k => ?_⟩
  rw [← hr, pow_right_comm θ (N + 1) k, pow_succ]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Finite localization into translated cubes with controlled input energy.
The scalar wave-table estimate uses equal-sized cubes for the two caps.
The error has a polynomial loss in the localization parameter and
geometric decay in the dyadic scale.

See Candy, arXiv:1707.08944, Theorem 5.1 and the proof of Proposition 4.3.
After normalizing the larger Hessian bound to one, the smaller bound is
greater than one quarter, so the two tables have the same subdivision.
A bounded change of coordinates can be handled by repeating the
subdivision a fixed number of times. The decay exponent in the physical
radius is (d + 3) / (2 * s) - (d + 1) / 2. Each support enlargement
is bounded by a constant times the inverse square root of the radius. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∀ s : ℝ, ((d : ℝ) + 3) / ((d : ℝ) + 1) < s → s < 2 →
      ∃ (k₀ : ℕ) (b C η : ℝ) (N : ℕ),
        0 < b ∧ 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
        (∀ k : ℕ, frequencyRadius ν b (k₀ + k) < capRadius ν) ∧
        ∀ (k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
          ∀ (φ : Space d → ℝ) (c₁ c₂ : Space d), Admissible ν φ c₁ c₂ →
            PairGeometry ν φ c₁ c₂ → TransversalFibers ν φ c₁ c₂ →
            TransversalFibers ν φ c₂ c₁ →
            ∀ g₁ g₂ : Space d → ℂ,
              CapInput c₁ (frequencyRadius ν b (k₀ + (k + 1))) g₁ →
              CapInput c₂ (frequencyRadius ν b (k₀ + (k + 1))) g₂ →
              ∃ (m : ℕ) (y : Fin m → Space (d + 1))
                (f₁ f₂ : Fin m → Space d → ℂ),
                (∀ i, CapInput c₁ (frequencyRadius ν b (k₀ + k)) (f₁ i)) ∧
                (∀ i, CapInput c₂ (frequencyRadius ν b (k₀ + k)) (f₂ i)) ∧
                tableEnergy f₁ ≤ ((1 + C * ε) * (eLpNorm g₁ 2 volume).toReal) ^ 2 ∧
                tableEnergy f₂ ≤ ((1 + C * ε) * (eLpNorm g₂ 2 volume).toReal) ^ 2 ∧
                productNorm s (k₀ + (k + 1)) φ g₁ g₂ 0 ≤
                  ENNReal.ofReal (1 + C * ε) * (∑ i, productNorm s (k₀ + k) φ (f₁ i) (f₂ i) (y i)) +
                    ENNReal.ofReal (C * (η ^ k / ε ^ N)) * inputCost g₁ g₂

def H2 : Prop :=
  ∀ (d : ℕ) (φ : Space d → ℝ) (U : Set (Space d)), MeasurableSet U → ContinuousOn φ U →
    ∀ (g : Space d → ℂ), MemLp g 2 volume → Function.support g ⊆ U →
      ∀ y : Space (d + 1), ∃ h : Space d → ℂ,
        MemLp h 2 volume ∧ Function.support h ⊆ Function.support g ∧
          eLpNorm h 2 volume = eLpNorm g 2 volume ∧
          ∀ x, extension φ h x = extension φ g (x + y)

/-- Approximation by the identity on each cap and by the central gradient
difference across the two caps. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∀ (φ : Space d → ℝ) (c₁ c₂ : Space d),
      Admissible ν φ c₁ c₂ → PairGeometry ν φ c₁ c₂ ∧
        TransversalFibers ν φ c₁ c₂ ∧ TransversalFibers ν φ c₂ c₁

lemma translated_le {d : ℕ} {ν s b B : ℝ} {k : ℕ}
    (hshift : H2) (hB : CubeBound d ν s b k B)
    (hr : frequencyRadius ν b k < capRadius ν)
    {φ : Space d → ℝ} {c₁ c₂ : Space d} (hφ : Admissible ν φ c₁ c₂)
    {f₁ f₂ : Space d → ℂ}
    (h₁ : CapInput c₁ (frequencyRadius ν b k) f₁)
    (h₂ : CapInput c₂ (frequencyRadius ν b k) f₂)
    (y : Space (d + 1)) :
    productNorm s k φ f₁ f₂ y ≤ ENNReal.ofReal B * inputCost f₁ f₂ := by
  let U := ball c₁ (capRadius ν) ∪ ball c₂ (capRadius ν)
  have hU : MeasurableSet U := (isOpen_ball.union isOpen_ball).measurableSet
  have hs₁ : Function.support f₁ ⊆ U :=
    h₁.2.trans ((closedBall_subset_ball hr).trans subset_union_left)
  have hs₂ : Function.support f₂ ⊆ U :=
    h₂.2.trans ((closedBall_subset_ball hr).trans subset_union_right)
  obtain ⟨g₁, hg₁, hf₁, hn₁, he₁⟩ := hshift d φ U hU hφ.1.continuousOn f₁ h₁.1 hs₁ y
  obtain ⟨g₂, hg₂, hf₂, hn₂, he₂⟩ := hshift d φ U hU hφ.1.continuousOn f₂ h₂.1 hs₂ y
  have h := hB φ c₁ c₂ hφ g₁ g₂ hg₁ hg₂ (hf₁.trans h₁.2) (hf₂.trans h₂.2)
  simp only [he₁, he₂, hn₁, hn₂] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro hloc hshift hgeometry d hd ν hν s hs hs₂
  obtain ⟨k₀, b, C, η, N, hb, hC, hη, hη₁, hr, hloc⟩ := hloc d hd ν hν s hs hs₂
  obtain ⟨θ, hθ, hθ₁, hdecay⟩ := decayParameter hη hη₁ N
  let M := C * (4 + 3 * C + C ^ 2)
  have hCM : C ≤ M := by
    dsimp [M]
    nlinarith [sq_nonneg C, pow_nonneg hC 3]
  have hM := hC.trans hCM
  refine ⟨k₀, b, M, θ, hb, hM, hθ.le, hθ₁, ?_⟩
  intro k B hB hsmall φ c₁ c₂ hφ g₁ g₂ hg₁ hg₂ hs₁ hs₂
  have hε : 0 < θ ^ k := by positivity
  have hε₁ : θ ^ k ≤ 1 := pow_le_one₀ hθ.le hθ₁.le
  let a := 1 + C * θ ^ k
  have ha : 0 ≤ a := by dsimp [a]; positivity
  obtain ⟨hgeo, htrans₁, htrans₂⟩ := hgeometry d hd ν hν φ c₁ c₂ hφ
  obtain ⟨m, y, f₁, f₂, hf₁, hf₂, he₁, he₂, hlocal⟩ :=
    hloc k (θ ^ k) hε hε₁ φ c₁ c₂ hφ hgeo htrans₁ htrans₂ g₁ g₂ ⟨hg₁, hs₁⟩ ⟨hg₂, hs₂⟩
  have henergy := table_cost_le (a := a) (fun i => (hf₁ i).1) (fun i => (hf₂ i).1) hg₁ hg₂ he₁ he₂
  have hsum : (∑ i, productNorm s (k₀ + k) φ (f₁ i) (f₂ i) (y i)) ≤
      ENNReal.ofReal B * (ENNReal.ofReal (a ^ 2) * inputCost g₁ g₂) := by
    calc
      _ ≤ ∑ i, ENNReal.ofReal B * inputCost (f₁ i) (f₂ i) :=
        Finset.sum_le_sum fun i _ => translated_le hshift hsmall (hr k) hφ (hf₁ i) (hf₂ i) (y i)
      _ = ENNReal.ofReal B * ∑ i, inputCost (f₁ i) (f₂ i) := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  rw [hdecay k] at hlocal
  have herr : 0 ≤ C * θ ^ k := mul_nonneg hC hε.le
  have hcoef := cubic_error_le hC hε.le hε₁
  have hmajorant : a ^ 3 * B + C * θ ^ k ≤ (1 + M * θ ^ k) * B + M * θ ^ k :=
    add_le_add (mul_le_mul_of_nonneg_right hcoef hB) (mul_le_mul_of_nonneg_right hCM hε.le)
  calc
    _ = productNorm s (k₀ + (k + 1)) φ g₁ g₂ 0 := by simp only [productNorm, add_zero] <;> rfl
    _ ≤ _ := hlocal
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal B * (ENNReal.ofReal (a ^ 2) * inputCost g₁ g₂)) +
        ENNReal.ofReal (C * θ ^ k) * inputCost g₁ g₂ :=
      add_le_add_left (mul_le_mul' le_rfl hsum) _
    _ = ENNReal.ofReal (a ^ 3 * B + C * θ ^ k) * inputCost g₁ g₂ := by
      rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg ha 3) hB) herr,
        ENNReal.ofReal_mul (pow_nonneg ha 3), pow_succ a 2, ENNReal.ofReal_mul (pow_nonneg ha 2),
        add_mul]
      ac_rfl
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hmajorant) le_rfl

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
