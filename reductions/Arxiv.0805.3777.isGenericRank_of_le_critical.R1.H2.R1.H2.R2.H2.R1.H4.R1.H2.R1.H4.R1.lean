import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! For eight slices only six seed widths survive the rounding test:
9, 10, 15, 16, 33 and 34. Each one is a concrete tangent spanning test.
The remaining family starts at nine slices. -/

namespace EightSliceSeeds

/-- A copy of the tangent spanning predicate of the parent reduction. -/
private def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t,
        (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))

private def rank (a m : ℕ) : ℕ := a * m * m ⌈/⌉ (a + m + m - 2)

private def bound (a : ℕ) : ℕ := (a * (a - 2) ^ 2 - a + 3) / 2 + 1

private def offset (a m : ℕ) : ℕ := a * (2 * m + 2 - a)

private def correction (a : ℕ) : ℕ := a * (a - 2) ^ 2

private def den (a m : ℕ) : ℕ := a + m + m - 2

private def Seed (a m : ℕ) : Prop :=
  7 ≤ a ∧ a < m ∧ m ≤ bound a ∧ (a, m) ≠ (7, 9) ∧
    (a, m) ≠ (7, 8) ∧ (a, m) ≠ (7, 85) ∧
    (m ≤ a + 2 ∨ (a, m) = (7, 11) ∨ rank a (m - 2) + a ≠ rank a m)

private instance seedDecidable (a m : ℕ) : Decidable (Seed a m) := by
  unfold Seed
  infer_instance

private def Survives (m : ℕ) : Prop :=
  Seed 8 m → (m ≤ 8+2 ∨ correction 8 > (4 - offset 8 (m-2) % 4) * den 8 (m-2)) →
    m = 9 ∨ m = 10 ∨ m = 15 ∨ m = 16 ∨ m = 33 ∨ m = 34

private instance survivesDecidable (m : ℕ) : Decidable (Survives m) := by
  unfold Survives
  infer_instance

theorem eight_widths (m : ℕ) (hs : Seed 8 m)
    (hc : m ≤ 8+2 ∨ correction 8 > (4 - offset 8 (m-2) % 4) * den 8 (m-2)) :
    m = 9 ∨ m = 10 ∨ m = 15 ∨ m = 16 ∨ m = 33 ∨ m = 34 := by
  have hm : m < 144 := by
    have hb := hs.2.2.1
    have hb8 : bound 8 = 142 := by decide
    omega
  have h0 : ∀ i : Fin 16, Survives i.val := by decide +kernel
  have h1 : ∀ i : Fin 16, Survives (16 + i.val) := by decide +kernel
  have h2 : ∀ i : Fin 16, Survives (32 + i.val) := by decide +kernel
  have h3 : ∀ i : Fin 16, Survives (48 + i.val) := by decide +kernel
  have h4 : ∀ i : Fin 16, Survives (64 + i.val) := by decide +kernel
  have h5 : ∀ i : Fin 16, Survives (80 + i.val) := by decide +kernel
  have h6 : ∀ i : Fin 16, Survives (96 + i.val) := by decide +kernel
  have h7 : ∀ i : Fin 16, Survives (112 + i.val) := by decide +kernel
  have h8 : ∀ i : Fin 16, Survives (128 + i.val) := by decide +kernel
  have range : ∀ {q n : ℕ}, (∀ i : Fin n, Survives (q+i.val)) →
      q ≤ m → m < q+n → Survives m := by
    intro q n hq hle hlt
    have he : q + (m-q) = m := by omega
    simpa only [he] using hq ⟨m-q, by omega⟩
  apply (show Survives m from ?_) hs hc
  by_cases hm0 : m < 16
  · exact h0 ⟨m,hm0⟩
  by_cases hm1 : m < 32
  · exact range h1 (by omega) (by omega)
  by_cases hm2 : m < 48
  · exact range h2 (by omega) (by omega)
  by_cases hm3 : m < 64
  · exact range h3 (by omega) (by omega)
  by_cases hm4 : m < 80
  · exact range h4 (by omega) (by omega)
  by_cases hm5 : m < 96
  · exact range h5 (by omega) (by omega)
  by_cases hm6 : m < 112
  · exact range h6 (by omega) (by omega)
  by_cases hm7 : m < 128
  · exact range h7 (by omega) (by omega)
  exact range h8 (by omega) (by omega)

end EightSliceSeeds

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H4_R1

open EightSliceSeeds

/-- Eight slices, widths nine and ten (tangent counts 27 and 31). -/
def H1 : Prop := Spans 8 9 9 27 ∧ Spans 8 10 10 31

/-- Eight slices, widths fifteen and sixteen (tangent counts 50 and 54). -/
def H2 : Prop := Spans 8 15 15 50 ∧ Spans 8 16 16 54

/-- Eight slices, widths thirty-three and thirty-four (tangent counts 121 and 125). -/
def H3 : Prop := Spans 8 33 33 121 ∧ Spans 8 34 34 125

/-- The remaining seeds have at least nine slices. -/
def H4 : Prop :=
  ∀ a m, 9 ≤ a → Seed a m →
    (m ≤ a+2 ∨ correction a > (4 - offset a (m-2) % 4) * den a (m-2)) →
    Spans a m m (rank a m)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 a m ha hseed hcond
  have hs : Seed a m := hseed
  have hc : m ≤ a+2 ∨ correction a > (4 - offset a (m-2) % 4) * den a (m-2) := hcond
  have goal : Spans a m m (rank a m) := by
    by_cases h8 : a = 8
    · subst a
      rcases eight_widths m hs hc with rfl | rfl | rfl | rfl | rfl | rfl
      · have e : rank 8 9 = 27 := by decide
        rw [e]; exact h1.1
      · have e : rank 8 10 = 31 := by decide
        rw [e]; exact h1.2
      · have e : rank 8 15 = 50 := by decide
        rw [e]; exact h2.1
      · have e : rank 8 16 = 54 := by decide
        rw [e]; exact h2.2
      · have e : rank 8 33 = 121 := by decide
        rw [e]; exact h3.1
      · have e : rank 8 34 = 125 := by decide
        rw [e]; exact h3.2
    · exact h4 a m (by omega) hs hc
  exact goal

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H4_R1
