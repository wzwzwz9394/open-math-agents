import OMAReductions.R_mo_185469_R2_H2_R1

/-!
Split H1 at m = 0.
-/

namespace OMA.R_mo_185469_R2_H2_R1_H1_R1

open OMA.S_mo_185469 OMA.R_mo_185469_R2

def H1 : Prop :=
  ∀ m : ℤ, m ≤ 0 → (m < -2000 ∨ 2000 < m) →
    m % 360 ∈ ([2, 78, 82, 138, 172, 182, 232, 258, 262, 272, 318, 352] : List ℤ) →
    m % 150 ≠ 62 →
    m % 300 ≠ 18 →
    (∀ z : ℤ, m ≠ z ^ 3 + 3 * z) →
    (∀ a b c d e g h k r s w t : ℤ,
      0 < r →
      8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 →
      4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 →
      8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 →
      4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 →
      8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w →
      4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) →
      m ≠ (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
          (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 4 * a ∧ m - (z ^ 3 + 3 * z) ≠ 10 * a) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 2 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 8 * a ∧ m - (z ^ 3 + 3 * z) ≠ 20 * a) →
    (∀ z a b x0 y0 : ℤ, 1 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)) →
    ∃ x y z : ℤ, f x y z = m

def H2 : Prop :=
  ∀ m : ℤ, 0 < m → (m < -2000 ∨ 2000 < m) →
    m % 360 ∈ ([2, 78, 82, 138, 172, 182, 232, 258, 262, 272, 318, 352] : List ℤ) →
    m % 150 ≠ 62 →
    m % 300 ≠ 18 →
    (∀ z : ℤ, m ≠ z ^ 3 + 3 * z) →
    (∀ a b c d e g h k r s w t : ℤ,
      0 < r →
      8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 →
      4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 →
      8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 →
      4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 →
      8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w →
      4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) →
      m ≠ (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
          (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 4 * a ∧ m - (z ^ 3 + 3 * z) ≠ 10 * a) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 2 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 8 * a ∧ m - (z ^ 3 + 3 * z) ≠ 20 * a) →
    (∀ z a b x0 y0 : ℤ, 1 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)) →
    ∃ x y z : ℤ, f x y z = m

theorem main : H1 → H2 → OMA.R_mo_185469_R2_H2_R1.H1 := by
  intro h1 h2 m
  rcases le_or_gt m 0 with hle | hgt
  · exact h1 m hle
  · exact h2 m hgt

end OMA.R_mo_185469_R2_H2_R1_H1_R1
