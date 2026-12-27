import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Split H2 at Y = 0.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ Y Z : ℤ, Y ≤ 0 → ∀ t : ℕ, ∀ u v w : ℤ,
    0 < t → t % 4 = 2 → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 1 → Y % 9 = 8 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    Z % 277 = 276 → (277 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    (691 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) → (529 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    ¬ (23 : ℤ) ∣ Y → ¬ (23 : ℤ) ∣ u → (23 : ℤ) ∣ v → (23 : ℤ) ∣ w → (529 : ℤ) ∣ v - w →
    Odd u → Odd v → w % 8 = 4 → (u + v) % 8 = 4 → (Z + u) % 8 = 0 →
    u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

def H2 : Prop :=
  ∀ Y Z : ℤ, 0 < Y → ∀ t : ℕ, ∀ u v w : ℤ,
    0 < t → t % 4 = 2 → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 1 → Y % 9 = 8 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    Z % 277 = 276 → (277 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    (691 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) → (529 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    ¬ (23 : ℤ) ∣ Y → ¬ (23 : ℤ) ∣ u → (23 : ℤ) ∣ v → (23 : ℤ) ∣ w → (529 : ℤ) ∣ v - w →
    Odd u → Odd v → w % 8 = 4 → (u + v) % 8 = 4 → (Z + u) % 8 = 0 →
    u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 Y Z
  rcases le_or_gt Y 0 with hle | hgt
  · exact h1 Y Z hle
  · exact h2 Y Z hgt

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
