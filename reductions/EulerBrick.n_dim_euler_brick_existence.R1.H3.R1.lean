import OMAReductions.R_EulerBrick_n_dim_euler_brick_existence_R1
import Mathlib

/-!
Count ordered pairs that fail a modular square test, including the diagonal.
The height bound must be uniform in the modulus, but the finite set of
integers can vary. Choosing a square modulus whose root is divisible by
every possible sum of two squares recovers exact squares by taking gcds.

The finite selection principle H1 is proved below. H2 is the open density
estimate. A clique of size k+1 has at most k+1 failures for any modulus,
which explains the strict threshold in H2.
-/

namespace OMA.R_EulerBrick_n_dim_euler_brick_existence_R1_H3_R1

open Finset
open scoped Classical

-- The loss from deleting d vertices is controlled by the square of k*d - t.
private lemma threshold (k d t b : ℕ) (h : (k + 1) * (b + d ^ 2) < (t + d) ^ 2) :
    k * b < t ^ 2 := by
  by_cases hk : k = 0
  · subst k
    by_contra! ht
    have : t = 0 := by nlinarith
    subst t
    simp at h
  by_contra! ht
  have h₁ := Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hk)
  have h₂ := Nat.mul_le_mul_left (k + 1) ht
  nlinarith [sq_nonneg ((k : ℤ) * d - t)]

/-- Selection from a symmetric relation with few missing ordered pairs. -/
def H1 : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ) (R : ℕ → ℕ → Prop), (∀ x y, R x y → R y x) →
    k * (∑ x ∈ S, (S.filter fun y => ¬ R x y).card) < S.card ^ 2 →
    ∃ a : Fin (k + 1) → ℕ, (∀ i, a i ∈ S) ∧ Pairwise (fun i j => R (a i) (a j))

/-- Local density at a height independent of the modulus. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℕ, 0 < q →
    let R := fun x y : ℕ => ∃ z : ℕ, z ^ 2 ≡ x ^ 2 + y ^ 2 [MOD q]
    ∃ S ⊆ Icc 1 N, k * (∑ x ∈ S, (S.filter fun y => ¬ R x y).card) < S.card ^ 2

theorem selection : H1 := by
  intro k
  induction k with
  | zero =>
    intro S R _ h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by nlinarith)
    exact ⟨fun _ => x, fun _ => hx, fun i j hne => (hne (by omega)).elim⟩
  | succ k ih =>
    intro S R hsym h
    let misses := fun (U : Finset ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ U, (U.filter fun y => ¬ P x y).card
    let f := fun x => (S.filter fun y => ¬ R x y).card
    have hS : S.Nonempty := by
      apply card_pos.mp
      by_contra! hz
      rw [show S.card = 0 by omega] at h
      simp at h
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image f hS
    let T := S.filter (R x)
    let D := S.filter fun y => ¬ R x y
    have hcard : T.card + D.card = S.card := card_filter_add_card_filter_not (R x)
    -- Each row in D contributes at least |D| misses by minimality of x.
    have bound : misses T R + D.card ^ 2 ≤ misses S R := by
      calc
        _ ≤ (∑ y ∈ T, f y) + ∑ y ∈ D, f y := by
          apply Nat.add_le_add
          · exact sum_le_sum fun y _ => card_le_card
              (filter_subset_filter _ (filter_subset _ _))
          · rw [sq, ← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun y hy => hmin y (mem_filter.mp hy).1
        _ = _ := sum_filter_add_sum_filter_not S (R x) f
    have ht := threshold k D.card T.card (misses T R) (by
      rw [hcard]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) h)
    obtain ⟨a, ha, hp⟩ := ih T R hsym ht
    refine ⟨Fin.cons x a, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => simpa using (show a i ∈ S from (mem_filter.mp (ha i)).1)
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rename_i j
        simpa using (mem_filter.mp (ha j)).2
      · rename_i i
        simpa using hsym _ _ (mem_filter.mp (ha i)).2
      · rename_i i j
        simpa using hp (show i ≠ j from fun e => hij (congrArg Fin.succ e))

private lemma square_gcd (z M : ℕ) (hM : 0 < M) :
    (z ^ 2).gcd (M ^ 2) = (z.gcd M) ^ 2 := by
  let d := z.gcd M
  have hd : 0 < d := Nat.gcd_pos_of_pos_right z hM
  have hc : (z / d).Coprime (M / d) := Nat.coprime_div_gcd_div_gcd hd
  have hz : d * (z / d) = z := Nat.mul_div_cancel' (Nat.gcd_dvd_left z M)
  have hm : d * (M / d) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right z M)
  calc
    _ = ((d * (z / d)) ^ 2).gcd ((d * (M / d)) ^ 2) := by rw [hz, hm]
    _ = d ^ 2 := by
      rw [mul_pow, mul_pow, Nat.gcd_mul_left, ((hc.pow_left 2).pow_right 2).gcd_eq_one,
        mul_one]

private lemma recover {N x y : ℕ} (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 N)
    (h : ∃ z : ℕ, z ^ 2 ≡ x ^ 2 + y ^ 2 [MOD (2 * N ^ 2).factorial ^ 2]) :
    ∃ c : ℚ, 0 ≤ c ∧ c ^ 2 = (x : ℚ) ^ 2 + (y : ℚ) ^ 2 := by
  let M := (2 * N ^ 2).factorial
  obtain ⟨z, hz⟩ := h
  obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_Icc.mp hy
  have hd : x ^ 2 + y ^ 2 ∣ M :=
    Nat.dvd_factorial (by nlinarith) (by nlinarith)
  have he : (z.gcd M) ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← square_gcd z M (Nat.factorial_pos _), hz.gcd_eq,
      Nat.gcd_eq_left (dvd_pow hd (by decide : 2 ≠ 0))]
  exact ⟨↑(z.gcd M), by positivity, by exact_mod_cast he⟩

private lemma parameter {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hs : c ^ 2 = a ^ 2 + b ^ 2) :
    ∃ t : ℚ, 1 < t ∧ (t ^ 2 - 1) / (2 * t) = a / b := by
  have hbc : b < c := by nlinarith
  refine ⟨(a + c) / b, (one_lt_div hb).mpr (by linarith), ?_⟩
  field_simp
  nlinarith

theorem main : H1 → H2 → OMA.R_EulerBrick_n_dim_euler_brick_existence_R1.H3 := by
  intro select density m
  obtain ⟨N, hN⟩ := density (m + 3)
  let q := (2 * N ^ 2).factorial ^ 2
  obtain ⟨S, hS, hcount⟩ := hN q (pow_pos (Nat.factorial_pos _) _)
  let R := fun x y : ℕ => ∃ z : ℕ, z ^ 2 ≡ x ^ 2 + y ^ 2 [MOD q]
  have symm : ∀ x y, R x y → R y x := by
    rintro x y ⟨z, hz⟩
    exact ⟨z, by rw [add_comm]; exact hz⟩
  obtain ⟨a, ha, hp⟩ := select (m + 3) S R symm hcount
  have pos (i) : 0 < (a i : ℚ) := by
    exact_mod_cast (show 0 < a i from (mem_Icc.mp (hS (ha i))).1)
  have diag {i j} (hij : i ≠ j) :=
    recover (hS (ha i)) (hS (ha j)) (hp hij)
  have param (i : Fin (m + 3)) :
      ∃ t : ℚ, 1 < t ∧ (t ^ 2 - 1) / (2 * t) = (a i.succ : ℚ) / a 0 := by
    obtain ⟨c, hc, hs⟩ := diag (Fin.succ_ne_zero i)
    exact parameter (pos i.succ) (pos 0) hc hs
  choose t ht he using param
  refine ⟨t, ht, ?_⟩
  intro i j hij
  obtain ⟨c, _, hs⟩ := diag (show i.succ ≠ j.succ from Fin.succ_injective _ |>.ne hij)
  rw [he i, he j, div_pow, div_pow, ← add_div, ← hs, ← div_pow]
  exact ⟨c / a 0, sq _⟩

end OMA.R_EulerBrick_n_dim_euler_brick_existence_R1_H3_R1
