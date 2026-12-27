import OMAReductions.R_mo_446494_R3
import Mathlib

/-!
# Step mo-446494.R3.H2: degree at most 9 proved, and a split of the rest by degree

`main` proves `OMA.R_mo_446494_R3.H2` outright for `1 ≤ d ≤ 9` (`H2_le9`). What is left is split
by `d`: `H1` is `10 ≤ d ≤ 26`, `H2` is `d ≥ 27` (the same split point 27 as mo-446494.R2.H2.R1).

Proof for `d ≤ 9`. Assume every check passes: `∑ f_i(j)^3 = j + 4` for `j ≤ 3d`.
* `poly_identity`: then `∑ f_i^3 = X + 4` as polynomials (agreement at `3d+1` points).
* `int_ext`: `c * f_i(n)` is an integer for every natural `n` (the `(d+1)`-th forward difference
  vanishes, so later values are integer combinations of earlier ones). Write `g_i(n) = c f_i(n)`,
  so `∑ g_i(n)^3 = (n+4) c^3`.
* `small_case` (`d ≤ 2`): `g(3) = g(0) - 3 g(1) + 3 g(2)`, so `g(3) ≡ g(0) (mod 3)` and the cubes
  agree mod 9, but `∑ g(3)^3 - ∑ g(0)^3 = 3 c^3`, so `3 ∣ c`.
* `mid_case` (`3 ≤ d ≤ 9`), using only `n = 0, 3, 6, 9`: with `B_i = Δ^9 g_i(0)` one has
  `g(9) = g(0) + 3 ((g(6) - g(3)) + 3 R) + B` (a ring identity in `g(0..9)`). Cubes mod 9 and
  `∑ g(0)^3 = 4 c^3`, `∑ g(9)^3 = 13 c^3` force `g_i(0) ≡ g_i(9) ≡ c (mod 3)` (`four_cubes`), so
  `B_i = 3 δ_i`. Expanding `∑ g(9)^3 - ∑ g(0)^3 = 9 c^3` mod 27 gives
  `c^3 ≡ ∑ (g_i(6) - g_i(3)) + ∑ δ_i (mod 3)`. Cubes mod 3 and `∑ g(6)^3 - ∑ g(3)^3 = 3 c^3`
  kill the first sum. For degree at most 9, `B_i = 9! c * coeff 9 (f i)` and the `X^27`
  coefficient of `X + 4` is zero, so `∑ δ_i^3 = 0`, hence `∑ δ_i ≡ 0`: then `3 ∣ c` (`core`).

Every step except the last holds in every degree: for any `d ≥ 3`, a counterexample needs
`∑_i Δ^9 g_i(0) ≡ 3 c^3 (mod 9)`. Ruling this out is what remains. The degree 12 argument of
`degreeTwelve` in reductions/mo-446494.R2.H2.R1.lean (proved for the root form) is a candidate
for the start of `H1`.
-/

-- Reduction mo-446494.R3.H2.R1 of step mo-446494.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_446494_R3_H2_R1

open Polynomial Finset

/-- `H2` of mo-446494.R3 for `10 ≤ d ≤ 26`. -/
def H1 : Prop := ∀ d : ℕ, 10 ≤ d → d ≤ 26 → ∀ f : Fin 4 → ℚ[X],
  (∀ i, (f i).natDegree ≤ d) →
  (∃ c : ℤ, ¬ (3 : ℤ) ∣ c ∧ ∀ i, ∀ j : ℕ, j ≤ d →
    ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ)) →
  ∃ j : ℕ, j ≤ 3*d ∧ (∑ i, ((f i).eval (j : ℚ))^3) ≠ (j : ℚ)+4

/-- `H2` of mo-446494.R3 for `d ≥ 27`. -/
def H2 : Prop := ∀ d : ℕ, 27 ≤ d → ∀ f : Fin 4 → ℚ[X],
  (∀ i, (f i).natDegree ≤ d) →
  (∃ c : ℤ, ¬ (3 : ℤ) ∣ c ∧ ∀ i, ∀ j : ℕ, j ≤ d →
    ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ)) →
  ∃ j : ℕ, j ≤ 3*d ∧ (∑ i, ((f i).eval (j : ℚ))^3) ≠ (j : ℚ)+4

theorem poly_identity (d : ℕ) (hd : 0 < d) (f : Fin 4 → ℚ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ d)
    (h : ∀ j : ℕ, j ≤ 3*d → (∑ i, ((f i).eval (j : ℚ))^3) = (j : ℚ)+4) :
    ∑ i, (f i)^3 = X + 4 := by
  classical
  let s : Finset ℚ := (Finset.range (3*d+1)).image (fun n : ℕ => (n : ℚ))
  have hs : s.card = 3*d+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdeg3 : (∑ i, (f i)^3).natDegree ≤ 3*d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    calc ((f i)^3).natDegree ≤ 3 * (f i).natDegree := natDegree_pow_le
      _ ≤ 3*d := by have := hdeg i; omega
  have hlin : (X + 4 : ℚ[X]).natDegree ≤ 3*d := by
    have : (X + 4 : ℚ[X]).natDegree ≤ 1 := by compute_degree
    omega
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s
  · rw [hs]
    calc (∑ i, (f i)^3 - (X + 4)).degree ≤ ((3*d : ℕ) : WithBot ℕ) := by
          apply Polynomial.degree_le_of_natDegree_le
          exact (natDegree_sub_le _ _).trans (max_le hdeg3 hlin)
      _ < ((3*d+1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self _
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hn' : n ≤ 3*d := by have := Finset.mem_range.mp hn; omega
    simp only [eval_finsetSum, eval_pow, eval_add, eval_X]
    rw [h n hn']
    norm_num


theorem int_ext (d : ℕ) (p : ℚ[X]) (hp : p.natDegree ≤ d) (c : ℤ)
    (h : ∀ j : ℕ, j ≤ d → ∃ a : ℤ, (c : ℚ) * p.eval (j : ℚ) = (a : ℚ)) :
    ∀ n : ℕ, ∃ a : ℤ, (c : ℚ) * p.eval (n : ℚ) = (a : ℚ) := by
  let q : ℚ[X] := C (c : ℚ) * p
  have hqe : ∀ x : ℚ, q.eval x = (c : ℚ) * p.eval x := fun x => by simp [q]
  have hq : q.natDegree < d + 1 := by
    have : q.natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
    omega
  have key : ∀ y : ℚ, q.eval (y + ((d+1 : ℕ) : ℚ)) =
      - ∑ k ∈ range (d+1), ((-1 : ℤ) ^ (d + 1 - k) * ((d+1).choose k : ℤ)) • q.eval (y + (k : ℚ)) := by
    intro y
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hq) y
    rw [fwdDiff_iter_eq_sum_shift, sum_range_succ] at hz
    simp only [nsmul_eq_mul, mul_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      one_smul, Pi.zero_apply] at hz
    linear_combination hz
  let S : Subring ℚ := (Int.castRingHom ℚ).range
  have hS : ∀ x : ℚ, x ∈ S ↔ ∃ a : ℤ, x = (a : ℚ) := fun x => by
    simp only [S, RingHom.mem_range, eq_intCast]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  have main : ∀ n : ℕ, q.eval (n : ℚ) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n ≤ d
      · obtain ⟨a, ha⟩ := h n hn
        rw [hS, hqe]; exact ⟨a, ha⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + (d+1) := ⟨n - (d+1), by omega⟩
        have := key (m : ℚ)
        rw [show (((m + (d+1) : ℕ)) : ℚ) = (m : ℚ) + ((d+1 : ℕ) : ℚ) by push_cast; ring, this]
        apply neg_mem
        apply sum_mem
        intro k hk
        apply zsmul_mem
        have hk' : k < d + 1 := mem_range.mp hk
        have := ih (m + k) (by omega)
        simpa using this
  intro n
  obtain ⟨a, ha⟩ := (hS _).mp (main n)
  exact ⟨a, by rw [← hqe]; exact ha⟩

theorem third_diff (p : ℚ[X]) (hp : p.natDegree ≤ 2) :
    p.eval 3 = p.eval 0 - 3 * p.eval 1 + 3 * p.eval 2 := by
  have h3 : p.natDegree < 3 := by omega
  rw [eval_eq_sum_range' h3, eval_eq_sum_range' h3, eval_eq_sum_range' h3, eval_eq_sum_range' h3]
  simp only [sum_range_succ, sum_range_zero]
  ring

theorem small_case (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 2) (f : Fin 4 → ℚ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hc : ∃ c : ℤ, ¬ (3 : ℤ) ∣ c ∧ ∀ i, ∀ j : ℕ, j ≤ d →
      ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ)) :
    ∃ j : ℕ, j ≤ 3*d ∧ (∑ i, ((f i).eval (j : ℚ))^3) ≠ (j : ℚ)+4 := by
  by_contra H
  push Not at H
  obtain ⟨c, hc3, hcint⟩ := hc
  have hA : ∀ i, ∀ n : ℕ, ∃ a : ℤ, (c : ℚ) * (f i).eval (n : ℚ) = (a : ℚ) :=
    fun i => int_ext d (f i) (hdeg i) c (hcint i)
  choose A hA using hA
  have h0 := H 0 (by omega)
  have h3 := H 3 (by omega)
  simp only [Fin.sum_univ_four] at h0 h3
  have rel : ∀ i, (A i 3 : ℚ) = A i 0 + 3 * (A i 2 - A i 1) := by
    intro i
    have := third_diff (f i) ((hdeg i).trans hd)
    rw [← hA i 3, ← hA i 0, ← hA i 1, ← hA i 2]
    push_cast
    rw [this]; ring
  have E : ((A 0 3 : ℚ)^3 + (A 1 3)^3 + (A 2 3)^3 + (A 3 3)^3)
      - ((A 0 0 : ℚ)^3 + (A 1 0)^3 + (A 2 0)^3 + (A 3 0)^3) = 3 * (c : ℚ)^3 := by
    simp only [← hA]
    push_cast at h0 h3 ⊢
    linear_combination (c : ℚ)^3 * h3 - (c : ℚ)^3 * h0
  simp only [rel] at E
  have EZ : ((A 0 0 + 3 * (A 0 2 - A 0 1))^3 + (A 1 0 + 3 * (A 1 2 - A 1 1))^3
      + (A 2 0 + 3 * (A 2 2 - A 2 1))^3 + (A 3 0 + 3 * (A 3 2 - A 3 1))^3)
      - ((A 0 0)^3 + (A 1 0)^3 + (A 2 0)^3 + (A 3 0)^3) = 3 * c^3 := by
    exact_mod_cast E
  apply hc3
  apply Int.prime_three.dvd_of_dvd_pow (n := 3)
  set t : Fin 4 → ℤ := fun i => A i 2 - A i 1 with ht
  set S : ℤ := ∑ i, ((A i 0)^2 * t i + 3 * A i 0 * (t i)^2 + 3 * (t i)^3) with hSdef
  have h9 : (3:ℤ) * c^3 = 3 * (3 * S) := by
    simp only [hSdef, Fin.sum_univ_four, ht]
    linear_combination (-1 : ℤ) * EZ
  exact ⟨S, mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0) h9⟩


theorem cube3 (a : ℤ) : 3 ∣ a^3 - a := by
  obtain ⟨q, r, h0, h1, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ a = r + 3*q :=
    ⟨a/3, a%3, by omega, by omega, by omega⟩
  have e : (r + 3*q)^3 - (r + 3*q) = (r^3 - r) + 3*(3*r^2*q + 9*r*q^2 + 9*q^3 - q) := by ring
  rw [e]
  apply dvd_add _ (dvd_mul_right _ _)
  interval_cases r <;> norm_num

theorem four_cubes (y0 y1 y2 y3 c : ℤ) (hc : ¬ (3:ℤ) ∣ c)
    (h : (9:ℤ) ∣ y0^3 + y1^3 + y2^3 + y3^3 - 4*c^3) :
    (3:ℤ) ∣ y0 - c ∧ (3:ℤ) ∣ y1 - c ∧ (3:ℤ) ∣ y2 - c ∧ (3:ℤ) ∣ y3 - c := by
  obtain ⟨q0, r0, a0, b0, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ y0 = r + 3*q :=
    ⟨y0/3, y0%3, by omega, by omega, by omega⟩
  obtain ⟨q1, r1, a1, b1, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ y1 = r + 3*q :=
    ⟨y1/3, y1%3, by omega, by omega, by omega⟩
  obtain ⟨q2, r2, a2, b2, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ y2 = r + 3*q :=
    ⟨y2/3, y2%3, by omega, by omega, by omega⟩
  obtain ⟨q3, r3, a3, b3, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ y3 = r + 3*q :=
    ⟨y3/3, y3%3, by omega, by omega, by omega⟩
  obtain ⟨k, s, as, bs, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ c = r + 3*q :=
    ⟨c/3, c%3, by omega, by omega, by omega⟩
  have hs : 1 ≤ s := by
    by_contra hs0
    apply hc
    have : s = 0 := by omega
    subst this
    exact ⟨k, by ring⟩
  have key : (9:ℤ) ∣ r0^3 + r1^3 + r2^3 + r3^3 - 4*s^3 := by
    have eq : r0^3 + r1^3 + r2^3 + r3^3 - 4*s^3 =
        ((r0 + 3*q0)^3 + (r1 + 3*q1)^3 + (r2 + 3*q2)^3 + (r3 + 3*q3)^3 - 4*(s + 3*k)^3)
        - 9 * ((r0^2*q0 + 3*r0*q0^2 + 3*q0^3) + (r1^2*q1 + 3*r1*q1^2 + 3*q1^3)
          + (r2^2*q2 + 3*r2*q2^2 + 3*q2^3) + (r3^2*q3 + 3*r3*q3^2 + 3*q3^3)
          - 4*(s^2*k + 3*s*k^2 + 3*k^3)) := by ring
    rw [eq]
    exact dvd_sub h (dvd_mul_right _ _)
  interval_cases r0 <;> interval_cases r1 <;> interval_cases r2 <;> interval_cases r3 <;>
    interval_cases s <;> omega

theorem core (c : ℤ) (x a3 a6 a9 B R : Fin 4 → ℤ)
    (hrel : ∀ i, a9 i = x i + 3*((a6 i - a3 i) + 3 * R i) + B i)
    (E0 : ∑ i, (x i)^3 = 4*c^3) (E3 : ∑ i, (a3 i)^3 = 7*c^3)
    (E6 : ∑ i, (a6 i)^3 = 10*c^3) (E9 : ∑ i, (a9 i)^3 = 13*c^3)
    (EB : ∑ i, (B i)^3 = 0) : (3:ℤ) ∣ c := by
  by_contra hc
  simp only [Fin.sum_univ_four] at E0 E3 E6 E9 EB
  obtain ⟨x0, x1, x2, x3⟩ := four_cubes (x 0) (x 1) (x 2) (x 3) c hc
    (by rw [E0]; simp)
  obtain ⟨y0, y1, y2, y3⟩ := four_cubes (a9 0) (a9 1) (a9 2) (a9 3) c hc
    (by rw [E9]; exact ⟨c^3, by ring⟩)
  have hB : ∀ i, (3:ℤ) ∣ B i := by
    intro i
    have h1 : B i = (a9 i - c) - (x i - c) - 3*((a6 i - a3 i) + 3 * R i) := by
      rw [hrel i]; ring
    rw [h1]
    refine dvd_sub (dvd_sub ?_ ?_) (dvd_mul_right _ _)
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  choose δ hδ using hB
  have Eδ : (δ 0)^3 + (δ 1)^3 + (δ 2)^3 + (δ 3)^3 = 0 := by
    have : (27:ℤ) * ((δ 0)^3 + (δ 1)^3 + (δ 2)^3 + (δ 3)^3) = 27 * 0 := by
      rw [hδ 0, hδ 1, hδ 2, hδ 3] at EB
      linear_combination EB
    exact mul_left_cancel₀ (by norm_num) this
  -- sum of δ is divisible by 3
  obtain ⟨kd0, hkd0⟩ := cube3 (δ 0)
  obtain ⟨kd1, hkd1⟩ := cube3 (δ 1)
  obtain ⟨kd2, hkd2⟩ := cube3 (δ 2)
  obtain ⟨kd3, hkd3⟩ := cube3 (δ 3)
  obtain ⟨k30, hk30⟩ := cube3 (a3 0)
  obtain ⟨k31, hk31⟩ := cube3 (a3 1)
  obtain ⟨k32, hk32⟩ := cube3 (a3 2)
  obtain ⟨k33, hk33⟩ := cube3 (a3 3)
  obtain ⟨k60, hk60⟩ := cube3 (a6 0)
  obtain ⟨k61, hk61⟩ := cube3 (a6 1)
  obtain ⟨k62, hk62⟩ := cube3 (a6 2)
  obtain ⟨k63, hk63⟩ := cube3 (a6 3)
  obtain ⟨m0, hm0⟩ := x0
  obtain ⟨m1, hm1⟩ := x1
  obtain ⟨m2, hm2⟩ := x2
  obtain ⟨m3, hm3⟩ := x3
  set u : Fin 4 → ℤ := fun i => (a6 i - a3 i) + 3 * R i + δ i with hu
  have h9 : ∀ i, a9 i = x i + 3 * u i := fun i => by rw [hrel i, hδ i, hu]; ring
  rw [h9 0, h9 1, h9 2, h9 3] at E9
  -- E9 - E0 gives c^3 = sum x^2 u + 3 * W
  have hc3 : (9:ℤ) * c^3 = 9 * (∑ i, ((x i)^2 * u i + 3 * x i * (u i)^2 + 3 * (u i)^3)) := by
    simp only [Fin.sum_univ_four]
    linear_combination E0 - E9
  have hc3' := mul_left_cancel₀ (by norm_num : (9:ℤ) ≠ 0) hc3
  simp only [Fin.sum_univ_four, hu] at hc3'
  apply hc
  apply Int.prime_three.dvd_of_dvd_pow (n := 3)
  -- sum (a6 - a3) = 3*(c^3 - ...) and sum δ = -3 * (kd ...)
  refine ⟨c^2 * (c^3 - (k60 + k61 + k62 + k63) + (k30 + k31 + k32 + k33)
      + (R 0 + R 1 + R 2 + R 3) - (kd0 + kd1 + kd2 + kd3))
      + ((2*c*m0 + 3*m0^2) * u 0 + (2*c*m1 + 3*m1^2) * u 1
         + (2*c*m2 + 3*m2^2) * u 2 + (2*c*m3 + 3*m3^2) * u 3)
      + (x 0 * (u 0)^2 + (u 0)^3 + x 1 * (u 1)^2 + (u 1)^3
         + x 2 * (u 2)^2 + (u 2)^3 + x 3 * (u 3)^2 + (u 3)^3), ?_⟩
  have hx0 : x 0 = c + 3*m0 := by linarith
  have hx1 : x 1 = c + 3*m1 := by linarith
  have hx2 : x 2 = c + 3*m2 := by linarith
  have hx3 : x 3 = c + 3*m3 := by linarith
  simp only [hu]
  rw [hx0, hx1, hx2, hx3] at hc3' ⊢
  linear_combination hc3' + c^2 * (E6 - E3) - c^2 * (hk60 + hk61 + hk62 + hk63)
    + c^2 * (hk30 + hk31 + hk32 + hk33) - c^2 * (hkd0 + hkd1 + hkd2 + hkd3) + c^2 * Eδ


theorem ninth (p : ℚ[X]) (hp : p.natDegree ≤ 9) :
    p.eval 9 - 9 * p.eval 8 + 36 * p.eval 7 - 84 * p.eval 6 + 126 * p.eval 5
      - 126 * p.eval 4 + 84 * p.eval 3 - 36 * p.eval 2 + 9 * p.eval 1 - p.eval 0
      = 362880 * p.coeff 9 := by
  have h : p.natDegree < 10 := by omega
  simp only [eval_eq_sum_range' h, sum_range_succ, sum_range_zero]
  ring

theorem mid_case (d : ℕ) (hd3 : 3 ≤ d) (hd : d ≤ 9) (f : Fin 4 → ℚ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hc : ∃ c : ℤ, ¬ (3 : ℤ) ∣ c ∧ ∀ i, ∀ j : ℕ, j ≤ d →
      ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ)) :
    ∃ j : ℕ, j ≤ 3*d ∧ (∑ i, ((f i).eval (j : ℚ))^3) ≠ (j : ℚ)+4 := by
  by_contra H
  push Not at H
  obtain ⟨c, hc3, hcint⟩ := hc
  have hA : ∀ i, ∀ n : ℕ, ∃ a : ℤ, (c : ℚ) * (f i).eval (n : ℚ) = (a : ℚ) :=
    fun i => int_ext d (f i) (hdeg i) c (hcint i)
  choose A hA using hA
  have hv : ∀ i (n : ℕ), (A i n : ℚ) = (c : ℚ) * (f i).eval (n : ℚ) := fun i n => (hA i n).symm
  have hid := poly_identity d (by omega) f hdeg H
  have hcoef : ∑ i, ((f i).coeff 9)^3 = 0 := by
    have h27 := congrArg (fun p : ℚ[X] => p.coeff 27) hid
    simp only [finsetSum_coeff] at h27
    have hp : ∀ i, ((f i)^3).coeff 27 = ((f i).coeff 9)^3 := fun i => by
      have := coeff_pow_of_natDegree_le (m := 3) ((hdeg i).trans hd)
      simpa using this
    simp only [hp] at h27
    rw [h27]
    simp [coeff_X]
  have En : ∀ n : ℕ, n ≤ 3*d → ∑ i, (A i n)^3 = ((n:ℤ)+4) * c^3 := by
    intro n hn
    have : (∑ i, (A i n : ℚ)^3) = ((n:ℚ)+4) * (c:ℚ)^3 := by
      calc (∑ i, (A i n : ℚ)^3) = ∑ i, (c:ℚ)^3 * ((f i).eval (n:ℚ))^3 := by
            refine sum_congr rfl (fun i _ => ?_); rw [hv]; ring
        _ = (c:ℚ)^3 * ∑ i, ((f i).eval (n:ℚ))^3 := by rw [mul_sum]
        _ = _ := by rw [H n hn]; ring
    exact_mod_cast this
  have E0 : ∑ i, (A i 0)^3 = 4 * c^3 := by have := En 0 (by omega); push_cast at this; linarith
  have E3 : ∑ i, (A i 3)^3 = 7 * c^3 := by have := En 3 (by omega); push_cast at this; linarith
  have E6 : ∑ i, (A i 6)^3 = 10 * c^3 := by have := En 6 (by omega); push_cast at this; linarith
  have E9 : ∑ i, (A i 9)^3 = 13 * c^3 := by have := En 9 (by omega); push_cast at this; linarith
  let B : Fin 4 → ℤ := fun i => A i 9 - 9 * A i 8 + 36 * A i 7 - 84 * A i 6 + 126 * A i 5
      - 126 * A i 4 + 84 * A i 3 - 36 * A i 2 + 9 * A i 1 - A i 0
  let R : Fin 4 → ℤ := fun i => -A i 1 + 4 * A i 2 - 9 * A i 3 + 14 * A i 4 - 14 * A i 5
      + 9 * A i 6 - 4 * A i 7 + A i 8
  have hrel : ∀ i, A i 9 = A i 0 + 3*((A i 6 - A i 3) + 3 * R i) + B i := fun i => by
    simp only [B, R]; ring
  have hBq : ∀ i, (B i : ℚ) = (c : ℚ) * 362880 * (f i).coeff 9 := by
    intro i
    have hn := ninth (f i) ((hdeg i).trans hd)
    simp only [B]
    push_cast
    simp only [hv]
    push_cast
    linear_combination (c : ℚ) * hn
  have EB : ∑ i, (B i)^3 = 0 := by
    have : (∑ i, (B i : ℚ)^3) = 0 := by
      calc (∑ i, (B i : ℚ)^3) = ((c:ℚ) * 362880)^3 * ∑ i, ((f i).coeff 9)^3 := by
            rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); rw [hBq]; ring
        _ = 0 := by rw [hcoef, mul_zero]
    exact_mod_cast this
  exact hc3 (core c (fun i => A i 0) (fun i => A i 3) (fun i => A i 6) (fun i => A i 9) B R
    hrel E0 E3 E6 E9 EB)

theorem H2_le9 (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 9) (f : Fin 4 → ℚ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hc : ∃ c : ℤ, ¬ (3 : ℤ) ∣ c ∧ ∀ i, ∀ j : ℕ, j ≤ d →
      ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ)) :
    ∃ j : ℕ, j ≤ 3*d ∧ (∑ i, ((f i).eval (j : ℚ))^3) ≠ (j : ℚ)+4 := by
  by_cases h2 : d ≤ 2
  · exact small_case d hd0 h2 f hdeg hc
  · exact mid_case d (by omega) hd f hdeg hc


theorem main : H1 → H2 → OMA.R_mo_446494_R3.H2 := by
  intro h1 h2
  unfold OMA.R_mo_446494_R3.H2
  intro d hd f hdeg hc
  by_cases h9 : d ≤ 9
  · exact H2_le9 d hd h9 f hdeg hc
  · by_cases h26 : d ≤ 26
    · exact h1 d (by omega) h26 f hdeg hc
    · exact h2 d (by omega) f hdeg hc

end OMA.R_mo_446494_R3_H2_R1
