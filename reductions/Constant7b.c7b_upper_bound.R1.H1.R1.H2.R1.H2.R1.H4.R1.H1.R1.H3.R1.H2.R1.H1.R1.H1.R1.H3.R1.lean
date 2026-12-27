import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from the sibling period-ratio reductions and their checked proofs.

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy
-- Reduces the explicit irrationality measure |pi / omega - p / q| >= 1 / q^(8 * 10^9)
-- for the lemniscatic period ratio pi / omega = 4 * eta to three modular pillars via
-- Chudnovsky's elliptic auxiliary function expanded in the algebraic local uniformizer
-- tau(z) = (1/4) wp'(2*omega*z + omega):
-- (H1) Lemniscatic elliptic-zeta-sigma analytic and tau-local-parameter package,
-- (H2) Prime-power LCM denominator bound D(S, K) <= exp((log K + 6) * S), and
-- (H3) Gauss circle count for R >= 10 and 4-fold symmetric 2D disk Hermite extrapolation
--      with 1/s!-normalized derivatives.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Real Complex Finset BigOperators

/-- Formal power series of `u(tau) = 1 + 2 * sum_{m>=1} w_m * tau^(2*m)`. -/
private def uSeries (w : ℕ → ℤ) (s : ℕ) : ℚ :=
  if s = 0 then 1
  else if s % 2 = 0 then 2 * (w (s / 2) : ℚ)
  else 0

/-- Formal power series of `g(tau) = sum_{n>=0} (b_n / (2*n+1)) * tau^(2*n+1)`. -/
private def gSeries (b : ℕ → ℤ) (s : ℕ) : ℚ :=
  if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ)
  else 0

/-- Formal `l`-th power of a power series `a : ℕ → ℚ`. -/
private def powSeries (a : ℕ → ℚ) (l : ℕ) : ℕ → ℚ :=
  Nat.rec (fun s => if s = 0 then 1 else 0)
    (fun _ prev s => ∑ r ∈ Finset.range (s + 1), prev r * a (s - r)) l

private lemma powSeries_zero (a : ℕ → ℚ) (s : ℕ) :
    powSeries a 0 s = if s = 0 then 1 else 0 := rfl

private lemma powSeries_succ (a : ℕ → ℚ) (l s : ℕ) :
    powSeries a (l + 1) s = ∑ r ∈ Finset.range (s + 1), powSeries a l r * a (s - r) := rfl

/-- Exact coefficient of `tau^s` in `(X + g(tau))^k * u(tau)^l`. -/
private noncomputable def tauTaylor (w b : ℕ → ℤ) (X : ℂ) (k l s : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℂ) * X ^ (k - j) *
      ∑ r ∈ Finset.range (s + 1),
        Rat.cast (powSeries (gSeries b) j r) * Rat.cast (powSeries (uSeries w) l (s - r))

/-- Pillar H1: Lemniscatic elliptic-zeta-sigma analytic and tau-local-parameter package. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let ps : (ℕ → ℚ) → ℕ → ℕ → ℚ := fun a l =>
    Nat.rec (fun s => if s = 0 then 1 else 0)
      (fun _ prev s => ∑ r ∈ Finset.range (s + 1), prev r * a (s - r)) l
  let uS (w : ℕ → ℤ) (s : ℕ) : ℚ := if s = 0 then 1 else if s % 2 = 0 then 2 * (w (s / 2) : ℚ) else 0
  let gS (b : ℕ → ℤ) (s : ℕ) : ℚ := if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ) else 0
  let tT (w b : ℕ → ℤ) (a b₀ : ℤ) (k l s : ℕ) : ℂ :=
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
      (((1 + 2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ)) ^ (k - j) *
        ∑ r ∈ Finset.range (s + 1), Rat.cast (ps (gS b) j r) * Rat.cast (ps (uS w) l (s - r))
  1 ≤ ω ∧ ω ≤ 2 ∧
  ∃ (E₀ E₁ E₂ : ℂ → ℂ) (w b : ℕ → ℤ),
    Differentiable ℂ E₀ ∧ Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧
    (∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    (∀ z : ℂ, ‖E₁ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    (∀ z : ℂ, ‖E₂ z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
    w 1 = 1 ∧ (∀ m, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m) ∧ (∀ n, |(b n : ℝ)| ≤ (12 : ℝ) ^ n) ∧
    ∀ (K L S : ℕ) (c : Fin K × Fin L → ℤ) (a b₀ : ℤ) (e : ℝ),
      let G (z : ℂ) := ∑ k : Fin K, ∑ l : Fin L,
        (c (k, l) : ℂ) * E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
      1 ≤ K → 1 ≤ L → 1 ≤ S → 0 ≤ e →
      ((∀ s < S, ‖∑ k, ∑ l, (c (k, l) : ℂ) * tT w b a b₀ k.1 l.1 s‖ ≤ e) →
        ∀ s < S, ‖iteratedDeriv s G ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤
          e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S) ∧
      ((∀ z : ℂ, ‖z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)‖ ≤ 1 / 4 → ‖G z‖ ≤ e) →
        ∀ s < S, ‖∑ k, ∑ l, (c (k, l) : ℂ) * tT w b a b₀ k.1 l.1 s‖ ≤ e * (100 : ℝ) ^ (K + L + S))

/-- Pillar H2: Prime-power LCM denominator bound for products of at most `K` positive
integers with sum at most `S`. -/
def H2 : Prop :=
  ∀ (K S : ℕ), 10 ≤ K → 10 * K ≤ S →
    ∃ D : ℕ, 1 ≤ D ∧
      (∀ (k : ℕ) (m : Fin k → ℕ),
        k ≤ K →
        (∀ j, 1 ≤ m j) →
        (∑ j, m j) ≤ S →
        (∏ j, m j) ∣ D) ∧
      (D : ℝ) ≤ Real.exp ((Real.log (K : ℝ) + 12) * (S : ℝ))

/-- Pillar H3: Gauss circle count for `R >= 10` and 4-fold symmetric 2D disk Hermite
extrapolation with `1/s!`-normalized derivatives. -/
def H3 : Prop :=
  let disk : ℕ → Finset (ℤ × ℤ) := fun R =>
    (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)
  (∀ R : ℕ, 10 ≤ R →
    (27 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((disk R).card : ℝ) ∧
    ((disk R).card : ℝ) ≤ (36 / 10 : ℝ) * (R : ℝ) ^ 2) ∧
  (∀ (R₀ T : ℕ) (lam Rcirc eps Mmax : ℝ) (G : ℂ → ℂ),
    10 ≤ R₀ →
    1 ≤ T →
    1 < lam → lam ≤ 2 →
    2 * (lam * (R₀ : ℝ) + 1) ≤ Rcirc →
    0 ≤ eps → 0 ≤ Mmax →
    Differentiable ℂ G →
    (∀ p ∈ disk R₀, ∀ s < T,
      ‖iteratedDeriv s G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ / (s.factorial : ℝ) ≤ eps) →
    (∀ w : ℂ, ‖w‖ ≤ Rcirc → ‖G w‖ ≤ Mmax) →
    ∀ z : ℂ, ‖z‖ ≤ lam * (R₀ : ℝ) + 1 →
      ‖G z‖ ≤
        ((((lam * (R₀ : ℝ) + 1) ^ 4 + (R₀ : ℝ) ^ 4) / (Rcirc ^ 4 - (R₀ : ℝ) ^ 4)) ^
            (((disk R₀).card * T : ℝ) / 4)) * Mmax +
          Real.exp ((Real.log (4 * (Rcirc + (R₀ : ℝ)) / (R₀ : ℝ)) + 4) *
            ((disk R₀).card * T : ℝ)) * eps)

section Helpers

private noncomputable def diskFinset (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)

private def gaussPt (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private noncomputable def zetaShift (p : ℤ × ℤ) (θ : ℂ) : ℂ :=
  ((1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I) / 4) * θ

private lemma norm_gaussPt_sq (p : ℤ × ℤ) :
    ‖gaussPt p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [gaussPt, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_gaussPt_le_of_mem {R : ℕ} {p : ℤ × ℤ} (hp : p ∈ diskFinset R) :
    ‖gaussPt p‖ ≤ (R : ℝ) := by
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2 := (Finset.mem_filter.mp hp).2
  have hle_r : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast hle
  rw [← norm_gaussPt_sq] at hle_r
  nlinarith [norm_nonneg (gaussPt p), Nat.cast_nonneg (α := ℝ) R]

private lemma norm_zetaShift_le (p : ℤ × ℤ) (θ : ℂ) :
    ‖zetaShift p θ‖ ≤ (1 + 2 * ‖gaussPt p‖) / 4 * ‖θ‖ := by
  unfold zetaShift
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  have h1 : ‖1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I‖ ≤ 1 + 2 * ‖gaussPt p‖ := by
    have heq : 1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I =
        1 + 2 * ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I) := by ring
    rw [heq]
    have htri := norm_add_le (1 : ℂ) (2 * ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I))
    have hconj : ‖(p.1 : ℂ) - (p.2 : ℂ) * Complex.I‖ = ‖gaussPt p‖ := by
      have hc : starRingEnd ℂ (gaussPt p) = (p.1 : ℂ) - (p.2 : ℂ) * Complex.I := by
        simp [gaussPt, sub_eq_add_neg]
      rw [← hc, Complex.norm_conj]
    rw [norm_one, norm_mul, Complex.norm_ofNat, hconj] at htri
    exact htri
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) (norm_nonneg θ)

private lemma zetaShift_sub (p : ℤ × ℤ) (θ₁ θ₂ : ℂ) :
    zetaShift p θ₁ - zetaShift p θ₂ = zetaShift p (θ₁ - θ₂) := by
  unfold zetaShift; ring

private lemma zetaShift_injective {θ : ℂ} (hθ : θ ≠ 0) :
    Function.Injective (fun p : ℤ × ℤ => zetaShift p θ) := by
  intro p q hpq
  unfold zetaShift at hpq
  have h1 : (1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I) / 4 =
      (1 + 2 * (q.1 : ℂ) - 2 * (q.2 : ℂ) * Complex.I) / 4 :=
    mul_right_cancel₀ hθ hpq
  have h2 : 1 + 2 * (p.1 : ℂ) - 2 * (p.2 : ℂ) * Complex.I =
      1 + 2 * (q.1 : ℂ) - 2 * (q.2 : ℂ) * Complex.I := by
    have := congrArg (fun z : ℂ => z * 4) h1
    simpa using this
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  exact Prod.ext hre him

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

private lemma exp_one_lt_272 : Real.exp 1 < (272 / 100 : ℝ) := by
  have := Real.exp_one_lt_d9
  linarith

private lemma pow_sub_norm_le {x y : ℂ} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∀ k : ℕ, ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * R ^ k * ‖x - y‖
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_norm_le hR hx hy k
    have hR0 : 0 ≤ R := by linarith
    have hRk : R ^ k ≤ R ^ (k + 1) := by rw [pow_succ]; nlinarith [pow_nonneg hR0 k]
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hsplit]
    have htri := norm_add_le ((x - y) * x ^ k) (y * (x ^ k - y ^ k))
    have h1 : ‖(x - y) * x ^ k‖ ≤ R ^ (k + 1) * ‖x - y‖ := by
      rw [norm_mul, norm_pow]
      have hxk : ‖x‖ ^ k ≤ R ^ (k + 1) := (pow_le_pow_left₀ (norm_nonneg x) hx k).trans hRk
      calc ‖x - y‖ * ‖x‖ ^ k ≤ ‖x - y‖ * R ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hxk (norm_nonneg _)
        _ = R ^ (k + 1) * ‖x - y‖ := mul_comm _ _
    have h2 : ‖y * (x ^ k - y ^ k)‖ ≤ (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by
      rw [norm_mul]
      calc ‖y‖ * ‖x ^ k - y ^ k‖ ≤ R * ((k : ℝ) * R ^ k * ‖x - y‖) :=
            mul_le_mul hy ih (norm_nonneg _) hR0
        _ = (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by rw [pow_succ]; ring
    have hcast : ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * ‖x - y‖ =
        R ^ (k + 1) * ‖x - y‖ + (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by push_cast; ring
    linarith

/-! card_card_card_ Section 1: Power-series integrality, l1 bounds, and Lipschitz estimates -/

private lemma uSeries_int (w : ℕ → ℤ) (s : ℕ) : ∃ z : ℤ, uSeries w s = (z : ℚ) := by
  unfold uSeries
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨2 * w (s / 2), by push_cast; ring⟩
  · exact ⟨0, by simp⟩

private lemma powSeries_uSeries_int (w : ℕ → ℤ) (l s : ℕ) :
    ∃ z : ℤ, powSeries (uSeries w) l s = (z : ℚ) := by
  induction l generalizing s with
  | zero =>
    rw [powSeries_zero]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ l ih =>
    rw [powSeries_succ]
    have hterm : ∀ r ∈ Finset.range (s + 1),
        ∃ z : ℤ, powSeries (uSeries w) l r * uSeries w (s - r) = (z : ℚ) := by
      intro r _
      obtain ⟨z1, hz1⟩ := ih r
      obtain ⟨z2, hz2⟩ := uSeries_int w (s - r)
      exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
    classical
    choose f hf using hterm
    refine ⟨∑ r ∈ Finset.range (s + 1), if hr : r ∈ Finset.range (s + 1) then f r hr else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun r hr => ?_
    simp [hr, hf r hr]

private lemma gSeries_zero (b : ℕ → ℤ) : gSeries b 0 = 0 := by
  unfold gSeries; simp

private lemma powSeries_gSeries_eq_zero_of_lt (b : ℕ → ℤ) :
    ∀ (j r : ℕ), r < j → powSeries (gSeries b) j r = 0
  | 0, _, h => by omega
  | j + 1, r, h => by
    rw [powSeries_succ]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases htj : t < j
    · rw [powSeries_gSeries_eq_zero_of_lt b j t htj, zero_mul]
    · have hrt : r - t = 0 := by omega
      rw [hrt, gSeries_zero, mul_zero]

private lemma exists_pos_tuple_sum {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∃ m : Fin j → ℕ, (∀ i, 1 ≤ m i) ∧ (∑ i, m i) = t := by
  refine ⟨fun i => if i.1 = 0 then t - j + 1 else 1, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> omega
  · have h0 : (⟨0, hj⟩ : Fin j) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, hj⟩ : Fin j),
        (if x.1 = 0 then t - j + 1 else 1) = j - 1 := by
      have hcongr : ∑ x ∈ Finset.univ.erase (⟨0, hj⟩ : Fin j),
          (if x.1 = 0 then t - j + 1 else 1) =
          ∑ _x ∈ Finset.univ.erase (⟨0, hj⟩ : Fin j), (1 : ℕ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ (⟨0, hj⟩ : Fin j) := Finset.ne_of_mem_erase hx
        have hne0 : x.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [hne0]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
      simp
    rw [hrest]
    omega

private lemma powSeries_gSeries_int_mul_gen (b : ℕ → ℤ) :
    ∀ (j r D : ℕ),
      (∀ (m : Fin j → ℕ), (∀ i, 1 ≤ m i) → (∑ i, m i) = r → (∏ i, m i) ∣ D) →
      ∃ z : ℤ, (D : ℚ) * powSeries (gSeries b) j r = (z : ℚ)
  | 0, r, D, _ => by
    rw [powSeries_zero]
    split_ifs
    · exact ⟨(D : ℤ), by simp⟩
    · exact ⟨0, by simp⟩
  | j + 1, r, D, hdiv => by
    rw [powSeries_succ, Finset.mul_sum]
    have hterm : ∀ t ∈ Finset.range (r + 1),
        ∃ z : ℤ, (D : ℚ) * (powSeries (gSeries b) j t * gSeries b (r - t)) = (z : ℚ) := by
      intro t ht
      have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      by_cases hodd : (r - t) % 2 = 1
      · by_cases htj : t < j
        · rw [powSeries_gSeries_eq_zero_of_lt b j t htj, zero_mul, mul_zero]
          exact ⟨0, by simp⟩
        · push_neg at htj
          have hrt_pos : 0 < r - t := by omega
          by_cases hj0 : j = 0
          · subst hj0
            by_cases ht0 : t = 0
            · subst ht0
              have hr_dvd : r ∣ D := by
                have h1 := hdiv (fun _ => r) (fun _ => by omega) (by simp)
                simpa using h1
              rcases hr_dvd with ⟨D', hD'⟩
              refine ⟨(D' : ℤ) * b (r / 2), ?_⟩
              rw [Nat.sub_zero] at hodd
              rw [powSeries_zero]
              unfold gSeries
              simp only [↓reduceIte, one_mul, Nat.sub_zero, hodd]
              rw [hD']
              push_cast
              have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
              field_simp [hr_ne]
            · exact ⟨0, by rw [powSeries_zero]; simp [ht0]⟩
          · have hj1 : 1 ≤ j := by omega
            obtain ⟨m₀, hm₀1, hm₀sum⟩ := exists_pos_tuple_sum hj1 htj
            have hrt_dvd_D : (r - t) ∣ D := by
              let m' : Fin (j + 1) → ℕ := Fin.snoc m₀ (r - t)
              have hm'1 : ∀ i, 1 ≤ m' i := by
                intro i
                refine Fin.lastCases ?_ ?_ i
                · simpa [m'] using (by omega : 1 ≤ r - t)
                · intro i0; simpa [m'] using hm₀1 i0
              have hm'sum : (∑ i, m' i) = r := by
                rw [Fin.sum_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
                omega
              have hm'prod : (∏ i, m' i) = (∏ i, m₀ i) * (r - t) := by
                rw [Fin.prod_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
              have hdvd := hdiv m' hm'1 hm'sum
              rw [hm'prod] at hdvd
              exact dvd_of_mul_left_dvd hdvd
            rcases hrt_dvd_D with ⟨D', hD'⟩
            have hdiv' : ∀ (m : Fin j → ℕ), (∀ i, 1 ≤ m i) → (∑ i, m i) = t → (∏ i, m i) ∣ D' := by
              intro m hm1 hmsum
              let m' : Fin (j + 1) → ℕ := Fin.snoc m (r - t)
              have hm'1 : ∀ i, 1 ≤ m' i := by
                intro i
                refine Fin.lastCases ?_ ?_ i
                · simpa [m'] using (by omega : 1 ≤ r - t)
                · intro i0; simpa [m'] using hm1 i0
              have hm'sum : (∑ i, m' i) = r := by
                rw [Fin.sum_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
                omega
              have hm'prod : (∏ i, m' i) = (∏ i, m i) * (r - t) := by
                rw [Fin.prod_univ_castSucc]
                simp only [m', Fin.snoc_castSucc, Fin.snoc_last]
              have hdvd := hdiv m' hm'1 hm'sum
              rw [hm'prod, hD', mul_comm (r - t) D'] at hdvd
              exact (Nat.mul_dvd_mul_iff_right hrt_pos).mp hdvd
            obtain ⟨z1, hz1⟩ := powSeries_gSeries_int_mul_gen b j t D' hdiv'
            refine ⟨z1 * b ((r - t) / 2), ?_⟩
            unfold gSeries
            simp only [hodd, ↓reduceIte]
            rw [hD']
            push_cast
            have hrt_ne : ((r - t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hrt_pos.ne'
            calc ((r - t : ℕ) : ℚ) * (D' : ℚ) *
                    (powSeries (gSeries b) j t * ((b ((r - t) / 2) : ℚ) / ((r - t : ℕ) : ℚ)))
                = ((D' : ℚ) * powSeries (gSeries b) j t) * (b ((r - t) / 2) : ℚ) := by
                    field_simp [hrt_ne]
              _ = (z1 : ℚ) * (b ((r - t) / 2) : ℚ) := by rw [hz1]
      · have hg0 : gSeries b (r - t) = 0 := by unfold gSeries; simp [hodd]
        exact ⟨0, by simp [hg0]⟩
    classical
    choose f hf using hterm
    refine ⟨∑ t ∈ Finset.range (r + 1), if ht : t ∈ Finset.range (r + 1) then f t ht else 0, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [ht, hf t ht]

private lemma powSeries_gSeries_int_mul {b : ℕ → ℤ} {K S D : ℕ}
    (hD_dvd : ∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D)
    {j r : ℕ} (hj : j ≤ K) (hr : r ≤ S) :
    ∃ z : ℤ, (D : ℚ) * powSeries (gSeries b) j r = (z : ℚ) :=
  powSeries_gSeries_int_mul_gen b j r D (fun m hm1 hmsum => hD_dvd j m hj hm1 (hmsum ▸ hr))

private lemma tauTaylor_gauss_int {w b : ℕ → ℤ} {K S D q : ℕ} {p : ℤ}
    (hq : 1 ≤ q)
    (hD_dvd : ∀ (k : ℕ) (m : Fin k → ℕ), k ≤ K → (∀ j, 1 ≤ m j) → (∑ j, m j) ≤ S → (∏ j, m j) ∣ D)
    (pt : ℤ × ℤ) {k l s : ℕ} (hk : k ≤ K) (hs : s ≤ S) :
    ∃ u v : ℤ,
      (((4 * q : ℕ) : ℂ) ^ K * (D : ℂ)) *
        tauTaylor w b (zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) k l s =
      (u : ℂ) + (v : ℂ) * Complex.I := by
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h4q_ne : ((4 * q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 4 * q ≠ 0)
  unfold tauTaylor
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1), ∃ u v : ℤ,
      (((4 * q : ℕ) : ℂ) ^ K * (D : ℂ)) *
        ((k.choose j : ℂ) * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (k - j) *
          ∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) =
      (u : ℂ) + (v : ℂ) * Complex.I := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    -- Step A: (D : C) * sum_r ... is an integer
    have hsum_int : ∃ z : ℤ,
        (D : ℂ) * ∑ r ∈ Finset.range (s + 1),
          ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ) =
        (z : ℂ) := by
      rw [Finset.mul_sum]
      have hr_int : ∀ r ∈ Finset.range (s + 1), ∃ z : ℤ,
          (D : ℂ) * (((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) =
          (z : ℂ) := by
        intro r hr
        have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        obtain ⟨z1, hz1⟩ := powSeries_gSeries_int_mul hD_dvd (le_trans hj_le hk) (le_trans hr_le hs)
        obtain ⟨z2, hz2⟩ := powSeries_uSeries_int w l (s - r)
        refine ⟨z1 * z2, ?_⟩
        have hz1c : (D : ℂ) * ((powSeries (gSeries b) j r : ℚ) : ℂ) = (z1 : ℂ) := by
          have := congrArg (Rat.cast (K := ℂ)) hz1
          simpa using this
        have hz2c : ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ) = (z2 : ℂ) := by
          have := congrArg (Rat.cast (K := ℂ)) hz2
          simpa using this
        rw [← mul_assoc, hz1c, hz2c]
        push_cast; ring
      classical
      choose f hf using hr_int
      refine ⟨∑ r ∈ Finset.range (s + 1), if hr : r ∈ Finset.range (s + 1) then f r hr else 0, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun r hr => ?_
      simp [hr, hf r hr]
    -- Step B: (4*q)^K * (zetaShift pt (p/q))^(k - j) is a Gaussian integer
    have hpow_int : ∃ u v : ℤ,
        ((4 * q : ℕ) : ℂ) ^ K * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (k - j) =
        (u : ℂ) + (v : ℂ) * Complex.I := by
      have hbase : ((4 * q : ℕ) : ℂ) * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) =
          (((1 + 2 * pt.1) * p : ℤ) : ℂ) + (((-2 * pt.2) * p : ℤ) : ℂ) * Complex.I := by
        unfold zetaShift
        push_cast
        field_simp [hq_ne]
        ring
      have hsplit : K = (K - (k - j)) + (k - j) := by omega
      have hmul_eq : ((4 * q : ℕ) : ℂ) ^ K * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (k - j) =
          ((4 * q : ℕ) : ℂ) ^ (K - (k - j)) *
            (((4 * q : ℕ) : ℂ) * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) ^ (k - j) := by
        conv_lhs => rw [hsplit, pow_add]
        rw [mul_assoc, ← mul_pow]
      rw [hmul_eq, hbase]
      have hgauss_pow : ∀ (n : ℕ) (a₀ b₀ : ℤ),
          ∃ u v : ℤ, ((a₀ : ℂ) + (b₀ : ℂ) * Complex.I) ^ n = (u : ℂ) + (v : ℂ) * Complex.I := by
        intro n
        induction n with
        | zero => intro _ _; exact ⟨1, 0, by simp⟩
        | succ n ih =>
          intro a₀ b₀
          obtain ⟨u, v, huv⟩ := ih a₀ b₀
          refine ⟨u * a₀ - v * b₀, u * b₀ + v * a₀, ?_⟩
          rw [pow_succ, huv]
          push_cast
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (v : ℂ) * (b₀ : ℂ) * hI2
      obtain ⟨u0, v0, huv0⟩ := hgauss_pow (k - j) ((1 + 2 * pt.1) * p) ((-2 * pt.2) * p)
      rw [huv0]
      refine ⟨((4 * q : ℤ) ^ (K - (k - j))) * u0, ((4 * q : ℤ) ^ (K - (k - j))) * v0, ?_⟩
      push_cast; ring
    obtain ⟨z, hz⟩ := hsum_int
    obtain ⟨u0, v0, huv0⟩ := hpow_int
    refine ⟨(k.choose j : ℤ) * u0 * z, (k.choose j : ℤ) * v0 * z, ?_⟩
    have hrearr :
        (((4 * q : ℕ) : ℂ) ^ K * (D : ℂ)) *
          ((k.choose j : ℂ) * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (k - j) *
            ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) =
        (k.choose j : ℂ) *
          (((4 * q : ℕ) : ℂ) ^ K * zetaShift pt (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (k - j)) *
          ((D : ℂ) * ∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by
      ring
    rw [hrearr, huv0, hz]
    push_cast; ring
  classical
  choose fu fv hf using hterm
  refine ⟨∑ j ∈ Finset.range (k + 1), if hj : j ∈ Finset.range (k + 1) then fu j hj else 0,
    ∑ j ∈ Finset.range (k + 1), if hj : j ∈ Finset.range (k + 1) then fv j hj else 0, ?_⟩
  rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [hj, ↓reduceDIte]
  exact hf j hj

private lemma geom_sum_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := by linarith
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    field_simp [h1.ne', (show r - 1 ≠ 0 by linarith)]
    ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ h1.le
  linarith [pow_nonneg hr0 N]

private lemma uSeries_l1_bound {w : ℕ → ℤ} (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (N : ℕ) :
    ∑ s ∈ Finset.range N, |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ 3 / 2 := by
  have hsplit : ∑ s ∈ Finset.range N, |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s ≤
      (1 : ℝ) + ∑ s ∈ (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0),
        2 * (12 / 64 : ℝ) ^ (s / 2) := by
    have hsub : ∑ s ∈ Finset.range N, |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s =
        ∑ s ∈ (Finset.range N).filter (fun s => s = 0), |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s +
        ∑ s ∈ (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0),
          |(uSeries w s : ℝ)| * (1 / 8 : ℝ) ^ s := by
      rw [← Finset.sum_union]
      · refine (Finset.sum_subset (by intro s hs; simp only [Finset.mem_union, Finset.mem_filter] at hs; rcases hs with h | h <;> exact h.1) ?_).symm
        intro s hs hnot
        simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
        have hs0 : s ≠ 0 := fun h => hnot.1 hs h
        have hse : s % 2 ≠ 0 := fun h => hnot.2 hs hs0 h
        unfold uSeries
        simp [hs0, hse]
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h2.2.1 h1.2
    rw [hsub]
    apply add_le_add
    · by_cases h0 : 0 ∈ Finset.range N
      · have hfilt : (Finset.range N).filter (fun s => s = 0) = {0} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
        rw [hfilt, Finset.sum_singleton]
        unfold uSeries; simp
      · have hfilt : (Finset.range N).filter (fun s => s = 0) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hs h; subst h; exact h0 hs
        rw [hfilt, Finset.sum_empty]; norm_num
    · refine Finset.sum_le_sum fun s hs => ?_
      simp only [Finset.mem_filter] at hs
      have hs0 : s ≠ 0 := hs.2.1
      have hse : s % 2 = 0 := hs.2.2
      unfold uSeries
      simp only [hs0, ↓reduceIte, hse]
      push_cast
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm1 : 1 ≤ s / 2 := by omega
      have hwm := hw (s / 2) hm1
      have hs_eq : s = 2 * (s / 2) := by omega
      calc 2 * |(w (s / 2) : ℝ)| * (1 / 8 : ℝ) ^ s
          ≤ 2 * (12 : ℝ) ^ (s / 2) * (1 / 8 : ℝ) ^ (2 * (s / 2)) := by
            rw [← hs_eq]; gcongr
        _ = 2 * (12 / 64 : ℝ) ^ (s / 2) := by
            rw [pow_mul, show ((1 / 8 : ℝ) ^ 2) = (1 / 64 : ℝ) by norm_num, mul_assoc, ← mul_pow]
            ring_nf
  have himg : ∑ s ∈ (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0),
        2 * (12 / 64 : ℝ) ^ (s / 2) ≤
      ∑ m ∈ Finset.range N, 2 * (12 / 64 : ℝ) ^ (m + 1) := by
    let S_even := (Finset.range N).filter (fun s => s ≠ 0 ∧ s % 2 = 0)
    have hinj : Set.InjOn (fun s : ℕ => s / 2 - 1) (S_even : Set ℕ) := by
      intro x hx y hy hxy
      simp only [S_even, Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      omega
    have hsub_img : S_even.image (fun s : ℕ => s / 2 - 1) ⊆ Finset.range N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
      simp only [S_even, Finset.mem_filter, Finset.mem_range] at hs ⊢
      omega
    have heq_sum : ∑ s ∈ S_even, 2 * (12 / 64 : ℝ) ^ (s / 2) =
        ∑ m ∈ S_even.image (fun s : ℕ => s / 2 - 1), 2 * (12 / 64 : ℝ) ^ (m + 1) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [S_even, Finset.mem_filter] at hs
      have : s / 2 - 1 + 1 = s / 2 := by omega
      rw [this]
    rw [heq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
  have hgeom := geom_sum_le_inv_sub (r := (12 / 64 : ℝ)) (by norm_num) (by norm_num) N
  have hshift : ∑ m ∈ Finset.range N, 2 * (12 / 64 : ℝ) ^ (m + 1) =
      2 * (12 / 64 : ℝ) * ∑ m ∈ Finset.range N, (12 / 64 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']; ring
  linarith

private lemma gSeries_l1_bound {b : ℕ → ℤ} (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n) (N : ℕ) :
    ∑ s ∈ Finset.range N, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ 1 / 4 := by
  let S_odd := (Finset.range N).filter (fun s => s % 2 = 1)
  have hfilt : ∑ s ∈ Finset.range N, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s =
      ∑ s ∈ S_odd, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro s hs hnot
    simp only [S_odd, Finset.mem_filter, not_and] at hnot
    have hne : s % 2 ≠ 1 := hnot hs
    unfold gSeries; simp [hne]
  rw [hfilt]
  have hterm : ∑ s ∈ S_odd, |(gSeries b s : ℝ)| * (1 / 8 : ℝ) ^ s ≤
      ∑ s ∈ S_odd, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) := by
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [S_odd, Finset.mem_filter] at hs
    have hodd : s % 2 = 1 := hs.2
    unfold gSeries
    simp only [hodd, ↓reduceIte]
    push_cast
    rw [abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < s) : (0 : ℝ) < (s : ℝ))]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hdiv : |(b (s / 2) : ℝ)| / (s : ℝ) ≤ (12 : ℝ) ^ (s / 2) := by
      calc |(b (s / 2) : ℝ)| / (s : ℝ) ≤ |(b (s / 2) : ℝ)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs1
        _ = |(b (s / 2) : ℝ)| := div_one _
        _ ≤ (12 : ℝ) ^ (s / 2) := hb (s / 2)
    have hs_eq : s = 2 * (s / 2) + 1 := by omega
    calc |(b (s / 2) : ℝ)| / (s : ℝ) * (1 / 8 : ℝ) ^ s
        ≤ (12 : ℝ) ^ (s / 2) * (1 / 8 : ℝ) ^ (2 * (s / 2) + 1) := by
          rw [← hs_eq]; gcongr
      _ = (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) := by
          rw [pow_succ, pow_mul, show ((1 / 8 : ℝ) ^ 2) = (1 / 64 : ℝ) by norm_num]
          rw [show (12 : ℝ) ^ (s / 2) * ((1 / 64 : ℝ) ^ (s / 2) * (1 / 8 : ℝ)) =
              (1 / 8 : ℝ) * ((12 : ℝ) * (1 / 64 : ℝ)) ^ (s / 2) by rw [mul_pow]; ring]
          ring_nf
  have himg : ∑ s ∈ S_odd, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) ≤
      ∑ n ∈ Finset.range N, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ n := by
    have hinj : Set.InjOn (fun s : ℕ => s / 2) (S_odd : Set ℕ) := by
      intro x hx y hy hxy
      simp only [S_odd, Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      omega
    have hsub : S_odd.image (fun s : ℕ => s / 2) ⊆ Finset.range N := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
      simp only [S_odd, Finset.mem_filter, Finset.mem_range] at hs ⊢
      omega
    have heq : ∑ s ∈ S_odd, (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ (s / 2) =
        ∑ n ∈ S_odd.image (fun s : ℕ => s / 2), (1 / 8 : ℝ) * (12 / 64 : ℝ) ^ n := by
      rw [Finset.sum_image hinj]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hgeom := geom_sum_le_inv_sub (r := (12 / 64 : ℝ)) (by norm_num) (by norm_num) N
  rw [← Finset.mul_sum] at hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at himg
  linarith

private lemma powSeries_l1_bound {a : ℕ → ℚ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : ∀ N : ℕ, ∑ s ∈ Finset.range N, |(a s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B) :
    ∀ (l N : ℕ), ∑ s ∈ Finset.range N, |(powSeries a l s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B ^ l
  | 0, N => by
    have hterm : ∀ s ∈ Finset.range N,
        |(powSeries a 0 s : ℝ)| * (1 / 8 : ℝ) ^ s = if s = 0 then 1 else 0 := by
      intro s _; rw [powSeries_zero]; split_ifs with hs <;> simp [hs]
    rw [Finset.sum_congr rfl hterm, pow_zero]
    by_cases h0 : 0 ∈ Finset.range N
    · rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => (1 : ℝ)), if_pos h0]
    · rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => (1 : ℝ)), if_neg h0]; norm_num
  | l + 1, N => by
    have ih := powSeries_l1_bound hB0 ha l N
    have hstep1 : ∑ s ∈ Finset.range N, |(powSeries a (l + 1) s : ℝ)| * (1 / 8 : ℝ) ^ s ≤
        ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1),
          (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
            (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [powSeries_succ]
      push_cast
      calc |∑ r ∈ Finset.range (s + 1), (powSeries a l r : ℝ) * (a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ s
          ≤ (∑ r ∈ Finset.range (s + 1), |(powSeries a l r : ℝ) * (a (s - r) : ℝ)|) * (1 / 8 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ r ∈ Finset.range (s + 1), |(powSeries a l r : ℝ) * (a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ s :=
            Finset.sum_mul _ _ _
        _ = ∑ r ∈ Finset.range (s + 1),
              (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
                (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hpow : (1 / 8 : ℝ) ^ s = (1 / 8 : ℝ) ^ r * (1 / 8 : ℝ) ^ (s - r) := by
              rw [← pow_add, Nat.add_sub_of_le hr_le]
            rw [abs_mul, hpow]; ring
    have hstep2 : ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1),
          (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
            (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) ≤
        (∑ r ∈ Finset.range N, |(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
          (∑ t ∈ Finset.range N, |(a t : ℝ)| * (1 / 8 : ℝ) ^ t) := by
      rw [Finset.sum_mul]
      have hprod : ∑ r ∈ Finset.range N,
            (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
              (∑ t ∈ Finset.range N, |(a t : ℝ)| * (1 / 8 : ℝ) ^ t) =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            (|(powSeries a l p.1 : ℝ)| * (1 / 8 : ℝ) ^ p.1) *
              (|(a p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      rw [hprod]
      let T := (Finset.range N).sigma (fun s => Finset.range (s + 1))
      have hsig : ∑ s ∈ Finset.range N, ∑ r ∈ Finset.range (s + 1),
            (|(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
              (|(a (s - r) : ℝ)| * (1 / 8 : ℝ) ^ (s - r)) =
          ∑ p ∈ T, (|(powSeries a l p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) *
              (|(a (p.1 - p.2) : ℝ)| * (1 / 8 : ℝ) ^ (p.1 - p.2)) := by
        exact (Finset.sum_sigma (Finset.range N) (fun s => Finset.range (s + 1))
          (fun p : (s : ℕ) × ℕ => (|(powSeries a l p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) *
            (|(a (p.1 - p.2) : ℝ)| * (1 / 8 : ℝ) ^ (p.1 - p.2)))).symm
      rw [hsig]
      have hinj : Set.InjOn (fun p : (s : ℕ) × ℕ => (p.2, p.1 - p.2)) (T : Set ((s : ℕ) × ℕ)) := by
        intro x hx y hy hxy
        simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx hy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext (by omega) (heq_of_eq hxy.1)
      have hsub : T.image (fun p : (s : ℕ) × ℕ => (p.2, p.1 - p.2)) ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp ⊢
        omega
      have heq : ∑ p ∈ T, (|(powSeries a l p.2 : ℝ)| * (1 / 8 : ℝ) ^ p.2) *
            (|(a (p.1 - p.2) : ℝ)| * (1 / 8 : ℝ) ^ (p.1 - p.2)) =
          ∑ q ∈ T.image (fun p : (s : ℕ) × ℕ => (p.2, p.1 - p.2)),
            (|(powSeries a l q.1 : ℝ)| * (1 / 8 : ℝ) ^ q.1) *
              (|(a q.2 : ℝ)| * (1 / 8 : ℝ) ^ q.2) := by
        rw [Finset.sum_image hinj]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    calc ∑ s ∈ Finset.range N, |(powSeries a (l + 1) s : ℝ)| * (1 / 8 : ℝ) ^ s
        ≤ (∑ r ∈ Finset.range N, |(powSeries a l r : ℝ)| * (1 / 8 : ℝ) ^ r) *
            (∑ t ∈ Finset.range N, |(a t : ℝ)| * (1 / 8 : ℝ) ^ t) := le_trans hstep1 hstep2
      _ ≤ B ^ l * B := mul_le_mul ih (ha N) (Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg hB0 l)
      _ = B ^ (l + 1) := (pow_succ B l).symm

private lemma powSeries_coeff_le {a : ℕ → ℚ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : ∀ N : ℕ, ∑ s ∈ Finset.range N, |(a s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B) (l s : ℕ) :
    |(powSeries a l s : ℝ)| ≤ B ^ l * (8 : ℝ) ^ s := by
  have h1 := powSeries_l1_bound hB0 ha l (s + 1)
  have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
  have h2 : |(powSeries a l s : ℝ)| * (1 / 8 : ℝ) ^ s ≤ B ^ l :=
    le_trans (Finset.single_le_sum (f := fun t => |(powSeries a l t : ℝ)| * (1 / 8 : ℝ) ^ t)
      (fun t _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by norm_num) t)) hmem) h1
  have h8 : (1 / 8 : ℝ) ^ s * (8 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
  calc |(powSeries a l s : ℝ)|
      = (|(powSeries a l s : ℝ)| * (1 / 8 : ℝ) ^ s) * (8 : ℝ) ^ s := by rw [mul_assoc, h8, mul_one]
    _ ≤ B ^ l * (8 : ℝ) ^ s := mul_le_mul_of_nonneg_right h2 (by positivity)

private lemma norm_tauTaylor_le {w b : ℕ → ℤ}
    (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    (X : ℂ) (k l s : ℕ) :
    ‖tauTaylor w b X k l s‖ ≤ (‖X‖ + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
  unfold tauTaylor
  have hu : ∀ t, ‖((powSeries (uSeries w) l t : ℚ) : ℂ)‖ ≤ (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ t := by
    intro t
    have h := powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 3 / 2) (uSeries_l1_bound hw) l t
    simpa [Complex.norm_ratCast] using h
  have hg : ∀ j r, ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ ≤ (1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r := by
    intro j r
    have h := powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (gSeries_l1_bound hb) j r
    simpa [Complex.norm_ratCast] using h
  have hinner : ∀ j,
      ‖∑ r ∈ Finset.range (s + 1),
        ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖ ≤
      (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
    intro j
    calc ‖∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
        ≤ ∑ r ∈ Finset.range (s + 1), ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul]
          calc ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ * ‖((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
              ≤ ((1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r) * ((3 / 2 : ℝ) ^ l * (8 : ℝ) ^ (s - r)) :=
                mul_le_mul (hg j r) (hu (s - r)) (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((8 : ℝ) ^ r * (8 : ℝ) ^ (s - r)) := by ring
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s := by
                rw [← pow_add, Nat.add_sub_of_le hr_le]
      _ = ((s + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by push_cast; ring
  calc ‖∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * X ^ (k - j) *
          ∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * ‖X‖ ^ (k - j)) *
            ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have h1 := hinner j
        calc (k.choose j : ℝ) * ‖X‖ ^ (k - j) *
              ‖∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
            ≤ (k.choose j : ℝ) * ‖X‖ ^ (k - j) *
              ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * ‖X‖ ^ (k - j)) *
              ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by ring
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * ‖X‖ ^ (k - j)) *
          ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := (Finset.sum_mul _ _ _).symm
    _ = (1 / 4 + ‖X‖) ^ k * ((3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
        rw [add_pow]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (‖X‖ + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by ring

private lemma norm_tauTaylor_sub_le {w b : ℕ → ℤ}
    (hw : ∀ m : ℕ, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m)
    (hb : ∀ n : ℕ, |(b n : ℝ)| ≤ (12 : ℝ) ^ n)
    {X Y : ℂ} {R : ℝ} (hR : 1 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (k l s : ℕ) :
    ‖tauTaylor w b X k l s - tauTaylor w b Y k l s‖ ≤
      (k : ℝ) * (R + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖ := by
  unfold tauTaylor
  rw [← Finset.sum_sub_distrib]
  have hu : ∀ t, ‖((powSeries (uSeries w) l t : ℚ) : ℂ)‖ ≤ (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ t := by
    intro t
    simpa [Complex.norm_ratCast] using
      powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 3 / 2) (uSeries_l1_bound hw) l t
  have hg : ∀ j r, ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ ≤ (1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r := by
    intro j r
    simpa [Complex.norm_ratCast] using
      powSeries_coeff_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (gSeries_l1_bound hb) j r
  have hinner : ∀ j,
      ‖∑ r ∈ Finset.range (s + 1),
        ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖ ≤
      (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
    intro j
    calc ‖∑ r ∈ Finset.range (s + 1),
            ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
        ≤ ∑ r ∈ Finset.range (s + 1), ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul]
          calc ‖((powSeries (gSeries b) j r : ℚ) : ℂ)‖ * ‖((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
              ≤ ((1 / 4 : ℝ) ^ j * (8 : ℝ) ^ r) * ((3 / 2 : ℝ) ^ l * (8 : ℝ) ^ (s - r)) :=
                mul_le_mul (hg j r) (hu (s - r)) (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((8 : ℝ) ^ r * (8 : ℝ) ^ (s - r)) := by ring
            _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * (8 : ℝ) ^ s := by
                rw [← pow_add, Nat.add_sub_of_le hr_le]
      _ = (1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ‖∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * X ^ (k - j) *
            ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ) -
          (k.choose j : ℂ) * Y ^ (k - j) *
            ∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ))‖
      ≤ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * R ^ (k - j)) *
            ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have hfac : (k.choose j : ℂ) * X ^ (k - j) *
            (∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) -
            (k.choose j : ℂ) * Y ^ (k - j) *
            (∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) =
            (k.choose j : ℂ) * (X ^ (k - j) - Y ^ (k - j)) *
            (∑ r ∈ Finset.range (s + 1),
              ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)) := by ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_natCast]
        have hpow := pow_sub_norm_le hR hX hY (k - j)
        have hkj : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j
        have hpow' : ‖X ^ (k - j) - Y ^ (k - j)‖ ≤ (k : ℝ) * R ^ (k - j) * ‖X - Y‖ :=
          hpow.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hkj (pow_nonneg (by linarith) _)) (norm_nonneg _))
        have h1 := hinner j
        calc (k.choose j : ℝ) * ‖X ^ (k - j) - Y ^ (k - j)‖ *
              ‖∑ r ∈ Finset.range (s + 1),
                ((powSeries (gSeries b) j r : ℚ) : ℂ) * ((powSeries (uSeries w) l (s - r) : ℚ) : ℂ)‖
            ≤ (k.choose j : ℝ) * ((k : ℝ) * R ^ (k - j) * ‖X - Y‖) *
              ((1 / 4 : ℝ) ^ j * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s) := by
              apply mul_le_mul _ h1 (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_left hpow' (by positivity)
          _ = ((k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * R ^ (k - j)) *
              ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) := by ring
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (1 / 4 : ℝ) ^ j * R ^ (k - j)) *
          ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) :=
        (Finset.sum_mul _ _ _).symm
    _ = (1 / 4 + R) ^ k * ((k : ℝ) * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖) := by
        rw [add_pow]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (k : ℝ) * (R + 1 / 4) ^ k * (3 / 2 : ℝ) ^ l * ((s : ℝ) + 1) * (8 : ℝ) ^ s * ‖X - Y‖ := by ring

/-! card_card_card_ Section 2: Elementary Vandermonde + local-uniformizer zero estimate -/

private lemma vandermonde_zero {K : ℕ} {f : Fin K → ℂ} (hf : Function.Injective f)
    {a : Fin K → ℂ} (hvan : ∀ i : Fin K, ∑ j : Fin K, f i ^ j.1 * a j = 0) :
    ∀ j : Fin K, a j = 0 := by
  let P : Polynomial ℂ := ∑ j : Fin K, Polynomial.C (a j) * Polynomial.X ^ j.1
  have hP_coeff : ∀ j : Fin K, P.coeff j.1 = a j := by
    intro j
    dsimp [P]
    rw [Polynomial.finset_sum_coeff]
    have hterm : ∀ j' : Fin K, (Polynomial.C (a j') * Polynomial.X ^ j'.1).coeff j.1 =
        if j' = j then a j else 0 := by
      intro j'
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h : j' = j
      · subst h; simp
      · have hne : j.1 ≠ j'.1 := fun he => h (Fin.ext he.symm)
        simp [h, hne]
    simp_rw [hterm]
    simp
  have hP_eval : ∀ i : Fin K, P.eval (f i) = 0 := by
    intro i
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simpa [mul_comm] using hvan i
  have hP_zero : P = 0 := by
    by_cases hK : K = 0
    · subst hK; simp [P]
    · have hP_deg : P.natDegree < K := by
        have hle : P.natDegree ≤ K - 1 := by
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro d hd
          dsimp [P]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : d ≠ j.1 := by omega
          simp [hne]
        omega
      by_contra hne
      have hcard : (Finset.univ.image f).card = K := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hP_eval i
      have hle1 : K ≤ P.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
      have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      omega
  intro j
  rw [← hP_coeff j, hP_zero, Polynomial.coeff_zero]

private def vSeries (w : ℕ → ℤ) (s : ℕ) : ℚ :=
  if s = 0 then 0 else uSeries w s

private lemma powSeries_add_unit (a : ℕ → ℚ) (ha0 : a 0 = 0) :
    ∀ (l s : ℕ),
      powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l s =
        ∑ m ∈ Finset.range (l + 1), (l.choose m : ℚ) * powSeries a m s := by
  intro l
  induction l with
  | zero =>
    intro s
    simp [powSeries]
  | succ l ih =>
    intro s
    rw [powSeries_succ]
    have hstep : ∑ r ∈ Finset.range (s + 1),
          powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l r *
            ((if s - r = 0 then (1 : ℚ) else 0) + a (s - r)) =
        powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l s +
          ∑ r ∈ Finset.range (s + 1),
            powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l r * a (s - r) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      have hite : ∀ r ∈ Finset.range (s + 1),
          powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l r *
            (if s - r = 0 then (1 : ℚ) else 0) =
          if r = s then powSeries (fun t => (if t = 0 then (1 : ℚ) else 0) + a t) l s else 0 := by
        intro r hr
        have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hrs : r = s
        · subst hrs; simp
        · have hne : s - r ≠ 0 := by omega
          simp [hrs, hne]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range (s + 1)) s,
        if_pos (Finset.mem_range.mpr (Nat.lt_succ_self s))]
    rw [hstep, ih s]
    simp_rw [ih]
    have hswap : ∑ r ∈ Finset.range (s + 1),
          (∑ m ∈ Finset.range (l + 1), (l.choose m : ℚ) * powSeries a m r) * a (s - r) =
        ∑ m ∈ Finset.range (l + 1), (l.choose m : ℚ) * powSeries a (m + 1) s := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [powSeries_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hswap]
    rw [Finset.sum_range_succ' (fun m => ((l + 1).choose m : ℚ) * powSeries a m s) (l + 1)]
    rw [Finset.sum_range_succ' (fun m => (l.choose m : ℚ) * powSeries a m s) l]
    rw [Finset.sum_range_succ (fun m => (l.choose m : ℚ) * powSeries a (m + 1) s) l]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self]
    have hcomb : ∑ k ∈ Finset.range l, (l.choose (k + 1) : ℚ) * powSeries a (k + 1) s +
        ∑ m ∈ Finset.range l, (l.choose m : ℚ) * powSeries a (m + 1) s =
        ∑ k ∈ Finset.range l, ((l + 1).choose (k + 1) : ℚ) * powSeries a (k + 1) s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ l k]
      push_cast; ring
    have hsplit_rhs : ∑ k ∈ Finset.range (l + 1), ((l + 1).choose (k + 1) : ℚ) * powSeries a (k + 1) s =
        (∑ k ∈ Finset.range l, ((l + 1).choose (k + 1) : ℚ) * powSeries a (k + 1) s) +
          powSeries a (l + 1) s := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_self]
    rw [hsplit_rhs, ← hcomb]
    ring

private lemma powSeries_vSeries_props {w : ℕ → ℤ} (hw1 : w 1 = 1) :
    ∀ m : ℕ,
      (∀ s < 2 * m, powSeries (vSeries w) m s = 0) ∧
      powSeries (vSeries w) m (2 * m) = (2 : ℚ) ^ m := by
  have hv0 : vSeries w 0 = 0 := by unfold vSeries; simp
  have hv1 : vSeries w 1 = 0 := by unfold vSeries uSeries; simp
  have hv2 : vSeries w 2 = 2 := by unfold vSeries uSeries; simp [hw1]
  intro m
  induction m with
  | zero =>
    refine ⟨fun s hs => by omega, by simp [powSeries]⟩
  | succ m ih =>
    constructor
    · intro s hs
      rw [powSeries_succ]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hrm : r < 2 * m
      · rw [ih.1 r hrm, zero_mul]
      · have hsr : s - r = 0 ∨ s - r = 1 := by omega
        rcases hsr with h0 | h1
        · rw [h0, hv0, mul_zero]
        · rw [h1, hv1, mul_zero]
    · rw [powSeries_succ]
      have hterm : ∀ r ∈ Finset.range (2 * (m + 1) + 1),
          powSeries (vSeries w) m r * vSeries w (2 * (m + 1) - r) =
            if r = 2 * m then (2 : ℚ) ^ m * 2 else 0 := by
        intro r hr
        have hr_le : r ≤ 2 * (m + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hrm : r = 2 * m
        · subst hrm
          have hsub : 2 * (m + 1) - 2 * m = 2 := by omega
          rw [if_pos rfl, ih.2, hsub, hv2]
        · rw [if_neg hrm]
          by_cases hlt : r < 2 * m
          · rw [ih.1 r hlt, zero_mul]
          · have hsr : 2 * (m + 1) - r = 0 ∨ 2 * (m + 1) - r = 1 := by omega
            rcases hsr with h0 | h1
            · rw [h0, hv0, mul_zero]
            · rw [h1, hv1, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (2 * (m + 1) + 1)) (2 * m),
        if_pos (Finset.mem_range.mpr (by omega)), pow_succ]

private lemma uSeries_zero_estimate {w : ℕ → ℤ} (hw1 : w 1 = 1) {L : ℕ} {c : Fin L → ℂ}
    (hvan : ∀ s < 2 * L, ∑ l : Fin L, c l * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) = 0) :
    ∀ l : Fin L, c l = 0 := by
  have hu_eq : uSeries w = fun t => (if t = 0 then (1 : ℚ) else 0) + vSeries w t := by
    funext t
    unfold vSeries uSeries
    split_ifs <;> simp
  have hv0 : vSeries w 0 = 0 := by unfold vSeries; simp
  let d : Fin L → ℂ := fun m => ∑ l : Fin L, if m.1 ≤ l.1 then (l.1.choose m.1 : ℂ) * c l else 0
  have hrew : ∀ s, ∑ l : Fin L, c l * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) =
      ∑ m : Fin L, d m * ((powSeries (vSeries w) m.1 s : ℚ) : ℂ) := by
    intro s
    have h1 : ∀ l : Fin L,
        c l * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) =
          ∑ m : Fin L, (if m.1 ≤ l.1 then (l.1.choose m.1 : ℂ) * c l else 0) *
            ((powSeries (vSeries w) m.1 s : ℚ) : ℂ) := by
      intro l
      rw [hu_eq, powSeries_add_unit (vSeries w) hv0 l.1 s]
      push_cast
      rw [Finset.mul_sum]
      have hfin : ∑ m ∈ Finset.range (l.1 + 1),
            c l * ((l.1.choose m : ℂ) * ((powSeries (vSeries w) m s : ℚ) : ℂ)) =
          ∑ m : Fin L, (if m.1 ≤ l.1 then (l.1.choose m.1 : ℂ) * c l else 0) *
            ((powSeries (vSeries w) m.1 s : ℚ) : ℂ) := by
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter (p := fun m : Fin L => m.1 ≤ l.1)]
        refine Finset.sum_bij (fun m hm => (⟨m, by have := Finset.mem_range.mp hm; omega⟩ : Fin L)) ?_ ?_ ?_ ?_
        · intro m hm
          have hml : m ≤ l.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml⟩
        · intro m1 _ m2 _ h; exact congrArg Fin.val h
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨m.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), Fin.ext rfl⟩
        · intro m hm
          dsimp only
          ring
      exact hfin
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
  have hd_zero : ∀ m : Fin L, d m = 0 := by
    intro m
    induction h : m.1 using Nat.strong_induction_on generalizing m with
    | _ n ih =>
      subst h
      have h0 := hvan (2 * m.1) (by omega)
      rw [hrew (2 * m.1)] at h0
      have hterm : ∀ m' : Fin L,
          d m' * ((powSeries (vSeries w) m'.1 (2 * m.1) : ℚ) : ℂ) =
            if m' = m then d m * (2 : ℂ) ^ m.1 else 0 := by
        intro m'
        by_cases hlt : m'.1 < m.1
        · have hne : m' ≠ m := fun he => by omega
          rw [if_neg hne, ih m'.1 hlt m' rfl, zero_mul]
        · by_cases heq : m' = m
          · subst heq
            rw [if_pos rfl, (powSeries_vSeries_props hw1 m'.1).2]
            push_cast; rfl
          · have hgt : 2 * m.1 < 2 * m'.1 := by
              have : m'.1 ≠ m.1 := fun h => heq (Fin.ext h)
              omega
            rw [if_neg heq, (powSeries_vSeries_props hw1 m'.1).1 (2 * m.1) hgt]
            simp
      simp_rw [hterm] at h0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero m.1 (by norm_num))
  -- Downward induction on l from L - 1 to 0
  have hc_zero : ∀ t (l : Fin L), L - 1 - l.1 = t → c l = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro l hl
      have h0 := hd_zero l
      dsimp [d] at h0
      have hterm : ∀ l' : Fin L,
          (if l.1 ≤ l'.1 then (l'.1.choose l.1 : ℂ) * c l' else 0) =
            if l' = l then c l else 0 := by
        intro l'
        by_cases hle : l.1 ≤ l'.1
        · by_cases heq : l' = l
          · subst heq; simp [Nat.choose_self]
          · have hgt : l.1 < l'.1 := lt_of_le_of_ne hle (fun h => heq (Fin.ext h.symm))
            have hc' : c l' = 0 := ih (L - 1 - l'.1) (by omega) l' rfl
            simp [hle, heq, hc']
        · have hne : l' ≠ l := fun he => hle (by rw [he])
          simp [hle, hne]
      simp_rw [hterm] at h0
      simpa using h0
  intro l
  exact hc_zero (L - 1 - l.1) l rfl

private lemma zero_estimate {w b : ℕ → ℤ} (hw1 : w 1 = 1)
    {K L S R : ℕ} {θ : ℂ} (hθ : θ ≠ 0)
    (hK_card : K ≤ (diskFinset R).card) (h2L_le_S : 2 * L ≤ S)
    (c : Fin K × Fin L → ℤ)
    (hvan : ∀ p ∈ diskFinset R, ∀ s < S,
      ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift p θ) k.1 l.1 s = 0) :
    c = 0 := by
  -- Extract K distinct points from diskFinset R
  obtain ⟨S_sub, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hK_card
  let e : Fin K ≃ S_sub := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
  let pts : Fin K → ℤ × ℤ := fun i => (e i).1
  have hpts_mem : ∀ i : Fin K, pts i ∈ diskFinset R := fun i => hS_sub (e i).2
  have hpts_inj : Function.Injective (fun i : Fin K => zetaShift (pts i) θ) :=
    (zetaShift_injective hθ).comp (Subtype.val_injective.comp e.injective)
  -- Rewrite sum as polynomial in X = zetaShift p θ of degree < K
  let H : Fin K → ℕ → ℂ := fun m s =>
    ∑ k : Fin K, if m.1 ≤ k.1 then
      ∑ l : Fin L, (c (k, l) : ℂ) * (k.1.choose (k.1 - m.1) : ℂ) *
        ∑ r ∈ Finset.range (s + 1),
          ((powSeries (gSeries b) (k.1 - m.1) r : ℚ) : ℂ) * ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ)
    else 0
  have hrew : ∀ (p : ℤ × ℤ) (s : ℕ),
      ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift p θ) k.1 l.1 s =
        ∑ m : Fin K, zetaShift p θ ^ m.1 * H m s := by
    intro p s
    have h1 : ∀ k : Fin K,
        ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift p θ) k.1 l.1 s =
          ∑ m : Fin K, zetaShift p θ ^ m.1 *
            (if m.1 ≤ k.1 then
              ∑ l : Fin L, (c (k, l) : ℂ) * (k.1.choose (k.1 - m.1) : ℂ) *
                ∑ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) (k.1 - m.1) r : ℚ) : ℂ) * ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ)
            else 0) := by
      intro k
      unfold tauTaylor
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      -- Reindex j in range (k+1) to m = k - j in Fin K (with m <= k)
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter (p := fun m : Fin K => m.1 ≤ k.1)]
      refine Finset.sum_bij (fun j _ => (⟨k.1 - j, by omega⟩ : Fin K)) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le k.1 j⟩
      · intro j1 hj1 j2 hj2 heq
        have h1' : j1 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
        have h2' : j2 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨k.1 - m.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext; dsimp; omega
      · intro j hj
        have hjk : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k.1 - (k.1 - j) = j := Nat.sub_sub_self hjk
        dsimp only
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by
      dsimp [H]
      rw [Finset.mul_sum]
  have hH_zero : ∀ (m : Fin K) (s : ℕ), s < S → H m s = 0 := by
    intro m s hs
    exact vandermonde_zero hpts_inj (fun i => by
      rw [← hrew (pts i) s]
      exact hvan (pts i) (hpts_mem i) s hs) m
  -- Downward induction on k from K - 1 to 0
  have hc_zero : ∀ t (k : Fin K), K - 1 - k.1 = t → ∀ l : Fin L, c (k, l) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk
      have hvan_k : ∀ s < 2 * L,
          ∑ l : Fin L, (c (k, l) : ℂ) * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) = 0 := by
        intro s hs
        have h0 := hH_zero k s (lt_of_lt_of_le hs h2L_le_S)
        dsimp [H] at h0
        have hterm : ∀ k' : Fin K,
            (if k.1 ≤ k'.1 then
              ∑ l : Fin L, (c (k', l) : ℂ) * (k'.1.choose (k'.1 - k.1) : ℂ) *
                ∑ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) (k'.1 - k.1) r : ℚ) : ℂ) *
                    ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ)
            else 0) =
            if k' = k then
              ∑ l : Fin L, (c (k, l) : ℂ) * ((powSeries (uSeries w) l.1 s : ℚ) : ℂ)
            else 0 := by
          intro k'
          by_cases hle : k.1 ≤ k'.1
          · by_cases heq : k' = k
            · subst heq
              simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
              refine Finset.sum_congr rfl fun l _ => ?_
              congr 1
              have hinner : ∀ r ∈ Finset.range (s + 1),
                  ((powSeries (gSeries b) 0 r : ℚ) : ℂ) * ((powSeries (uSeries w) l.1 (s - r) : ℚ) : ℂ) =
                    if r = 0 then ((powSeries (uSeries w) l.1 s : ℚ) : ℂ) else 0 := by
                intro r _; rw [powSeries_zero]; split_ifs with hr
                · subst hr; simp
                · simp
              rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (s + 1)) 0,
                if_pos (Finset.mem_range.mpr (Nat.succ_pos s))]
            · have hgt : k.1 < k'.1 := lt_of_le_of_ne hle (fun h => heq (Fin.ext h.symm))
              have hc' : ∀ l : Fin L, c (k', l) = 0 := ih (K - 1 - k'.1) (by omega) k' rfl
              simp [hle, heq, hc']
          · have hne : k' ≠ k := fun he => hle (by rw [he])
            simp [hle, hne]
        simp_rw [hterm] at h0
        simpa using h0
      have hc_c := uSeries_zero_estimate hw1 hvan_k
      intro l
      exact Int.cast_eq_zero.mp (hc_c l)
  funext kl
  exact hc_zero (K - 1 - kl.1.1) kl.1 rfl kl.2

/-! card_card_card_ Section 3: Pigeonhole Siegel's Lemma for `2 * m <= n` -/

private lemma siegel_int {m n M : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n) (hM : 1 ≤ M)
    (A : Fin m → Fin n → ℤ) (hA : ∀ i : Fin m, ∑ j : Fin n, (A i j).natAbs ≤ M) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ j : Fin n, |(x j : ℝ)| ≤ (M : ℝ)) ∧
      (∀ i : Fin m, ∑ j : Fin n, A i j * x j = 0) := by
  let P : Fin m → ℤ := fun i => ∑ j : Fin n, if 0 < A i j then A i j else 0
  let N : Fin m → ℤ := fun i => ∑ j : Fin n, if A i j < 0 then -A i j else 0
  have hP_nn : ∀ i, 0 ≤ P i := fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> omega
  have hN_nn : ∀ i, 0 ≤ N i := fun i => Finset.sum_nonneg fun j _ => by split_ifs <;> omega
  have hPN_sum : ∀ i, P i + N i ≤ (M : ℤ) := by
    intro i
    have h1 : P i + N i = ∑ j : Fin n, ((A i j).natAbs : ℤ) := by
      dsimp [P, N]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    rw [h1]
    exact_mod_cast hA i
  let f : (Fin n → Fin (M + 1)) → (Fin m → Fin (M * M + 1)) := fun y i =>
    ⟨((∑ j : Fin n, A i j * (y j : ℤ)) + (M : ℤ) * N i).toNat, by
      have hlo : -((M : ℤ) * N i) ≤ ∑ j : Fin n, A i j * (y j : ℤ) := by
        have h1 : -((M : ℤ) * N i) = ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) := by
          dsimp [N]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1]
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Nat.cast_nonneg _
        have hyM : (y j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
        split_ifs with hneg
        · nlinarith
        · nlinarith
      have hhi : ∑ j : Fin n, A i j * (y j : ℤ) ≤ (M : ℤ) * P i := by
        have h1 : (M : ℤ) * P i = ∑ j : Fin n, (if 0 < A i j then A i j * (M : ℤ) else 0) := by
          dsimp [P]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1]
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y j : ℤ) := Nat.cast_nonneg _
        have hyM : (y j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
        split_ifs with hpos
        · nlinarith
        · nlinarith
      have hbound : (∑ j : Fin n, A i j * (y j : ℤ)) + (M : ℤ) * N i ≤ (M * M : ℤ) := by
        have := hPN_sum i
        nlinarith
      omega⟩
  have hcard : Fintype.card (Fin m → Fin (M * M + 1)) < Fintype.card (Fin n → Fin (M + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h1 : M * M + 1 < (M + 1) ^ 2 := by nlinarith
    have h2 : (M * M + 1) ^ m < ((M + 1) ^ 2) ^ m := Nat.pow_lt_pow_left h1 (by omega)
    have h3 : ((M + 1) ^ 2) ^ m ≤ (M + 1) ^ n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hmn
    exact lt_of_lt_of_le h2 h3
  obtain ⟨y₁, y₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext j
    have hj : (y₁ j : ℤ) - (y₂ j : ℤ) = 0 := congrFun h0 j
    exact Fin.ext (by omega)
  · intro j
    have h1 : (y₁ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₁ j).isLt
    have h2 : (y₂ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₂ j).isLt
    have h3 : (0 : ℤ) ≤ (y₁ j : ℤ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (y₂ j : ℤ) := Nat.cast_nonneg _
    have habs : |((y₁ j : ℤ) - (y₂ j : ℤ))| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast habs
  · intro i
    have hi := congrArg Fin.val (congrFun heq i)
    dsimp [f] at hi
    have hlo1 : 0 ≤ (∑ j : Fin n, A i j * (y₁ j : ℤ)) + (M : ℤ) * N i := by
      have h1 : -((M : ℤ) * N i) = ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) := by
        dsimp [N]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have h2 : ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) ≤
          ∑ j : Fin n, A i j * (y₁ j : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y₁ j : ℤ) := Nat.cast_nonneg _
        have hyM : (y₁ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₁ j).isLt
        split_ifs <;> nlinarith
      linarith
    have hlo2 : 0 ≤ (∑ j : Fin n, A i j * (y₂ j : ℤ)) + (M : ℤ) * N i := by
      have h1 : -((M : ℤ) * N i) = ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) := by
        dsimp [N]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have h2 : ∑ j : Fin n, (if A i j < 0 then A i j * (M : ℤ) else 0) ≤
          ∑ j : Fin n, A i j * (y₂ j : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hy0 : (0 : ℤ) ≤ (y₂ j : ℤ) := Nat.cast_nonneg _
        have hyM : (y₂ j : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y₂ j).isLt
        split_ifs <;> nlinarith
      linarith
    have hsum_eq : ∑ j : Fin n, A i j * (y₁ j : ℤ) = ∑ j : Fin n, A i j * (y₂ j : ℤ) := by omega
    calc ∑ j : Fin n, A i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = ∑ j : Fin n, A i j * (y₁ j : ℤ) - ∑ j : Fin n, A i j * (y₂ j : ℤ) := by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hsum_eq

/-! card_card_card_ Section 4: Extrapolation iteration and main proof -/

private lemma iter_extrap {K R₀ : ℕ} {Pred : ℤ × ℤ → Prop}
    (hR₀ : 10 ≤ R₀)
    (hstep : ∀ R : ℕ, R₀ ≤ R → (diskFinset R).card < K →
      (∀ p ∈ diskFinset R, Pred p) →
      (∀ p ∈ diskFinset (Nat.floor ((11 / 10 : ℝ) * (R : ℝ))), Pred p))
    (hinit : ∀ p ∈ diskFinset R₀, Pred p) :
    ∃ R_final : ℕ, K ≤ (diskFinset R_final).card ∧ ∀ p ∈ diskFinset R_final, Pred p := by
  have haux : ∀ fuel R : ℕ, K - (diskFinset R).card ≤ fuel → R₀ ≤ R →
      (∀ p ∈ diskFinset R, Pred p) →
      ∃ R_final : ℕ, K ≤ (diskFinset R_final).card ∧ ∀ p ∈ diskFinset R_final, Pred p := by
    intro fuel
    induction fuel with
    | zero =>
      intro R hfuel _ hR
      exact ⟨R, by omega, hR⟩
    | succ fuel ih =>
      intro R hfuel hR_ge hR
      by_cases hdone : K ≤ (diskFinset R).card
      · exact ⟨R, hdone, hR⟩
      · push_neg at hdone
        set R' : ℕ := Nat.floor ((11 / 10 : ℝ) * (R : ℝ))
        have hR_lt_R' : R + 1 ≤ R' := by
          dsimp [R']
          rw [Nat.le_floor_iff (by positivity)]
          have h10 : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans hR₀ hR_ge)
          push_cast; linarith
        have hsub : diskFinset R ⊆ diskFinset R' := by
          intro p hp
          simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          have hRR' : (R : ℤ) ≤ (R' : ℤ) := by exact_mod_cast (by omega : R ≤ R')
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
          nlinarith [hp.2, hRR']
        have hstrict : (diskFinset R).card < (diskFinset R').card := by
          refine Finset.card_lt_card ⟨hsub, ?_⟩
          intro hrev
          have hmem : ((R' : ℤ), (0 : ℤ)) ∈ diskFinset R' := by
            simp only [diskFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith⟩
          have hmemR := hrev hmem
          simp only [diskFinset, Finset.mem_filter] at hmemR
          have hRR' : (R : ℤ) < (R' : ℤ) := by exact_mod_cast (by omega : R < R')
          nlinarith [hmemR.2]
        exact ih R' (by omega) (by omega) (hstep R hR_ge hdone hR)
  exact haux (K - (diskFinset R₀).card) R₀ le_rfl le_rfl hinit

private lemma gauss_int_eq_zero_of_norm_lt_one {u v : ℤ}
    (h : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ < 1) : (u : ℂ) + (v : ℂ) * Complex.I = 0 := by
  have hsq : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hlt1 : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 < 1 := by
    rw [← hsq]; nlinarith [norm_nonneg ((u : ℂ) + (v : ℂ) * Complex.I)]
  have hint : u ^ 2 + v ^ 2 < 1 := by exact_mod_cast hlt1
  have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
  simp [hu0, hv0]

end Helpers

set_option maxHeartbeats 1600000 in
private theorem periodRatioGap : H1 → H2 → H3 →
    (∃ N : ℕ, ∀ (p : ℤ) (q : ℕ), N ≤ q →
      1 / (q : ℝ) ^ (7999500000 : ℕ) ≤
        |Real.pi / (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) -
          (p : ℝ) / (q : ℝ)|) := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h1 with ⟨hω_ge1, hω_le2, E₀, E₁, E₂, w, b,
    hE₀_diff, hE₁_diff, hE₂_diff, hE₀_b, hE₁_b, hE₂_b, hw1, hw_b, hb_b, hbridge⟩
  rcases h3 with ⟨hdisk_card, hhermite⟩
  have hω_pos : 0 < ω := by linarith
  -- Choose N₀ large enough that Q = ceil(log q) >= 10^12
  refine ⟨Nat.ceil (Real.exp ((10 : ℝ) ^ 12)), ?_⟩
  intro p q hq_ge
  by_contra hlt
  rw [not_le] at hlt
  set Q : ℕ := Nat.ceil (Real.log (q : ℝ))
  have hlog_ge : (10 : ℝ) ^ 12 ≤ Real.log (q : ℝ) := by
    have hq_exp : Real.exp ((10 : ℝ) ^ 12) ≤ (q : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hq_ge)
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hq_exp
    calc (10 : ℝ) ^ 12 = Real.log (Real.exp ((10 : ℝ) ^ 12)) := (Real.log_exp _).symm
      _ ≤ Real.log (q : ℝ) := Real.log_le_log (Real.exp_pos _) hq_exp
  have hQ_ge_nat : 10 ^ 12 ≤ Q := by
    have : ((10 ^ 12 : ℕ) : ℝ) ≤ (Q : ℝ) := by
      have h10 : ((10 ^ 12 : ℕ) : ℝ) = (10 : ℝ) ^ 12 := by norm_num
      rw [h10]
      exact hlog_ge.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hQ_r : (10 : ℝ) ^ 12 ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_nat
  have hq_pos_nat : 1 ≤ q := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := le_trans (Real.one_le_exp (by positivity))
      (le_trans (Nat.le_ceil (Real.exp ((10 : ℝ) ^ 12))) (by exact_mod_cast hq_ge))
    exact_mod_cast h1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hlog_le_Q : Real.log (q : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_lt_log : (Q : ℝ) - 1 < Real.log (q : ℝ) := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (q : ℝ))
    linarith
  have hq_le_expQ : (q : ℝ) ≤ Real.exp (Q : ℝ) := by
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr hlog_le_Q
  have hexp_le_q : Real.exp ((Q : ℝ) - 1) ≤ (q : ℝ) := by
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr hQ_lt_log.le
  -- Bound |pi / omega - p / q| in terms of exp(-7999 * 10^6 * Q)
  set θ : ℝ := Real.pi / ω
  set r₀ : ℝ := (p : ℝ) / (q : ℝ)
  have hθ_lo : (3 / 2 : ℝ) < θ := by
    dsimp [θ]
    rw [lt_div_iff₀ hω_pos]
    have := Real.pi_gt_three
    linarith
  have hθ_hi : θ < 4 := by
    dsimp [θ]
    rw [div_lt_iff₀ hω_pos]
    have := Real.pi_lt_four
    linarith
  have hdiff_exp : |θ - r₀| < Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
    have hq_pow : Real.exp ((7999 * (10 : ℝ) ^ 6) * (Q : ℝ)) ≤ (q : ℝ) ^ (7999500000 : ℕ) := by
      have h1 : Real.exp (((7999500000 : ℕ) : ℝ) * ((Q : ℝ) - 1)) ≤ (q : ℝ) ^ (7999500000 : ℕ) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le_q _
      refine le_trans (Real.exp_le_exp.mpr ?_) h1
      push_cast; linarith
    have hinv : (1 : ℝ) / (q : ℝ) ^ (7999500000 : ℕ) ≤ Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
      rw [show -(7999 * (10 : ℝ) ^ 6) * (Q : ℝ) = -((7999 * (10 : ℝ) ^ 6) * (Q : ℝ)) by ring,
        Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hq_pow
    exact lt_of_lt_of_le hlt hinv
  have hdiff_half : |θ - r₀| < 1 / 2 := by
    refine lt_trans hdiff_exp ?_
    have harg : -(7999 * (10 : ℝ) ^ 6) * (Q : ℝ) ≤ -1 := by linarith
    have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [exp_one_gt_271]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr harg) he1
  have hr₀_pos : 0 < r₀ := by
    have hsub := abs_sub_lt_iff.mp hdiff_half
    linarith [hsub.1, hsub.2, hθ_lo]
  have hr₀_hi : r₀ < 5 := by
    have hsub := abs_sub_lt_iff.mp hdiff_half
    linarith [hsub.1, hsub.2, hθ_hi]
  have hr₀_ne_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  -- Parameters: K = 50000, L = 60 * Q, S = 2000 * Q, R₀ = 10 (kept abstract to avoid whnf blowup)
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 50000 := ⟨50000, rfl⟩
  let L : ℕ := 60 * Q
  let S : ℕ := 2000 * Q
  obtain ⟨R₀, hR₀_eq⟩ : ∃ R₀ : ℕ, R₀ = 10 := ⟨10, rfl⟩
  have hK_r : (K : ℝ) = 50000 := by exact_mod_cast hK_eq
  have hR₀_r : (R₀ : ℝ) = 10 := by exact_mod_cast hR₀_eq
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := by omega
  have hS1 : 1 ≤ S := by omega
  have h2L_le_S : 2 * L ≤ S := by omega
  -- Apply H2 for denominator D
  obtain ⟨D, hD1, hD_dvd, hD_exp⟩ := h2 K S (by omega) (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hlogK_le : Real.log (K : ℝ) ≤ 11 := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have h1 : (50000 : ℝ) ≤ (271 / 100 : ℝ) ^ 11 := by norm_num
    have h2 : (271 / 100 : ℝ) ^ 11 < Real.exp 11 := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    linarith
  have hD_le_exp : (D : ℝ) ≤ Real.exp (46000 * (Q : ℝ)) := by
    refine hD_exp.trans (Real.exp_le_exp.mpr ?_)
    have hS_r : (S : ℝ) = 2000 * (Q : ℝ) := by dsimp [S]; push_cast; ring
    rw [hS_r]
    nlinarith only [hlogK_le, hQ_r]
  obtain ⟨Den, hDen_eq⟩ : ∃ Den : ℕ, Den = (4 * q) ^ K * D := ⟨(4 * q) ^ K * D, rfl⟩
  have hDen_pos : (0 : ℝ) < (Den : ℝ) := by
    have : 0 < Den := by rw [hDen_eq]; exact Nat.mul_pos (pow_pos (by omega) K) (by omega)
    exact_mod_cast this
  have hDen_le_exp : (Den : ℝ) ≤ Real.exp (96001 * (Q : ℝ)) := by
    have h4q : ((4 * q : ℕ) : ℝ) ^ K ≤ Real.exp (50001 * (Q : ℝ)) := by
      have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (4 : ℝ) ≤ (271 / 100 : ℝ) ^ 2 := by norm_num
        have h2 : (271 / 100 : ℝ) ^ 2 < Real.exp 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      have h4q1 : ((4 * q : ℕ) : ℝ) ≤ Real.exp ((Q : ℝ) + 2) := by
        push_cast
        calc 4 * (q : ℝ) ≤ Real.exp 2 * Real.exp (Q : ℝ) :=
              mul_le_mul h4_le hq_le_expQ hq_pos.le (Real.exp_pos _).le
          _ = Real.exp ((Q : ℝ) + 2) := by rw [← Real.exp_add]; ring_nf
      calc ((4 * q : ℕ) : ℝ) ^ K ≤ (Real.exp ((Q : ℝ) + 2)) ^ K :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h4q1 K
        _ = Real.exp ((K : ℝ) * ((Q : ℝ) + 2)) := (Real.exp_nat_mul _ K).symm
        _ ≤ Real.exp (50001 * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr
            rw [hK_r]; linarith
    rw [hDen_eq]
    push_cast
    calc ((4 * (q : ℝ)) ^ K) * (D : ℝ)
        ≤ Real.exp (50001 * (Q : ℝ)) * Real.exp (46000 * (Q : ℝ)) := by
          have h4q' : (4 * (q : ℝ)) ^ K ≤ Real.exp (50001 * (Q : ℝ)) := by simpa using h4q
          exact mul_le_mul h4q' hD_le_exp hD_pos.le (Real.exp_pos _).le
      _ = Real.exp (96001 * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
  -- Extract Gaussian-integer real/imag parts for every (pt, k, l, s)
  have hgauss_all : ∃ (U V : (ℤ × ℤ) → Fin K → Fin L → Fin S → ℤ),
      ∀ (pt : ℤ × ℤ) (k : Fin K) (l : Fin L) (s : Fin S),
        (Den : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s.1 =
          (U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I := by
    classical
    have hex : ∀ (pt : ℤ × ℤ) (k : Fin K) (l : Fin L) (s : Fin S),
        ∃ u v : ℤ, (Den : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s.1 =
          (u : ℂ) + (v : ℂ) * Complex.I := fun pt k l s => by
      obtain ⟨u, v, huv⟩ := tauTaylor_gauss_int (w := w) (b := b) (K := K) (S := S) (D := D) (p := p)
        hq_pos_nat hD_dvd pt k.isLt.le s.isLt.le
      refine ⟨u, v, ?_⟩
      have hcast : (Den : ℂ) = ((4 * q : ℕ) : ℂ) ^ K * (D : ℂ) := by
        rw [hDen_eq]; push_cast; ring
      rw [hcast]
      exact huv
    exact ⟨fun pt k l s => (hex pt k l s).choose,
      fun pt k l s => (hex pt k l s).choose_spec.choose,
      fun pt k l s => (hex pt k l s).choose_spec.choose_spec⟩
  obtain ⟨U, V, hUV⟩ := hgauss_all
  -- Set up Siegel system on diskFinset R₀ (R₀ = 10)
  have hN0_bounds : (27 / 10 : ℝ) * (R₀ : ℝ) ^ 2 ≤ ((diskFinset R₀).card : ℝ) ∧
      ((diskFinset R₀).card : ℝ) ≤ (36 / 10 : ℝ) * (R₀ : ℝ) ^ 2 :=
    hdisk_card R₀ (by omega)
  have hN0_hi_nat : (diskFinset R₀).card ≤ 360 := by
    have h1 : ((diskFinset R₀).card : ℝ) ≤ 360 := by
      have := hN0_bounds.2
      rw [hR₀_r] at this; linarith
    exact_mod_cast h1
  have hN0_pos_nat : 1 ≤ (diskFinset R₀).card := by
    have h1 : (1 : ℝ) ≤ ((diskFinset R₀).card : ℝ) := by
      have := hN0_bounds.1
      rw [hR₀_r] at this; linarith
    exact_mod_cast h1
  -- Bound |U pt k l s|, |V pt k l s| on diskFinset R₀
  have hUV_bound_R0 : ∀ pt ∈ diskFinset R₀, ∀ (k : Fin K) (l : Fin L) (s : Fin S),
      |(U pt k l s : ℝ)| ≤ Real.exp (102063 * (Q : ℝ)) ∧
      |(V pt k l s : ℝ)| ≤ Real.exp (102063 * (Q : ℝ)) := by
    intro pt hpt k l s
    have hnorm_pt : ‖gaussPt pt‖ ≤ 10 := by
      have h1 := norm_gaussPt_le_of_mem hpt
      linarith
    have hX : ‖zetaShift pt (r₀ : ℂ)‖ ≤ 27 := by
      have h1 := norm_zetaShift_le pt (r₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos] at h1
      nlinarith only [h1, hnorm_pt, hr₀_pos, hr₀_hi]
    have htau := norm_tauTaylor_le hw_b hb_b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s.1
    have h28 : (‖zetaShift pt (r₀ : ℂ)‖ + 1 / 4) ^ k.1 ≤ Real.exp (Q : ℝ) := by
      have h1 : ‖zetaShift pt (r₀ : ℂ)‖ + 1 / 4 ≤ 28 := by linarith
      have h2 : (28 : ℝ) ≤ Real.exp 4 := by
        have ha : (28 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 4 < Real.exp 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      calc (‖zetaShift pt (r₀ : ℂ)‖ + 1 / 4) ^ k.1
          ≤ (28 : ℝ) ^ k.1 := pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ (28 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) k.isLt.le
        _ ≤ (Real.exp 4) ^ K := pow_le_pow_left₀ (by norm_num) h2 K
        _ = Real.exp ((K : ℝ) * 4) := (Real.exp_nat_mul 4 K).symm
        _ ≤ Real.exp (Q : ℝ) := Real.exp_le_exp.mpr (by rw [hK_r]; linarith)
    have h32 : (3 / 2 : ℝ) ^ l.1 ≤ Real.exp (60 * (Q : ℝ)) := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
      calc (3 / 2 : ℝ) ^ l.1 ≤ (3 / 2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) l.isLt.le
        _ ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h1 L
        _ = Real.exp ((L : ℝ) * 1) := (Real.exp_nat_mul 1 L).symm
        _ = Real.exp (60 * (Q : ℝ)) := by dsimp [L]; push_cast; ring_nf
    have hs1 : ((s.1 : ℝ) + 1) ≤ Real.exp (Q : ℝ) := by
      have h1 : (s.1 : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast s.isLt
      have h2 : (S : ℝ) ≤ 2000 * (Q : ℝ) := by dsimp [S]; push_cast; linarith
      have h3 : (2000 : ℝ) * (Q : ℝ) ≤ Real.exp (Q : ℝ) := by
        have ha : 1 + (Q : ℝ) + (Q : ℝ) ^ 2 / 2 ≤ Real.exp (Q : ℝ) :=
          Real.quadratic_le_exp_of_nonneg (by positivity)
        nlinarith only [ha, hQ_r]
      linarith
    have h8s : (8 : ℝ) ^ s.1 ≤ Real.exp (6000 * (Q : ℝ)) := by
      have h1 : (8 : ℝ) ≤ Real.exp 3 := by
        have ha : (8 : ℝ) ≤ (271 / 100 : ℝ) ^ 3 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 3 < Real.exp 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      calc (8 : ℝ) ^ s.1 ≤ (8 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) s.isLt.le
        _ ≤ (Real.exp 3) ^ S := pow_le_pow_left₀ (by norm_num) h1 S
        _ = Real.exp ((S : ℝ) * 3) := (Real.exp_nat_mul 3 S).symm
        _ = Real.exp (6000 * (Q : ℝ)) := by dsimp [S]; push_cast; ring_nf
    have hnorm_uv : ‖(U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I‖ ≤ Real.exp (102063 * (Q : ℝ)) := by
      rw [← hUV pt k l s, norm_mul, Complex.norm_natCast]
      have htau_b : ‖tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s.1‖ ≤ Real.exp (6062 * (Q : ℝ)) := by
        calc ‖tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s.1‖
            ≤ (‖zetaShift pt (r₀ : ℂ)‖ + 1 / 4) ^ k.1 * (3 / 2 : ℝ) ^ l.1 * ((s.1 : ℝ) + 1) * (8 : ℝ) ^ s.1 := htau
          _ ≤ Real.exp (Q : ℝ) * Real.exp (60 * (Q : ℝ)) * Real.exp (Q : ℝ) * Real.exp (6000 * (Q : ℝ)) :=
              mul_le_mul (mul_le_mul (mul_le_mul h28 h32 (by positivity) (Real.exp_pos _).le)
                hs1 (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
                h8s (by positivity) (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
          _ = Real.exp (6062 * (Q : ℝ)) := by simp only [← Real.exp_add]; congr 1; ring
      calc (Den : ℝ) * ‖tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s.1‖
          ≤ Real.exp (96001 * (Q : ℝ)) * Real.exp (6062 * (Q : ℝ)) :=
            mul_le_mul hDen_le_exp htau_b (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (102063 * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
    have hre : |(U pt k l s : ℝ)| ≤ ‖(U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm ((U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I)
      have h2 : ((U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I).re = (U pt k l s : ℝ) := by
        simp [Complex.add_re, Complex.mul_re]
      rwa [h2] at h1
    have him : |(V pt k l s : ℝ)| ≤ ‖(U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_im_le_norm ((U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I)
      have h2 : ((U pt k l s : ℂ) + (V pt k l s : ℂ) * Complex.I).im = (V pt k l s : ℝ) := by
        simp [Complex.add_im, Complex.mul_im]
      rwa [h2] at h1
    exact ⟨hre.trans hnorm_uv, him.trans hnorm_uv⟩
  -- Build Siegel matrix and invoke siegel_int
  let eCol : Fin (K * L) ≃ Fin K × Fin L := finProdFinEquiv.symm
  let eRow' : Fin (2 * (diskFinset R₀).card * S) ≃ (Bool × {p // p ∈ diskFinset R₀} × Fin S) :=
    (Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
      ring)).symm
  let A_mat : Fin (2 * (diskFinset R₀).card * S) → Fin (K * L) → ℤ := fun i j =>
    let row := eRow' i
    let kl := eCol j
    if row.1 then U row.2.1.1 kl.1 kl.2 row.2.2 else V row.2.1.1 kl.1 kl.2 row.2.2
  let M_siegel : ℕ := Nat.ceil (Real.exp (102065 * (Q : ℝ)))
  have hM_ge1 : 1 ≤ M_siegel := by
    have : (1 : ℝ) ≤ (M_siegel : ℝ) := (Real.one_le_exp (by positivity)).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hA_row : ∀ i : Fin (2 * (diskFinset R₀).card * S),
      ∑ j : Fin (K * L), (A_mat i j).natAbs ≤ M_siegel := by
    intro i
    have hreal : (∑ j : Fin (K * L), ((A_mat i j).natAbs : ℝ)) ≤ (M_siegel : ℝ) := by
      have hKL_exp : ((K * L : ℕ) : ℝ) ≤ Real.exp (Q : ℝ) := by
        have h1 : ((K * L : ℕ) : ℝ) = 3 * (10 : ℝ) ^ 6 * (Q : ℝ) := by
          push_cast; rw [hK_r]; dsimp [L]; push_cast; ring
        have h2 : 1 + (Q : ℝ) + (Q : ℝ) ^ 2 / 2 ≤ Real.exp (Q : ℝ) :=
          Real.quadratic_le_exp_of_nonneg (by positivity)
        rw [h1]; nlinarith only [h2, hQ_r]
      calc ∑ j : Fin (K * L), ((A_mat i j).natAbs : ℝ)
          ≤ ∑ _j : Fin (K * L), Real.exp (102063 * (Q : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hcast : ((A_mat i j).natAbs : ℝ) = |(A_mat i j : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hcast]
            dsimp [A_mat]
            split_ifs
            · exact (hUV_bound_R0 _ (eRow' i).2.1.2 _ _ _).1
            · exact (hUV_bound_R0 _ (eRow' i).2.1.2 _ _ _).2
        _ = ((K * L : ℕ) : ℝ) * Real.exp (102063 * (Q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ Real.exp (Q : ℝ) * Real.exp (102063 * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right hKL_exp (Real.exp_pos _).le
        _ = Real.exp (102064 * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (102065 * (Q : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (M_siegel : ℝ) := Nat.le_ceil _
    exact_mod_cast hreal
  have h2mn : 2 * (2 * (diskFinset R₀).card * S) ≤ K * L := by
    rw [hK_eq]
    dsimp [L, S]
    calc 2 * (2 * (diskFinset R₀).card * (2000 * Q))
        = 8000 * (diskFinset R₀).card * Q := by ring
      _ ≤ 8000 * 360 * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 8000 hN0_hi_nat)
      _ ≤ 50000 * (60 * Q) := by omega
  have hm1 : 1 ≤ 2 * (diskFinset R₀).card * S :=
    Nat.mul_pos (Nat.mul_pos (by omega) hN0_pos_nat) hS1
  obtain ⟨x_vec, hx_ne, hx_abs, hx_van⟩ := siegel_int hm1 h2mn hM_ge1 A_mat hA_row
  let c : Fin K × Fin L → ℤ := fun kl => x_vec (eCol.symm kl)
  have hc_ne : c ≠ 0 := by
    intro h0; apply hx_ne; funext j
    have := congrFun h0 (eCol j)
    simpa [c] using this
  have hc_abs : ∀ kl, |(c kl : ℝ)| ≤ Real.exp (102066 * (Q : ℝ)) := by
    intro kl
    have h1 := hx_abs (eCol.symm kl)
    have h2 : (M_siegel : ℝ) ≤ Real.exp (102066 * (Q : ℝ)) := by
      have hceil : (M_siegel : ℝ) < Real.exp (102065 * (Q : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      have h1_le : (1 : ℝ) ≤ Real.exp (102065 * (Q : ℝ)) := Real.one_le_exp (by positivity)
      have h2_le : (2 : ℝ) ≤ Real.exp (Q : ℝ) := by linarith [Real.add_one_le_exp (Q : ℝ)]
      calc (M_siegel : ℝ) ≤ Real.exp (102065 * (Q : ℝ)) + Real.exp (102065 * (Q : ℝ)) := by linarith
        _ = 2 * Real.exp (102065 * (Q : ℝ)) := by ring
        _ ≤ Real.exp (Q : ℝ) * Real.exp (102065 * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
        _ = Real.exp (102066 * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
    exact h1.trans h2
  -- Approximated tau-sum vanishes on diskFinset R₀
  have hvan_R0 : ∀ pt ∈ diskFinset R₀, ∀ s < S,
      ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s = 0 := by
    intro pt hpt s hs
    have hsum_eq : (Den : ℂ) *
        (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s) =
        ((∑ j : Fin (K * L), U pt (eCol j).1 (eCol j).2 ⟨s, hs⟩ * x_vec j : ℤ) : ℂ) +
        ((∑ j : Fin (K * L), V pt (eCol j).1 (eCol j).2 ⟨s, hs⟩ * x_vec j : ℤ) : ℂ) * Complex.I := by
      rw [Finset.mul_sum]
      have h1 : ∑ k : Fin K, (Den : ℂ) *
            (∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s) =
          ∑ kl : Fin K × Fin L,
            (c kl : ℂ) * ((Den : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) kl.1.1 kl.2.1 s) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1, ← eCol.sum_comp]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hUVj := hUV pt (eCol j).1 (eCol j).2 ⟨s, hs⟩
      dsimp [c]
      rw [Equiv.symm_apply_apply, hUVj]
      ring
    have hU0 : ∑ j : Fin (K * L), U pt (eCol j).1 (eCol j).2 ⟨s, hs⟩ * x_vec j = 0 := by
      have h := hx_van (eRow'.symm (true, ⟨pt, hpt⟩, ⟨s, hs⟩))
      simpa [A_mat] using h
    have hV0 : ∑ j : Fin (K * L), V pt (eCol j).1 (eCol j).2 ⟨s, hs⟩ * x_vec j = 0 := by
      have h := hx_van (eRow'.symm (false, ⟨pt, hpt⟩, ⟨s, hs⟩))
      simpa [A_mat] using h
    rw [hU0, hV0] at hsum_eq
    simp only [Int.cast_zero, zero_mul, add_zero] at hsum_eq
    have hDen_ne : (Den : ℂ) ≠ 0 := by exact_mod_cast hDen_pos.ne'
    exact (mul_eq_zero.mp hsum_eq).resolve_left hDen_ne
  -- Define G(z) and check differentiability
  let G : ℂ → ℂ := fun z =>
    ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) *
      E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
  have hG_diff : Differentiable ℂ G := by
    dsimp [G]
    refine Differentiable.fun_sum fun k _ => Differentiable.fun_sum fun l _ => ?_
    exact (((differentiable_const _).mul (hE₀_diff.pow _)).mul (hE₂_diff.pow _)).mul (hE₁_diff.pow _)
  -- Helper: Lipschitz difference between true θ and approx r₀ at any pt with ‖gaussPt pt‖ ≤ 150
  have hLip : ∀ (pt : ℤ × ℤ) (s : ℕ), ‖gaussPt pt‖ ≤ 150 → s < S →
      ‖(∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s) -
       (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s)‖ ≤
      Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
    intro pt s hpt hs
    rw [← Finset.sum_sub_distrib]
    have hX1 : ‖zetaShift pt (θ : ℂ)‖ ≤ 400 := by
      have h1 := norm_zetaShift_le pt (θ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
      nlinarith only [h1, hpt, hθ_lo, hθ_hi]
    have hX2 : ‖zetaShift pt (r₀ : ℂ)‖ ≤ 400 := by
      have h1 := norm_zetaShift_le pt (r₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos] at h1
      nlinarith only [h1, hpt, hr₀_pos, hr₀_hi]
    have hXdiff : ‖zetaShift pt (θ : ℂ) - zetaShift pt (r₀ : ℂ)‖ ≤
        80 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
      rw [zetaShift_sub]
      have h1 := norm_zetaShift_le pt ((θ : ℂ) - (r₀ : ℂ))
      have h2 : ‖(θ : ℂ) - (r₀ : ℂ)‖ = |θ - r₀| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h2] at h1
      calc ‖zetaShift pt ((θ : ℂ) - (r₀ : ℂ))‖
          ≤ (1 + 2 * ‖gaussPt pt‖) / 4 * |θ - r₀| := h1
        _ ≤ 80 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
            apply mul_le_mul (by linarith) hdiff_exp.le (abs_nonneg _) (by norm_num)
    have h401 : (400 + 1 / 4 : ℝ) ^ K ≤ Real.exp (Q : ℝ) := by
      have h1 : (400 + 1 / 4 : ℝ) ≤ Real.exp 7 := by
        have ha : (400 + 1 / 4 : ℝ) ≤ (271 / 100 : ℝ) ^ 7 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 7 < Real.exp 7 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      calc (400 + 1 / 4 : ℝ) ^ K ≤ (Real.exp 7) ^ K := pow_le_pow_left₀ (by norm_num) h1 K
        _ = Real.exp ((K : ℝ) * 7) := (Real.exp_nat_mul 7 K).symm
        _ ≤ Real.exp (Q : ℝ) := Real.exp_le_exp.mpr (by rw [hK_r]; linarith)
    have h32 : (3 / 2 : ℝ) ^ L ≤ Real.exp (60 * (Q : ℝ)) := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
      calc (3 / 2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h1 L
        _ = Real.exp ((L : ℝ) * 1) := (Real.exp_nat_mul 1 L).symm
        _ = Real.exp (60 * (Q : ℝ)) := by dsimp [L]; push_cast; ring_nf
    have h8s : (8 : ℝ) ^ S ≤ Real.exp (6000 * (Q : ℝ)) := by
      have h1 : (8 : ℝ) ≤ Real.exp 3 := by
        have ha : (8 : ℝ) ≤ (271 / 100 : ℝ) ^ 3 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 3 < Real.exp 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      calc (8 : ℝ) ^ S ≤ (Real.exp 3) ^ S := pow_le_pow_left₀ (by norm_num) h1 S
        _ = Real.exp ((S : ℝ) * 3) := (Real.exp_nat_mul 3 S).symm
        _ = Real.exp (6000 * (Q : ℝ)) := by dsimp [S]; push_cast; ring_nf
    have hpre : ((K : ℝ) * (L : ℝ)) * ((K : ℝ) * ((s : ℝ) + 1) * 80) ≤ Real.exp (Q : ℝ) := by
      have hs_le : (s : ℝ) + 1 ≤ 2000 * (Q : ℝ) := by
        have : s + 1 ≤ S := hs
        have : (s : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast this
        dsimp [S] at this; push_cast at this; exact this
      have hq4 : (Q : ℝ) ^ 4 / 24 ≤ Real.exp (Q : ℝ) := by
        have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ (Q : ℝ)) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
        norm_num at this
        have hq_nn : (0 : ℝ) ≤ (Q : ℝ) := by linarith
        nlinarith only [this, hq_nn, pow_nonneg hq_nn 2, pow_nonneg hq_nn 3]
      have h1 : ((K : ℝ) * (L : ℝ)) * ((K : ℝ) * ((s : ℝ) + 1) * 80) ≤
          24 * (10 : ℝ) ^ 15 * (Q : ℝ) ^ 2 := by
        have hKL : (K : ℝ) * (L : ℝ) = 3 * (10 : ℝ) ^ 6 * (Q : ℝ) := by
          rw [hK_r]; dsimp [L]; push_cast; ring
        rw [hKL, hK_r]
        nlinarith only [hs_le, hQ_r]
      have hQ2_big : 24 * (10 : ℝ) ^ 15 ≤ (Q : ℝ) ^ 2 / 24 := by nlinarith only [hQ_r]
      have hq_cmp : 24 * (10 : ℝ) ^ 15 * (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 / 24 := by
        calc 24 * (10 : ℝ) ^ 15 * (Q : ℝ) ^ 2
            ≤ ((Q : ℝ) ^ 2 / 24) * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hQ2_big (sq_nonneg _)
          _ = (Q : ℝ) ^ 4 / 24 := by ring
      linarith
    calc ‖∑ k : Fin K, (∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s -
            ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s)‖
        ≤ ∑ _k : Fin K, ∑ _l : Fin L,
            (Real.exp (102066 * (Q : ℝ)) * ((K : ℝ) * Real.exp (Q : ℝ) * Real.exp (60 * (Q : ℝ)) *
              ((s : ℝ) + 1) * Real.exp (6000 * (Q : ℝ)) *
              (80 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ))))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_intCast]
          have hsub := norm_tauTaylor_sub_le hw_b hb_b (by norm_num : (1 : ℝ) ≤ 400) hX1 hX2 k.1 l.1 s
          have hsub' : ‖tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s -
              tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s‖ ≤
              (K : ℝ) * Real.exp (Q : ℝ) * Real.exp (60 * (Q : ℝ)) * ((s : ℝ) + 1) *
                Real.exp (6000 * (Q : ℝ)) * (80 * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ))) := by
            refine hsub.trans ?_
            have hk_le : (k.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt.le
            have h401' : (400 + 1 / 4 : ℝ) ^ k.1 ≤ Real.exp (Q : ℝ) :=
              (pow_le_pow_right₀ (by norm_num) k.isLt.le).trans h401
            have h32' : (3 / 2 : ℝ) ^ l.1 ≤ Real.exp (60 * (Q : ℝ)) :=
              (pow_le_pow_right₀ (by norm_num) l.isLt.le).trans h32
            have h8s' : (8 : ℝ) ^ s ≤ Real.exp (6000 * (Q : ℝ)) :=
              (pow_le_pow_right₀ (by norm_num) hs.le).trans h8s
            exact mul_le_mul
              (mul_le_mul
                (mul_le_mul
                  (mul_le_mul (mul_le_mul hk_le h401' (by positivity) (Nat.cast_nonneg _))
                    h32' (by positivity) (by positivity))
                  (le_refl ((s : ℝ) + 1)) (by positivity) (by positivity))
                h8s' (by positivity) (by positivity))
              hXdiff (norm_nonneg _) (by positivity)
          exact mul_le_mul (hc_abs (k, l)) hsub' (norm_nonneg _) (Real.exp_pos _).le
      _ = (((K : ℝ) * (L : ℝ)) * ((K : ℝ) * ((s : ℝ) + 1) * 80)) *
            (Real.exp (102066 * (Q : ℝ)) * Real.exp (Q : ℝ) * Real.exp (60 * (Q : ℝ)) *
              Real.exp (6000 * (Q : ℝ)) * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Real.exp (Q : ℝ) * (Real.exp (102066 * (Q : ℝ)) * Real.exp (Q : ℝ) * Real.exp (60 * (Q : ℝ)) *
            Real.exp (6000 * (Q : ℝ)) * Real.exp (-(7999 * (10 : ℝ) ^ 6) * (Q : ℝ))) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
      _ ≤ Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
          simp only [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
  -- Extrapolation step
  have hstep : ∀ R : ℕ, R₀ ≤ R → (diskFinset R).card < K →
      (∀ pt ∈ diskFinset R, ∀ s < S,
        ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s = 0) →
      (∀ pt ∈ diskFinset (Nat.floor ((11 / 10 : ℝ) * (R : ℝ))), ∀ s < S,
        ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s = 0) := by
    intro R hR_ge hR_lt hvan_R pt hpt s hs
    have hR_ge10 : 10 ≤ R := by omega
    have hNR_bounds : (27 / 10 : ℝ) * (R : ℝ) ^ 2 ≤ ((diskFinset R).card : ℝ) ∧
        ((diskFinset R).card : ℝ) ≤ (36 / 10 : ℝ) * (R : ℝ) ^ 2 := hdisk_card R hR_ge10
    set N : ℕ := (diskFinset R).card
    have hR_le_136 : (R : ℝ) ≤ 136 := by
      have hlt_r : ((diskFinset R).card : ℝ) < (K : ℝ) := by exact_mod_cast hR_lt
      have h1 : (27 / 10 : ℝ) * (R : ℝ) ^ 2 < 50000 := by linarith [hNR_bounds.1, hlt_r, hK_r]
      have hR_nat : R ≤ 136 := by
        by_contra hgt
        have h137 : (137 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 137 ≤ R)
        nlinarith only [h1, h137]
      exact_mod_cast hR_nat
    have hN_ge_270 : (270 : ℝ) ≤ (N : ℝ) := by
      have h10 : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 10 ≤ R)
      nlinarith only [hNR_bounds.1, h10]
    have hN_lt_K : (N : ℝ) ≤ 50000 := by
      have h1 : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hR_lt.le
      linarith [hK_r]
    -- 1. Forward bridge: bound normalized derivatives of G on diskFinset R
    set eps_G : ℝ := Real.exp (-(7990 * (10 : ℝ) ^ 6) * (Q : ℝ))
    have hG_deriv : ∀ p₁ ∈ diskFinset R, ∀ s₁ < S,
        ‖iteratedDeriv s₁ G (gaussPt p₁)‖ / (s₁.factorial : ℝ) ≤ eps_G := by
      intro p₁ hp₁ s₁ hs₁
      have hp₁_norm : ‖gaussPt p₁‖ ≤ 150 := (norm_gaussPt_le_of_mem hp₁).trans (by linarith)
      have htrue_small : ∀ t < S,
          ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift p₁ (θ : ℂ)) k.1 l.1 t‖ ≤
            Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)) := by
        intro t ht
        have h0 := hvan_R p₁ hp₁ t ht
        have hl := hLip p₁ t hp₁_norm ht
        rwa [h0, sub_zero] at hl
      have hb1 := (hbridge K L S c p₁.1 p₁.2 (Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)))
        hK1 hL1 hS1 (Real.exp_pos _).le).1 htrue_small s₁ hs₁
      refine hb1.trans ?_
      have h10_6 : (10 : ℝ) ^ 6 ≤ Real.exp 14 := by
        have ha : (10 : ℝ) ^ 6 ≤ (271 / 100 : ℝ) ^ 14 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 14 < Real.exp 14 := by
          rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      have hpi_ball : Real.pi * (‖gaussPt p₁‖ + 1) ^ 2 ≤ 73000 := by
        have hpi_le : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have h1 : ‖gaussPt p₁‖ + 1 ≤ 137 := by linarith [norm_gaussPt_le_of_mem hp₁]
        have hsq : (‖gaussPt p₁‖ + 1) ^ 2 ≤ 137 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith only [hpi_le, hsq, Real.pi_pos, sq_nonneg (‖gaussPt p₁‖ + 1)]
      have hbase_le : (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2) ≤ Real.exp 73014 := by
        calc (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)
            ≤ Real.exp 14 * Real.exp 73000 :=
              mul_le_mul h10_6 (Real.exp_le_exp.mpr hpi_ball) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp 73014 := by rw [← Real.exp_add]; norm_num
      have hKL_pow : ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)) ^ (K + L) ≤
          Real.exp (4500000 * (Q : ℝ)) := by
        calc ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)) ^ (K + L)
            ≤ (Real.exp 73014) ^ (K + L) := pow_le_pow_left₀ (by positivity) hbase_le _
          _ = Real.exp (((K + L : ℕ) : ℝ) * 73014) := (Real.exp_nat_mul 73014 _).symm
          _ ≤ Real.exp (4500000 * (Q : ℝ)) := by
              apply Real.exp_le_exp.mpr
              push_cast; rw [hK_r]; dsimp [L]; push_cast; linarith
      have h100S : (100 : ℝ) ^ S ≤ Real.exp (10000 * (Q : ℝ)) := by
        have h1 : (100 : ℝ) ≤ Real.exp 5 := by
          have ha : (100 : ℝ) ≤ (271 / 100 : ℝ) ^ 5 := by norm_num
          have hb' : (271 / 100 : ℝ) ^ 5 < Real.exp 5 := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          linarith
        calc (100 : ℝ) ^ S ≤ (Real.exp 5) ^ S := pow_le_pow_left₀ (by norm_num) h1 S
          _ = Real.exp ((S : ℝ) * 5) := (Real.exp_nat_mul 5 S).symm
          _ = Real.exp (10000 * (Q : ℝ)) := by dsimp [S]; push_cast; ring_nf
      calc Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)) *
              ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖gaussPt p₁‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S
          ≤ Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)) * Real.exp (4500000 * (Q : ℝ)) *
              Real.exp (10000 * (Q : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKL_pow (Real.exp_pos _).le) h100S
              (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ ≤ eps_G := by
            dsimp [eps_G]
            simp only [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith
    -- 2. Bound ‖G w‖ on ‖w‖ ≤ Rcirc = (33/10) * R
    set Rcirc : ℝ := (33 / 10 : ℝ) * (R : ℝ)
    set Mmax : ℝ := Real.exp (102910 * (Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ))
    have hG_Mmax : ∀ w₀ : ℂ, ‖w₀‖ ≤ Rcirc → ‖G w₀‖ ≤ Mmax := by
      intro w₀ hw₀
      have hRcirc_le : Rcirc ≤ 450 := by dsimp [Rcirc]; linarith
      have h10_6 : (10 : ℝ) ^ 6 ≤ Real.exp 14 := by
        have ha : (10 : ℝ) ^ 6 ≤ (271 / 100 : ℝ) ^ 14 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 14 < Real.exp 14 := by
          rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      have h10_KL : ((10 : ℝ) ^ 6) ^ (K + L) ≤ Real.exp (841 * (Q : ℝ)) := by
        calc ((10 : ℝ) ^ 6) ^ (K + L) ≤ (Real.exp 14) ^ (K + L) := pow_le_pow_left₀ (by positivity) h10_6 _
          _ = Real.exp (((K + L : ℕ) : ℝ) * 14) := (Real.exp_nat_mul 14 _).symm
          _ ≤ Real.exp (841 * (Q : ℝ)) := by
              apply Real.exp_le_exp.mpr; push_cast; rw [hK_r]; dsimp [L]; push_cast; linarith
      have h1w_K : (1 + ‖w₀‖) ^ K ≤ Real.exp (Q : ℝ) := by
        have h1 : 1 + ‖w₀‖ ≤ Real.exp 7 := by
          have ha : (451 : ℝ) ≤ (271 / 100 : ℝ) ^ 7 := by norm_num
          have hb' : (271 / 100 : ℝ) ^ 7 < Real.exp 7 := by
            rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          linarith
        calc (1 + ‖w₀‖) ^ K ≤ (Real.exp 7) ^ K := pow_le_pow_left₀ (by positivity) h1 K
          _ = Real.exp ((K : ℝ) * 7) := (Real.exp_nat_mul 7 K).symm
          _ ≤ Real.exp (Q : ℝ) := Real.exp_le_exp.mpr (by rw [hK_r]; linarith)
      have hpi_KL : (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) ≤
          Real.exp ((Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ)) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hpi_le : Real.pi ≤ 315 / 100 := by
          have := Real.pi_lt_d2; linarith
        have hw0_sq : ‖w₀‖ ^ 2 ≤ Rcirc ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₀ 2
        have hpiK : (K : ℝ) * (Real.pi * ‖w₀‖ ^ 2) ≤ (Q : ℝ) := by
          have h1 : Real.pi * ‖w₀‖ ^ 2 ≤ (315 / 100 : ℝ) * 450 ^ 2 := by
            have h450 : ‖w₀‖ ^ 2 ≤ 450 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw₀.trans hRcirc_le) 2
            nlinarith only [hpi_le, h450, Real.pi_pos, sq_nonneg ‖w₀‖]
          rw [hK_r]; linarith
        have hpiL : (L : ℝ) * (Real.pi * ‖w₀‖ ^ 2) ≤ 780 * (N : ℝ) * (Q : ℝ) := by
          have hR2_le : (R : ℝ) ^ 2 ≤ (10 / 27 : ℝ) * (N : ℝ) := by linarith [hNR_bounds.1]
          have h1 : Real.pi * ‖w₀‖ ^ 2 ≤ 13 * (N : ℝ) := by
            have h2 : Rcirc ^ 2 = (1089 / 100 : ℝ) * (R : ℝ) ^ 2 := by dsimp [Rcirc]; ring
            nlinarith only [hpi_le, hw0_sq, h2, hR2_le, Real.pi_pos, sq_nonneg ‖w₀‖]
          have hL_eq : (L : ℝ) = 60 * (Q : ℝ) := by dsimp [L]; push_cast; ring
          rw [hL_eq]
          nlinarith only [h1, hQ_r]
        push_cast; linarith
      have hKL_exp : ((K * L : ℕ) : ℝ) ≤ Real.exp (Q : ℝ) := by
        have h1 : ((K * L : ℕ) : ℝ) = 3 * (10 : ℝ) ^ 6 * (Q : ℝ) := by
          push_cast; rw [hK_r]; dsimp [L]; push_cast; ring
        have h2 : 1 + (Q : ℝ) + (Q : ℝ) ^ 2 / 2 ≤ Real.exp (Q : ℝ) :=
          Real.quadratic_le_exp_of_nonneg (by positivity)
        rw [h1]; nlinarith only [h2, hQ_r]
      dsimp [G]
      calc ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) *
              E₀ w₀ ^ (K - k.1 + (L - l.1)) * E₂ w₀ ^ k.1 * E₁ w₀ ^ l.1‖
          ≤ ∑ _k : Fin K, ∑ _l : Fin L,
              (Real.exp (102066 * (Q : ℝ)) * Real.exp (841 * (Q : ℝ)) * Real.exp (Q : ℝ) *
                Real.exp ((Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, norm_pow, norm_pow, norm_pow]
            have hE0p := pow_le_pow_left₀ (norm_nonneg _) (hE₀_b w₀) (K - k.1 + (L - l.1))
            have hE2p := pow_le_pow_left₀ (norm_nonneg _) (hE₂_b w₀) k.1
            have hE1p := pow_le_pow_left₀ (norm_nonneg _) (hE₁_b w₀) l.1
            have hexp_sum : K - k.1 + (L - l.1) + k.1 + l.1 = K + L := by omega
            have hprod_E : ‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1 ≤
                ((10 : ℝ) ^ 6) ^ (K + L) * (1 + ‖w₀‖) ^ K * (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) := by
              have h1w : (1 + ‖w₀‖) ^ k.1 ≤ (1 + ‖w₀‖) ^ K :=
                pow_le_pow_right₀ (by linarith [norm_nonneg w₀]) k.isLt.le
              calc ‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1
                  ≤ ((10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K - k.1 + (L - l.1)) *
                    ((10 : ℝ) ^ 6 * (1 + ‖w₀‖) * Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ k.1 *
                    ((10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ l.1 :=
                    mul_le_mul (mul_le_mul hE0p hE2p (pow_nonneg (norm_nonneg _) _) (by positivity))
                      hE1p (pow_nonneg (norm_nonneg _) _) (by positivity)
                _ = ((10 : ℝ) ^ 6) ^ (K - k.1 + (L - l.1) + k.1 + l.1) * (1 + ‖w₀‖) ^ k.1 *
                    (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K - k.1 + (L - l.1) + k.1 + l.1) := by
                    simp only [mul_pow, pow_add]; ring
                _ = ((10 : ℝ) ^ 6) ^ (K + L) * (1 + ‖w₀‖) ^ k.1 *
                    (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) := by rw [hexp_sum]
                _ ≤ ((10 : ℝ) ^ 6) ^ (K + L) * (1 + ‖w₀‖) ^ K *
                    (Real.exp (Real.pi * ‖w₀‖ ^ 2)) ^ (K + L) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1w (by positivity)) (by positivity)
            calc |(c (k, l) : ℝ)| * ‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1
                = |(c (k, l) : ℝ)| * (‖E₀ w₀‖ ^ (K - k.1 + (L - l.1)) * ‖E₂ w₀‖ ^ k.1 * ‖E₁ w₀‖ ^ l.1) := by ring
              _ ≤ Real.exp (102066 * (Q : ℝ)) *
                  (Real.exp (841 * (Q : ℝ)) * Real.exp (Q : ℝ) *
                    Real.exp ((Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ))) := by
                  apply mul_le_mul (hc_abs (k, l)) _ (by positivity) (Real.exp_pos _).le
                  exact hprod_E.trans (mul_le_mul (mul_le_mul h10_KL h1w_K (by positivity) (Real.exp_pos _).le)
                    hpi_KL (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
              _ = Real.exp (102066 * (Q : ℝ)) * Real.exp (841 * (Q : ℝ)) * Real.exp (Q : ℝ) *
                    Real.exp ((Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ)) := by ring
        _ = ((K * L : ℕ) : ℝ) * (Real.exp (102066 * (Q : ℝ)) * Real.exp (841 * (Q : ℝ)) *
              Real.exp (Q : ℝ) * Real.exp ((Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ Real.exp (Q : ℝ) * (Real.exp (102066 * (Q : ℝ)) * Real.exp (841 * (Q : ℝ)) *
              Real.exp (Q : ℝ) * Real.exp ((Q : ℝ) + 780 * (N : ℝ) * (Q : ℝ))) :=
            mul_le_mul_of_nonneg_right hKL_exp (by positivity)
        _ = Mmax := by dsimp [Mmax]; simp only [← Real.exp_add]; congr 1; ring
    -- 3. Apply H3 (4-fold Hermite extrapolation) on disk(R) to ball |z| <= (11/10)*R + 1
    have hRcirc_cond : 2 * ((11 / 10 : ℝ) * (R : ℝ) + 1) ≤ Rcirc := by
      have h10 : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge10
      dsimp [Rcirc]; linarith
    have hG_small : ∀ z : ℂ, ‖z - gaussPt pt‖ ≤ 1 / 4 →
        ‖G z‖ ≤ Real.exp (-(155000 : ℝ) * (Q : ℝ)) := by
      intro z hz
      have hz_norm : ‖z‖ ≤ (11 / 10 : ℝ) * (R : ℝ) + 1 := by
        have hpt_n : ‖gaussPt pt‖ ≤ (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) :=
          norm_gaussPt_le_of_mem hpt
        have hfl : (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) ≤ (11 / 10 : ℝ) * (R : ℝ) :=
          Nat.floor_le (by positivity)
        have htri : ‖z‖ ≤ ‖z - gaussPt pt‖ + ‖gaussPt pt‖ := by
          have := norm_add_le (z - gaussPt pt) (gaussPt pt); simpa using this
        linarith
      have hh := hhermite R S (11 / 10) Rcirc eps_G Mmax G hR_ge10 hS1 (by norm_num) (by norm_num)
        hRcirc_cond (Real.exp_pos _).le (Real.exp_pos _).le hG_diff hG_deriv hG_Mmax z hz_norm
      -- Bound term 1 (Mmax damping)
      have hterm1 :
          ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) * Mmax ≤ (1 / 2 : ℝ) * Real.exp (-(155000 : ℝ) * (Q : ℝ)) := by
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have h10 : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge10
        have hnum : ((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4 ≤ (30736 / 10000 : ℝ) * (R : ℝ) ^ 4 := by
          have h1 : (11 / 10 : ℝ) * (R : ℝ) + 1 ≤ (12 / 10 : ℝ) * (R : ℝ) := by linarith
          have h2 : ((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 ≤ ((12 / 10 : ℝ) * (R : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1 4
          linarith [show ((12 / 10 : ℝ) * (R : ℝ)) ^ 4 + (R : ℝ) ^ 4 = (30736 / 10000 : ℝ) * (R : ℝ) ^ 4 by ring]
        have hden : Rcirc ^ 4 - (R : ℝ) ^ 4 = (1175921 / 10000 : ℝ) * (R : ℝ) ^ 4 := by
          dsimp [Rcirc]; ring
        have hratio : (((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4) ≤
            Real.exp (-(7 / 2 : ℝ)) := by
          rw [hden]
          have hden_pos : 0 < (1175921 / 10000 : ℝ) * (R : ℝ) ^ 4 := by positivity
          have h1 : (((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) /
              ((1175921 / 10000 : ℝ) * (R : ℝ) ^ 4) ≤ 1 / 38 := by
            rw [div_le_div_iff₀ hden_pos (by norm_num)]
            linarith [hnum, pow_pos hR_pos 4]
          have h38 : Real.exp (7 / 2 : ℝ) ≤ 38 := by
            have hsq : Real.exp (7 / 2 : ℝ) ^ 2 ≤ 38 ^ 2 := by
              rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = 7 by norm_num]
              have h7 : Real.exp 7 < (272 / 100 : ℝ) ^ 7 := by
                rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
                exact pow_lt_pow_left₀ exp_one_lt_272 (Real.exp_pos 1).le (by norm_num)
              have hnum7 : (272 / 100 : ℝ) ^ 7 ≤ 38 ^ 2 := by norm_num
              linarith
            nlinarith only [hsq, Real.exp_pos (7 / 2 : ℝ)]
          have hinv38 : (1 : ℝ) / 38 ≤ Real.exp (-(7 / 2 : ℝ)) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) h38
          exact h1.trans hinv38
        have hbase_nn : 0 ≤ (((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4) := by
          rw [hden]; positivity
        have hpow_le : ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) ≤ Real.exp (-(1750 : ℝ) * (N : ℝ) * (Q : ℝ)) := by
          calc ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
                (((N : ℝ) * (S : ℝ)) / 4)
              ≤ (Real.exp (-(7 / 2 : ℝ))) ^ (((N : ℝ) * (S : ℝ)) / 4) :=
                Real.rpow_le_rpow hbase_nn hratio (by positivity)
            _ = Real.exp (-(7 / 2 : ℝ) * (((N : ℝ) * (S : ℝ)) / 4)) := (Real.exp_mul _ _).symm
            _ = Real.exp (-(1750 : ℝ) * (N : ℝ) * (Q : ℝ)) := by
                dsimp [S]; push_cast; congr 1; ring
        have hhalf : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        calc ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) * Mmax
            ≤ Real.exp (-(1750 : ℝ) * (N : ℝ) * (Q : ℝ)) * Mmax :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
          _ = Real.exp (102910 * (Q : ℝ) - 970 * (N : ℝ) * (Q : ℝ)) := by
              dsimp [Mmax]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-1) * Real.exp (-(155000 : ℝ) * (Q : ℝ)) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              nlinarith only [hN_ge_270, hQ_r]
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(155000 : ℝ) * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      -- Bound term 2 (eps_G amplification)
      have hterm2 :
          Real.exp ((Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ))) * eps_G ≤
            (1 / 2 : ℝ) * Real.exp (-(155000 : ℝ) * (Q : ℝ)) := by
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have hfrac : 4 * (Rcirc + (R : ℝ)) / (R : ℝ) = 172 / 10 := by
          dsimp [Rcirc]; field_simp [hR_pos.ne']; ring
        have hlog4 : Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) ≤ 4 := by
          rw [hfrac, Real.log_le_iff_le_exp (by norm_num)]
          have ha : (172 / 10 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 := by norm_num
          have hb' : (271 / 100 : ℝ) ^ 4 < Real.exp 4 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
          linarith
        have hamp : (Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ)) ≤
            800 * (10 : ℝ) ^ 6 * (Q : ℝ) := by
          have hS_eq : (S : ℝ) = 2000 * (Q : ℝ) := by dsimp [S]; push_cast; ring
          rw [hS_eq]
          have hNS : (N : ℝ) * (2000 * (Q : ℝ)) ≤ 50000 * (2000 * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right hN_lt_K (by positivity)
          calc (Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (2000 * (Q : ℝ)))
              ≤ (4 + 4) * (50000 * (2000 * (Q : ℝ))) :=
                mul_le_mul (by linarith [hlog4]) hNS (by positivity) (by norm_num)
            _ = 800 * (10 : ℝ) ^ 6 * (Q : ℝ) := by ring
        have hhalf : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt_271]
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        calc Real.exp ((Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ))) * eps_G
            ≤ Real.exp (800 * (10 : ℝ) ^ 6 * (Q : ℝ)) * Real.exp (-(7990 * (10 : ℝ) ^ 6) * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hamp) (Real.exp_pos _).le
          _ ≤ Real.exp (-1) * Real.exp (-(155000 : ℝ) * (Q : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(155000 : ℝ) * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
      have hh' : ‖G z‖ ≤
          ((((11 / 10 : ℝ) * (R : ℝ) + 1) ^ 4 + (R : ℝ) ^ 4) / (Rcirc ^ 4 - (R : ℝ) ^ 4)) ^
              (((N : ℝ) * (S : ℝ)) / 4) * Mmax +
          Real.exp ((Real.log (4 * (Rcirc + (R : ℝ)) / (R : ℝ)) + 4) * ((N : ℝ) * (S : ℝ))) * eps_G := by
        exact hh
      linarith
    -- 4. Backward bridge (H1) at pt + Lipschitz + Liouville
    have htrue_pt :
        ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s‖ ≤
          Real.exp (-(155000 : ℝ) * (Q : ℝ)) * (100 : ℝ) ^ (K + L + S) :=
      (hbridge K L S c pt.1 pt.2 (Real.exp (-(155000 : ℝ) * (Q : ℝ)))
        hK1 hL1 hS1 (Real.exp_pos _).le).2 hG_small s hs
    have hpt_norm : ‖gaussPt pt‖ ≤ 150 := by
      have h1 : ‖gaussPt pt‖ ≤ (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) :=
        norm_gaussPt_le_of_mem hpt
      have h2 : (Nat.floor ((11 / 10 : ℝ) * (R : ℝ)) : ℝ) ≤ (11 / 10 : ℝ) * (R : ℝ) :=
        Nat.floor_le (by positivity)
      linarith
    have hlip_pt := hLip pt s hpt_norm hs
    have h100_KLS : (100 : ℝ) ^ (K + L + S) ≤ Real.exp (10301 * (Q : ℝ)) := by
      have h1 : (100 : ℝ) ≤ Real.exp 5 := by
        have ha : (100 : ℝ) ≤ (271 / 100 : ℝ) ^ 5 := by norm_num
        have hb' : (271 / 100 : ℝ) ^ 5 < Real.exp 5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        linarith
      calc (100 : ℝ) ^ (K + L + S) ≤ (Real.exp 5) ^ (K + L + S) := pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp (((K + L + S : ℕ) : ℝ) * 5) := (Real.exp_nat_mul 5 _).symm
        _ ≤ Real.exp (10301 * (Q : ℝ)) := by
            apply Real.exp_le_exp.mpr; push_cast; rw [hK_r]; dsimp [L, S]; push_cast; linarith
    have happrox_lt :
        ‖(Den : ℂ) * ∑ k : Fin K, ∑ l : Fin L,
          (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast]
      have htri :
          ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s‖ ≤
          ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s‖ +
          ‖(∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s) -
           (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s)‖ := by
        have := norm_sub_le
          (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s)
          ((∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (θ : ℂ)) k.1 l.1 s) -
           (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s))
        simpa using this
      have hpart1 : Real.exp (-(155000 : ℝ) * (Q : ℝ)) * (100 : ℝ) ^ (K + L + S) ≤
          Real.exp (-(144699 : ℝ) * (Q : ℝ)) := by
        calc Real.exp (-(155000 : ℝ) * (Q : ℝ)) * (100 : ℝ) ^ (K + L + S)
            ≤ Real.exp (-(155000 : ℝ) * (Q : ℝ)) * Real.exp (10301 * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_left h100_KLS (Real.exp_pos _).le
          _ = Real.exp (-(144699 : ℝ) * (Q : ℝ)) := by rw [← Real.exp_add]; ring_nf
      have hpart2 : Real.exp (-(7998 * (10 : ℝ) ^ 6) * (Q : ℝ)) ≤
          Real.exp (-(144699 : ℝ) * (Q : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have hsum_le :
          ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s‖ ≤
            2 * Real.exp (-(144699 : ℝ) * (Q : ℝ)) := by
        linarith
      calc (Den : ℝ) *
            ‖∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s‖
          ≤ Real.exp (96001 * (Q : ℝ)) * (2 * Real.exp (-(144699 : ℝ) * (Q : ℝ))) :=
            mul_le_mul hDen_le_exp hsum_le (norm_nonneg _) (Real.exp_pos _).le
        _ = 2 * Real.exp (-(48698 : ℝ) * (Q : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ < 1 := by
            have h2 : (2 : ℝ) * Real.exp (-1) < 1 := by
              rw [Real.exp_neg]
              have he : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_271]
              have hinv : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
                rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
              linarith
            have hexp : Real.exp (-(48698 : ℝ) * (Q : ℝ)) ≤ Real.exp (-1) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith
    -- Since Den * approx is a Gaussian integer of norm < 1, it equals 0!
    have hgi : (Den : ℂ) *
        (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s) =
        ((∑ k : Fin K, ∑ l : Fin L, c (k, l) * U pt k l ⟨s, hs⟩ : ℤ) : ℂ) +
        ((∑ k : Fin K, ∑ l : Fin L, c (k, l) * V pt k l ⟨s, hs⟩ : ℤ) : ℂ) * Complex.I := by
      rw [Finset.mul_sum]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 := hUV pt k l ⟨s, hs⟩
      calc (Den : ℂ) * ((c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s)
          = (c (k, l) : ℂ) * ((Den : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s) := by ring
        _ = (c (k, l) : ℂ) * ((U pt k l ⟨s, hs⟩ : ℂ) + (V pt k l ⟨s, hs⟩ : ℂ) * Complex.I) := by rw [h1]
        _ = (c (k, l) : ℂ) * (U pt k l ⟨s, hs⟩ : ℂ) + (c (k, l) : ℂ) * (V pt k l ⟨s, hs⟩ : ℂ) * Complex.I := by ring
    rw [hgi] at happrox_lt
    have h0 := gauss_int_eq_zero_of_norm_lt_one happrox_lt
    rw [← hgi] at h0
    have hDen_ne : (Den : ℂ) ≠ 0 := by exact_mod_cast hDen_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left hDen_ne
  -- Iterate extrapolation until K <= card_disk(R_final)
  obtain ⟨R_final, hRf_card, hRf_van⟩ :=
    iter_extrap (K := K) (R₀ := R₀)
      (Pred := fun pt => ∀ s < S,
        ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * tauTaylor w b (zetaShift pt (r₀ : ℂ)) k.1 l.1 s = 0)
      (by omega) hstep hvan_R0
  -- Vandermonde + local uniformizer zero estimate contradicts c != 0
  exact hc_ne (zero_estimate hw1 hr₀_ne_c hRf_card h2L_le_S c hRf_van)

open Filter

theorem main : H1 → H2 → H3 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨N, hN⟩ := periodRatioGap h1 h2 h3
  let x := Real.pi / (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4))
  change Irrational x ∧ ¬ LiouvilleWith (8 * (10 : ℝ) ^ 9) x
  have hg : ∀ (p : ℤ) (q : ℕ), N ≤ q →
      1 / (q : ℝ) ^ (7999500000 : ℕ) ≤ |x - (p : ℝ) / (q : ℝ)| := hN
  constructor
  · rw [irrational_iff_ne_rational]
    intro a b hb he
    let k : ℕ := max 1 N
    let q : ℕ := k * b.natAbs
    let p : ℤ := (k : ℤ) * a * b.sign
    have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hbabs : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    have hq : 0 < q := Nat.mul_pos hk hbabs
    have hNq : N ≤ q := by
      change N ≤ k * b.natAbs
      exact (le_max_right 1 N).trans (Nat.le_mul_of_pos_right _ hbabs)
    have hpq : (p : ℝ) / (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      rw [div_eq_div_iff hq' hb']
      have hsign : (b.sign : ℝ) * (b : ℝ) = (b.natAbs : ℝ) := by
        simpa only [Int.cast_mul, Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self_eq_natAbs b)
      simp only [p, q, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      calc
        _ = (a : ℝ) * ((k : ℝ) * ((b.sign : ℝ) * (b : ℝ))) := by ring
        _ = _ := by rw [hsign]
    have hgap := hg p q hNq
    rw [hpq, ← he, sub_self, abs_zero] at hgap
    exact (not_le_of_gt (by positivity : 0 < 1 / (q : ℝ) ^ (7999500000 : ℕ))) hgap
  · intro h
    have hf := h.frequently_lt_rpow_neg
      (by norm_num : (7999500000 : ℝ) < 8 * (10 : ℝ) ^ 9)
    obtain ⟨q, hq, p, _, hp⟩ :=
      ((eventually_ge_atTop (max 1 N)).and_frequently hf).exists
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
    rw [show (7999500000 : ℝ) = ((7999500000 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hq0, Real.rpow_natCast, ← one_div] at hp
    exact (not_lt_of_ge (hg p q ((le_max_right 1 N).trans hq))) hp

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
