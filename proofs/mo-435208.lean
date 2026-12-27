import OMAStatements.S_mo_435208

/-
mo-435208 · https://mathoverflow.net/questions/435208
本题的前提与非 Wieferich 奇素数的无穷性矛盾。下文先证明所需的素数定理，
再用 Matsusaka 的行列式方法证明该无穷性。最后用 Nat.totient_prime
把指数 p - 1 改写成 Nat.totient p，并单独处理素数 2。

This file adapts and combines the following Apache-2.0 sources for Lean 4.33.1.
See LICENSE in the repository root.
* Henrik Bachmann, There are infinitely many non-Wolstenholme and non-Wieferich primes.
  https://github.com/henrik3141/NonWolstenholmeWieferichLean
  Lean formalization by Claude Opus 5.5, as credited by the original project.
  Only the Wieferich result and the shared lemmas it uses are retained.
* https://github.com/leanprover-community/mathlib4/tree/v4.36.0/Mathlib
  Excerpts adapted from SchwartzSpace/CompactSupport, WienerIkehara and WeakPNT,
  plus supporting lemmas from the following files.
Analysis/SumIntegralComparisons
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin H. Wilson, Alastair Irving
ContDiff/Basic
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
Integral/IntegralEqImproper
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
Manifold/PartitionOfUnity
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
Order/Chebyshev
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
SpecialFunctions/ImproperIntegrals
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
NumberTheory/Chebyshev
Copyright (c) 2025 Alastair Irving. All rights reserved.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/

section
open Real MeasureTheory Set Filter Function
open scoped ContDiff Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
lemma HasCompactSupport.exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact Finset.le_sup' A (by grind)

lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

theorem integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrableOn_comp_log_Ioi_zero (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (log x))).symm

open scoped Manifold
variable [FiniteDimensional ℝ E]
theorem exists_contDiff_support_eq_eq_one_iff {s t : Set E} (hs : IsOpen s) (ht : IsClosed t)
    (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using exists_contMDiff_support_eq_eq_one_iff (n := ⊤) (I := 𝓘(ℝ, E)) hs ht h

end
section
open Set MeasureTheory intervalIntegral

variable {x₀ : ℝ} {a b : ℕ} {f g : ℝ → ℝ}

private theorem intervalIntegrable_subset_of_integrableOn
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a)))
    (k : ℕ) (hk : k + 1 ≤ a) : IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le (by simp)]
  apply Icc_subset_Icc <;> simp [-Nat.cast_add, hk]

theorem AntitoneOn.sum_le_integral_of_integrableOn (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x :=
  have hii := intervalIntegrable_subset_of_integrableOn hfi
  calc
  _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
  _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have := hii _ hi
    rify at hi this ⊢
    exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _ ↦ by apply hf <;> grind
  _ = _ := by
    convert! sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]

end
namespace Finset
variable {f c g : ℕ → ℝ} {n : ℕ}
theorem sum_mul_le_sum_mul_of_sum_range_le
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by simpa [sub_nonneg] using hfc k hk

  simp_rw [← sub_mul, mul_comm (_ - _) (g _), ← smul_eq_mul,
    sum_range_by_parts g (fun i ↦ c i - f i) n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hg₀ (n - 1)) (hD n le_rfl))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (Nat.le_succ i)))
    (hD (i + 1) (by omega))
end Finset

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/

/-!
# Compactly supported functions are dense in Schwartz space

This file shows that the compactly supported Schwartz functions are dense in `𝓢(E, F)`, by
multiplying a Schwartz function by a rescaled smooth cutoff.

## Main statements

* `SchwartzMap.tendsto_smulLeftCLM_comp_smul`: if `φ` is smooth, compactly supported, and equal
  to `1` near the origin, then `(fun x ↦ φ (ε • x)) • f → f` in the Schwartz topology as `ε → 0`.
* `SchwartzMap.dense_hasCompactSupport`: compactly supported Schwartz functions are dense.
-/

noncomputable section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in
/-- Multiplying a Schwartz function `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to
`f` in each Schwartz seminorm as `ε → 0`, when `φ` is smooth, compactly supported, and equal to
`1` near the origin. -/
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := hφc.exists_bound_iteratedFDeriv hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in
/-- As `ε → 0`, multiplying `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to `f` in
the Schwartz topology, for any smooth, compactly supported `φ` equal to `1` near the origin. -/
theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

/-- Compactly supported Schwartz functions are dense in `𝓢(E, F)`. -/
theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap

end

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/

/-!
# The Wiener-Ikehara Tauberian theorem

Let `f : ℕ → ℝ` be non-negative with `∑ n ≤ x, f n ≪ x`, whose `L`-series `F` extends
continuously to `Re s ≥ 1` after subtracting `A / (s - 1)`.  Then
`∑ n < N, f n = A * N + o(N)`.

The classical theorem does not need the bound `∑ n ≤ x, f n ≪ x`, only the convergence of `F(s)`
for `Re s > 1` (which the bound implies); it is assumed here because it simplifies the proof.

## Main results

* `WienerIkehara.tendsto_sum_div`, `WienerIkehara.tendsto_sum_range_div`: the Wiener-Ikehara
Tauberian theorem, summing over reals `n ≤ x` and over naturals `n < N` respectively.
* `WienerIkehara.tendsto_sum_div_smooth`, `WienerIkehara.tendsto_sum_div_smooth_real`: versions
for smooth cutoffs.

## Proof outline

Writing `ψ̂` for the Fourier transform, the proof studies `S f A σ ψ̂ x`, the difference
between `∑' n, term f σ n * ψ̂ (log (n / x) / (2 * π))` and its polar counterpart.  Rewriting both
halves as Fourier integrals (`sum_term_mul_fourier_eq`, `integral_exp_mul_fourier_eq`) cancels the
pole and expresses `S` through `G` (`sum_term_mul_sub_mul_integral_eq`); letting `σ → 1`
and applying the Riemann-Lebesgue lemma gives `S f A 1 ψ̂ x → 0`, first for compactly supported
test functions (`tendsto_S_one_fourier_of_hasCompactSupport`) and then for all Schwartz
functions (`tendsto_S_one_fourier`).
Surjectivity of the Fourier transform on Schwartz space upgrades this to a smoothed form of the
theorem (`tendsto_sum_div_smooth_real`), and non-negativity of `f` together with a smooth Urysohn
lemma (`exists_cutoff`) replaces the smooth cutoff by the indicator of
an interval, whence the theorem (`tendsto_sum_div`).

This file is adapted from the `PrimeNumberTheoremAnd` project.
-/

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Topology ContDiff ComplexConjugate

namespace SchwartzMap

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

/-- In the arguments of this file, it is convenient to isolate a bespoke seminorm for
Schwartz functions that controls the decay of their Fourier transform. -/
private def Q : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

private lemma Q_nonneg : 0 ≤ ψ.Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

private lemma continuous_Q : Continuous Q :=
  (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp (by fun_prop)).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp (by fun_prop))

private lemma norm_fourier_le_Q_mul : ‖𝓕 ψ u‖ ≤ ψ.Q * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), Q]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

end SchwartzMap

namespace WienerIkehara

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

private abbrev c₀ := π⁻¹ * 2⁻¹

private def S₁ : ℂ := ∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * φ (c₀ * log (n / x))

private def S₂ : ℂ := A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ (c₀ * u)

/-- A key statistic in the Wiener--Ikehara analysis involving an exponent `σ`, a test
function `φ`, and a scale parameter `x`. -/
private def S : ℂ := S₁ f σ φ x - S₂ A σ φ x

private lemma S₂_one : S₂ A 1 φ x = A * ∫ u in Ici (-log x), φ (c₀ * u) := by
  simp [S₂]

/- The data and hypotheses for the Wiener-Ikehara theorem, supplied as individual hypotheses:
a nonnegative function `f` (`hpos`) obeying a Chebyshev-type bound with constant `C` (`bound`),
an asymptotic constant `A`, and a continuous extension `G` of `s ↦ LSeries f s - A / (s - 1)`
to `re s ≥ 1` (`hG`, `hG'`). -/
variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
private lemma C_nonneg : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
private lemma lSeriesSummable : LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hpos zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k), rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ .range (2 * n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hpos k
    _ ≤ _ := (bound (2 * n)).trans_eq (by push_cast; ring)

include hx in
private lemma fourierChar_neg_mul_log_div {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (𝐞 (-(c₀ * log (n / x) * t)) : ℂ) = x ^ (t * I) / n ^ (t * I) := by
  simp [fourierChar_apply, cpow_def_of_ne_zero, hx.ne', hn, ← Complex.exp_sub, log_div,
    ofReal_log, hx.le]
  congr
  field

include bound hpos hx hσ in
private lemma sum_term_mul_fourier_eq :
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using
          (lSeriesSummable bound hpos hσ).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp [*]
      rw [Circle.smul_def, fourierChar_neg_mul_log_div hx hn]
      simp [cpow_add, field, *]

include hx hσ in
private lemma mul_integral_exp_mul_fourierChar_eq (t : ℝ) :
    ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      x ^ (t * I) / (σ + t * I - 1) := by
  have : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr with u
    push_cast [fourierChar_apply, ← Complex.exp_add]
    congr 1
    field
  rw [this, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (mod_cast hx.ne')]
  push_cast
  ring_nf

include hx hσ in
private lemma integral_exp_mul_fourier_eq :
    S₂ A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    convert! exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ) using 1
    ext u; ring_nf
  rw [S₂, mul_assoc]; congr 1
  calc
  _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
      ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * (c₀ * u))) • ψ t := by
    simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
  _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
    congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
      (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
  _ = _ := by
    rw [← integral_const_mul]
    congr with t
    simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, mul_integral_exp_mul_fourierChar_eq hx hσ]
    ring

include hx in
private lemma continuous_cpow_mul_I : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

include bound hpos hG hG' hx in
/-- The main result of this section: an initial Fourier identity expressing a sum of
`f` as an error term of Fourier integral type. -/
private lemma sum_term_mul_sub_mul_integral_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {σ : ℝ} (hσ : 1 < σ) : S f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow := continuous_cpow_mul_I hx
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    hG.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [S, sum_term_mul_fourier_eq bound hpos ψ hx hσ, integral_exp_mul_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [hG' (hσt t)]
  ring

end FourierIdentities

section Weight

variable {a c t x : ℝ} {n : ℕ}

/-- A weight function appearing in the analysis. -/
private def w (t : ℝ) : ℝ := (t * (1 + (c₀ * log t) ^ 2))⁻¹

private lemma w_nonneg (ht : 0 ≤ t) : 0 ≤ w t := by rw [w]; positivity

private lemma hasDerivAt_w (ht : t ≠ 0) : HasDerivAt w
    (- (c₀ ^ 2 * (log t + 1) ^ 2 + (1 - c₀) * (1 + c₀)) * w t ^ 2) t := by
  have : HasDerivAt (fun t ↦ t * (1 + (c₀ * log t) ^ 2))
      (1 + 2 * c₀ ^ 2 * log t + (c₀ * log t) ^ 2) t := by
    convert! (hasDerivAt_id' t).mul ?_ (d' := 2 * c₀ ^ 2 * t⁻¹ * log t) using 1
    · grind
    convert! (((hasDerivAt_log ht).const_mul _).pow (f' := c₀ * t⁻¹) 2).const_add _ using 1
    ring
  unfold w
  convert! this.inv (by positivity) using 1
  grind

private lemma antitoneOn_w : AntitoneOn w (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_w (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_w (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < c₀ ^ 2 * (log x + 1) ^ 2 + (1 - c₀) * (1 + c₀) := by
    have : π⁻¹ ≤ 2⁻¹ := by simp [field, two_le_pi]
    positivity [(by nlinarith : 0 < 1 - π⁻¹ * 2⁻¹)]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

private lemma integrableOn_mul_w_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * w (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) : t⁻¹ • (a * c * (1 + (c₀ * (log t - log c)) ^ 2)⁻¹) = a * w (t / c)
      := by
    have : 0 < 1 + (c₀ * (log t - log c)) ^ 2 := by positivity
    simp [w, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    this measurableSet_Ioi

private lemma antitoneOn_inv_mul_w_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * w (t / x)) (Ioc 0 n) := by
  intro u ⟨_, _⟩ v ⟨_, _⟩ huv
  apply mul_le_mul le_rfl ?_ (w_nonneg (by positivity)) (by positivity)
  exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by grw [huv])

private lemma integrableOn_inv_mul_w_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * w (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_w_div (by positivity)) Icc_subset_Ici_self

private lemma inv_mul_w_div (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * w (t / x) = (t * (1 + (c₀ * log (t / x)) ^ 2))⁻¹ := by
  rw [w, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]

private lemma inv_mul_w_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * w (t / x) ≤ 1 := by
  rw [inv_mul_w_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

private lemma antitone_ite_w (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * w (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp hij]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_w_div_le_one hx.ne' (mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  · gcongr
    exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by gcongr)

end Weight

section LimitingFourierIdentity

private lemma tendsto_integral_mul_cpow_mul_I {ψ : ℝ → ℂ} :
    Tendsto (fun x : ℝ ↦ ∫ t, ψ t * x ^ (t * I)) atTop (𝓝 0) := by
  have : ∀ᶠ x : ℝ in atTop, ∫ t, ψ t * x ^ (t * I) = ∫ t, ψ t * exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx'
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx', mul_assoc]
  simp_rw [tendsto_congr' this]
  convert_to Tendsto (fun x ↦ 𝓕 ψ (-c₀ * log x)) atTop (𝓝 0)
  · ext; congr with _
    simp only [← ofReal_mul, mul_comm (ψ _), fourierChar, Circle.exp,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg]
    congr; field
  exact (zero_at_infty_fourier ψ).comp <| Tendsto.mono_right
    (tendsto_log_atTop.const_mul_atTop_of_neg (by simp [pi_pos])) atBot_le_cocompact

private abbrev C₀ := 1 + ∫ t in Ioi 0, w t

private lemma C₀_nonneg : 0 ≤ C₀ :=
  add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi (by grind [w_nonneg]))

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hΨ : HasCompactSupport Ψ) (hx : 1 ≤ x) (n : ℕ)

include hx in
private lemma sum_range_ite_w_le :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * w (i / x)) ≤ 1 + ∫ t in Ioi 0, w t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using C₀_nonneg
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * w (t / x) := by
      simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * w (t / x))
        (by simpa using antitoneOn_inv_mul_w_div hx₀)
        (by simpa using integrableOn_inv_mul_w_div hx₀)
    _ = ∫ t in 0..m / x, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div w hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, w t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (integrableOn_mul_w_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ w_nonneg ht.le)
        (Filter.Eventually.of_forall fun _ h ↦ Ioc_subset_Ioi_self h)

include bound hpos hx in
private lemma bound_sum_log_range :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + (c₀ * log (i / x)) ^ 2)⁻¹ ≤ C * C₀ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := C_nonneg bound hpos
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * w (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, w, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * w (i / x)) :=
      Finset.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (hpos _)] using bound k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (w_nonneg (by positivity))])
        ((antitone_ite_w hx₀).antitoneOn _)
    _ ≤ C * C₀ := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_w_le hx n

include bound hpos hx in
private lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹ := summable_of_sum_range_le
  (fun _ ↦ by positivity) (fun n ↦ by simpa using bound_sum_log_range bound hpos hx n)

private lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖(term f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ ≤
    Ψ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul (1 / (2 * π) * log (n / x)))
    (norm_nonneg (f n / n)) using 1
  · simp [term_of_ne_zero']
  · simp; grind

include bound hpos hx in
private theorem tendsto_S₁ : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range bound hpos hx).mul_left Ψ.Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      exact (continuous_const.div
        (Complex.continuous_ofReal.const_cpow (Or.inl (by exact_mod_cast hn)))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn)))).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
private theorem tendsto_S₂ : Tendsto (S₂ A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₂ A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ (c₀ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include hG hΨ hx in
private theorem tendsto_integral_G_mul :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * Ψ t * x ^ (t * I))) := by
  have hcpow := continuous_cpow_mul_I (zero_lt_one.trans_le hx)
  have hGc : Continuous fun p : ℝ × ℝ ↦ G (max p.1 1 + p.2 * I) :=
    hG.comp_continuous (by fun_prop) fun p ↦ by simp
  have hF : Continuous (uncurry fun σ t : ℝ ↦ G (max σ 1 + t * I) * Ψ t * x ^ (t * I)) :=
    (hGc.mul (Ψ.continuous.comp continuous_snd)).mul (hcpow.comp continuous_snd)
  have hI (σ : ℝ) : ∫ (t : ℝ) in tsupport Ψ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) =
      ∫ t : ℝ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
  have := (continuous_parametric_integral_of_continuous (μ := volume) hF hΨ).tendsto 1
  simp only [hI] at this
  simp only [max_self, ofReal_one] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

include bound hG hG' hpos hΨ in
private lemma tendsto_S_one_fourier_of_hasCompactSupport :
    Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  apply (tendsto_integral_mul_cpow_mul_I (ψ := fun t ↦ G (1 + t * I) * (Ψ t))).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [S]
  apply (tendsto_nhds_unique_of_eventuallyEq ((tendsto_S₁ bound hpos Ψ hx).sub (tendsto_S₂ Ψ hx))
    (tendsto_integral_G_mul hG Ψ hΨ hx) _).symm
  exact (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun σ hσ ↦
    sum_term_mul_sub_mul_integral_eq bound hG hG' hpos (by linarith) hΨ hσ))

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ φ φ' : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

private lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 Ψ (c₀ * u)‖ ≤ Ψ.Q * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ Ψ.Q * (1 + (c₀ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ Ψ.norm_fourier_le_Q_mul _)).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ mul_nonneg Ψ.Q_nonneg (by positivity)))

include bound hpos hx in
private lemma summable_term_mul : Summable fun n ↦ ‖(term (fun n : ℕ ↦ (f n : ℂ)) 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
/-- The map `φ ↦ S f A 1 (𝓕 φ) x` is linear in the test function. -/
private lemma S_one_sub : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have fourier_sub : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' := by
    rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg, sub_eq_add_neg]
  simp only [S, S₁, S₂_one, fourier_sub, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include bound hpos in
/-- `φ ↦ S f A 1 (𝓕 φ) x` is bounded by a multiple of the seminorm `φ.Q`, uniformly in `x ≥ 1`. -/
private lemma exists_norm_S_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖S f A 1 (𝓕 φ) x‖ ≤ φ.Q * K := by
  refine ⟨C * C₀ + |A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹, fun φ x hx ↦ ?_⟩
  have h₁ : ‖S₁ f 1 (𝓕 φ) x‖ ≤ φ.Q * (C * C₀) := by
    rw [S₁, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul bound hpos φ hx)).trans ?_
    calc
      _ ≤ ∑' n, φ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul bound hpos φ hx).tsum_mono
          ((summable_sum_log_range bound hpos hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range bound hpos hx)) φ.Q_nonneg
  have h₂ : ‖S₂ A 1 (𝓕 φ) x‖ ≤ φ.Q * (|A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹) := by
    simp only [S₂_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  rw [S]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (mul_add ..).symm)

include bound hG hG' hpos in
private lemma tendsto_S_one_fourier : Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_S_one_le (A := A) bound hpos
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | (Ψ - φ).Q * K < ε / 2}
    (isOpen_lt ((SchwartzMap.continuous_Q.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [Q] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_S_one_fourier_of_hasCompactSupport bound hG hG' hpos φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  calc
    _ = ‖S f A 1 (𝓕 (Ψ - φ)) x + S f A 1 (𝓕 φ) x‖ := by
      rw [S_one_sub bound hpos Ψ φ hx, sub_add_cancel]
    _ < _ := by grw [norm_add_le, hφ, hK (Ψ - φ) hx, hφQ]; grind

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hplus in
private lemma eventually_eq_zero_of_tsupport_subset : ∀ᶠ x in 𝓝 0, ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ lt_irrefl 0 <| mem_Ioi.mp (hplus h))

include hsupp hplus in
private theorem hasCompactSupport_comp_exp : HasCompactSupport (ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp ⊢
  exact ⟨tendsto_exp_atBot <| eventually_eq_zero_of_tsupport_subset hplus,
    tendsto_exp_atTop hsupp.2⟩

/-- If `ψ` vanishes near `0`, then eventually `∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y`. -/
private lemma eventually_setIntegral_Ioi_inv_eq (hψ : ∀ᶠ x in 𝓝 0, ψ x = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hψ
  filter_upwards [eventually_gt_atTop ε⁻¹] with x hx
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (inv_pos.mpr ((inv_pos.mpr hε).trans hx)).le) fun y ⟨hy, hy'⟩ ↦ h ?_).symm
  rw [Real.dist_eq, sub_zero, abs_of_pos hy]
  exact lt_of_le_of_lt (le_of_not_gt (show ¬x⁻¹ < y from hy')) (inv_lt_of_inv_lt₀ hε hx)

include hsmooth hsupp hplus in
/-- `y ↦ y * ψ y`, written in the variable `c₀ * log y`, is a Fourier transform. -/
private lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g (c₀ * log y) = y * ψ y := by
  let h x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := (contDiff_const.mul contDiff_id).exp
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    simpa using! (hasCompactSupport_comp_exp hsupp hplus).comp_smul two_pi_pos.ne' |>.mul_left
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, h]
  field_simp
  rw [exp_log hy]

include bound hG hG' hpos hsmooth hsupp hplus in
/-- A smoothed *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function with `∑ i < n, f i ≤ C * n` whose L-series has a simple pole at `s = 1` with residue `A`
and otherwise extends continuously to the closed half-plane `re s ≥ 1`, then `f` behaves like `A`
asymptotically with respect to smooth weights with compact support in `(0, ∞)`. -/
lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have h3 : ∀ᶠ x in atTop,
      S f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, eventually_setIntegral_Ioi_inv_eq
      (eventually_eq_zero_of_tsupport_subset hplus)] with x hx hint
    simp only [S, S₁, S₂_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(eventually_eq_zero_of_tsupport_subset hplus).self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_S_one_fourier bound hG hG' hpos g).congr' h3

include bound hG hG' hpos in
/-- A version of smoothed Wiener-Ikehara for real-valued cutoffs. -/
lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth bound hG hG' hpos
      (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
      (by rwa [tsupport, support_comp_eq]; simp))
  simp at this; norm_cast at this

end Smooth

/-- A smooth Urysohn lemma for cutoffs supported away from the
origin, additionally controlling the integral of the cutoff from above and below by the lengths of
`Ioo a d` and `Icc b c` respectively. -/
private lemma exists_cutoff {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      indicator (Icc b c) 1 ≤ ψ ∧ ψ ≤ indicator (Ioo a d) 1 ∧
      c - b ≤ ∫ y in Ioi 0, ψ y ∧ ∫ y in Ioi 0, ψ y ≤ d - a := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo hab hcd)
  have h5 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h3 ▸ Ioo_subset_Icc_self)
  have h6 := indicator_le' (fun x hx ↦ ((h4 x).mp hx).ge) fun x _ ↦ (h2 (mem_range_self x)).1
  have h7 : ψ ≤ indicator (Ioo a d) 1 := fun x ↦ le_indicator_apply
    (fun _ ↦ (h2 (mem_range_self x)).2) (fun hx ↦
      (notMem_support.mp (show x ∉ support ψ by rw [h3]; exact hx)).le)
  have h8 : tsupport ψ ⊆ Ioi 0 := by grind [tsupport, closure_Ioo]
  have h9 : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h5
  have h10 : ∫ y in Ioi 0, ψ y = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      notMem_support.1 fun h ↦ hx (h8 (subset_tsupport _ h))
  have h11 {s} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) : Integrable (indicator s (1 : ℝ → ℝ))
    := (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, h1, h5, h8, h6, h7, ?_, ?_⟩
  · rw [h10, ← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (h11 measurableSet_Icc (by simp)) h9 h6
  · rw [h10, ← volume_real_Ioo_of_le (by order), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono h9 (h11 measurableSet_Ioo (by simp)) h7

include hpos bound hG hG' in
private lemma A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, h1, h2, h3, h4, -, h6, -⟩ :=
    exists_cutoff one_pos one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (h4 y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hpos n) (hψ _)) hx

private lemma summable_mul {x : ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable fun n ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  simp only [HasFiniteSupport, support_mul]
  apply Finite.inter_of_right
  rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi ↦ by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

private lemma hasCompactSupport_indicator_Ico (u v : ℝ) :
    HasCompactSupport (indicator (Ico u v) (1 : ℝ → ℝ)) :=
  .of_support_subset_isCompact isCompact_Icc (support_indicator_subset.trans Ico_subset_Icc_self)

private lemma tsum_mul_indicator_Ico {N : ℕ} (hN : (0 : ℝ) < N) (u : ℝ) :
    ∑' n, f n * (indicator (Ico u 1) 1 (n / N)) = ∑ i ∈ .Ico ⌈u * N⌉₊ N, f i := by
  rw [tsum_eq_sum (s := .Ico ⌈u * N⌉₊ N)]
  · apply Finset.sum_congr rfl
    simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]
  · simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]

include bound hG hG' hpos in
private lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < _ := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0) (Ioi_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/3))).exists
  obtain ⟨ψ, h1, h2, h3, -, h5, _, -⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [A_nonneg bound hG hG' hpos])
    (a := c)), eventually_gt_atTop 0] with N hN1 _
  have : (0 : ℝ) < N := by norm_cast
  refine hN1.trans_le ?_
  simp only [comp_apply]
  grw [(h5.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico this, zero_mul, Nat.ceil_zero, Nat.Ico_zero_eq_range]
  exacts [hpos _, summable_mul h2 this, summable_mul (hasCompactSupport_indicator_Ico 0 1) this]

include bound hG hG' hpos in
private lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ < c := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0) (Iio_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, h1, h2, h3, h4, -, -, _⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by
    nlinarith [A_nonneg bound hG hG' hpos]
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN1 _ hN3
  have hN : (0 : ℝ) < N := by norm_cast
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, ← tsum_mul_indicator_Ico hN, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans h4) _, (by exact hN1 : (∑' n, f n * ψ (n / N)) / N < _),
    bound, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN3]
  · field_simp; grind
  · exact C_nonneg bound hpos
  · positivity
  exacts [hpos _, summable_mul (hasCompactSupport_indicator_Ico _ _) hN, summable_mul h2 hN]

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n < N`; see
`WienerIkehara.tendsto_sum_div` for the version summing over reals `n ≤ x`. -/
theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div bound hG hG' hpos,
    fun _ ↦ eventually_sum_range_div_lt bound hG hG' hpos⟩

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n ≤ x` for real `x`; see
`WienerIkehara.tendsto_sum_range_div` for the version summing over naturals `n < N`. -/
theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div bound hG hG' hpos).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · simpa only [add_div, one_div, add_zero] using
        (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara

end

section
open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter Chebyshev Real Finset Asymptotics
open scoped Topology
namespace Chebyshev
theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto (by simp)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  intro x
  simp only [id]
  by_cases h : x ≤ 0
  · simp [Real.sqrt_eq_zero_of_nonpos h]
  · have hx : 0 < x := by linarith
    field_simp
    exact (Real.sq_sqrt hx.le).symm
end Chebyshev

end

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/

section

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form, stated for a unit
`a` of `ZMod q`: the average of `residueClass a` over `[0, x]` tends to `(φ q)⁻¹`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    (fun N ↦ (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (fun s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form.  For `a` coprime
to `q`, the von Mangoldt function summed over `n ≤ x` with `n ≡ a [MOD q]` grows like
`x / φ q`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace Chebyshev

/-- **The prime number theorem, `ψ` form**: `ψ x / x → 1` as `x → ∞`, where
`ψ x = ∑ n ≤ x, Λ n` is the Chebyshev function `Chebyshev.psi`. -/
theorem tendsto_psi_div_atTop : Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1) := by
  simpa [Nat.modEq_one, totient_one, psi_eq_sum_Icc] using
    tendsto_sum_modEq_div_atTop (q := 1) (a := 0) (by simp)

/-- **The prime number theorem, `ψ` form**: `ψ x ∼ x`, where `ψ x = ∑ n ≤ x, Λ n` is the
Chebyshev function `Chebyshev.psi`. -/
theorem isEquivalent_psi_id : ψ ~[atTop] id := by
  rw [isEquivalent_iff_tendsto_one (by exact eventually_ne_atTop 0)]
  exact tendsto_psi_div_atTop.congr (by simp)

/-- **The prime number theorem, `θ` form**: `θ x / x → 1` as `x → ∞`, where
`θ x = ∑ p ≤ x, log p` (over primes `p`) is the Chebyshev function `Chebyshev.theta`. -/
theorem tendsto_theta_div_atTop : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1) := by
  simpa using (tendsto_psi_div_atTop.sub isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).congr
    fun x ↦ by grind [Pi.sub_apply]

/-- **The prime number theorem, `θ` form**: `θ x ~ x`, where `θ x = ∑ p ≤ x, log p` (over
primes `p`) is the Chebyshev function `Chebyshev.theta`. -/
theorem isEquivalent_theta_id : θ ~[atTop] id := by
  rw [isEquivalent_iff_tendsto_one (by exact eventually_ne_atTop 0)]
  exact tendsto_theta_div_atTop.congr (by simp)

end Chebyshev
end

/-! ## 非 Wieferich 素数的无穷性 -/

section
open Finset

namespace NonWolstenholme

section Gen
variable {R : Type*} [CommRing R]

/-- Coefficient of `(t+x)^{-k}` in `(t+x)^{-r} (t+y)^{-s}` for `d = y - x ≠ 0`. -/
noncomputable def coef (r s k : ℕ) (d : ℤ) : R :=
  (-1) ^ (r - k) * ((r + s - k - 1).choose (s - 1) : R) * Ring.inverse (d : R) ^ (r + s - k)

/-- Partial fractions of `(t+x)^{-r} (t+y)^{-s}`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def PF (f : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) : R :=
  if x = y then f x (r + s) else
    (∑ k ∈ Icc 1 r, coef r s k (y - x) * f x k) + ∑ k ∈ Icc 1 s, coef s r k (x - y) * f y k

/-- Partial fractions of `E_{a,r}(t) O_{b,s}(t)`, with `(t+u)^{-k}` replaced by `f u k`. -/
noncomputable def entry (f : ℤ → ℕ → R) (a r b s : ℕ) : R :=
  PF f a r b s + (-1) ^ r * PF f (-a) r b s - (-1) ^ s * PF f a r (-b) s
    - (-1) ^ (r + s) * PF f (-a) r (-b) s

end Gen

section Field
variable {F : Type*} [Field F]

/-- `E_{a,r}(t)`. -/
def Ef (a r : ℕ) (t : F) : F := (t + a)⁻¹ ^ r + (-1) ^ r * (t - a)⁻¹ ^ r
/-- `O_{a,r}(t)`. -/
def Of (a r : ℕ) (t : F) : F := (t + a)⁻¹ ^ r - (-1) ^ r * (t - a)⁻¹ ^ r

end Field

end NonWolstenholme

end

section
/-
Definitions for the second assertion of the Main Theorem of *There are infinitely many non-Wolstenholme and non-Wieferich primes*:
infinitely many primes `p` with `2^{p-1} ≢ 1 (mod p^2)`.

The variable is doubled: the poles `±a`, `a ∈ {1/2, 1, …, m}`, of the paper become the integers
`±j`, `1 ≤ j ≤ 2m`, and the integers `n` of the interval become `s = 2n`. This multiplies every row
and every column of the matrix of the paper by `2`.
-/

open Finset

namespace NonWolstenholme.Wieferich

section Gen
variable {R : Type*} [CommRing R]

/-- `∑_{i=1}^{n} g i`, with the usual convention `-∑_{i=n+1}^{0} g i` for `n < 0`. -/
noncomputable def rsum {M : Type*} [AddCommGroup M] (n : ℤ) (g : ℤ → M) : M :=
  ∑ i ∈ Ioc 0 n, g i - ∑ i ∈ Ioc n 0, g i

/-- The finite sums `D_{u,k}` of the paper in the doubled variable, at the point `z` (i.e. `s = 2z`). -/
noncomputable def Dd (z : R) (u : ℤ) (k : ℕ) : R :=
  if Even u then rsum (u / 2) (fun i => Ring.inverse (2 * z + 2 * i) ^ k)
  else Ring.inverse 2 * (rsum ((u - 1) / 2) (fun i => Ring.inverse (2 * z + 1 + 2 * i) ^ k)
      + rsum ((u + 1) / 2) (fun i => Ring.inverse (2 * z - 1 + 2 * i) ^ k))

/-- Selects the coefficients of the simple poles at odd integers (the half-integers of the paper). -/
def oddInd (u : ℤ) (k : ℕ) : R := if k = 1 ∧ Odd u then 1 else 0

/-- The matrix with entries `T_R(z) - T_R(w) + c ∑_{u odd} c_{u,1}`. -/
noncomputable def KL (m : ℕ) (z w c : R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R := fun i j =>
  entry (Dd z) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1 - entry (Dd w) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    + c * entry oddInd ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1

/-- The matrix `K_m` of the paper for the second assertion (up to the factor `2` on rows and columns). -/
noncomputable def K1 (m : ℕ) (z w : R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  KL m z w (Ring.inverse 4)

end Gen

/-- The rational matrix: `z = -1/4`, `w = -1/6`. -/
noncomputable abbrev K1q (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℚ := K1 m (-(4 : ℚ)⁻¹) (-(6 : ℚ)⁻¹)

section Field
variable {F : Type*} [Field F]

/-- `e_a(s) = 1/(s+a) - 1/(s-a)`. -/
def ef (a : ℕ) (s : F) : F := (s + a)⁻¹ - (s - a)⁻¹
/-- `o_a(s) = 1/(s+a) + 1/(s-a)`. -/
def of (a : ℕ) (s : F) : F := (s + a)⁻¹ + (s - a)⁻¹

/-- `∑_{g<n≤h} e_i(2n) o_j(2n)`. -/
def Gram1 (m g h : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) F := fun i j =>
  ∑ n ∈ Ioc g h, ef ((i : ℕ) + 1) (2 * (n : F)) * of ((j : ℕ) + 1) (2 * (n : F))

/-- `∑_{g<n≤h} (½(1/(2n+1) + 1/(2n-1)) - 1/(2n))`, i.e. `(A_h - A_g)/2` in the paper. -/
def Lsum (g h : ℕ) : F :=
  ∑ n ∈ Ioc g h, ((2 : F)⁻¹ * (((2 * n + 1 : ℕ) : F)⁻¹ + ((2 * n - 1 : ℕ) : F)⁻¹) - ((2 * n : ℕ) : F)⁻¹)

end Field

/-- `p` is a Wieferich prime to base `2`. -/
def IsWief (p : ℕ) : Prop := p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- The `p`-adic cost of the denominator of `det K1q m`. -/
def denBound1 (m p : ℕ) : ℕ :=
  if p = 2 then 4 * m * (Nat.log 2 (6 * m + 12) + 1)
  else if p ≤ 2 * m then 4 * m * Nat.log p (6 * m + 12)
  else 2 * ((Icc 1 (2 * m)).filter
    (fun j => p ≤ 2 * m + j ∨ (Even j ∧ p ≤ 3 * j + 1) ∨ (Odd j ∧ p ≤ 2 * j + 3))).card

end NonWolstenholme.Wieferich

end

section
open Finset

namespace NonWolstenholme

section Gen
variable {R : Type*} [CommRing R]

lemma inverse_neg' (u : R) : Ring.inverse (-u) = -Ring.inverse u := by
  by_cases hu : IsUnit u
  · have hu' : IsUnit (-u) := (IsUnit.neg_iff u).2 hu
    calc Ring.inverse (-u) = Ring.inverse (-u) * ((-u) * (-Ring.inverse u)) := by
          rw [neg_mul_neg, Ring.mul_inverse_cancel u hu, mul_one]
      _ = (Ring.inverse (-u) * (-u)) * (-Ring.inverse u) := by ring
      _ = -Ring.inverse u := by rw [Ring.inverse_mul_cancel _ hu', one_mul]
  · have hu' : ¬ IsUnit (-u) := fun h => hu ((IsUnit.neg_iff u).1 h)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', neg_zero]

lemma inverse_neg_pow (u : R) (k : ℕ) :
    Ring.inverse (-u) ^ k = (-1) ^ k * Ring.inverse u ^ k := by
  rw [inverse_neg', neg_pow]

lemma coef_neg (r s k : ℕ) (d : ℤ) :
    (coef r s k (-d) : R) = (-1) ^ (r + s - k) * coef r s k d := by
  simp only [coef, Int.cast_neg, inverse_neg_pow]; ring

lemma PF_reflect (g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => (-1) ^ (k + 1) * g (-u) k) x r y s
      = (-1) ^ (r + s + 1) * PF g (-x) r (-y) s := by
  by_cases hxy : x = y
  · subst hxy; simp [PF]
  · have hxy' : ¬ (-x = -y) := by omega
    simp only [PF, hxy, hxy', ite_false, mul_add, mul_sum]
    have e1 : -y - -x = -(y - x) := by ring
    have e2 : -x - -y = -(x - y) := by ring
    rw [e1, e2]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ r := (mem_Icc.1 hk).2
      obtain ⟨e, he⟩ : ∃ e, r + s = k + e := ⟨r + s - k, by omega⟩
      rw [coef_neg, show r + s - k = e by omega, he]
      have : ((-1 : R) ^ e) * (-1) ^ e = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-(-1 : R) ^ (k + 1) * coef r s k (y - x) * g (-x) k) * this
    · refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ s := (mem_Icc.1 hk).2
      obtain ⟨e, he⟩ : ∃ e, s + r = k + e := ⟨s + r - k, by omega⟩
      rw [coef_neg, show s + r - k = e by omega, show r + s = k + e by omega]
      have : ((-1 : R) ^ e) * (-1) ^ e = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-(-1 : R) ^ (k + 1) * coef s r k (x - y) * g (-y) k) * this

lemma PF_sub (f g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => f u k - g u k) x r y s = PF f x r y s - PF g x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_sub, sum_sub_distrib]; ring

lemma entry_sub (f g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => f u k - g u k) a r b s = entry f a r b s - entry g a r b s := by
  simp only [entry, PF_sub]; ring

lemma entry_reflect (g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => (-1) ^ (k + 1) * g (-u) k) a r b s = entry g a r b s := by
  rw [entry, entry]
  simp only [PF_reflect, neg_neg]
  simp only [pow_add, pow_one]
  rcases neg_one_pow_eq_or R r with hr | hr <;> rcases neg_one_pow_eq_or R s with hs | hs <;>
    rw [hr, hs] <;> ring

lemma PF_add (f g : ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => f u k + g u k) x r y s = PF f x r y s + PF g x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_add, sum_add_distrib]; ring

lemma entry_add (f g : ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => f u k + g u k) a r b s = entry f a r b s + entry g a r b s := by
  simp only [entry, PF_add]; ring

lemma PF_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℕ → R) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ) :
    PF (fun u k => ∑ n ∈ S, f n u k) x r y s = ∑ n ∈ S, PF (f n) x r y s := by
  unfold PF; split_ifs
  · rfl
  · simp only [mul_sum, sum_add_distrib]
    congr 1 <;> exact sum_comm

lemma entry_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℕ → R) (a r b s : ℕ) :
    entry (fun u k => ∑ n ∈ S, f n u k) a r b s = ∑ n ∈ S, entry (f n) a r b s := by
  simp only [entry, PF_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]

end Gen

section Field
variable {F : Type*} [Field F]

lemma PF_inv (t : F) (x y : ℤ) (r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (hx : t + x ≠ 0) (hy : t + y ≠ 0) (hxy : x ≠ y → (y : F) - x ≠ 0) :
    PF (fun u k => (t + u)⁻¹ ^ k) x r y s = (t + x)⁻¹ ^ r * (t + y)⁻¹ ^ s := by
  unfold PF
  split_ifs with h
  · subst h; exact pow_add _ _ _
  · have hd := hxy h
    have hd' : (x : F) - y ≠ 0 := fun h' => hd (by linear_combination -h')
    have I2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [coef, Ring.inverse_eq_inv', I2] <;> field_simp <;> ring

lemma EO_entry (t : F) (a b r s : ℕ) (hr : r = 1 ∨ r = 2) (hs : s = 1 ∨ s = 2)
    (h1 : t + a ≠ 0) (h2 : t - a ≠ 0) (h3 : t + b ≠ 0) (h4 : t - b ≠ 0)
    (hd1 : a ≠ b → (b : F) - a ≠ 0) (hd2 : (b : F) + a ≠ 0) :
    Ef a r t * Of b s t = entry (fun u k => (t + u)⁻¹ ^ k) a r b s := by
  have h1' : t + ((a : ℤ) : F) ≠ 0 := by simpa using h1
  have h2' : t + ((-(a : ℤ) : ℤ) : F) ≠ 0 := by simpa [sub_eq_add_neg] using h2
  have h3' : t + ((b : ℤ) : F) ≠ 0 := by simpa using h3
  have h4' : t + ((-(b : ℤ) : ℤ) : F) ≠ 0 := by simpa [sub_eq_add_neg] using h4
  unfold entry
  rw [PF_inv t _ _ r s hr hs h1' h3', PF_inv t _ _ r s hr hs h2' h3',
    PF_inv t _ _ r s hr hs h1' h4', PF_inv t _ _ r s hr hs h2' h4']
  · simp only [Ef, Of]; push_cast; ring
  · intro h; push_cast; intro h'
    exact hd1 (by intro e; apply h; rw [e]) (by linear_combination -h')
  · intro _; push_cast; intro h'; exact hd2 (by linear_combination -h')
  · intro _; push_cast; intro h'; exact hd2 (by linear_combination h')
  · intro h; push_cast; intro h'
    exact hd1 (by intro e; apply h; rw [e]) (by linear_combination h')

lemma intCast_ne_zero_of (N : ℕ) (hF : ∀ n : ℕ, 0 < n → n ≤ N → (n : F) ≠ 0) (x : ℤ) (hx : x ≠ 0)
    (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) : (x : F) ≠ 0 := by
  rcases le_or_gt 0 x with h | h
  · have := hF x.toNat (by omega) (by omega)
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg h] at this
  · have := hF (-x).toNat (by omega) (by omega)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg] at this
    exact fun h' => this (by rw [h', neg_zero])

end Field

end NonWolstenholme

end

section
open Finset

namespace NonWolstenholme

variable (p : ℕ) [hp : Fact p.Prime]

/-- The rationals whose denominator is prime to `p`. -/
def Zp : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.one_lt.ne'
  add_mem' {a b} ha hb := fun h =>
    ((Nat.Prime.dvd_mul hp.out).1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.one_lt.ne'
  neg_mem' {a} ha := by simpa using ha

theorem mem_Zp {q : ℚ} : q ∈ Zp p ↔ ¬ p ∣ q.den := Iff.rfl

theorem den_ne_zero_of_mem {q : ℚ} (h : q ∈ Zp p) : ((q.den : ℕ) : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- Reduction modulo `p`. -/
noncomputable def red : Zp p →+* ZMod p where
  toFun q := ((q : ℚ) : ZMod p)
  map_one' := by simp
  map_mul' a b := Rat.cast_mul_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)
  map_zero' := by simp
  map_add' a b := Rat.cast_add_of_ne_zero (den_ne_zero_of_mem p a.2) (den_ne_zero_of_mem p b.2)

theorem padicNorm_den_pos (q : ℚ) : 0 < padicNorm p (q.den : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rcases (padicNorm.nonneg (p := p) (q.den : ℚ)).eq_or_lt with h | h
  · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h.symm) hden
  · exact h

theorem mem_Zp_iff_padicNorm {q : ℚ} : q ∈ Zp p ↔ padicNorm p q ≤ 1 := by
  rw [mem_Zp, ← Rat.num_div_den q, padicNorm.div, Rat.num_div_den q]
  constructor
  · intro h
    rw [(padicNorm.nat_eq_one_iff (p := p) q.den).2 h, div_one]
    exact padicNorm.of_int _
  · intro h hd
    have h1 : padicNorm p (q.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff q.den).2 hd
    have h2 : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hd
      rw [q.reduced] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    have h3 := (padicNorm.int_eq_one_iff (p := p) q.num).2 h2
    rw [h3, div_le_one (padicNorm_den_pos p q)] at h
    linarith

/-- An element of `ℤ_(p)` reducing to zero has norm at most `1/p`. -/
theorem padicNorm_le_of_red_eq_zero {q : Zp p} (h : red p q = 0) :
    padicNorm p (q : ℚ) ≤ (p : ℚ)⁻¹ := by
  have hq : ((q : ℚ) : ZMod p) = 0 := h
  have hd := den_ne_zero_of_mem p q.2
  rw [Rat.cast_def, div_eq_zero_iff] at hq
  have hn : ((q : ℚ).num : ZMod p) = 0 := hq.resolve_right hd
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have h1 : padicNorm p ((q : ℚ).num : ℚ) ≤ (p : ℚ) ^ (-(1 : ℕ) : ℤ) :=
    padicNorm.dvd_iff_norm_le.1 (by simpa using hn)
  have h2 : padicNorm p (((q : ℚ).den : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (fun h' => hd (by rwa [ZMod.natCast_eq_zero_iff]))
  rw [← Rat.num_div_den (q : ℚ), padicNorm.div, h2, div_one]
  simpa using h1

variable {p}

section Nat
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_ringInverse {u : R} (hu : IsUnit u) : f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit, show f v = ((Units.map f.toMonoidHom v : Sˣ) : S) from rfl,
    Ring.inverse_unit]
  rfl

theorem coef_map (r s k : ℕ) {d : ℤ} (hd : IsUnit (d : R)) :
    f (coef r s k d) = coef r s k d := by
  simp only [coef, map_mul, map_pow, map_neg, map_one, map_natCast,
    map_ringInverse f hd, map_intCast]

theorem PF_map (g : ℤ → ℕ → R) (g' : ℤ → ℕ → S) (x : ℤ) (r : ℕ) (y : ℤ) (s : ℕ)
    (hd : x ≠ y → IsUnit (((y - x : ℤ)) : R))
    (hx : ∀ k, f (g x k) = g' x k) (hy : ∀ k, f (g y k) = g' y k) :
    f (PF g x r y s) = PF g' x r y s := by
  unfold PF
  split_ifs with h
  · exact hx _
  · have h1 := hd h
    have h2 : IsUnit (((x - y : ℤ)) : R) := by
      have : (((x - y : ℤ)) : R) = -(((y - x : ℤ)) : R) := by push_cast; ring
      rw [this]; exact h1.neg
    simp only [map_add, map_sum, map_mul, coef_map f _ _ _ h1, coef_map f _ _ _ h2, hx, hy]

end Nat

/-- The point `-1/6` in `ℤ_(p)`. -/
noncomputable def z6 : Zp p := -Ring.inverse 6

theorem coe_zp_natCast (n : ℕ) : ((n : Zp p) : ℚ) = n := by simp

theorem isUnit_of_padicNorm_eq_one (q : Zp p) (h : padicNorm p (q : ℚ) = 1) : IsUnit q := by
  have hq : (q : ℚ) ≠ 0 := by
    intro h0
    rw [h0, padicNorm.zero] at h
    exact zero_ne_one h
  have hinv : (q : ℚ)⁻¹ ∈ Zp p := (mem_Zp_iff_padicNorm p).2 (by
    rw [inv_eq_one_div, padicNorm.div, padicNorm.one, h]; norm_num)
  exact ⟨⟨q, ⟨_, hinv⟩, Subtype.ext (by simp [hq]), Subtype.ext (by simp [hq])⟩, rfl⟩

theorem isUnit_natCast_zp (n : ℕ) (h0 : 0 < n) (hn : n < p) : IsUnit (n : Zp p) := by
  apply isUnit_of_padicNorm_eq_one
  rw [coe_zp_natCast, padicNorm.nat_eq_one_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem coe_z6 (h6 : 6 < p) : ((z6 (p := p) : Zp p) : ℚ) = -(6 : ℚ)⁻¹ := by
  have hu : IsUnit (6 : Zp p) := by
    simpa using isUnit_natCast_zp (p := p) 6 (by norm_num) h6
  have := map_ringInverse (Zp p).subtype hu
  simp only [Subring.coe_subtype] at this
  have h6' : ((6 : Zp p) : ℚ) = 6 := by simpa using coe_zp_natCast (p := p) 6
  rw [z6, Subring.coe_neg, this, h6', Ring.inverse_eq_inv']

end NonWolstenholme

end

section
/-
If the reduction of a matrix over `ℤ_(p)` factors through `L` dimensions, its determinant is
divisible by `p^{n-L}`.
-/

open Finset

namespace NonWolstenholme

section Aux
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicNorm_coe_le_one (q : Zp p) : padicNorm p (q : ℚ) ≤ 1 :=
  (mem_Zp_iff_padicNorm p).1 q.2

theorem padicNorm_eq_one_of_red_ne_zero {q : Zp p} (h : red p q ≠ 0) :
    padicNorm p (q : ℚ) = 1 := by
  have hq : ((q : ℚ) : ZMod p) ≠ 0 := h
  have hd := den_ne_zero_of_mem p q.2
  rw [Rat.cast_def] at hq
  have hn : ((q : ℚ).num : ZMod p) ≠ 0 := fun h0 => hq (by rw [h0, zero_div])
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  have h1 : padicNorm p ((q : ℚ).num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hn
  have h2 : padicNorm p (((q : ℚ).den : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 (fun h' => hd (by rwa [ZMod.natCast_eq_zero_iff]))
  rw [← Rat.num_div_den (q : ℚ), padicNorm.div, h1, h2, div_one]

theorem padicNorm_prod {α : Type*} (s : Finset α) (F : α → ℚ) :
    padicNorm p (∏ i ∈ s, F i) = ∏ i ∈ s, padicNorm p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, padicNorm.mul, ih]

theorem padicNorm_det_le_of_rows {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (Zp p))
    (Z : Finset n) (hZ : ∀ i ∈ Z, ∀ j, padicNorm p (M i j : ℚ) ≤ (p : ℚ)⁻¹) :
    padicNorm p (M.det : ℚ) ≤ (p : ℚ)⁻¹ ^ Z.card := by
  have hdet : ((M.det : Zp p) : ℚ) = (M.map (Zp p).subtype).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hp0 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
  rw [hdet, Matrix.det_apply']
  refine padicNorm.sum_le' (fun σ _ => ?_) (pow_nonneg hp0 _)
  rw [padicNorm.mul]
  have hs : padicNorm p (((Equiv.Perm.sign σ : ℤ) : ℚ)) ≤ 1 := padicNorm.of_int _
  have hprod : padicNorm p (∏ i, (M.map (Zp p).subtype) (σ i) i) ≤ (p : ℚ)⁻¹ ^ Z.card := by
    rw [padicNorm_prod]
    calc ∏ i, padicNorm p ((M.map (Zp p).subtype) (σ i) i)
        ≤ ∏ i, (fun k => if k ∈ Z then (p : ℚ)⁻¹ else 1) (σ i) := by
          apply Finset.prod_le_prod (fun i _ => padicNorm.nonneg _)
          intro i _
          simp only [Matrix.map_apply, Subring.coe_subtype]
          split_ifs with h
          · exact hZ _ h _
          · exact padicNorm_coe_le_one _
      _ = ∏ k, (if k ∈ Z then (p : ℚ)⁻¹ else 1) :=
          Equiv.prod_comp σ (fun k => if k ∈ Z then (p : ℚ)⁻¹ else 1)
      _ = (p : ℚ)⁻¹ ^ Z.card := by rw [Finset.prod_ite_mem]; simp
  calc _ ≤ 1 * ((p : ℚ)⁻¹ ^ Z.card) := mul_le_mul hs hprod (padicNorm.nonneg _) zero_le_one
    _ = _ := one_mul _

end Aux

theorem padicNorm_det_le_of_red (p : ℕ) [Fact p.Prime] {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (A : Matrix n n (Zp p)) (U : Matrix n ι (ZMod p)) (V : Matrix ι n (ZMod p))
    (h : A.map (red p) = U * V) :
    padicNorm p (A.det : ℚ) ≤ (p : ℚ) ^ ((Fintype.card ι : ℤ) - Fintype.card n) := by
  classical
  let L : ZMod p → Zp p := fun x => ((x.val : ℕ) : Zp p)
  have hL : ∀ x, red p (L x) = x := fun x => by simp [L]
  obtain ⟨l, l', D, hD⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal (A.map (red p))
  set Pb := (l.map Matrix.TransvectionStruct.toMatrix).prod with hPb
  set Qb := (l'.map Matrix.TransvectionStruct.toMatrix).prod with hQb
  let P : Matrix n n (Zp p) := Pb.map L
  let Q : Matrix n n (Zp p) := Qb.map L
  have hPr : P.map (red p) = Pb := by ext i j; simp [P, hL]
  have hQr : Q.map (red p) = Qb := by ext i j; simp [Q, hL]
  have hdPb : Pb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l
  have hdQb : Qb.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod l'
  have hdetP : padicNorm p (P.det : ℚ) = 1 := by
    apply padicNorm_eq_one_of_red_ne_zero
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hPr, hdPb]
    exact one_ne_zero
  have hdetQ : padicNorm p (Q.det : ℚ) = 1 := by
    apply padicNorm_eq_one_of_red_ne_zero
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hQr, hdQb]
    exact one_ne_zero
  let M := P * A * Q
  have hMr : M.map (red p) = Matrix.diagonal D := by
    simp only [M, Matrix.map_mul, hPr, hQr, hD]
  have hrank : (Finset.univ.filter (fun i => D i ≠ 0)).card ≤ Fintype.card ι := by
    have h1 : (Matrix.diagonal D).rank = Fintype.card {i // D i ≠ 0} := Matrix.rank_diagonal D
    have h2 : (Matrix.diagonal D).rank = (A.map (red p)).rank := by
      rw [← hD, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [hdQb]; exact isUnit_one),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hdPb]; exact isUnit_one)]
    have h3 : (A.map (red p)).rank ≤ Fintype.card ι := by
      rw [h]; exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
    rw [Fintype.card_subtype] at h1
    omega
  set Z := Finset.univ.filter (fun i => D i = 0) with hZdef
  have hZc : Fintype.card n ≤ Z.card + Fintype.card ι := by
    have e : Finset.univ.filter (fun i => D i ≠ 0) = Zᶜ := by
      ext i; simp [hZdef]
    rw [e, Finset.card_compl] at hrank
    have := Finset.card_le_univ Z
    omega
  have hZ : ∀ i ∈ Z, ∀ j, padicNorm p (M i j : ℚ) ≤ (p : ℚ)⁻¹ := by
    intro i hi j
    apply padicNorm_le_of_red_eq_zero
    have := congrFun (congrFun hMr i) j
    simp only [Matrix.map_apply] at this
    rw [this, Matrix.diagonal_apply]
    rw [hZdef, Finset.mem_filter] at hi
    split_ifs with hij
    · subst hij; exact hi.2
    · rfl
  have hMdet := padicNorm_det_le_of_rows M Z hZ
  have hdetM : ((M.det : Zp p) : ℚ) = (P.det : ℚ) * A.det * Q.det := by
    simp only [M, Matrix.det_mul, Subring.coe_mul]
  rw [hdetM, padicNorm.mul, padicNorm.mul, hdetP, hdetQ, one_mul, mul_one] at hMdet
  refine hMdet.trans ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  omega

end NonWolstenholme

end

section
open Finset

namespace NonWolstenholme

section Helpers

lemma natCast_ne_zero_of_lt {q : ℕ} {x : ℕ} (h0 : 0 < x) (h : x < q) : (x : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

lemma eq_of_sq_eq {q : ℕ} [Fact q.Prime] {x y : ℕ} (hx : x < q) (hy : y < q) (h0 : 0 < x + y)
    (hxy : x + y < q) (h : (x : ZMod q) ^ 2 = (y : ZMod q) ^ 2) : x = y := by
  have : ((x : ZMod q) - y) * ((x + y : ℕ) : ZMod q) = 0 := by
    push_cast; linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  · exact absurd h1 (natCast_ne_zero_of_lt h0 hxy)

end Helpers

end NonWolstenholme

end

section
open Finset

namespace NonWolstenholme

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma pn_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    padicNorm p (∏ i ∈ s, f i) = ∏ i ∈ s, padicNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, padicNorm.mul, ih]

lemma pn_pow (q : ℚ) (n : ℕ) : padicNorm p (q ^ n) = padicNorm p q ^ n := by
  simpa using pn_prod (p := p) (range n) (fun _ => q)

omit hp in
lemma pn_neg_one_pow (n : ℕ) : padicNorm p ((-1 : ℚ) ^ n) = 1 := by
  rcases neg_one_pow_eq_or ℚ n with h | h <;> simp [h]

lemma pn_det_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ) (u : n → ℕ)
    (h : ∀ i j, padicNorm p (A i j) ≤ (p : ℚ) ^ (u i + u j)) :
    padicNorm p A.det ≤ (p : ℚ) ^ (2 * ∑ i, u i) := by
  rw [Matrix.det_apply]
  refine padicNorm.sum_le' (fun σ _ => ?_) (by positivity)
  have hs : padicNorm p ((Equiv.Perm.sign σ) • ∏ i, A (σ i) i) = padicNorm p (∏ i, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1, padicNorm.neg]
  rw [hs, pn_prod]
  calc ∏ i, padicNorm p (A (σ i) i) ≤ ∏ i, (p : ℚ) ^ (u (σ i) + u i) :=
        prod_le_prod (fun i _ => padicNorm.nonneg _) (fun i _ => h _ _)
    _ = (p : ℚ) ^ (2 * ∑ i, u i) := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, Equiv.sum_comp σ u, two_mul]

lemma pn_inv_int_le (d : ℤ) (c : ℕ) (hd : d ≠ 0) (hlt : d.natAbs < p ^ (c + 1)) :
    padicNorm p ((d : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
  have hp1 : 1 < p := hp.out.one_lt
  have key : ∀ n : ℕ, 0 < n → n < p ^ (c + 1) → padicNorm p ((n : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
    intro n hn hnl
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [padicNorm.eq_zpow_of_nonzero (inv_ne_zero hn0), padicValRat.inv, neg_neg,
      padicValRat.of_nat, padicValNat_def' hp.out.ne_one hn.ne']
    have hv : multiplicity p n ≤ c := by
      have h1 : p ^ multiplicity p n ≤ n := Nat.le_of_dvd hn (pow_multiplicity_dvd p n)
      have h2 : p ^ multiplicity p n < p ^ (c + 1) := lt_of_le_of_lt h1 hnl
      have := (Nat.pow_lt_pow_iff_right (by omega)).1 h2
      omega
    rw [zpow_natCast]
    exact pow_le_pow_right₀ (by exact_mod_cast hp1.le) hv
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simp only [Int.natAbs_natCast] at hlt
    have hn : 0 < n := by omega
    simpa only [Int.cast_natCast] using key n hn hlt
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hlt
    have hn : 0 < n := by omega
    simpa only [Int.cast_neg, Int.cast_natCast, inv_neg, padicNorm.neg] using key n hn hlt

end Padic

section Padic2
variable {p : ℕ} [hp : Fact p.Prime]

lemma pn_pow_le (q : ℚ) (k c : ℕ) (h : padicNorm p q ≤ (p : ℚ) ^ c) :
    padicNorm p (q ^ k) ≤ (p : ℚ) ^ (k * c) := by
  rw [pn_pow, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (padicNorm.nonneg _) h _

lemma pn_PF_le (f : ℤ → ℕ → ℚ) (x y : ℤ) (r s : ℕ) (N : ℚ) (hN : 0 ≤ N)
    (h0 : x = y → padicNorm p (f x (r + s)) ≤ N)
    (h1 : x ≠ y → ∀ k ∈ Icc 1 r, padicNorm p (coef r s k (y - x) * f x k) ≤ N)
    (h2 : x ≠ y → ∀ k ∈ Icc 1 s, padicNorm p (coef s r k (x - y) * f y k) ≤ N) :
    padicNorm p (PF f x r y s) ≤ N := by
  unfold PF
  split_ifs with hxy
  · exact h0 hxy
  · exact le_trans padicNorm.nonarchimedean
      (max_le (padicNorm.sum_le' (h1 hxy) hN) (padicNorm.sum_le' (h2 hxy) hN))

lemma pn_entry_le (f : ℤ → ℕ → ℚ) (a r b s : ℕ) (N : ℚ)
    (h : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → padicNorm p (PF f x r y s) ≤ N) :
    padicNorm p (entry f a r b s) ≤ N := by
  unfold entry
  have e1 := h a b (Or.inl rfl) (Or.inl rfl)
  have e2 := h (-a) b (Or.inr rfl) (Or.inl rfl)
  have e3 := h a (-b) (Or.inl rfl) (Or.inr rfl)
  have e4 := h (-a) (-b) (Or.inr rfl) (Or.inr rfl)
  refine le_trans padicNorm.sub (max_le (le_trans padicNorm.sub (max_le
    (le_trans padicNorm.nonarchimedean (max_le e1 ?_)) ?_)) ?_)
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e2
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e3
  · rw [padicNorm.mul, pn_neg_one_pow, one_mul]; exact e4

end Padic2

lemma abs_inv_int_le (d : ℤ) : |(d : ℚ)⁻¹| ≤ 1 := by
  rcases eq_or_ne d 0 with h | h
  · simp [h]
  · rw [abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs h

lemma abs_four_le (A B C D : ℚ) : |A + B - C - D| ≤ |A| + |B| + |C| + |D| := by
  have h1 := abs_sub A B
  have h2 := abs_sub (A + B - C) D
  have h3 := abs_sub (A + B) C
  have h4 := abs_add_le A B
  linarith

lemma abs_sign_mul (n : ℕ) (q : ℚ) : |(-1 : ℚ) ^ n * q| = |q| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma abs_entry_le (f : ℤ → ℕ → ℚ) (a r b s : ℕ) (N : ℚ)
    (h : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → |PF f x r y s| ≤ N) :
    |entry f a r b s| ≤ 4 * N := by
  have e1 := h a b (Or.inl rfl) (Or.inl rfl)
  have e2 := h (-a) b (Or.inr rfl) (Or.inl rfl)
  have e3 := h a (-b) (Or.inl rfl) (Or.inr rfl)
  have e4 := h (-a) (-b) (Or.inr rfl) (Or.inr rfl)
  have := abs_four_le (PF f a r b s) ((-1 : ℚ) ^ r * PF f (-a) r b s)
    ((-1 : ℚ) ^ s * PF f a r (-b) s) ((-1 : ℚ) ^ (r + s) * PF f (-a) r (-b) s)
  rw [abs_sign_mul, abs_sign_mul, abs_sign_mul] at this
  unfold entry
  linarith

end NonWolstenholme

end

section
open Finset

namespace NonWolstenholme

/-- If `‖Δ‖_p ≤ p^{-d_p}` on a set `S` of primes and `‖Δ‖_p ≤ p^{b_p}` for all primes,
with `b_p = 0` outside `T`, then `∑_S d_p log p ≤ log |Δ| + ∑_T b_p log p`. -/
theorem log_bound (Δ : ℚ) (hΔ : Δ ≠ 0) (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (d b : ℕ → ℕ)
    (hd : ∀ p ∈ S, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (-(d p : ℤ)))
    (hb : ∀ p, ∀ _ : Fact p.Prime, padicNorm p Δ ≤ (p : ℚ) ^ (b p))
    (hbT : ∀ p, p.Prime → p ∉ T → b p = 0) :
    ∑ p ∈ S, (d p : ℝ) * Real.log p ≤ Real.log |(Δ : ℝ)| + ∑ p ∈ T, (b p : ℝ) * Real.log p := by
  set N := Δ.num.natAbs with hN
  set D := Δ.den with hD
  have hN0 : N ≠ 0 := by simp [N, Rat.num_ne_zero.mpr hΔ]
  have hD0 : D ≠ 0 := Δ.den_nz
  have habs : Real.log |(Δ : ℝ)| = Real.log N - Real.log D := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs,
      Real.log_div (by simpa [abs_eq_zero] using Rat.num_ne_zero.mpr hΔ) (by simp)]
  have hv : ∀ p, padicValRat p Δ = (padicValNat p N : ℤ) - padicValNat p D := fun p => rfl
  have hS' : ∀ p ∈ S, d p ≤ N.factorization p := by
    intro p hp
    have hpp := hS p hp
    have h := hd p hp ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_nonzero hΔ,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hpp.one_lt), hv] at h
    rw [Nat.factorization_def _ hpp]
    omega
  have hT' : ∀ p, p.Prime → D.factorization p ≤ b p := by
    intro p hpp
    have h := hb p ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_nonzero hΔ, ← zpow_natCast,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hpp.one_lt), hv] at h
    rw [Nat.factorization_def _ hpp]
    by_cases hpD : p ∣ D
    · have hpN : ¬ p ∣ N := fun hpN =>
        (Nat.Prime.coprime_iff_not_dvd hpp).1 (Nat.Coprime.coprime_dvd_left hpN Δ.reduced) hpD
      rw [padicValNat.eq_zero_of_not_dvd hpN] at h
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpD]; omega
  have hlogN : Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hlogD : Real.log D = ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h1 : ∑ p ∈ S, (d p : ℝ) * Real.log p ≤ Real.log N := by
    calc ∑ p ∈ S, (d p : ℝ) * Real.log p
        ≤ ∑ p ∈ S, (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum; intro p hp
          have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hS p hp).one_lt.le)
          gcongr; exact hS' p hp
      _ ≤ ∑ p ∈ S ∪ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg subset_union_left
          intro p _ _; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
      _ = Real.log N := by
          rw [hlogN]; symm
          apply sum_subset subset_union_right
          intro p _ hp
          have : N.factorization p = 0 :=
            Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
          simp [this]
  have h2 : Real.log D ≤ ∑ p ∈ T, (b p : ℝ) * Real.log p := by
    rw [hlogD]
    calc ∑ p ∈ D.primeFactors, (D.factorization p : ℝ) * Real.log p
        ≤ ∑ p ∈ D.primeFactors, (b p : ℝ) * Real.log p := by
          apply sum_le_sum; intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpp.one_lt.le)
          gcongr; exact hT' p hpp
      _ ≤ ∑ p ∈ T, (b p : ℝ) * Real.log p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            by_contra hpT
            have h0 := hbT p hpp hpT
            have h3 := hT' p hpp
            have h4 : 0 < D.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hpp hD0 (Nat.dvd_of_mem_primeFactors hp)
            omega
          · intro p _ _; exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  rw [habs]; linarith

end NonWolstenholme

end

section
/-
`A_{h_4} - A_{h_6} ≡ 1/2 (mod p)` at a Wieferich prime, in the form `Lsum (p/6) (p/4) = 1/4`.
-/

open Finset

namespace NonWolstenholme.Wieferich

section FermatAux

/-- `H_n = ∑_{i=1}^n 1/i` in a field. -/
def fqH {F : Type*} [Field F] (n : ℕ) : F := ∑ i ∈ Ioc 0 n, (i : F)⁻¹

theorem fqH_succ {F : Type*} [Field F] (n : ℕ) :
    (fqH (n + 1) : F) = fqH n + ((n + 1 : ℕ) : F)⁻¹ := by
  unfold fqH
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem fq_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ i ∈ range (m + 1), f i = f 0 + ∑ i ∈ Ioc 0 m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le m), add_assoc]

/-- The exact identity `∑_{n=1}^m (½(1/(2n+1)+1/(2n-1)) - 1/(2n)) = A_m / 2`. -/
theorem fq_L {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, ((2 : F)⁻¹ * (((2 * n + 1 : ℕ) : F)⁻¹ + ((2 * n - 1 : ℕ) : F)⁻¹)
        - ((2 * n : ℕ) : F)⁻¹))
      = (2 : F)⁻¹ * (2 * (fqH (2 * m) - fqH m) + ((2 * m + 1 : ℕ) : F)⁻¹ - 1) := by
  have hs : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  induction m with
  | zero => simp [fqH]
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      fqH_succ, fqH_succ, fqH_succ, show 2 * m + 1 + 1 - 1 = 2 * m + 1 by omega]
    have e : ((2 * m + 1 + 1 : ℕ) : F) = 2 * ((m + 1 : ℕ) : F) := by push_cast; ring
    have e' : ((2 * m + 1 + 1 + 1 : ℕ) : F) = ((2 * (m + 1) + 1 : ℕ) : F) := by push_cast; ring
    rw [e, e', mul_inv]
    linear_combination (-(2 : F)⁻¹ * ((m + 1 : ℕ) : F)⁻¹) * hs

/-- `∑_{j=1}^h (-1)^{j-1}/j = H_h - H_{⌊h/2⌋}`. -/
theorem fq_alt {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h : ℕ) :
    ∑ j ∈ Ioc 0 h, (-1 : F) ^ (j - 1) * (j : F)⁻¹ = fqH h - fqH (h / 2) := by
  have hs : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  induction h with
  | zero => simp [fqH]
  | succ h ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le h), ih, fqH_succ, Nat.add_sub_cancel]
    rcases Nat.even_or_odd' h with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = 2 * k / 2 by omega, Even.neg_one_pow ⟨k, by ring⟩]
      ring
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, fqH_succ k,
        Odd.neg_one_pow ⟨k, rfl⟩]
      have e : ((2 * k + 1 + 1 : ℕ) : F) = 2 * ((k + 1 : ℕ) : F) := by push_cast; ring
      rw [e, mul_inv]
      linear_combination (-((k + 1 : ℕ) : F)⁻¹) * hs

theorem fq_natCast_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hn : n < p) :
    ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hn

/-- `binom(p-1, k) ≡ (-1)^k (mod p)` for `k < p`. -/
theorem fq_choose_pred (p : ℕ) [Fact p.Prime] :
    ∀ k, k < p → ((Nat.choose (p - 1) k : ℕ) : ZMod p) = (-1) ^ k := by
  have hp := (Fact.out : p.Prime)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 : Nat.choose p (k + 1) = Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) := by
      have := Nat.choose_succ_succ' (p - 1) k
      rwa [Nat.sub_add_cancel hp.one_lt.le] at this
    have h2 : ((Nat.choose p (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (Nat.succ_ne_zero k) hk
    rw [h1, Nat.cast_add, ih (by omega)] at h2
    rw [pow_succ]
    linear_combination h2

/-- `binom(p, j)/p ≡ (-1)^{j-1}/j (mod p)` for `0 < j < p`. -/
theorem fq_quot (p : ℕ) [Fact p.Prime] (j : ℕ) (hj0 : 0 < j) (hjp : j < p) :
    ((Nat.choose p j / p : ℕ) : ZMod p) = (-1) ^ (j - 1) * (j : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hd : p ∣ Nat.choose p j := hp.dvd_choose_self hj0.ne' hjp
  have hpc : Nat.choose p j = p * (Nat.choose p j / p) := (Nat.mul_div_cancel' hd).symm
  have key : Nat.choose (p - 1) (j - 1) = (Nat.choose p j / p) * j := by
    have := Nat.add_one_mul_choose_eq (p - 1) (j - 1)
    rw [Nat.sub_add_cancel hp.one_lt.le, Nat.sub_add_cancel hj0, hpc, mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hjne : (j : ZMod p) ≠ 0 := fq_natCast_ne_zero p j hj0 hjp
  have := fq_choose_pred p (j - 1) (by omega)
  rw [key, Nat.cast_mul] at this
  rw [← this, mul_inv_cancel_right₀ hjne]

/-- If `p^2` divides `∑_{i∈s} binom(p, k i)`, then `∑_{i∈s} (-1)^{k i - 1}/(k i) ≡ 0 (mod p)`. -/
theorem fq_T (p : ℕ) [Fact p.Prime] (k : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < k * i ∧ k * i < p)
    (hdvd : p ^ 2 ∣ ∑ i ∈ s, Nat.choose p (k * i)) :
    ∑ i ∈ s, (-1 : ZMod p) ^ (k * i - 1) * ((k * i : ℕ) : ZMod p)⁻¹ = 0 := by
  have hp := (Fact.out : p.Prime)
  have h1 : ∑ i ∈ s, Nat.choose p (k * i) = p * ∑ i ∈ s, (Nat.choose p (k * i) / p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Nat.mul_div_cancel' (hp.dvd_choose_self (hs i hi).1.ne' (hs i hi).2)).symm
  rw [h1, pow_two] at hdvd
  have h2 : p ∣ ∑ i ∈ s, (Nat.choose p (k * i) / p) := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
  have h3 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  rw [Nat.cast_sum] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fq_quot p (k * i) (hs i hi).1 (hs i hi).2]

/-- `3 ∑_{i ≤ n/3} binom(n, 3i) = 2^n + 1` for `n ≡ ±1 (mod 6)`. -/
theorem fq_three_filter (n : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 5) :
    3 * ∑ i ∈ range (n / 3 + 1), Nat.choose n (3 * i) = 2 ^ n + 1 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have h0 : 1 + ω + ω ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hz : ∀ j : ℕ, (1 + ω ^ j + (ω ^ 2) ^ j) = if j % 3 = 0 then 3 else 0 := by
    intro j
    have hj : ω ^ j = ω ^ (j % 3) := by
      conv_lhs => rw [← Nat.mod_add_div j 3, pow_add, pow_mul, h3, one_pow, mul_one]
    rw [← pow_mul, mul_comm 2 j, pow_mul, hj]
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
    · rw [h]; norm_num
    · rw [h, if_neg (by norm_num)]; linear_combination h0
    · rw [h, if_neg (by norm_num)]; linear_combination h0 + ω * h3
  have hfil : (Finset.range (n + 1)).filter (fun j => j % 3 = 0) =
      (Finset.range (n / 3 + 1)).image (fun i => 3 * i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨j / 3, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have key : ((3 * ∑ i ∈ range (n / 3 + 1), Nat.choose n (3 * i) : ℕ) : ℂ) =
      (1 + 1) ^ n + (ω + 1) ^ n + (ω ^ 2 + 1) ^ n := by
    rw [add_pow, add_pow, add_pow, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have : ∀ j ∈ range (n + 1), (1 : ℂ) ^ j * 1 ^ (n - j) * (n.choose j : ℂ)
        + ω ^ j * 1 ^ (n - j) * (n.choose j : ℂ) + (ω ^ 2) ^ j * 1 ^ (n - j) * (n.choose j : ℂ)
        = if j % 3 = 0 then 3 * (n.choose j : ℂ) else 0 := by
      intro j _
      have := hz j
      split_ifs at this ⊢ with hj
      · simp only [one_pow, mul_one]; linear_combination (n.choose j : ℂ) * this
      · simp only [one_pow, mul_one]; linear_combination (n.choose j : ℂ) * this
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, hfil,
      Finset.sum_image (fun a _ b _ h => by simpa using h)]
    push_cast
    rw [Finset.mul_sum]
  have e1 : ω + 1 = -ω ^ 2 := by linear_combination h0
  have e2 : ω ^ 2 + 1 = -ω := by linear_combination h0
  have h6a : (ω + 1) ^ 6 = 1 := by
    rw [e1, show (-ω ^ 2) ^ 6 = (ω ^ 3) ^ 4 by ring, h3, one_pow]
  have h6b : (ω ^ 2 + 1) ^ 6 = 1 := by
    rw [e2, show (-ω) ^ 6 = (ω ^ 3) ^ 2 by ring, h3, one_pow]
  have hsum : (ω + 1) ^ n + (ω ^ 2 + 1) ^ n = 1 := by
    rcases hn with h | h
    · rw [show n = 6 * (n / 6) + 1 by omega, pow_add, pow_add, pow_mul, pow_mul, h6a, h6b]
      simp only [one_pow, one_mul, pow_one]
      linear_combination h0
    · rw [show n = 6 * (n / 6) + 5 by omega, pow_add, pow_add, pow_mul, pow_mul, h6a, h6b]
      simp only [one_pow, one_mul]
      rw [e1, e2]
      linear_combination (-1 : ℂ) * h0 + (-ω * (ω ^ 6 + ω ^ 3 + 1) - ω ^ 2) * h3
  rw [add_assoc, hsum] at key
  norm_num at key
  exact_mod_cast key

/-- `H_{⌊p/2⌋} ≡ H_{⌊p/4⌋} (mod p)` at a Wieferich prime. -/
theorem fq_half (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hW : IsWief p) :
    (fqH (p / 2) : ZMod p) = fqH (p / 4) := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have hsum : ∑ i ∈ Ioc 0 (p / 2), Nat.choose p (1 * i) = 2 ^ (p - 1) - 1 := by
    have := Nat.sum_range_choose_halfway (p / 2)
    rw [show 2 * (p / 2) + 1 = p by omega, fq_range_eq, Nat.choose_zero_right] at this
    have e : (4 : ℕ) ^ (p / 2) = 2 ^ (p - 1) := by
      rw [show p - 1 = 2 * (p / 2) by omega, pow_mul]; norm_num
    simp only [one_mul]
    omega
  have hT := fq_T p 1 (Ioc 0 (p / 2)) (fun i hi => by
    simp only [Finset.mem_Ioc] at hi; omega) (by rw [hsum]; exact hW)
  simp only [one_mul] at hT
  rw [fq_alt h2, Nat.div_div_eq_div_mul] at hT
  exact sub_eq_zero.mp hT

/-- `H_{⌊p/3⌋} ≡ H_{⌊p/6⌋} (mod p)` at a Wieferich prime. -/
theorem fq_third (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hW : IsWief p) :
    (fqH (p / 3) : ZMod p) = fqH (p / 6) := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have h2F : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have h3F : (3 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 3 (by norm_num) (by omega)
    exact_mod_cast this
  have hf := fq_three_filter p h6
  rw [fq_range_eq, mul_zero, Nat.choose_zero_right] at hf
  set S := ∑ i ∈ Ioc 0 (p / 3), Nat.choose p (3 * i) with hS
  have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3S : 3 * S = 2 * (2 ^ (p - 1) - 1) := by
    rw [hpow] at hf
    omega
  have hdvd3 : p ^ 2 ∣ 3 * S := by
    rw [h3S]; exact Dvd.dvd.mul_left hW 2
  have hcop : Nat.Coprime (p ^ 2) 3 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  have hdvd : p ^ 2 ∣ S := hcop.dvd_of_dvd_mul_left hdvd3
  have hT := fq_T p 3 (Ioc 0 (p / 3)) (fun i hi => by
    simp only [Finset.mem_Ioc] at hi; omega) hdvd
  have hterm : ∀ i ∈ Ioc 0 (p / 3), (-1 : ZMod p) ^ (3 * i - 1) * ((3 * i : ℕ) : ZMod p)⁻¹ =
      (3 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ (i - 1) * (i : ZMod p)⁻¹) := by
    intro i hi
    simp only [Finset.mem_Ioc] at hi
    rw [show 3 * i - 1 = (i - 1) + 2 * i by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
    push_cast
    rw [mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fq_alt h2F, Nat.div_div_eq_div_mul] at hT
  exact sub_eq_zero.mp ((mul_eq_zero.mp hT).resolve_left (inv_ne_zero h3F))

theorem fq_piece4 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    2 * (fqH (2 * (p / 4)) : ZMod p) + ((2 * (p / 4) + 1 : ℕ) : ZMod p)⁻¹ =
      2 * fqH (p / 2) + 2 := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hself : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · set k := p / 4 with hk
    have hpk : p = 4 * k + 1 := by omega
    rw [show p / 2 = 2 * k by omega]
    have hc : ((4 * k + 1 : ℕ) : ZMod p) = 0 := by rw [← hpk]; exact hself
    have e : ((2 * k + 1 : ℕ) : ZMod p) * 2 = 1 := by
      push_cast at hc ⊢; linear_combination hc
    rw [inv_eq_of_mul_eq_one_right e]
  · set k := p / 4 with hk
    have hpk : p = 4 * k + 3 := by omega
    rw [show p / 2 = 2 * k + 1 by omega, fqH_succ]
    have hc : ((4 * k + 3 : ℕ) : ZMod p) = 0 := by rw [← hpk]; exact hself
    have e : ((2 * k + 1 : ℕ) : ZMod p) * (-2) = 1 := by
      push_cast at hc ⊢; linear_combination (-1 : ZMod p) * hc
    rw [inv_eq_of_mul_eq_one_right e]
    ring

theorem fq_piece6 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    2 * (fqH (2 * (p / 6)) : ZMod p) + ((2 * (p / 6) + 1 : ℕ) : ZMod p)⁻¹ =
      2 * fqH (p / 3) + 3 * (2 : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h2F : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have hs : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2F
  have hself : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with h | h
  · set k := p / 6 with hk
    have hpk : p = 6 * k + 1 := by omega
    rw [show p / 3 = 2 * k by omega]
    have hc : ((6 * k + 1 : ℕ) : ZMod p) = 0 := by rw [← hpk]; exact hself
    have e : ((2 * k + 1 : ℕ) : ZMod p) * (3 * 2⁻¹) = 1 := by
      push_cast at hc ⊢; linear_combination (2 : ZMod p)⁻¹ * hc + hs
    rw [inv_eq_of_mul_eq_one_right e]
  · set k := p / 6 with hk
    have hpk : p = 6 * k + 5 := by omega
    rw [show p / 3 = 2 * k + 1 by omega, fqH_succ]
    have hc : ((6 * k + 5 : ℕ) : ZMod p) = 0 := by rw [← hpk]; exact hself
    have e : ((2 * k + 1 : ℕ) : ZMod p) * (-(3 * 2⁻¹)) = 1 := by
      push_cast at hc ⊢; linear_combination (-(2 : ZMod p)⁻¹) * hc + hs
    rw [inv_eq_of_mul_eq_one_right e]
    ring

end FermatAux

theorem wief_Lsum (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (hW : IsWief p) :
    (Lsum (p / 6) (p / 4) : ZMod p) = (4 : ZMod p)⁻¹ := by
  have h2F : (2 : ZMod p) ≠ 0 := by
    have := fq_natCast_ne_zero p 2 (by norm_num) (by omega)
    exact_mod_cast this
  have hs : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2F
  have h4 : (4 : ZMod p)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← mul_inv]; norm_num
  unfold Lsum
  have hsplit := Finset.sum_Ioc_consecutive
    (fun n : ℕ => ((2 : ZMod p)⁻¹ * (((2 * n + 1 : ℕ) : ZMod p)⁻¹ + ((2 * n - 1 : ℕ) : ZMod p)⁻¹)
      - ((2 * n : ℕ) : ZMod p)⁻¹)) (Nat.zero_le (p / 6)) (by omega : p / 6 ≤ p / 4)
  beta_reduce at hsplit
  rw [fq_L h2F, fq_L h2F] at hsplit
  have A := fq_piece4 p hp
  have B := fq_piece6 p hp
  have C := fq_half p hp hW
  have D := fq_third p hp hW
  rw [h4]
  linear_combination hsplit + (2 : ZMod p)⁻¹ * A - (2 : ZMod p)⁻¹ * B
    + 2 * (2 : ZMod p)⁻¹ * C - 2 * (2 : ZMod p)⁻¹ * D - 2 * (2 : ZMod p)⁻¹ * hs

end NonWolstenholme.Wieferich

end

section
/-
Reflection and the interval identity for the second assertion.
-/

open Finset

namespace NonWolstenholme.Wieferich

section Gen
variable {R : Type*} [CommRing R]

lemma iv1_rsum_zero (f : ℤ → R) : rsum 0 f = 0 := by simp [rsum]

lemma iv1_rsum_succ (n : ℤ) (f : ℤ → R) : rsum (n + 1) f = rsum n f + f (n + 1) := by
  unfold rsum
  rcases le_or_gt 0 n with hn | hn
  · rw [← insert_Ioc_right_eq_Ioc_add_one hn, sum_insert (by simp),
      Ioc_eq_empty_of_le (by omega : (0 : ℤ) ≤ n + 1), Ioc_eq_empty_of_le hn]
    simp only [sum_empty]; ring
  · rw [← insert_Ioc_add_one_left_eq_Ioc hn, sum_insert (by simp),
      Ioc_eq_empty_of_le (by omega : n + 1 ≤ 0), Ioc_eq_empty_of_le hn.le]
    simp only [sum_empty]; ring

lemma iv1_rsum_pred (n : ℤ) (f : ℤ → R) : rsum (n - 1) f = rsum n f - f n := by
  have := iv1_rsum_succ (n - 1) f
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma iv1_rsum_mul (n : ℤ) (c : R) (f : ℤ → R) : rsum n (fun i => c * f i) = c * rsum n f := by
  simp only [rsum, ← mul_sum, mul_sub]

lemma iv1_rsum_shift (w : ℤ) (ψ : ℤ → R) :
    rsum w (fun i => ψ (i + 1)) - rsum w ψ = ψ (w + 1) - ψ 1 := by
  refine Int.induction_on w ?_ (fun i ih => ?_) (fun i ih => ?_)
  · simp [iv1_rsum_zero]
  · rw [iv1_rsum_succ, iv1_rsum_succ]
    linear_combination ih
  · rw [iv1_rsum_pred, iv1_rsum_pred, sub_add_cancel]
    linear_combination ih

lemma iv1_rsum_reflect (w : ℤ) (f : ℤ → R) : rsum w (fun i => f (1 - i)) = -rsum (-w) f := by
  refine Int.induction_on w ?_ (fun i ih => ?_) (fun i ih => ?_)
  · simp [iv1_rsum_zero]
  · rw [iv1_rsum_succ, ih, show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring, iv1_rsum_pred,
      show (1 : ℤ) - ((i : ℤ) + 1) = -(i : ℤ) by ring]
    ring
  · rw [iv1_rsum_pred, ih, show -(-(i : ℤ) - 1) = (i : ℤ) + 1 by ring, iv1_rsum_succ, neg_neg,
      show (1 : ℤ) - -(i : ℤ) = (i : ℤ) + 1 by ring]
    ring

lemma iv1_sum_shift (g h : ℕ) (hgh : g ≤ h) (w : ℤ) (φ : ℤ → R) :
    ∑ n ∈ Ioc g h, φ ((n : ℤ) + w)
      = ∑ n ∈ Ioc g h, φ n + rsum w (fun i => φ (h + i)) - rsum w (fun i => φ (g + i)) := by
  induction h, hgh using Nat.le_induction with
  | base => simp
  | succ h hgh ih =>
    rw [sum_Ioc_succ_top hgh, sum_Ioc_succ_top hgh, ih]
    have key := iv1_rsum_shift w (fun i => φ ((h : ℤ) + i))
    have e1 : rsum w (fun i => φ (((h + 1 : ℕ) : ℤ) + i))
        = rsum w (fun i => φ ((h : ℤ) + (i + 1))) := by
      congr 1; funext i; congr 1; push_cast; ring
    rw [e1]
    have e2 : φ ((h : ℤ) + (w + 1)) = φ (((h + 1 : ℕ) : ℤ) + w) := by
      congr 1; push_cast; ring
    have e3 : φ ((h : ℤ) + 1) = φ (((h + 1 : ℕ) : ℤ)) := by rw [Nat.cast_succ]
    rw [e2, e3] at key
    linear_combination -key

lemma iv1_Dd_reflect (z : R) (u : ℤ) (k : ℕ) : Dd (-1 - z) u k = (-1) ^ (k + 1) * Dd z (-u) k := by
  obtain ⟨w, rfl | rfl⟩ := Int.even_or_odd' u
  · have he : Even (2 * w) := even_two_mul w
    have he' : Even (-(2 * w)) := even_neg.2 he
    have hw : 2 * w / 2 = w := by omega
    have hw' : -(2 * w) / 2 = -w := by omega
    simp only [Dd, he, he', ↓reduceIte, hw, hw']
    have e : ∀ i : ℤ, Ring.inverse (2 * (-1 - z) + 2 * (i : R)) ^ k
        = (-1) ^ k * Ring.inverse (2 * z + 2 * ((1 - i : ℤ) : R)) ^ k := by
      intro i
      rw [← inverse_neg_pow]; congr 2; push_cast; ring
    simp only [e, iv1_rsum_mul]
    rw [iv1_rsum_reflect w (fun j : ℤ => Ring.inverse (2 * z + 2 * (j : R)) ^ k)]
    ring
  · have ho : ¬ Even (2 * w + 1) := Int.not_even_iff_odd.mpr (odd_two_mul_add_one w)
    have ho' : ¬ Even (-(2 * w + 1)) := by rwa [even_neg]
    have h1 : (2 * w + 1 - 1) / 2 = w := by omega
    have h2 : (2 * w + 1 + 1) / 2 = w + 1 := by omega
    have h3 : (-(2 * w + 1) - 1) / 2 = -(w + 1) := by omega
    have h4 : (-(2 * w + 1) + 1) / 2 = -w := by omega
    simp only [Dd, ho, ho', ↓reduceIte, h1, h2, h3, h4]
    have e1 : ∀ i : ℤ, Ring.inverse (2 * (-1 - z) + 1 + 2 * (i : R)) ^ k
        = (-1) ^ k * Ring.inverse (2 * z - 1 + 2 * ((1 - i : ℤ) : R)) ^ k := by
      intro i
      rw [← inverse_neg_pow]; congr 2; push_cast; ring
    have e2 : ∀ i : ℤ, Ring.inverse (2 * (-1 - z) - 1 + 2 * (i : R)) ^ k
        = (-1) ^ k * Ring.inverse (2 * z + 1 + 2 * ((1 - i : ℤ) : R)) ^ k := by
      intro i
      rw [← inverse_neg_pow]; congr 2; push_cast; ring
    simp only [e1, e2, iv1_rsum_mul]
    rw [iv1_rsum_reflect w (fun j : ℤ => Ring.inverse (2 * z - 1 + 2 * (j : R)) ^ k),
      iv1_rsum_reflect (w + 1) (fun j : ℤ => Ring.inverse (2 * z + 1 + 2 * (j : R)) ^ k)]
    ring

lemma iv1_PF_diag (E : ℤ → ℕ → R) (x : ℤ) : PF E x 1 x 1 = E x 2 := by simp [PF]

lemma iv1_PF11 (E : ℤ → ℕ → R) (x y : ℤ) (hxy : x ≠ y) :
    PF E x 1 y 1 = Ring.inverse ((y : R) - x) * (E x 1 - E y 1) := by
  have e : Ring.inverse ((x : R) - y) = -Ring.inverse ((y : R) - x) := by
    rw [← inverse_neg', neg_sub]
  simp [PF, hxy, coef, e]
  ring

lemma iv1_entry_lin (E O : ℤ → ℕ → R) (c : R) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : ∀ x y : ℤ, E x 1 - E y 1 = c * (O x 1 - O y 1))
    (h2 : E a 2 = E (-a) 2) (h3 : O a 2 = O (-a) 2) :
    entry E a 1 b 1 = c * entry O a 1 b 1 := by
  by_cases hab : a = b
  · subst hab
    have n1 : (-(a : ℤ)) ≠ a := by omega
    have n2 : (a : ℤ) ≠ -a := by omega
    simp only [entry, iv1_PF_diag, iv1_PF11 E _ _ n1, iv1_PF11 E _ _ n2, iv1_PF11 O _ _ n1,
      iv1_PF11 O _ _ n2, h1 (-(a : ℤ)) a, h1 a (-(a : ℤ)), h2, h3]
    ring
  · have m1 : (a : ℤ) ≠ b := by omega
    have m2 : (-(a : ℤ)) ≠ b := by omega
    have m3 : (a : ℤ) ≠ -b := by omega
    have m4 : (-(a : ℤ)) ≠ -b := by omega
    simp only [entry, iv1_PF11 E _ _ m1, iv1_PF11 E _ _ m2, iv1_PF11 E _ _ m3, iv1_PF11 E _ _ m4,
      iv1_PF11 O _ _ m1, iv1_PF11 O _ _ m2, iv1_PF11 O _ _ m3, iv1_PF11 O _ _ m4,
      h1 a b, h1 (-(a : ℤ)) b, h1 a (-(b : ℤ)), h1 (-(a : ℤ)) (-(b : ℤ))]
    ring

end Gen

/-- Reflection `T_R(-1-z) = T_R(z)`, over every commutative ring. -/
theorem entry_Dd_reflect {R : Type*} [CommRing R] (z : R) (a b : ℕ) :
    entry (Dd (-1 - z)) a 1 b 1 = entry (Dd z) a 1 b 1 := by
  have h : Dd (-1 - z) = fun u k => (-1) ^ (k + 1) * Dd z (-u) k := by
    funext u k; exact iv1_Dd_reflect z u k
  rw [h, entry_reflect]

section Field
variable {F : Type*} [Field F]

/-- The sums over the interval that are not absorbed by `Dd`. -/
noncomputable def iv1_P (g h : ℕ) (u : ℤ) (k : ℕ) : F :=
  if Even u then ∑ n ∈ Ioc g h, (2 * (n : F))⁻¹ ^ k
  else 2⁻¹ * ∑ n ∈ Ioc g h, ((2 * (n : F) + 1)⁻¹ ^ k + (2 * (n : F) - 1)⁻¹ ^ k)

lemma iv1_long (g h : ℕ) (hgh : g ≤ h) (h2 : (2 : F) ≠ 0) (u : ℤ) (k : ℕ) :
    ∑ n ∈ Ioc g h, (2 * (n : F) + u)⁻¹ ^ k = Dd (h : F) u k - Dd (g : F) u k + iv1_P g h u k := by
  obtain ⟨w, rfl | rfl⟩ := Int.even_or_odd' u
  · have he : Even (2 * w) := even_two_mul w
    have hw : 2 * w / 2 = w := by omega
    simp only [Dd, iv1_P, he, ↓reduceIte, hw, Ring.inverse_eq_inv']
    have key := iv1_sum_shift g h hgh w (fun j : ℤ => (2 * (j : F))⁻¹ ^ k)
    simp only [Int.cast_add, Int.cast_natCast, mul_add] at key
    push_cast
    rw [key]; ring
  · have ho : ¬ Even (2 * w + 1) := Int.not_even_iff_odd.mpr (odd_two_mul_add_one w)
    have hw1 : (2 * w + 1 - 1) / 2 = w := by omega
    have hw2 : (2 * w + 1 + 1) / 2 = w + 1 := by omega
    simp only [Dd, iv1_P, ho, ↓reduceIte, hw1, hw2, Ring.inverse_eq_inv']
    have k1 := iv1_sum_shift g h hgh w (fun j : ℤ => (2 * (j : F) + 1)⁻¹ ^ k)
    have k2 := iv1_sum_shift g h hgh (w + 1) (fun j : ℤ => (2 * (j : F) - 1)⁻¹ ^ k)
    have r1 : ∀ z i : F, 2 * (z + i) + 1 = 2 * z + 1 + 2 * i := fun z i => by ring
    have r2 : ∀ z i : F, 2 * (z + i) - 1 = 2 * z - 1 + 2 * i := fun z i => by ring
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, r1, r2] at k1 k2
    have t : ∀ n ∈ Ioc g h, (2 * (n : F) + ((2 * w + 1 : ℤ) : F))⁻¹ ^ k
        = 2⁻¹ * ((2 * (n : F) + 1 + 2 * (w : F))⁻¹ ^ k
          + (2 * (n : F) - 1 + 2 * ((w : F) + 1))⁻¹ ^ k) := by
      intro n _
      have a1 : 2 * (n : F) + 1 + 2 * (w : F) = 2 * (n : F) + ((2 * w + 1 : ℤ) : F) := by
        push_cast; ring
      have a2 : 2 * (n : F) - 1 + 2 * ((w : F) + 1) = 2 * (n : F) + ((2 * w + 1 : ℤ) : F) := by
        push_cast; ring
      rw [a1, a2, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    rw [sum_congr rfl t, ← mul_sum]
    simp only [sum_add_distrib]
    rw [k1, k2]
    ring

lemma iv1_entry_P (g h a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    entry (iv1_P (F := F) g h) a 1 b 1 = Lsum g h * entry oddInd a 1 b 1 := by
  set S0 : F := ∑ n ∈ Ioc g h, (2 * (n : F))⁻¹ with hS0
  set S1 : F := 2⁻¹ * ∑ n ∈ Ioc g h, ((2 * (n : F) + 1)⁻¹ + (2 * (n : F) - 1)⁻¹) with hS1
  have hL : (Lsum g h : F) = S1 - S0 := by
    rw [hS0, hS1, Lsum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ 2 * n := by rw [mem_Ioc] at hn; omega
    push_cast [Nat.cast_sub hn1]
    ring
  have P0 : ∀ x : ℤ, Even x → iv1_P (F := F) g h x 1 = S0 := fun x hx => by
    simp only [iv1_P, if_pos hx, pow_one, hS0]
  have P1 : ∀ x : ℤ, ¬ Even x → iv1_P (F := F) g h x 1 = S1 := fun x hx => by
    simp only [iv1_P, if_neg hx, pow_one, hS1]
  have O0 : ∀ x : ℤ, Even x → (oddInd x 1 : F) = 0 := fun x hx =>
    if_neg (by rintro ⟨_, h⟩; exact (Int.not_odd_iff_even.mpr hx) h)
  have O1 : ∀ x : ℤ, ¬ Even x → (oddInd x 1 : F) = 1 := fun x hx =>
    if_pos ⟨rfl, Int.not_even_iff_odd.mp hx⟩
  apply iv1_entry_lin _ _ _ a b ha hb
  · intro x y
    by_cases hx : Even x <;> by_cases hy : Even y
    · rw [P0 x hx, P0 y hy, O0 x hx, O0 y hy]; ring
    · rw [P0 x hx, P1 y hy, O0 x hx, O1 y hy, hL]; ring
    · rw [P1 x hx, P0 y hy, O1 x hx, O0 y hy, hL]; ring
    · rw [P1 x hx, P1 y hy, O1 x hx, O1 y hy]; ring
  · simp only [iv1_P, even_neg]
  · simp [oddInd]

lemma iv1_gram_entry (m g h : ℕ) (hmg : m < g) (hgh : g ≤ h)
    (hF : ∀ n : ℕ, 0 < n → n ≤ 2 * h + 2 * m + 1 → (n : F) ≠ 0)
    (a b : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ 2 * m) (hb1 : 1 ≤ b) (hb : b ≤ 2 * m) :
    ∑ n ∈ Ioc g h, ef a (2 * (n : F)) * of b (2 * (n : F))
      = entry (Dd (h : F)) a 1 b 1 - entry (Dd (g : F)) a 1 b 1
        + Lsum g h * entry oddInd a 1 b 1 := by
  have hZ := intCast_ne_zero_of (2 * h + 2 * m + 1) hF
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast hF 2 (by norm_num) (by omega)
  have hd1 : a ≠ b → (b : F) - a ≠ 0 := by
    intro hab
    have := hZ ((b : ℤ) - a) (by omega) (by push_cast; omega) (by push_cast; omega)
    push_cast at this; exact this
  have hd2 : (b : F) + a ≠ 0 := by
    have := hZ ((b : ℤ) + a) (by omega) (by push_cast; omega) (by push_cast; omega)
    push_cast at this; exact this
  have step1 : ∀ n ∈ Ioc g h, ef a (2 * (n : F)) * of b (2 * (n : F))
      = entry (fun u k => (2 * (n : F) + u)⁻¹ ^ k) a 1 b 1 := by
    intro n hn
    rw [mem_Ioc] at hn
    have e1 : ef a (2 * (n : F)) = Ef a 1 (2 * (n : F)) := by simp only [ef, Ef]; ring
    have e2 : of b (2 * (n : F)) = Of b 1 (2 * (n : F)) := by simp only [of, Of]; ring
    have g1 : ∀ v : ℤ, -(2 * m : ℤ) ≤ v → v ≤ 2 * m → 2 * (n : F) + v ≠ 0 := by
      intro v hv1 hv2
      have := hZ (2 * (n : ℤ) + v) (by omega) (by push_cast; omega) (by push_cast; omega)
      push_cast at this; exact this
    rw [e1, e2]
    apply EO_entry _ _ _ _ _ (Or.inl rfl) (Or.inl rfl)
    · simpa using g1 a (by omega) (by omega)
    · simpa [sub_eq_add_neg] using g1 (-(a : ℤ)) (by omega) (by omega)
    · simpa using g1 b (by omega) (by omega)
    · simpa [sub_eq_add_neg] using g1 (-(b : ℤ)) (by omega) (by omega)
    · exact hd1
    · exact hd2
  have hfun : (fun (u : ℤ) (k : ℕ) => ∑ n ∈ Ioc g h, (2 * (n : F) + u)⁻¹ ^ k)
      = fun u k => Dd (h : F) u k - Dd (g : F) u k + iv1_P g h u k := by
    funext u k; exact iv1_long g h hgh h2 u k
  rw [sum_congr rfl step1, ← entry_sum, hfun, entry_add, entry_sub, iv1_entry_P g h a b ha1 hb1]

lemma iv1_neg_inv (d X : F) (hd : d ≠ 0) (hX : d * X = -1) : -d⁻¹ = X := by
  rw [eq_comm, ← mul_right_inj' hd, hX, mul_neg, mul_inv_cancel₀ hd]

end Field

/-- The interval identity in a field: the sum over `g < n ≤ h` of `e_i(2n) o_j(2n)`. -/
theorem gram1_eq {F : Type*} [Field F] (m g h : ℕ) (hmg : m < g) (hgh : g ≤ h)
    (hF : ∀ n : ℕ, 0 < n → n ≤ 2 * h + 2 * m + 1 → (n : F) ≠ 0) :
    Gram1 m g h = KL m (h : F) (g : F) (Lsum g h) := by
  ext i j
  simp only [Gram1, KL]
  exact iv1_gram_entry m g h hmg hgh hF _ _ (by omega) (by omega) (by omega) (by omega)

/-- Modulo a Wieferich prime `p > 6m+6` the matrix is the sum over `p/6 < n ≤ p/4`. -/
theorem K1_mod_p (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpm : 6 * m + 6 < p) (hW : IsWief p) :
    K1 m (-(4 : ZMod p)⁻¹) (-(6 : ZMod p)⁻¹) = Gram1 m (p / 6) (p / 4) := by
  have hp := (Fact.out : p.Prime)
  have hF' : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n hn1 hn2 hn
    rw [ZMod.natCast_eq_zero_iff] at hn
    have := Nat.le_of_dvd hn1 hn
    omega
  have hF : ∀ n : ℕ, 0 < n → n ≤ 2 * (p / 4) + 2 * m + 1 → (n : ZMod p) ≠ 0 :=
    fun n hn1 hn2 => hF' n hn1 (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast hF' 4 (by norm_num) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by exact_mod_cast hF' 6 (by norm_num) (by omega)
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hmg : m < p / 6 := by omega
  have hgh : p / 6 ≤ p / 4 := Nat.div_le_div_left (by norm_num) (by norm_num)
  rw [gram1_eq m (p / 6) (p / 4) hmg hgh hF, wief_Lsum p (by omega) hW]
  have e4 : ∀ a b : ℕ, entry (Dd (-(4 : ZMod p)⁻¹)) a 1 b 1
      = entry (Dd ((p / 4 : ℕ) : ZMod p)) a 1 b 1 := by
    intro a b
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hr | hr
    · have hpe : p = 4 * (p / 4) + 1 := by omega
      have h0 : ((4 * (p / 4) + 1 : ℕ) : ZMod p) = 0 := by
        rw [← hpe]; exact ZMod.natCast_self p
      push_cast at h0
      rw [iv1_neg_inv (4 : ZMod p) ((p / 4 : ℕ) : ZMod p) h4 (by linear_combination h0)]
    · have hpe : p = 4 * (p / 4) + 3 := by omega
      have h0 : ((4 * (p / 4) + 3 : ℕ) : ZMod p) = 0 := by
        rw [← hpe]; exact ZMod.natCast_self p
      push_cast at h0
      rw [iv1_neg_inv (4 : ZMod p) (-1 - ((p / 4 : ℕ) : ZMod p)) h4
        (by linear_combination -h0), entry_Dd_reflect]
  have e6 : ∀ a b : ℕ, entry (Dd (-(6 : ZMod p)⁻¹)) a 1 b 1
      = entry (Dd ((p / 6 : ℕ) : ZMod p)) a 1 b 1 := by
    intro a b
    rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with hr | hr
    · have hpe : p = 6 * (p / 6) + 1 := by omega
      have h0 : ((6 * (p / 6) + 1 : ℕ) : ZMod p) = 0 := by
        rw [← hpe]; exact ZMod.natCast_self p
      push_cast at h0
      rw [iv1_neg_inv (6 : ZMod p) ((p / 6 : ℕ) : ZMod p) h6 (by linear_combination h0)]
    · have hpe : p = 6 * (p / 6) + 5 := by omega
      have h0 : ((6 * (p / 6) + 5 : ℕ) : ZMod p) = 0 := by
        rw [← hpe]; exact ZMod.natCast_self p
      push_cast at h0
      rw [iv1_neg_inv (6 : ZMod p) (-1 - ((p / 6 : ℕ) : ZMod p)) h6
        (by linear_combination -h0), entry_Dd_reflect]
  ext i j
  simp only [K1, KL, e4, e6, Ring.inverse_eq_inv']

end NonWolstenholme.Wieferich

end

section
/-
Reduction modulo `p` of the matrix for the second assertion.
-/

open Finset

namespace NonWolstenholme.Wieferich

section rd1Nat
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem rd1_isUnit_intCast {N : ℕ} (hu : ∀ n : ℕ, 0 < n → n ≤ N → IsUnit (n : R)) {d : ℤ}
    (h0 : d ≠ 0) (h1 : d.natAbs ≤ N) : IsUnit (d : R) := by
  have hn := hu d.natAbs (by omega) h1
  rcases Int.natAbs_eq d with h | h
  · rw [h]; simpa using hn
  · rw [h]; simpa using hn.neg

theorem rd1_rsum_map (n : ℤ) (g : ℤ → R) (g' : ℤ → S)
    (h : ∀ i, (0 < i ∧ i ≤ n) ∨ (n < i ∧ i ≤ 0) → f (g i) = g' i) :
    f (rsum n g) = rsum n g' := by
  unfold rsum
  rw [map_sub, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => h i (Or.inl (Finset.mem_Ioc.1 hi))
  · exact Finset.sum_congr rfl fun i hi => h i (Or.inr (Finset.mem_Ioc.1 hi))

theorem rd1_Dd_map (m : ℕ) (z : R) (h2 : IsUnit (2 : R))
    (hz : ∀ i : ℤ, -(2 * m + 1 : ℤ) ≤ i → i ≤ 2 * m + 1 → IsUnit (2 * z + i))
    (u : ℤ) (hu : u.natAbs ≤ 2 * m) (k : ℕ) : f (Dd z u k) = Dd (f z) u k := by
  unfold Dd
  split_ifs with he
  · apply rd1_rsum_map
    intro i hi
    have hU : IsUnit (2 * z + 2 * (i : R)) := by
      have e : 2 * z + 2 * (i : R) = 2 * z + ((2 * i : ℤ) : R) := by push_cast; ring
      rw [e]; exact hz _ (by omega) (by omega)
    rw [map_pow, map_ringInverse f hU]
    simp only [map_add, map_mul, map_ofNat, map_intCast]
  · rw [map_mul, map_ringInverse f h2, map_ofNat, map_add]
    congr 2
    · apply rd1_rsum_map
      intro i hi
      have hU : IsUnit (2 * z + 1 + 2 * (i : R)) := by
        have e : 2 * z + 1 + 2 * (i : R) = 2 * z + ((1 + 2 * i : ℤ) : R) := by push_cast; ring
        rw [e]; exact hz _ (by omega) (by omega)
      rw [map_pow, map_ringInverse f hU]
      simp only [map_add, map_mul, map_ofNat, map_intCast, map_one]
    · apply rd1_rsum_map
      intro i hi
      have hU : IsUnit (2 * z - 1 + 2 * (i : R)) := by
        have e : 2 * z - 1 + 2 * (i : R) = 2 * z + ((-1 + 2 * i : ℤ) : R) := by push_cast; ring
        rw [e]; exact hz _ (by omega) (by omega)
      rw [map_pow, map_ringInverse f hU]
      simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast, map_one]

theorem rd1_oddInd_map (u : ℤ) (k : ℕ) : f (oddInd u k) = oddInd u k := by
  unfold oddInd
  split_ifs <;> simp

theorem rd1_entry_map (N : ℕ) (hu : ∀ n : ℕ, 0 < n → n ≤ 2 * N → IsUnit (n : R))
    (g : ℤ → ℕ → R) (g' : ℤ → ℕ → S) (hg : ∀ x : ℤ, x.natAbs ≤ N → ∀ k, f (g x k) = g' x k)
    (a r b s : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    f (entry g a r b s) = entry g' a r b s := by
  have hD : ∀ x y : ℤ, x.natAbs ≤ N → y.natAbs ≤ N → x ≠ y → IsUnit (((y - x : ℤ)) : R) :=
    fun x y hx hy hxy => rd1_isUnit_intCast hu (by omega) (by omega)
  have hP : ∀ x y : ℤ, x.natAbs ≤ N → y.natAbs ≤ N → ∀ r s : ℕ,
      f (PF g x r y s) = PF g' x r y s := fun x y hx hy r s =>
    PF_map f g g' x r y s (hD x y hx hy) (hg x hx) (hg y hy)
  unfold entry
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one]
  rw [hP _ _ (by omega) (by omega), hP _ _ (by omega) (by omega), hP _ _ (by omega) (by omega),
    hP _ _ (by omega) (by omega)]

end rd1Nat

/-- Naturality of `K1` under ring homomorphisms, provided the inverted elements are units. -/
theorem K1_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (z w : R)
    (hu : ∀ n : ℕ, 0 < n → n ≤ 4 * m + 4 → IsUnit (n : R))
    (hz : ∀ i : ℤ, -(2 * m + 1 : ℤ) ≤ i → i ≤ 2 * m + 1 → IsUnit (2 * z + i))
    (hw : ∀ i : ℤ, -(2 * m + 1 : ℤ) ≤ i → i ≤ 2 * m + 1 → IsUnit (2 * w + i)) :
    (K1 m z w).map f = K1 m (f z) (f w) := by
  ext i j
  simp only [Matrix.map_apply, K1, KL]
  have ha := i.2
  have hb := j.2
  have h2 : IsUnit (2 : R) := by simpa using hu 2 (by norm_num) (by omega)
  have h4 : IsUnit (4 : R) := by simpa using hu 4 (by norm_num) (by omega)
  have hu' : ∀ n : ℕ, 0 < n → n ≤ 2 * (2 * m) → IsUnit (n : R) :=
    fun n h0 hn => hu n h0 (by omega)
  rw [map_add, map_sub, map_mul, map_ringInverse f h4, map_ofNat,
    rd1_entry_map f (2 * m) hu' _ _ (fun x hx k => rd1_Dd_map f m z h2 hz x hx k) _ _ _ _
      (by omega) (by omega),
    rd1_entry_map f (2 * m) hu' _ _ (fun x hx k => rd1_Dd_map f m w h2 hw x hx k) _ _ _ _
      (by omega) (by omega),
    rd1_entry_map f (2 * m) hu' _ _ (fun x _ k => rd1_oddInd_map f x k) _ _ _ _
      (by omega) (by omega)]

variable {p : ℕ} [Fact p.Prime]

/-- The point `-1/4` in `ℤ_(p)`. -/
noncomputable def z4 : Zp p := -Ring.inverse 4

/-- The matrix for the second assertion over `ℤ_(p)`. -/
noncomputable def K1z (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) (Zp p) :=
  K1 m (z4 (p := p)) (z6 (p := p))

theorem rd1_coe_z4 (h4 : 4 < p) : ((z4 (p := p) : Zp p) : ℚ) = -(4 : ℚ)⁻¹ := by
  have hu : IsUnit (4 : Zp p) := by
    simpa using isUnit_natCast_zp (p := p) 4 (by norm_num) h4
  have := map_ringInverse (Zp p).subtype hu
  simp only [Subring.coe_subtype] at this
  have h4' : ((4 : Zp p) : ℚ) = 4 := by simpa using coe_zp_natCast (p := p) 4
  rw [z4, Subring.coe_neg, this, h4', Ring.inverse_eq_inv']

theorem rd1_isUnit_z4 (m : ℕ) (hpm : 6 * m + 6 < p) (i : ℤ) (h1 : -(2 * m + 1 : ℤ) ≤ i)
    (h2 : i ≤ 2 * m + 1) : IsUnit (2 * z4 (p := p) + (i : Zp p)) := by
  apply isUnit_of_padicNorm_eq_one
  have hv : ((2 * z4 (p := p) + (i : Zp p) : Zp p) : ℚ) =
      ((2 * i - 1 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) := by
    have e2 : ((2 : Zp p) : ℚ) = 2 := by simpa using coe_zp_natCast (p := p) 2
    rw [Subring.coe_add, Subring.coe_mul, rd1_coe_z4 (by omega), e2]
    push_cast
    field_simp
    ring
  rw [hv, padicNorm.div, (padicNorm.nat_eq_one_iff _).2, (padicNorm.int_eq_one_iff _).2, div_one]
  · intro hd
    have hd' := Int.natCast_dvd.1 hd
    exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
  · intro hd
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)

theorem rd1_isUnit_z6 (m : ℕ) (hpm : 6 * m + 6 < p) (i : ℤ) (h1 : -(2 * m + 1 : ℤ) ≤ i)
    (h2 : i ≤ 2 * m + 1) : IsUnit (2 * z6 (p := p) + (i : Zp p)) := by
  apply isUnit_of_padicNorm_eq_one
  have hv : ((2 * z6 (p := p) + (i : Zp p) : Zp p) : ℚ) =
      ((3 * i - 1 : ℤ) : ℚ) / ((3 : ℕ) : ℚ) := by
    have e2 : ((2 : Zp p) : ℚ) = 2 := by simpa using coe_zp_natCast (p := p) 2
    rw [Subring.coe_add, Subring.coe_mul, coe_z6 (by omega), e2]
    push_cast
    field_simp
    ring
  rw [hv, padicNorm.div, (padicNorm.nat_eq_one_iff _).2, (padicNorm.int_eq_one_iff _).2, div_one]
  · intro hd
    have hd' := Int.natCast_dvd.1 hd
    exact absurd (Nat.le_of_dvd (by omega) hd') (by omega)
  · intro hd
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)

theorem rd1_K1z_map (m : ℕ) (hpm : 6 * m + 6 < p) {S : Type*} [CommRing S] (f : Zp p →+* S) :
    (K1z (p := p) m).map f = K1 m (f (z4 (p := p))) (f (z6 (p := p))) :=
  K1_map f m _ _ (fun n h0 hn => isUnit_natCast_zp n h0 (by omega)) (rd1_isUnit_z4 m hpm)
    (rd1_isUnit_z6 m hpm)

theorem K1z_map_subtype (m : ℕ) (hm : 1 ≤ m) (hpm : 6 * m + 6 < p) :
    (K1z (p := p) m).map (Zp p).subtype = K1q m := by
  rw [rd1_K1z_map m hpm]
  simp only [Subring.coe_subtype, K1q]
  rw [rd1_coe_z4 (by omega), coe_z6 (by omega)]

theorem K1z_map_red (m : ℕ) (hm : 1 ≤ m) (hpm : 6 * m + 6 < p) :
    (K1z (p := p) m).map (red p) = K1 m (-(4 : ZMod p)⁻¹) (-(6 : ZMod p)⁻¹) := by
  rw [rd1_K1z_map m hpm]
  have hu4 : IsUnit (4 : Zp p) := by
    simpa using isUnit_natCast_zp (p := p) 4 (by norm_num) (by omega)
  have hu6 : IsUnit (6 : Zp p) := by
    simpa using isUnit_natCast_zp (p := p) 6 (by norm_num) (by omega)
  have e4 : red p (z4 (p := p)) = -(4 : ZMod p)⁻¹ := by
    rw [z4, map_neg, map_ringInverse _ hu4, map_ofNat, Ring.inverse_eq_inv']
  have e6 : red p (z6 (p := p)) = -(6 : ZMod p)⁻¹ := by
    rw [z6, map_neg, map_ringInverse _ hu6, map_ofNat, Ring.inverse_eq_inv']
  rw [e4, e6]

theorem det_K1q_eq (m : ℕ) (hm : 1 ≤ m) (hpm : 6 * m + 6 < p) :
    (K1q m).det = ((K1z (p := p) m).det : ℚ) := by
  rw [← K1z_map_subtype m hm hpm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem red_det_K1z (m : ℕ) (hm : 1 ≤ m) (hpm : 6 * m + 6 < p) :
    red p (K1z (p := p) m).det = (K1 m (-(4 : ZMod p)⁻¹) (-(6 : ZMod p)⁻¹)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, K1z_map_red m hm hpm]

end NonWolstenholme.Wieferich

end

section
/-
At a prime `q = 24m+1` the matrix `Gram1 m (4m) (6m)` is invertible.
-/

open Finset

namespace NonWolstenholme.Wieferich

section Ip1Helpers

variable {F : Type*} [Field F]

lemma ip1_ef_mul (a : ℕ) (s : F) (h1 : s + a ≠ 0) (h2 : s - a ≠ 0) :
    ef a s * (s ^ 2 - (a : F) ^ 2) = -2 * a := by
  have : s ^ 2 - (a : F) ^ 2 = (s + a) * (s - a) := by ring
  rw [this]; unfold ef; field_simp; ring

lemma ip1_of_mul (a : ℕ) (s : F) (h1 : s + a ≠ 0) (h2 : s - a ≠ 0) :
    of a s * (s ^ 2 - (a : F) ^ 2) = 2 * s := by
  have : s ^ 2 - (a : F) ^ 2 = (s + a) * (s - a) := by ring
  rw [this]; unfold of; field_simp; ring

open Polynomial in
lemma ip1_indep {k : ℕ} (β : Fin k → F) (hβ : Function.Injective β)
    (u : Fin k → F) (hu : ∀ a, u a ≠ 0) (c : Fin k → F) (Y : Finset F) (hY : k ≤ Y.card)
    (hz : ∀ y ∈ Y, ∑ a, c a * u a * ∏ b ∈ univ.erase a, (y - β b) = 0) : c = 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · funext i; exact i.elim0
  let D : Fin k → F[X] := fun a => ∏ b ∈ univ.erase a, (X - C (β b))
  let S : F[X] := ∑ a, C (c a * u a) * D a
  have hev : ∀ y, S.eval y = ∑ a, c a * u a * ∏ b ∈ univ.erase a, (y - β b) := by
    intro y; simp [S, D, eval_finsetSum, eval_prod]
  have hDdeg : ∀ a, (D a).natDegree ≤ k - 1 := by
    intro a
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ b ∈ univ.erase a, (X - C (β b)).natDegree ≤ ∑ b ∈ univ.erase a, 1 := by
          apply sum_le_sum; intro b _; exact natDegree_X_sub_C_le _
      _ = k - 1 := by simp [card_erase_of_mem]
  have hSdeg : S.natDegree < k := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) ?_) (by omega)
    intro a _
    exact (natDegree_C_mul_le _ _).trans (hDdeg a)
  have hS0 : S = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' S Y
    (fun y hy => by rw [hev]; exact hz y hy) (by omega)
  funext a
  have h := hev (β a)
  rw [hS0, eval_zero, sum_eq_single a] at h
  · have hD : ∏ b ∈ univ.erase a, (β a - β b) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro b hb
      exact sub_ne_zero.2 (fun h => (mem_erase.1 hb).1 (hβ h).symm)
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact (mul_eq_zero.1 h').resolve_right (hu a)
    · exact absurd h' hD
  · intro b _ hba
    rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hba, mem_univ a⟩) (sub_self _), mul_zero]
  · intro h; exact absurd (mem_univ a) h

end Ip1Helpers

lemma ip1_nodes_card (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) :
    2 * m ≤ ((Ioc (4 * m) (6 * m)).image (fun n : ℕ => (2 * (n : ZMod q)) ^ 2)).card := by
  rw [card_image_of_injOn, Nat.card_Ioc]
  · omega
  intro n1 hn1 n2 hn2 h12
  simp only [coe_Ioc, Set.mem_Ioc] at hn1 hn2
  dsimp only at h12
  have h12' : ((2 * n1 : ℕ) : ZMod q) ^ 2 = ((2 * n2 : ℕ) : ZMod q) ^ 2 := by
    push_cast; exact h12
  have := NonWolstenholme.eq_of_sq_eq (by omega) (by omega) (by omega) (by omega) h12'
  omega

lemma ip1_poles_inj (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) :
    Function.Injective (fun a : Fin (2 * m) => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2) := by
  intro a b hab
  have := NonWolstenholme.eq_of_sq_eq (q := q) (by omega) (by omega) (by omega) (by omega) hab
  exact Fin.ext (by omega)

lemma ip1_two_n (q n : ℕ) : 2 * (n : ZMod q) = ((2 * n : ℕ) : ZMod q) := by push_cast; ring

lemma ip1_pos (m q : ℕ) (hq : q = 24 * m + 1) (n : ℕ) (hn : n ∈ Ioc (4 * m) (6 * m))
    (a : Fin (2 * m)) :
    2 * (n : ZMod q) + (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 ∧
      2 * (n : ZMod q) - (((a : ℕ) + 1 : ℕ) : ZMod q) ≠ 0 := by
  rw [mem_Ioc] at hn
  have := a.isLt
  rw [ip1_two_n]
  refine ⟨?_, ?_⟩
  · rw [← Nat.cast_add]; exact NonWolstenholme.natCast_ne_zero_of_lt (by omega) (by omega)
  · rw [← Nat.cast_sub (by omega)]
    exact NonWolstenholme.natCast_ne_zero_of_lt (by omega) (by omega)

theorem ip1_E_indep (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Fin (2 * m) → ZMod q)
    (h : ∀ n ∈ Ioc (4 * m) (6 * m), ∑ i, c i * ef ((i : ℕ) + 1) (2 * (n : ZMod q)) = 0) :
    c = 0 := by
  classical
  refine ip1_indep (fun a : Fin (2 * m) => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2)
    (ip1_poles_inj m q hq) (fun a => -2 * (((a : ℕ) + 1 : ℕ) : ZMod q)) ?_ c _
    (ip1_nodes_card m q hq) ?_
  · intro a
    have h2 : ((2 * ((a : ℕ) + 1) : ℕ) : ZMod q) ≠ 0 :=
      NonWolstenholme.natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    intro h0; apply h2; push_cast at h0 ⊢; linear_combination -h0
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    have hn0 := congrArg
      (· * ∏ b : Fin (2 * m), ((2 * (n : ZMod q)) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2))
      (h n hn)
    simp only [zero_mul, sum_mul] at hn0
    rw [← hn0]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_prod_erase univ _ (mem_univ a)]
    obtain ⟨h1, h2⟩ := ip1_pos m q hq n hn a
    have e1 := ip1_ef_mul _ _ h1 h2
    linear_combination
      (-(c a) * ∏ b ∈ univ.erase a, ((2 * (n : ZMod q)) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2))
        * e1

theorem ip1_O_indep (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (c : Fin (2 * m) → ZMod q)
    (h : ∀ n ∈ Ioc (4 * m) (6 * m), ∑ i, c i * of ((i : ℕ) + 1) (2 * (n : ZMod q)) = 0) :
    c = 0 := by
  classical
  refine ip1_indep (fun a : Fin (2 * m) => (((a : ℕ) + 1 : ℕ) : ZMod q) ^ 2)
    (ip1_poles_inj m q hq) (fun _ => 2) ?_ c _ (ip1_nodes_card m q hq) ?_
  · intro a
    have h2 : ((2 : ℕ) : ZMod q) ≠ 0 :=
      NonWolstenholme.natCast_ne_zero_of_lt (by omega) (by have := a.isLt; omega)
    exact_mod_cast h2
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
    have hn0 := congrArg
      (· * ∏ b : Fin (2 * m), ((2 * (n : ZMod q)) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2))
      (h n hn)
    simp only [zero_mul, sum_mul] at hn0
    have hnz : 2 * (n : ZMod q) ≠ 0 := by
      rw [mem_Ioc] at hn
      rw [ip1_two_n]
      exact NonWolstenholme.natCast_ne_zero_of_lt (by omega) (by omega)
    refine (mul_eq_zero.1 ?_).resolve_left hnz
    rw [← hn0, mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_prod_erase univ _ (mem_univ a)]
    obtain ⟨h1, h2⟩ := ip1_pos m q hq n hn a
    have e1 := ip1_of_mul _ _ h1 h2
    linear_combination
      (-(c a) * ∏ b ∈ univ.erase a, ((2 * (n : ZMod q)) ^ 2 - (((b : ℕ) + 1 : ℕ) : ZMod q) ^ 2))
        * e1

theorem det_gram1_ne_zero (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) :
    (Gram1 m (4 * m) (6 * m) : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod q)).det ≠ 0 := by
  classical
  have hcard : Fintype.card (Fin (2 * m)) = Fintype.card (Ioc (4 * m) (6 * m)) := by
    simp only [Fintype.card_fin, Fintype.card_coe, Nat.card_Ioc]
    omega
  let e : Fin (2 * m) ≃ Ioc (4 * m) (6 * m) := Fintype.equivOfCardEq hcard
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod q) := fun i k =>
    ef ((i : ℕ) + 1) (2 * (((e k : ℕ)) : ZMod q))
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod q) := fun k j =>
    of ((j : ℕ) + 1) (2 * (((e k : ℕ)) : ZMod q))
  have hG : (Gram1 m (4 * m) (6 * m) : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod q)) = A * B := by
    ext i j
    simp only [Gram1, A, B]
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e (fun n : Ioc (4 * m) (6 * m) =>
      ef ((i : ℕ) + 1) (2 * ((n : ℕ) : ZMod q)) * of ((j : ℕ) + 1) (2 * ((n : ℕ) : ZMod q)))).symm
  have hA : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv
    apply ip1_E_indep m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simp only [Matrix.vecMul, dotProduct, A, Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact this
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    apply ip1_O_indep m q hq v
    intro n hn
    have := congrFun hv0 (e.symm ⟨n, hn⟩)
    simp only [Matrix.mulVec, dotProduct, B, Equiv.apply_symm_apply, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hG, Matrix.det_mul]
  exact mul_ne_zero hA hB

end NonWolstenholme.Wieferich

end

section
/-
The denominator and the absolute value of `det K1q m`.
-/

open Finset

namespace NonWolstenholme.Wieferich

/-! ### Explicit inverses of the bases -/

lemma bd1_inv_q0 (i : ℤ) :
    Ring.inverse (2 * (-(4 : ℚ)⁻¹) + 2 * (i : ℚ)) = 2 * (((4 * i - 1 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (2 * (-(4 : ℚ)⁻¹) + 2 * (i : ℚ)) = (4 * i - 1) / 2 by ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma bd1_inv_q1 (i : ℤ) :
    Ring.inverse (2 * (-(4 : ℚ)⁻¹) + 1 + 2 * (i : ℚ)) = 2 * (((4 * i + 1 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (2 * (-(4 : ℚ)⁻¹) + 1 + 2 * (i : ℚ)) = (4 * i + 1) / 2 by ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma bd1_inv_q2 (i : ℤ) :
    Ring.inverse (2 * (-(4 : ℚ)⁻¹) - 1 + 2 * (i : ℚ)) = 2 * (((4 * i - 3 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (2 * (-(4 : ℚ)⁻¹) - 1 + 2 * (i : ℚ)) = (4 * i - 3) / 2 by ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma bd1_inv_s0 (i : ℤ) :
    Ring.inverse (2 * (-(6 : ℚ)⁻¹) + 2 * (i : ℚ)) = 3 * (((6 * i - 1 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (2 * (-(6 : ℚ)⁻¹) + 2 * (i : ℚ)) = (6 * i - 1) / 3 by ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma bd1_inv_s1 (i : ℤ) :
    Ring.inverse (2 * (-(6 : ℚ)⁻¹) + 1 + 2 * (i : ℚ)) = 3 * (((6 * i + 2 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (2 * (-(6 : ℚ)⁻¹) + 1 + 2 * (i : ℚ)) = (6 * i + 2) / 3 by ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma bd1_inv_s2 (i : ℤ) :
    Ring.inverse (2 * (-(6 : ℚ)⁻¹) - 1 + 2 * (i : ℚ)) = 3 * (((6 * i - 4 : ℤ)) : ℚ)⁻¹ := by
  rw [Ring.inverse_eq_inv, show (2 * (-(6 : ℚ)⁻¹) - 1 + 2 * (i : ℚ)) = (6 * i - 4) / 3 by ring,
    inv_div]
  push_cast
  rw [div_eq_mul_inv]

lemma bd1_coef11 (d : ℤ) : (coef 1 1 1 d : ℚ) = (d : ℚ)⁻¹ := by
  simp [coef, Ring.inverse_eq_inv]

lemma bd1_entry_smul (c : ℚ) (f : ℤ → ℕ → ℚ) (a b : ℕ) :
    c * entry f a 1 b 1 = entry (fun u k => c * f u k) a 1 b 1 := by
  simp only [entry, PF, Finset.Icc_self, Finset.sum_singleton]
  split_ifs <;> ring

/-! ### `p`-adic estimates -/

/-- An integer whose `p`-adic valuation is at most `c`. -/
def bd1Good (p c : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ¬ (p : ℤ) ^ (c + 1) ∣ n

/-- The selected indices for `p > 2m`. -/
def bd1sel (m p a : ℕ) : ℕ :=
  if p ≤ 2 * m + a ∨ (Even a ∧ p ≤ 3 * a + 1) ∨ (Odd a ∧ p ≤ 2 * a + 3) then 1 else 0

lemma bd1_not_dvd (n : ℤ) (q : ℕ) (hn : n ≠ 0) (hlt : n.natAbs < q) : ¬ (q : ℤ) ∣ n := by
  intro h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.ofNat_dvd_left.mp h)
  omega

lemma bd1_le_of_dvd (n : ℤ) (q : ℕ) (hn : n ≠ 0) (h : (q : ℤ) ∣ n) : q ≤ n.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.ofNat_dvd_left.mp h)

lemma bd1_good_of_lt (p c : ℕ) (n : ℤ) (hn : n ≠ 0) (hlt : n.natAbs < p ^ (c + 1)) :
    bd1Good p c n := by
  refine ⟨hn, ?_⟩
  have := bd1_not_dvd n (p ^ (c + 1)) hn hlt
  push_cast at this
  exact this

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma bd1_pn_inv (n : ℤ) (c : ℕ) (hn : n ≠ 0) (h : ¬ (p : ℤ) ^ (c + 1) ∣ n) :
    padicNorm p ((n : ℚ)⁻¹) ≤ (p : ℚ) ^ c := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [padicNorm.eq_zpow_of_nonzero (inv_ne_zero hn0), padicValRat.inv, neg_neg,
    padicValRat.of_int]
  have hv : padicValInt p n ≤ c := by
    by_contra hc
    exact h ((padicValInt_dvd_iff (c + 1) n).2 (Or.inr (by omega)))
  rw [zpow_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) hv

lemma bd1_good0_two (n k : ℤ) (hn : n = 2 * k) (hk : k ≠ 0) (hlt : k.natAbs < p)
    (hp2 : p ≠ 2) : bd1Good p 0 n := by
  refine ⟨by omega, fun h => ?_⟩
  rw [zero_add, pow_one, hn] at h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases hpz.dvd_or_dvd h with h2 | h2
  · have := Int.le_of_dvd (by norm_num) h2
    have := hp.out.two_le
    omega
  · exact bd1_not_dvd k p hk hlt h2

lemma bd1_pn_two : padicNorm p (2 : ℚ) ≤ 1 := by simpa using padicNorm.of_nat (p := p) 2

lemma bd1_pn_three : padicNorm p (3 : ℚ) ≤ 1 := by simpa using padicNorm.of_nat (p := p) 3

lemma bd1_pn_half (e : ℕ) (he : p = 2 → 1 ≤ e) : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e := by
  have h2 := hp.out.two_le
  have hlt : (2 : ℤ).natAbs < p ^ (e + 1) := by
    rcases Nat.lt_or_ge 2 p with h | h
    · calc (2 : ℤ).natAbs = 2 := rfl
        _ < p := h
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · have hp2 : p = 2 := by omega
      have he1 := he hp2
      rw [hp2]
      calc (2 : ℤ).natAbs = 2 := rfl
        _ < 2 ^ (1 + 1) := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := bd1_pn_inv (p := p) 2 e (by norm_num) (bd1_good_of_lt p e 2 (by norm_num) hlt).2
  rwa [Int.cast_ofNat] at this

lemma bd1_pn_rsum (n : ℤ) (g : ℤ → ℚ) (N : ℚ) (hN : 0 ≤ N)
    (h : ∀ i, (0 < i ∧ i ≤ n) ∨ (n < i ∧ i ≤ 0) → padicNorm p (g i) ≤ N) :
    padicNorm p (rsum n g) ≤ N := by
  unfold rsum
  refine le_trans padicNorm.sub (max_le ?_ ?_)
  · exact padicNorm.sum_le' (fun i hi => h i (Or.inl (by simpa [mem_Ioc] using hi))) hN
  · exact padicNorm.sum_le' (fun i hi => h i (Or.inr (by simpa [mem_Ioc] using hi))) hN

lemma bd1_pn_Dd_gen (z : ℚ) (A0 A1 A2 : ℤ → ℤ) (q : ℚ) (hq : padicNorm p q ≤ 1)
    (e0 : ∀ i : ℤ, Ring.inverse (2 * z + 2 * (i : ℚ)) = q * ((A0 i : ℤ) : ℚ)⁻¹)
    (e1 : ∀ i : ℤ, Ring.inverse (2 * z + 1 + 2 * (i : ℚ)) = q * ((A1 i : ℤ) : ℚ)⁻¹)
    (e2 : ∀ i : ℤ, Ring.inverse (2 * z - 1 + 2 * (i : ℚ)) = q * ((A2 i : ℤ) : ℚ)⁻¹)
    (u : ℤ) (k c e : ℕ) (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e)
    (h0 : u % 2 = 0 → ∀ i : ℤ, (0 < i ∧ i ≤ u / 2) ∨ (u / 2 < i ∧ i ≤ 0) → bd1Good p c (A0 i))
    (h1 : u % 2 = 1 → ∀ i : ℤ, (0 < i ∧ i ≤ (u - 1) / 2) ∨ ((u - 1) / 2 < i ∧ i ≤ 0) →
      bd1Good p c (A1 i))
    (h2 : u % 2 = 1 → ∀ i : ℤ, (0 < i ∧ i ≤ (u + 1) / 2) ∨ ((u + 1) / 2 < i ∧ i ≤ 0) →
      bd1Good p c (A2 i)) :
    padicNorm p (Dd z u k) ≤ (p : ℚ) ^ (e + k * c) := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hterm : ∀ n : ℤ, bd1Good p c n →
      padicNorm p ((q * (n : ℚ)⁻¹) ^ k) ≤ (p : ℚ) ^ (k * c) := by
    intro n hn
    apply pn_pow_le
    rw [padicNorm.mul]
    calc _ ≤ 1 * (p : ℚ) ^ c :=
          mul_le_mul hq (bd1_pn_inv n c hn.1 hn.2) (padicNorm.nonneg _) zero_le_one
      _ = _ := one_mul _
  unfold Dd
  split_ifs with hu
  · have hu' : u % 2 = 0 := Int.even_iff.mp hu
    refine le_trans (bd1_pn_rsum _ _ ((p : ℚ) ^ (k * c)) (by positivity) (fun i hi => ?_))
      (pow_le_pow_right₀ hp1 (Nat.le_add_left _ _))
    simp only [e0]
    exact hterm _ (h0 hu' i hi)
  · have hu' : u % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one u with h | h
      · exact absurd (Int.even_iff.mpr h) hu
      · exact h
    rw [padicNorm.mul, Ring.inverse_eq_inv (2 : ℚ), pow_add]
    refine mul_le_mul he (le_trans padicNorm.nonarchimedean (max_le ?_ ?_)) (padicNorm.nonneg _)
      (by positivity)
    · exact bd1_pn_rsum _ _ _ (by positivity)
        (fun i hi => by simp only [e1]; exact hterm _ (h1 hu' i hi))
    · exact bd1_pn_rsum _ _ _ (by positivity)
        (fun i hi => by simp only [e2]; exact hterm _ (h2 hu' i hi))

lemma bd1_pn_Dd4 (u : ℤ) (k c e : ℕ) (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e)
    (h0 : u % 2 = 0 → ∀ i : ℤ, (0 < i ∧ i ≤ u / 2) ∨ (u / 2 < i ∧ i ≤ 0) →
      bd1Good p c (4 * i - 1))
    (h1 : u % 2 = 1 → ∀ i : ℤ, (0 < i ∧ i ≤ (u - 1) / 2) ∨ ((u - 1) / 2 < i ∧ i ≤ 0) →
      bd1Good p c (4 * i + 1))
    (h2 : u % 2 = 1 → ∀ i : ℤ, (0 < i ∧ i ≤ (u + 1) / 2) ∨ ((u + 1) / 2 < i ∧ i ≤ 0) →
      bd1Good p c (4 * i - 3)) :
    padicNorm p (Dd (-(4 : ℚ)⁻¹) u k) ≤ (p : ℚ) ^ (e + k * c) :=
  bd1_pn_Dd_gen _ (fun i => 4 * i - 1) (fun i => 4 * i + 1) (fun i => 4 * i - 3) 2 bd1_pn_two
    bd1_inv_q0 bd1_inv_q1 bd1_inv_q2 u k c e he h0 h1 h2

lemma bd1_pn_Dd6 (u : ℤ) (k c e : ℕ) (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e)
    (h0 : u % 2 = 0 → ∀ i : ℤ, (0 < i ∧ i ≤ u / 2) ∨ (u / 2 < i ∧ i ≤ 0) →
      bd1Good p c (6 * i - 1))
    (h1 : u % 2 = 1 → ∀ i : ℤ, (0 < i ∧ i ≤ (u - 1) / 2) ∨ ((u - 1) / 2 < i ∧ i ≤ 0) →
      bd1Good p c (6 * i + 2))
    (h2 : u % 2 = 1 → ∀ i : ℤ, (0 < i ∧ i ≤ (u + 1) / 2) ∨ ((u + 1) / 2 < i ∧ i ≤ 0) →
      bd1Good p c (6 * i - 4)) :
    padicNorm p (Dd (-(6 : ℚ)⁻¹) u k) ≤ (p : ℚ) ^ (e + k * c) :=
  bd1_pn_Dd_gen _ (fun i => 6 * i - 1) (fun i => 6 * i + 2) (fun i => 6 * i - 4) 3 bd1_pn_three
    bd1_inv_s0 bd1_inv_s1 bd1_inv_s2 u k c e he h0 h1 h2

lemma bd1_pn_entry_f (f : ℤ → ℕ → ℚ) (a b ca cb e Ta Tb : ℕ)
    (hfa : ∀ x : ℤ, (x = a ∨ x = -a) → ∀ k : ℕ, padicNorm p (f x k) ≤ (p : ℚ) ^ (e + k * ca))
    (hfb : ∀ y : ℤ, (y = b ∨ y = -b) → ∀ k : ℕ, padicNorm p (f y k) ≤ (p : ℚ) ^ (e + k * cb))
    (hdiag : a = b → e + 2 * ca ≤ Ta + Tb)
    (hd : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → x ≠ y → ∃ δ : ℕ,
      padicNorm p (((y - x : ℤ) : ℚ)⁻¹) ≤ (p : ℚ) ^ δ ∧ δ + e + ca ≤ Ta + Tb ∧
        δ + e + cb ≤ Ta + Tb) :
    padicNorm p (entry f a 1 b 1) ≤ (p : ℚ) ^ (Ta + Tb) := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  apply pn_entry_le
  intro x y hx hy
  apply pn_PF_le _ _ _ _ _ _ (by positivity)
  · intro hxy
    have hab : a = b := by omega
    exact le_trans (hfa x hx 2) (pow_le_pow_right₀ hp1 (hdiag hab))
  · intro hxy k hk
    rw [Finset.Icc_self, Finset.mem_singleton] at hk
    subst hk
    obtain ⟨δ, h1, h2, -⟩ := hd x y hx hy hxy
    rw [bd1_coef11, padicNorm.mul]
    calc _ ≤ (p : ℚ) ^ δ * (p : ℚ) ^ (e + 1 * ca) :=
          mul_le_mul h1 (hfa x hx 1) (padicNorm.nonneg _) (by positivity)
      _ = (p : ℚ) ^ (δ + (e + 1 * ca)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 (by omega)
  · intro hxy k hk
    rw [Finset.Icc_self, Finset.mem_singleton] at hk
    subst hk
    obtain ⟨δ, h1, -, h3⟩ := hd x y hx hy hxy
    rw [bd1_coef11, padicNorm.mul,
      show ((x - y : ℤ) : ℚ) = -((y - x : ℤ) : ℚ) by push_cast; ring, inv_neg, padicNorm.neg]
    calc _ ≤ (p : ℚ) ^ δ * (p : ℚ) ^ (e + 1 * cb) :=
          mul_le_mul h1 (hfb y hy 1) (padicNorm.nonneg _) (by positivity)
      _ = (p : ℚ) ^ (δ + (e + 1 * cb)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 (by omega)

lemma bd1_pn_odd_part (a b e Ta Tb : ℕ) (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e)
    (hd : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → x ≠ y → ∃ δ : ℕ,
      padicNorm p (((y - x : ℤ) : ℚ)⁻¹) ≤ (p : ℚ) ^ δ ∧ δ + 2 * e ≤ Ta + Tb) :
    padicNorm p (Ring.inverse 4 * entry oddInd a 1 b 1) ≤ (p : ℚ) ^ (Ta + Tb) := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h4 : padicNorm p (Ring.inverse (4 : ℚ)) ≤ (p : ℚ) ^ (2 * e) := by
    rw [Ring.inverse_eq_inv, show (4 : ℚ)⁻¹ = 2⁻¹ * 2⁻¹ by norm_num, padicNorm.mul, two_mul,
      pow_add]
    exact mul_le_mul he he (padicNorm.nonneg _) (by positivity)
  have hodd : ∀ x : ℤ, padicNorm p (oddInd x 1 : ℚ) ≤ 1 := by
    intro x
    unfold oddInd
    split_ifs <;> simp
  rw [bd1_entry_smul]
  apply pn_entry_le
  intro x y hx hy
  apply pn_PF_le _ _ _ _ _ _ (by positivity)
  · intro _
    have h0 : (oddInd x (1 + 1) : ℚ) = 0 := by simp [oddInd]
    simp only [h0, mul_zero, padicNorm.zero]
    positivity
  · intro hxy k hk
    rw [Finset.Icc_self, Finset.mem_singleton] at hk
    subst hk
    obtain ⟨δ, h1, h2⟩ := hd x y hx hy hxy
    rw [bd1_coef11, padicNorm.mul, padicNorm.mul]
    calc _ ≤ (p : ℚ) ^ δ * ((p : ℚ) ^ (2 * e) * 1) :=
          mul_le_mul h1 (mul_le_mul h4 (hodd x) (padicNorm.nonneg _) (by positivity))
            (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)) (by positivity)
      _ = (p : ℚ) ^ (δ + 2 * e) := by rw [mul_one, pow_add]
      _ ≤ _ := pow_le_pow_right₀ hp1 h2
  · intro hxy k hk
    rw [Finset.Icc_self, Finset.mem_singleton] at hk
    subst hk
    obtain ⟨δ, h1, h2⟩ := hd x y hx hy hxy
    rw [bd1_coef11, padicNorm.mul, padicNorm.mul,
      show ((x - y : ℤ) : ℚ) = -((y - x : ℤ) : ℚ) by push_cast; ring, inv_neg, padicNorm.neg]
    calc _ ≤ (p : ℚ) ^ δ * ((p : ℚ) ^ (2 * e) * 1) :=
          mul_le_mul h1 (mul_le_mul h4 (hodd y) (padicNorm.nonneg _) (by positivity))
            (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)) (by positivity)
      _ = (p : ℚ) ^ (δ + 2 * e) := by rw [mul_one, pow_add]
      _ ≤ _ := pow_le_pow_right₀ hp1 h2

lemma bd1_pn_entry_K (a b ca cb e Ta Tb : ℕ) (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e)
    (hfa : ∀ z : ℚ, (z = -(4 : ℚ)⁻¹ ∨ z = -(6 : ℚ)⁻¹) → ∀ x : ℤ, (x = a ∨ x = -a) →
      ∀ k : ℕ, padicNorm p (Dd z x k) ≤ (p : ℚ) ^ (e + k * ca))
    (hfb : ∀ z : ℚ, (z = -(4 : ℚ)⁻¹ ∨ z = -(6 : ℚ)⁻¹) → ∀ y : ℤ, (y = b ∨ y = -b) →
      ∀ k : ℕ, padicNorm p (Dd z y k) ≤ (p : ℚ) ^ (e + k * cb))
    (hdiag : a = b → e + 2 * ca ≤ Ta + Tb)
    (hd : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → x ≠ y → ∃ δ : ℕ,
      padicNorm p (((y - x : ℤ) : ℚ)⁻¹) ≤ (p : ℚ) ^ δ ∧ δ + e + ca ≤ Ta + Tb ∧
        δ + e + cb ≤ Ta + Tb ∧ δ + 2 * e ≤ Ta + Tb) :
    padicNorm p (entry (Dd (-(4 : ℚ)⁻¹)) a 1 b 1 - entry (Dd (-(6 : ℚ)⁻¹)) a 1 b 1
      + Ring.inverse 4 * entry oddInd a 1 b 1) ≤ (p : ℚ) ^ (Ta + Tb) := by
  have hd1 : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → x ≠ y → ∃ δ : ℕ,
      padicNorm p (((y - x : ℤ) : ℚ)⁻¹) ≤ (p : ℚ) ^ δ ∧ δ + e + ca ≤ Ta + Tb ∧
        δ + e + cb ≤ Ta + Tb := by
    intro x y hx hy hxy
    obtain ⟨δ, h1, h2, h3, -⟩ := hd x y hx hy hxy
    exact ⟨δ, h1, h2, h3⟩
  have hd2 : ∀ x y : ℤ, (x = a ∨ x = -a) → (y = b ∨ y = -b) → x ≠ y → ∃ δ : ℕ,
      padicNorm p (((y - x : ℤ) : ℚ)⁻¹) ≤ (p : ℚ) ^ δ ∧ δ + 2 * e ≤ Ta + Tb := by
    intro x y hx hy hxy
    obtain ⟨δ, h1, -, -, h4⟩ := hd x y hx hy hxy
    exact ⟨δ, h1, h4⟩
  refine le_trans padicNorm.nonarchimedean (max_le (le_trans padicNorm.sub (max_le ?_ ?_))
    (bd1_pn_odd_part a b e Ta Tb he hd2))
  · exact bd1_pn_entry_f _ a b ca cb e Ta Tb (hfa _ (Or.inl rfl)) (hfb _ (Or.inl rfl)) hdiag hd1
  · exact bd1_pn_entry_f _ a b ca cb e Ta Tb (hfa _ (Or.inr rfl)) (hfb _ (Or.inr rfl)) hdiag hd1

/-! #### The case `p ≤ 2m` -/

lemma bd1_Dd_small (m a D e : ℕ) (ha : a ≤ 2 * m) (hD : 6 * m + 12 < p ^ (D + 1))
    (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e) (z : ℚ) (hz : z = -(4 : ℚ)⁻¹ ∨ z = -(6 : ℚ)⁻¹)
    (x : ℤ) (hx : x = a ∨ x = -a) (k : ℕ) :
    padicNorm p (Dd z x k) ≤ (p : ℚ) ^ (e + k * D) := by
  rcases hz with rfl | rfl
  · exact bd1_pn_Dd4 x k D e he
      (fun _ i hi => bd1_good_of_lt p D _ (by omega) (by omega))
      (fun _ i hi => bd1_good_of_lt p D _ (by omega) (by omega))
      (fun _ i hi => bd1_good_of_lt p D _ (by omega) (by omega))
  · exact bd1_pn_Dd6 x k D e he
      (fun _ i hi => bd1_good_of_lt p D _ (by omega) (by omega))
      (fun _ i hi => bd1_good_of_lt p D _ (by omega) (by omega))
      (fun _ i hi => bd1_good_of_lt p D _ (by omega) (by omega))

lemma bd1_entry_small (m D e : ℕ) (hD : 6 * m + 12 < p ^ (D + 1))
    (he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ e) (i j : Fin (2 * m)) :
    padicNorm p (K1q m i j) ≤ (p : ℚ) ^ ((D + e) + (D + e)) := by
  have hi := i.isLt
  have hj := j.isLt
  show padicNorm p (entry (Dd (-(4 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    - entry (Dd (-(6 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    + Ring.inverse 4 * entry oddInd ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1) ≤ _
  apply bd1_pn_entry_K ((i : ℕ) + 1) ((j : ℕ) + 1) D D e (D + e) (D + e) he
  · intro z hz x hx k
    exact bd1_Dd_small m _ D e (by omega) hD he z hz x hx k
  · intro z hz x hx k
    exact bd1_Dd_small m _ D e (by omega) hD he z hz x hx k
  · intro _
    omega
  · intro x y hx hy hxy
    exact ⟨D, pn_inv_int_le (p := p) (y - x) D (by omega) (by omega), by omega, by omega,
      by omega⟩

/-! #### The case `p > 2m` -/

lemma bd1_Dd_large (m a : ℕ) (hpm : 2 * m < p) (hp2 : p ≠ 2) (ha : a ≤ 2 * m)
    (hsq : 6 * m + 12 < p ^ (1 + 1)) (z : ℚ) (hz : z = -(4 : ℚ)⁻¹ ∨ z = -(6 : ℚ)⁻¹)
    (x : ℤ) (hx : x = a ∨ x = -a) (k : ℕ) :
    padicNorm p (Dd z x k) ≤ (p : ℚ) ^ (0 + k * bd1sel m p a) := by
  have he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ 0 := bd1_pn_half 0 (fun h => absurd h hp2)
  unfold bd1sel
  split_ifs with hs
  · rcases hz with rfl | rfl
    · exact bd1_pn_Dd4 x k 1 0 he
        (fun _ i hi => bd1_good_of_lt p 1 _ (by omega) (by omega))
        (fun _ i hi => bd1_good_of_lt p 1 _ (by omega) (by omega))
        (fun _ i hi => bd1_good_of_lt p 1 _ (by omega) (by omega))
    · exact bd1_pn_Dd6 x k 1 0 he
        (fun _ i hi => bd1_good_of_lt p 1 _ (by omega) (by omega))
        (fun _ i hi => bd1_good_of_lt p 1 _ (by omega) (by omega))
        (fun _ i hi => bd1_good_of_lt p 1 _ (by omega) (by omega))
  · simp only [Nat.even_iff, Nat.odd_iff, not_or, not_and, not_le] at hs
    obtain ⟨hs1, hs2, -⟩ := hs
    have hp01 : p ^ (0 + 1) = p := by simp
    rcases hz with rfl | rfl
    · exact bd1_pn_Dd4 x k 0 0 he
        (fun _ i hi => bd1_good_of_lt p 0 _ (by omega) (by omega))
        (fun _ i hi => bd1_good_of_lt p 0 _ (by omega) (by omega))
        (fun _ i hi => bd1_good_of_lt p 0 _ (by omega) (by omega))
    · exact bd1_pn_Dd6 x k 0 0 he
        (fun hu i hi => by
          have h3 := hs2 (by omega)
          exact bd1_good_of_lt p 0 _ (by omega) (by omega))
        (fun _ i hi => bd1_good0_two _ (3 * i + 1) (by ring) (by omega) (by omega) hp2)
        (fun _ i hi => bd1_good0_two _ (3 * i - 2) (by ring) (by omega) (by omega) hp2)

lemma bd1_entry_large (m : ℕ) (hm : 2 ≤ m) (hpm : 2 * m < p) (i j : Fin (2 * m)) :
    padicNorm p (K1q m i j) ≤ (p : ℚ) ^ (bd1sel m p ((i : ℕ) + 1) + bd1sel m p ((j : ℕ) + 1)) := by
  have hi := i.isLt
  have hj := j.isLt
  have hp2 : p ≠ 2 := by omega
  have hsq : 6 * m + 12 < p ^ (1 + 1) := by
    have := Nat.mul_le_mul hpm hpm
    rw [show (1 : ℕ) + 1 = 2 from rfl, pow_two]
    nlinarith
  have he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ 0 := bd1_pn_half 0 (fun h => absurd h hp2)
  show padicNorm p (entry (Dd (-(4 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    - entry (Dd (-(6 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    + Ring.inverse 4 * entry oddInd ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1) ≤ _
  apply bd1_pn_entry_K _ _ (bd1sel m p ((i : ℕ) + 1)) (bd1sel m p ((j : ℕ) + 1)) 0 _ _ he
  · intro z hz x hx k
    exact bd1_Dd_large m _ hpm hp2 (by omega) hsq z hz x hx k
  · intro z hz x hx k
    exact bd1_Dd_large m _ hpm hp2 (by omega) hsq z hz x hx k
  · intro hab
    rw [hab]
    omega
  · intro x y hx hy hxy
    by_cases hd : (p : ℤ) ∣ (y - x)
    · have hle := bd1_le_of_dvd (y - x) p (by omega) hd
      have hsa : bd1sel m p ((i : ℕ) + 1) = 1 := by
        unfold bd1sel
        rw [if_pos (Or.inl (by omega))]
      have hsb : bd1sel m p ((j : ℕ) + 1) = 1 := by
        unfold bd1sel
        rw [if_pos (Or.inl (by omega))]
      refine ⟨1, bd1_pn_inv _ 1 (by omega) (bd1_good_of_lt p 1 _ (by omega) (by omega)).2,
        ?_, ?_, ?_⟩ <;> omega
    · refine ⟨0, bd1_pn_inv _ 0 (by omega) (by rwa [zero_add, pow_one]), ?_, ?_, ?_⟩ <;> omega

end Padic

theorem padicNorm_det_K1q_le (m p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) :
    padicNorm p (K1q m).det ≤ (p : ℚ) ^ (denBound1 m p) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  by_cases hpm : p ≤ 2 * m
  · have hD : 6 * m + 12 < p ^ (Nat.log p (6 * m + 12) + 1) := Nat.lt_pow_succ_log_self hp1 _
    have he : padicNorm p (2⁻¹ : ℚ) ≤ (p : ℚ) ^ (if p = 2 then 1 else 0) :=
      bd1_pn_half _ (fun h => by simp [h])
    have h := pn_det_le (p := p) (K1q m)
      (fun _ => Nat.log p (6 * m + 12) + (if p = 2 then 1 else 0))
      (fun i j => bd1_entry_small m _ _ hD he i j)
    refine le_trans h (le_of_eq ?_)
    congr 1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    unfold denBound1
    split_ifs with h2
    · subst h2
      ring
    · ring
  · rw [not_le] at hpm
    have h := pn_det_le (p := p) (K1q m) (fun i => bd1sel m p ((i : ℕ) + 1))
      (fun i j => bd1_entry_large m hm hpm i j)
    refine le_trans h (le_of_eq ?_)
    congr 1
    unfold denBound1
    rw [if_neg (by omega), if_neg (by omega), Finset.card_filter]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun a => bd1sel m p (a + 1)) (2 * m), ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_add' (fun a => bd1sel m p a) 0 (2 * m) 1, zero_add,
      Finset.Ico_add_one_right_eq_Icc]
    rfl

/-! ### The absolute value -/

lemma bd1_abs_rsum (n : ℤ) (g : ℤ → ℚ) (M : ℚ) (L : ℕ) (hL : n.natAbs ≤ L) (hM : 0 ≤ M)
    (h : ∀ i, (0 < i ∧ i ≤ n) ∨ (n < i ∧ i ≤ 0) → |g i| ≤ M) : |rsum n g| ≤ L * M := by
  unfold rsum
  refine le_trans (abs_sub _ _) ?_
  have h1 : |∑ i ∈ Ioc 0 n, g i| ≤ (n.toNat : ℚ) * M := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ M
      (fun i hi => h i (Or.inl (by simpa [mem_Ioc] using hi)))) ?_
    rw [Int.card_Ioc, nsmul_eq_mul, sub_zero]
  have h2 : |∑ i ∈ Ioc n 0, g i| ≤ ((-n).toNat : ℚ) * M := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul _ _ M
      (fun i hi => h i (Or.inr (by simpa [mem_Ioc] using hi)))) ?_
    rw [Int.card_Ioc, nsmul_eq_mul, zero_sub]
  have h3 : ((n.toNat : ℕ) : ℚ) + (((-n).toNat : ℕ) : ℚ) ≤ L := by
    exact_mod_cast (by omega : n.toNat + (-n).toNat ≤ L)
  nlinarith

lemma bd1_abs_term (q : ℚ) (hq0 : 0 ≤ q) (hq : q ≤ 3) (n : ℤ) (k : ℕ) (hk : k ≤ 2) :
    |(q * (n : ℚ)⁻¹) ^ k| ≤ 9 := by
  rw [abs_pow, abs_mul, abs_of_nonneg hq0]
  have h1 : q * |(n : ℚ)⁻¹| ≤ 3 := by
    have := abs_inv_int_le n
    nlinarith [abs_nonneg ((n : ℚ)⁻¹)]
  calc (q * |(n : ℚ)⁻¹|) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
    _ = 9 := by norm_num

lemma bd1_abs_Dd_gen (z : ℚ) (A0 A1 A2 : ℤ → ℤ) (q : ℚ) (hq0 : 0 ≤ q) (hq : q ≤ 3)
    (e0 : ∀ i : ℤ, Ring.inverse (2 * z + 2 * (i : ℚ)) = q * ((A0 i : ℤ) : ℚ)⁻¹)
    (e1 : ∀ i : ℤ, Ring.inverse (2 * z + 1 + 2 * (i : ℚ)) = q * ((A1 i : ℤ) : ℚ)⁻¹)
    (e2 : ∀ i : ℤ, Ring.inverse (2 * z - 1 + 2 * (i : ℚ)) = q * ((A2 i : ℤ) : ℚ)⁻¹)
    (m : ℕ) (u : ℤ) (k : ℕ) (hk : k ≤ 2) (hu : u.natAbs ≤ 2 * m) :
    |Dd z u k| ≤ 9 * (m + 1) := by
  unfold Dd
  split_ifs with h
  · refine le_trans (bd1_abs_rsum (u / 2) _ 9 (m + 1) (by omega) (by norm_num) (fun i _ => ?_))
      (le_of_eq (by push_cast; ring))
    simp only [e0]
    exact bd1_abs_term q hq0 hq _ k hk
  · rw [abs_mul, Ring.inverse_eq_inv (2 : ℚ), abs_of_pos (by norm_num : (0 : ℚ) < 2⁻¹)]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (bd1_abs_rsum ((u - 1) / 2) _ 9 (m + 1) (by omega) (by norm_num) (fun i _ => ?_))
      (bd1_abs_rsum ((u + 1) / 2) _ 9 (m + 1) (by omega) (by norm_num) (fun i _ => ?_)))
      (by norm_num)) (le_of_eq ?_)
    · simp only [e1]
      exact bd1_abs_term q hq0 hq _ k hk
    · simp only [e2]
      exact bd1_abs_term q hq0 hq _ k hk
    · push_cast
      ring

lemma bd1_abs_Dd (z : ℚ) (hz : z = -(4 : ℚ)⁻¹ ∨ z = -(6 : ℚ)⁻¹) (m : ℕ) (u : ℤ) (k : ℕ)
    (hk : k ≤ 2) (hu : u.natAbs ≤ 2 * m) : |Dd z u k| ≤ 9 * (m + 1) := by
  rcases hz with rfl | rfl
  · exact bd1_abs_Dd_gen _ (fun i => 4 * i - 1) (fun i => 4 * i + 1) (fun i => 4 * i - 3) 2
      (by norm_num) (by norm_num) bd1_inv_q0 bd1_inv_q1 bd1_inv_q2 m u k hk hu
  · exact bd1_abs_Dd_gen _ (fun i => 6 * i - 1) (fun i => 6 * i + 2) (fun i => 6 * i - 4) 3
      (by norm_num) (by norm_num) bd1_inv_s0 bd1_inv_s1 bd1_inv_s2 m u k hk hu

lemma bd1_abs_PF11 (f : ℤ → ℕ → ℚ) (x y : ℤ) (M : ℚ) (hM : 0 ≤ M)
    (hf : ∀ u k, (u = x ∨ u = y) → 1 ≤ k → k ≤ 2 → |f u k| ≤ M) :
    |PF f x 1 y 1| ≤ 2 * M := by
  unfold PF
  split_ifs with hxy
  · have := hf x (1 + 1) (Or.inl rfl) (by norm_num) (by norm_num)
    linarith
  · simp only [Finset.Icc_self, Finset.sum_singleton, bd1_coef11]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have h1 := abs_inv_int_le (y - x)
    have h2 := abs_inv_int_le (x - y)
    have h3 := hf x 1 (Or.inl rfl) le_rfl (by norm_num)
    have h4 := hf y 1 (Or.inr rfl) le_rfl (by norm_num)
    nlinarith [abs_nonneg ((((y - x : ℤ)) : ℚ)⁻¹), abs_nonneg ((((x - y : ℤ)) : ℚ)⁻¹),
      abs_nonneg (f x 1), abs_nonneg (f y 1)]

lemma bd1_abs_entry11 (f : ℤ → ℕ → ℚ) (a b : ℕ) (M : ℚ) (hM : 0 ≤ M)
    (hf : ∀ u : ℤ, (u = a ∨ u = -a ∨ u = b ∨ u = -b) → ∀ k, 1 ≤ k → k ≤ 2 → |f u k| ≤ M) :
    |entry f a 1 b 1| ≤ 8 * M := by
  have := abs_entry_le f a 1 b 1 (2 * M) (fun x y hx hy => bd1_abs_PF11 f x y M hM
    (fun u k hu hk1 hk2 => hf u (by omega) k hk1 hk2))
  linarith

lemma bd1_abs_K1q_entry (m : ℕ) (hm : 1 ≤ m) (i j : Fin (2 * m)) : |K1q m i j| ≤ 1000 * m := by
  have hi := i.isLt
  have hj := j.isLt
  have hD : ∀ z : ℚ, (z = -(4 : ℚ)⁻¹ ∨ z = -(6 : ℚ)⁻¹) →
      |entry (Dd z) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1| ≤ 8 * (9 * (m + 1)) := by
    intro z hz
    apply bd1_abs_entry11 _ _ _ _ (by positivity)
    intro u hu k _ hk2
    exact bd1_abs_Dd z hz m u k hk2 (by omega)
  have h1 := hD _ (Or.inl rfl)
  have h2 := hD _ (Or.inr rfl)
  have h3 : |entry (oddInd : ℤ → ℕ → ℚ) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1| ≤ 8 * 1 :=
    bd1_abs_entry11 _ _ _ 1 zero_le_one (fun u _ k _ _ => by unfold oddInd; split_ifs <;> simp)
  show |entry (Dd (-(4 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    - entry (Dd (-(6 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1
    + Ring.inverse 4 * entry oddInd ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1| ≤ _
  rw [Ring.inverse_eq_inv (4 : ℚ)]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 4⁻¹)]
  have h5 := abs_sub (entry (Dd (-(4 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1)
    (entry (Dd (-(6 : ℚ)⁻¹)) ((i : ℕ) + 1) 1 ((j : ℕ) + 1) 1)
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  linarith

theorem abs_det_K1q_le (m : ℕ) (hm : 1 ≤ m) :
    |(K1q m).det| ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) * (1000 * m) ^ (2 * m) := by
  have h := Matrix.det_le (A := K1q m) (abv := AbsoluteValue.abs) (x := 1000 * (m : ℚ))
    (fun i j => bd1_abs_K1q_entry m hm i j)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  have hf : (((2 * m).factorial : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) ^ (2 * m) := by
    exact_mod_cast Nat.factorial_le_pow _
  calc |(K1q m).det| = AbsoluteValue.abs (K1q m).det := rfl
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

end NonWolstenholme.Wieferich

end

section
/-
The two sums over primes, evaluated with the prime number theorem.
-/

open Finset Real
open Filter Topology Chebyshev Asymptotics

namespace NonWolstenholme

/-- `∑_{p ≤ X} (X - p) log p`. -/
noncomputable def primeRamp (X : ℝ) : ℝ := ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p

theorem primeRamp_nat (n : ℕ) : primeRamp n = ∑ j ∈ range n, θ (j : ℝ) := by
  induction n with
  | zero => simp [primeRamp, Finset.filter_singleton, Nat.not_prime_zero]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [primeRamp, Nat.floor_natCast, sum_filter]
    rw [sum_Icc_succ_top (by omega)]
    rw [theta_eq_sum_Icc, Nat.floor_natCast, sum_filter, ← sum_add_distrib]
    push_cast
    simp only [sub_self, zero_mul, ite_self, add_zero]
    apply sum_congr rfl; intro p _
    split_ifs <;> ring

theorem primeRamp_eq (X : ℝ) : primeRamp X = primeRamp ⌊X⌋₊ + (X - ⌊X⌋₊) * θ X := by
  simp only [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro p _; ring

theorem primeRamp_nat_tendsto : Tendsto (fun n : ℕ => primeRamp n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h1 : (fun j : ℕ => θ (j : ℝ) - j) =o[atTop] (fun j : ℕ => (j : ℝ)) :=
    isEquivalent_theta_id.isLittleO.comp_tendsto tendsto_natCast_atTop_atTop
  have hsum : ∀ n : ℕ, ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    intro n
    have := sum_range_id_mul_two n
    have h2 : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = (n * (n - 1) : ℕ) := by exact_mod_cast this
    push_cast at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn] at h2; push_cast at h2; linarith
  have hg : Tendsto (fun n : ℕ => ∑ i ∈ range n, (i : ℝ)) atTop atTop := by
    simp only [hsum]
    apply tendsto_atTop_mono (f := fun n : ℕ => ((n : ℝ) - 1) / 2)
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    · apply Tendsto.atTop_div_const (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (h1.sum_range (fun j => Nat.cast_nonneg j) hg).tendsto_div_nhds_zero
  have h3 : Tendsto (fun n : ℕ => (∑ i ∈ range n, (i : ℝ)) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    simp only [hsum]
    have : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
      ((tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).div_const 2)
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 := (h2.mul h3).add h3
  rw [zero_mul, zero_add] at h4
  apply h4.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < ∑ i ∈ range n, (i : ℝ) := by
    rw [hsum]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_pos _ (by norm_num); nlinarith
  rw [primeRamp_nat, sum_sub_distrib]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem primeRamp_tendsto : Tendsto (fun X : ℝ => primeRamp X / X ^ 2) atTop (𝓝 (1 / 2)) := by
  have hA := (primeRamp_nat_tendsto.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    ((tendsto_nat_floor_div_atTop (R := ℝ)).pow 2)
  rw [one_pow, mul_one] at hA
  -- error term (X - ⌊X⌋) θ X / X² → 0
  have hB : Tendsto (fun X : ℝ => (X - ⌊X⌋₊) * θ X / X ^ 2) atTop (𝓝 0) := by
    have hC : Tendsto (fun X : ℝ => Real.log 4 / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero' _ _ hC
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have := Nat.floor_le (show 0 ≤ X by linarith)
      have := theta_nonneg X
      apply div_nonneg (mul_nonneg (by linarith) this) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have h1 := Nat.floor_le (show 0 ≤ X by linarith)
      have h2 := Nat.lt_floor_add_one X
      have h3 := theta_nonneg X
      have h4 := theta_le_log4_mul_x (show 0 ≤ X by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (X - ⌊X⌋₊) * θ X ≤ θ X := by nlinarith
      nlinarith
  have := hA.add hB
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hfl : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hX)
  rw [primeRamp_eq X]
  simp only [Function.comp]
  have : X ≠ 0 := by positivity
  have : (⌊X⌋₊ : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_div (a b : ℝ) : Tendsto (fun m : ℕ => (a * m + b) / m) atTop (𝓝 a) := by
  have : Tendsto (fun m : ℕ => a + b / m) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem asymp_lin_atTop (a b : ℝ) (ha : 0 < a) : Tendsto (fun m : ℕ => a * m + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

theorem asymp_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => θ (a * m + b) / m) atTop (𝓝 a) := by
  have := (tendsto_theta_div_atTop.comp (asymp_lin_atTop a b ha)).mul (asymp_lin_div a b)
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

theorem asymp_psi_sub_theta_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (ψ (a * m + b) - θ (a * m + b)) / m) atTop (𝓝 0) := by
  have := (isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp (asymp_lin_atTop a b ha)).mul
    (asymp_lin_div a b)
  rw [zero_mul] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, Pi.sub_apply, id]
  field_simp

theorem primeRamp_lin (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => primeRamp (a * m + b) / (m : ℝ) ^ 2) atTop (𝓝 (a ^ 2 / 2)) := by
  have := (primeRamp_tendsto.comp (asymp_lin_atTop a b ha)).mul ((asymp_lin_div a b).pow 2)
  rw [show 1 / 2 * a ^ 2 = a ^ 2 / 2 by ring] at this
  apply this.congr'
  filter_upwards [(asymp_lin_atTop a b ha).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with m hm hm1
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

/-- The limit of `∑_{am+b < p ≤ cm+d} (cm+d-p) log p / m²`. -/
theorem asymp_T_lin (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (primeRamp (c * m + d) - primeRamp (a * m + b)
      - ((c * m + d) - (a * m + b)) * θ (a * m + b)) / (m : ℝ) ^ 2) atTop
      (𝓝 (c ^ 2 / 2 - a ^ 2 / 2 - (c - a) * a)) := by
  have := ((primeRamp_lin c d hc).sub (primeRamp_lin a b ha)).sub ((asymp_lin_div (c - a) (d - b)).mul (asymp_theta_lin a b ha))
  apply this.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem asymp_sum_max_eq (L K : ℕ) (X : ℝ) (hL : (L : ℝ) ≤ X) (hK : ⌊X⌋₊ ≤ K) :
    ∑ p ∈ (Ioc L K).filter Nat.Prime, max (X - p) 0 * Real.log p
      = primeRamp X - primeRamp L - (X - L) * θ (L : ℝ) := by
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg L) hL
  have hLK : L ≤ ⌊X⌋₊ := Nat.le_floor hL
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ ⌊X⌋₊)]
  have h2 : ∑ p ∈ ((Ioc L K).filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊X⌋₊),
      max (X - p) 0 * Real.log p = 0 := by
    apply sum_eq_zero; intro p hp
    simp only [mem_filter, not_le] at hp
    have : X < p := (Nat.floor_lt hX0).1 hp.2
    rw [max_eq_right (by linarith), zero_mul]
  rw [h2, add_zero]
  have hset : ((Ioc L K).filter Nat.Prime).filter (fun p => p ≤ ⌊X⌋₊)
      = (Ioc L ⌊X⌋₊).filter Nat.Prime := by
    ext p; by_cases hp : p.Prime <;> simp [hp]
    omega
  rw [hset]
  have hsplit : primeRamp X = ∑ p ∈ (Icc 0 L).filter Nat.Prime, (X - p) * Real.log p
      + ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p := by
    rw [primeRamp, ← sum_filter_add_sum_filter_not _ (fun p => p ≤ L)]
    congr 2 <;> ext p <;> by_cases hp : p.Prime <;> simp [hp] <;> omega
  have hfirst : ∑ p ∈ (Icc 0 L).filter Nat.Prime, (X - p) * Real.log p
      = primeRamp L + (X - L) * θ (L : ℝ) := by
    rw [primeRamp, Nat.floor_natCast, theta_eq_sum_Icc, Nat.floor_natCast, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro p _; ring
  have hmax : ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, max (X - p) 0 * Real.log p
      = ∑ p ∈ (Ioc L ⌊X⌋₊).filter Nat.Prime, (X - p) * Real.log p := by
    apply sum_congr rfl; intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0).1 hp.1.2
    rw [max_eq_left (by linarith)]
  rw [hmax]; linarith

theorem asymp_sum_log_le_theta (L K : ℕ) :
    ∑ p ∈ (Ioc L K).filter Nat.Prime, Real.log p ≤ θ (K : ℝ) := by
  rw [theta_eq_sum_Icc, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p; by_cases hp : p.Prime <;> simp [hp]
  · intro p _ _; exact Real.log_natCast_nonneg p

end NonWolstenholme

end

section
/-
The two sums over primes for the second assertion.
-/

open Finset Real
open Filter Topology Chebyshev Asymptotics

namespace NonWolstenholme.Wieferich

theorem as1_lower_pt (m p : ℕ) (h2 : p < 24 * m) :
    (1 / 12) * max (((24 * m : ℕ) : ℝ) - p) 0 - 1 ≤
      (((2 * m : ℤ) - (((p / 4 : ℕ) : ℤ) - ((p / 6 : ℕ) : ℤ))) : ℝ) := by
  have h3 : 12 * (p / 4) ≤ p + 12 + 12 * (p / 6) := by omega
  generalize p / 4 = a at h3 ⊢
  generalize p / 6 = b at h3 ⊢
  have h4 : (12 * a : ℝ) ≤ p + 12 + 12 * b := by exact_mod_cast h3
  have r3 : (p : ℝ) < 24 * m := by exact_mod_cast h2
  rw [max_eq_left (by push_cast; linarith)]
  push_cast
  linarith

theorem lower_sum1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in Filter.atTop,
    (27 / 2 - ε) * (m : ℝ) ^ 2 ≤ ∑ p ∈ (Ioo (6 * m + 6) (24 * m)).filter Nat.Prime,
      (((2 * m : ℤ) - (((p / 4 : ℕ) : ℤ) - ((p / 6 : ℕ) : ℤ))) : ℝ) * Real.log p := by
  have h := ((asymp_T_lin 6 6 24 0 (by norm_num) (by norm_num)).const_mul (1 / 12)).sub
    ((asymp_theta_lin 24 0 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hval : (1 / 12 : ℝ) * ((24 : ℝ) ^ 2 / 2 - 6 ^ 2 / 2 - (24 - 6) * 6) - 24 * 0 = 27 / 2 := by
    norm_num
  rw [hval] at h
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.1 h).1 (27 / 2 - ε) (by linarith), eventually_ge_atTop 1]
    with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set A := (Ioo (6 * m + 6) (24 * m)).filter Nat.Prime
  have hA : A = (Ioc (6 * m + 6) (24 * m)).filter Nat.Prime := by
    ext p; simp only [A, mem_filter, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, h3⟩
      rintro rfl
      have := h3.eq_one_or_self_of_dvd 2 (Dvd.intro (12 * m) (by ring))
      omega
  have hstep : ∑ p ∈ A, ((1 / 12) * max (((24 * m : ℕ) : ℝ) - p) 0 - 1) * Real.log p
      ≤ ∑ p ∈ A, (((2 * m : ℤ) - (((p / 4 : ℕ) : ℤ) - ((p / 6 : ℕ) : ℤ))) : ℝ) * Real.log p := by
    apply sum_le_sum; intro p hp
    simp only [A, mem_filter, mem_Ioo] at hp
    exact mul_le_mul_of_nonneg_right (as1_lower_pt m p hp.1.2) (Real.log_natCast_nonneg p)
  have hexp : ∑ p ∈ A, ((1 / 12) * max (((24 * m : ℕ) : ℝ) - p) 0 - 1) * Real.log p
      = (1 / 12) * ∑ p ∈ A, max (((24 * m : ℕ) : ℝ) - p) 0 * Real.log p
        - ∑ p ∈ A, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro p _; ring
  have e1 := asymp_sum_max_eq (6 * m + 6) (24 * m) ((24 * m : ℕ) : ℝ)
    (by push_cast; linarith [(show (1:ℝ) ≤ m by exact_mod_cast hm1)])
    (by rw [Nat.floor_natCast])
  have e3 := asymp_sum_log_le_theta (6 * m + 6) (24 * m)
  rw [← hA] at e1 e3
  rw [hexp, e1] at hstep
  generalize (∑ p ∈ A, (((2 * m : ℤ) - (((p / 4 : ℕ) : ℤ) - ((p / 6 : ℕ) : ℤ))) : ℝ)
    * Real.log p) = S at hstep ⊢
  push_cast at hstep e3
  have key := mul_le_mul_of_nonneg_right hm.le (sq_nonneg (m : ℝ))
  have hF : ((1 / 12) * ((primeRamp (24 * m) - primeRamp (6 * m + 6)
      - (24 * m - (6 * m + 6)) * θ (6 * m + 6)) / (m : ℝ) ^ 2)
      - θ (24 * m) / m * (1 / m)) * (m : ℝ) ^ 2
      = (1 / 12) * (primeRamp (24 * m) - primeRamp (6 * m + 6) - (24 * m - (6 * m + 6)) * θ (6 * m + 6))
      - θ (24 * m) := by
    field_simp
  rw [hF] at key
  linarith

theorem as1_card_le (m p : ℕ) (hm : 2 ≤ m) (h1 : 2 * m < p) :
    ((Icc 1 (2 * m)).filter
      (fun j => p ≤ 2 * m + j ∨ (Even j ∧ p ≤ 3 * j + 1) ∨ (Odd j ∧ p ≤ 2 * j + 3))).card
      ≤ (4 * m + 1 - p) + (min m ((p - 2 * m - 1) / 2) + 1 - (p + 4) / 6)
        + (min (m - 1) ((p - 2 * m - 2) / 2) + 1 - (p - 2) / 4) := by
  calc _ ≤ (Icc (p - 2 * m) (2 * m)
        ∪ (Icc ((p + 4) / 6) (min m ((p - 2 * m - 1) / 2))).image (fun i => 2 * i)
        ∪ (Icc ((p - 2) / 4) (min (m - 1) ((p - 2 * m - 2) / 2))).image (fun i => 2 * i + 1)).card := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_Icc] at hj
        obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
        simp only [mem_union, mem_Icc, mem_image]
        by_cases hA : p - 2 * m ≤ j
        · left; left; exact ⟨hA, hj2⟩
        · rcases Nat.even_or_odd j with he | ho
          · left; right
            have he' := Nat.even_iff.1 he
            have : p ≤ 3 * j + 1 := by
              rcases hj3 with h | ⟨_, h⟩ | ⟨ho, _⟩
              · omega
              · exact h
              · exact absurd ho (Nat.not_odd_iff_even.2 he)
            exact ⟨j / 2, ⟨by omega, by omega⟩, by omega⟩
          · right
            have ho' := Nat.odd_iff.1 ho
            have : p ≤ 2 * j + 3 := by
              rcases hj3 with h | ⟨he, _⟩ | ⟨_, h⟩
              · omega
              · exact absurd ho (Nat.not_odd_iff_even.2 he)
              · exact h
            exact ⟨j / 2, ⟨by omega, by omega⟩, by omega⟩
    _ ≤ _ := by
        refine (card_union_le _ _).trans ?_
        refine add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_
        · simp only [Nat.card_Icc]; omega
        · exact card_image_le.trans (by simp only [Nat.card_Icc]; omega)
        · exact card_image_le.trans (by simp only [Nat.card_Icc]; omega)

theorem as1_den_pt (m p : ℕ) (hm : 2 ≤ m) (h1 : 2 * m < p) (h2 : p ≤ 6 * m + 1) :
    (denBound1 m p : ℝ) ≤ (1 / 3) * max (((6 * m + 1 : ℕ) : ℝ) - p) 0
      + max (((4 * m : ℕ) : ℝ) - p) 0 + (2 / 3) * max (((3 * m : ℕ) : ℝ) - p) 0 + 6 := by
  have hc := as1_card_le m p hm h1
  simp only [denBound1, show ¬ p = 2 by omega, show ¬ p ≤ 2 * m by omega, ↓reduceIte]
  generalize ((Icc 1 (2 * m)).filter
    (fun j => p ≤ 2 * m + j ∨ (Even j ∧ p ≤ 3 * j + 1) ∨ (Odd j ∧ p ≤ 2 * j + 3))).card = c at hc ⊢
  have r2 : (p : ℝ) ≤ 6 * m + 1 := by exact_mod_cast h2
  rw [max_eq_left (by push_cast; linarith)]
  rcases le_or_gt p (3 * m) with hp | hp
  · have h3 : 6 * c + 6 * p ≤ 24 * m + 19 := by omega
    have h4 : (6 * c + 6 * p : ℝ) ≤ 24 * m + 19 := by exact_mod_cast h3
    have hp' : (p : ℝ) ≤ 3 * m := by exact_mod_cast hp
    rw [max_eq_left (by push_cast; linarith), max_eq_left (by push_cast; linarith)]
    push_cast; linarith
  · have hp' : (3 * m : ℝ) < p := by exact_mod_cast hp
    rcases le_or_gt p (4 * m) with hq | hq
    · have h3 : 6 * c + 4 * p ≤ 18 * m + 19 := by omega
      have h4 : (6 * c + 4 * p : ℝ) ≤ 18 * m + 19 := by exact_mod_cast h3
      have hq' : (p : ℝ) ≤ 4 * m := by exact_mod_cast hq
      rw [max_eq_left (by push_cast; linarith), max_eq_right (by push_cast; linarith)]
      push_cast; linarith
    · have h3 : 6 * c + p ≤ 6 * m + 19 := by omega
      have h4 : (6 * c + p : ℝ) ≤ 6 * m + 19 := by exact_mod_cast h3
      have hq' : (4 * m : ℝ) < p := by exact_mod_cast hq
      rw [max_eq_right (by push_cast; linarith), max_eq_right (by push_cast; linarith)]
      push_cast; linarith

theorem upper_sum1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in Filter.atTop,
    ∑ p ∈ (Iic (6 * m + 1)).filter Nat.Prime, (denBound1 m p : ℝ) * Real.log p
      ≤ (13 + ε) * (m : ℝ) ^ 2 := by
  have h := (((((asymp_theta_lin 2 0 (by norm_num)).add
    (asymp_psi_sub_theta_lin 6 12 (by norm_num))).const_mul 4).add
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul 4)).add
    ((((asymp_T_lin 2 0 6 1 (by norm_num) (by norm_num)).const_mul (1 / 3)).add
    (asymp_T_lin 2 0 4 0 (by norm_num) (by norm_num))).add
    ((asymp_T_lin 2 0 3 0 (by norm_num) (by norm_num)).const_mul (2 / 3)))).add
    (((asymp_theta_lin 6 1 (by norm_num)).mul tendsto_one_div_atTop_nhds_zero_nat).const_mul 6)
  have h2 := h.congr' (f₂ := fun m : ℕ =>
    (4 * m * (θ (2 * m) + (ψ (6 * m + 12) - θ (6 * m + 12))) + 4 * m
      + (1 / 3) * (primeRamp (6 * m + 1) - primeRamp (2 * m) - (6 * m + 1 - 2 * m) * θ (2 * m))
      + (primeRamp (4 * m) - primeRamp (2 * m) - (4 * m - 2 * m) * θ (2 * m))
      + (2 / 3) * (primeRamp (3 * m) - primeRamp (2 * m) - (3 * m - 2 * m) * θ (2 * m))
      + 6 * θ (6 * m + 1)) / (m : ℝ) ^ 2) (by
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have : (m : ℝ) ≠ 0 := by positivity
    simp only [add_zero]
    field_simp
    ring)
  filter_upwards [(tendsto_order.1 h2).2 (13 + ε) (by norm_num; linarith),
    eventually_ge_atTop 2] with m hm hm2
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ hm0] at hm
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  set B := (Iic (6 * m + 1)).filter Nat.Prime
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ 2 * m)]
  -- small primes
  have hB1 : ∑ p ∈ B.filter (fun p => p ≤ 2 * m), (denBound1 m p : ℝ) * Real.log p
      ≤ 4 * m * (θ ((2 * m : ℕ) : ℝ) + (ψ ((6 * m + 12 : ℕ) : ℝ) - θ ((6 * m + 12 : ℕ) : ℝ)))
        + 4 * m := by
    have e1 : ∀ p ∈ B.filter (fun p => p ≤ 2 * m), (denBound1 m p : ℝ) * Real.log p
        = 4 * m * (Real.log p + ((Nat.log p (6 * m + 12) : ℝ) - 1) * Real.log p)
          + (if p = 2 then 4 * m * Real.log p else 0) := by
      intro p hp; simp only [mem_filter] at hp
      by_cases hp2 : p = 2
      · subst hp2
        simp only [denBound1, ↓reduceIte]
        push_cast; ring
      · simp only [denBound1, hp2, hp.2, ↓reduceIte]
        push_cast; ring
    rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_ite_eq']
    have hlog2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      push_cast; linarith
    have hite : (if 2 ∈ B.filter (fun p => p ≤ 2 * m) then 4 * (m : ℝ) * Real.log ((2 : ℕ) : ℝ)
        else 0) ≤ 4 * m := by
      split_ifs
      · nlinarith
      · positivity
    apply add_le_add _ hite
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [theta_eq_sum_Icc, Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p; by_cases hp : p.Prime <;> simp [B, hp]
      · intro p _ _; exact Real.log_natCast_nonneg p
    · rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log, ← sum_sub_distrib]
      have : ∑ p ∈ Nat.primesLE (6 * m + 12), ((Nat.log p (6 * m + 12) : ℝ) * Real.log p - Real.log p)
          = ∑ p ∈ Nat.primesLE (6 * m + 12), ((Nat.log p (6 * m + 12) : ℝ) - 1) * Real.log p := by
        apply sum_congr rfl; intro p _; ring
      rw [this]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [B, mem_filter, mem_Iic] at hp
        rw [Nat.mem_primesLE]; exact ⟨by omega, hp.1.2⟩
      · intro p hp _
        rw [Nat.mem_primesLE] at hp
        have : 1 ≤ Nat.log p (6 * m + 12) := Nat.log_pos hp.2.one_lt (by omega)
        have : (1 : ℝ) ≤ Nat.log p (6 * m + 12) := by exact_mod_cast this
        exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)
  -- large primes
  have hB2set : B.filter (fun p => ¬ p ≤ 2 * m) = (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime := by
    ext p; by_cases hp : p.Prime <;> simp [B, hp]
    omega
  have hB2 : ∑ p ∈ B.filter (fun p => ¬ p ≤ 2 * m), (denBound1 m p : ℝ) * Real.log p
      ≤ (1 / 3) * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime,
          max (((6 * m + 1 : ℕ) : ℝ) - p) 0 * Real.log p
        + ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, max (((4 * m : ℕ) : ℝ) - p) 0 * Real.log p
        + (2 / 3) * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime,
          max (((3 * m : ℕ) : ℝ) - p) 0 * Real.log p
        + 6 * ∑ p ∈ (Ioc (2 * m) (6 * m + 1)).filter Nat.Prime, Real.log p := by
    rw [hB2set, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum; intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have := mul_le_mul_of_nonneg_right (as1_den_pt m p hm2 hp.1.1 hp.1.2) (Real.log_natCast_nonneg p)
    linarith
  have e1 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((6 * m + 1 : ℕ) : ℝ) (by push_cast; linarith)
    (by rw [Nat.floor_natCast])
  have e2 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((4 * m : ℕ) : ℝ) (by push_cast; linarith)
    (by rw [Nat.floor_natCast]; omega)
  have e4 := asymp_sum_max_eq (2 * m) (6 * m + 1) ((3 * m : ℕ) : ℝ) (by push_cast; linarith)
    (by rw [Nat.floor_natCast]; omega)
  have e3 := asymp_sum_log_le_theta (2 * m) (6 * m + 1)
  rw [e1, e2, e4] at hB2
  push_cast at hB1 hB2 e3
  linarith

theorem arch_small1 : ∀ᶠ m : ℕ in Filter.atTop,
    Real.log ((((2 * m : ℕ) : ℝ) ^ (2 * m)) * (1000 * m) ^ (2 * m)) ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (1 / 20000 : ℝ) * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1 / 20000),
      Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by linarith)] at hx
    exact hx
  have h2 : Filter.Tendsto (fun m : ℕ => (1000 : ℝ) * m) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h3 : Real.log (2 * (m:ℝ)) ≤ Real.log (1000 * m) :=
    Real.log_le_log (by positivity) (by linarith)
  push_cast
  nlinarith

end NonWolstenholme.Wieferich

end

section
open Finset

namespace NonWolstenholme.Wieferich

/-- `Gram1 m g h = U * V` with inner dimension `h - g`. -/
theorem gram1_eq_mul {F : Type*} [Field F] (m g h : ℕ) :
    Gram1 m g h = (Matrix.of fun (i : Fin (2 * m)) (n : Ioc g h) =>
        ef ((i : ℕ) + 1) (2 * ((n : ℕ) : F)))
      * (Matrix.of fun (n : Ioc g h) (j : Fin (2 * m)) => of ((j : ℕ) + 1) (2 * ((n : ℕ) : F))) := by
  ext i j
  simp only [Gram1, Matrix.mul_apply, Matrix.of_apply]
  exact (Finset.sum_coe_sort (Ioc g h)
    (fun n : ℕ => ef ((i : ℕ) + 1) (2 * (n : F)) * of ((j : ℕ) + 1) (2 * (n : F)))).symm

/-- The rank bound at a Wieferich prime, as a bound for the `p`-adic norm. -/
theorem padicNorm_det_K1q_W (m p : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hpm : 6 * m + 6 < p)
    (hW : IsWief p) :
    padicNorm p (K1q m).det ≤ (p : ℚ) ^ (((p / 4 - p / 6 : ℕ) : ℤ) - (2 * m : ℕ)) := by
  rw [det_K1q_eq m hm hpm]
  have h := padicNorm_det_le_of_red p (K1z m) _ _
    ((K1z_map_red m hm hpm).trans ((K1_mod_p m p hm hpm hW).trans (gram1_eq_mul m (p / 6) (p / 4))))
  simpa [Fintype.card_coe] using h

/-- The determinant is nonzero when `q = 24m+1` is a Wieferich prime. -/
theorem det_K1q_ne_zero (m q : ℕ) [Fact q.Prime] (hq : q = 24 * m + 1) (hm : 1 ≤ m) (hW : IsWief q) :
    (K1q m).det ≠ 0 := by
  have hpm : 6 * m + 6 < q := by omega
  rw [det_K1q_eq (p := q) m hm hpm]
  intro h0
  have h1 := red_det_K1z (p := q) m hm hpm
  rw [K1_mod_p m q hm hpm hW, show q / 6 = 4 * m by omega, show q / 4 = 6 * m by omega] at h1
  have h2 : (K1z (p := q) m).det = 0 := Subtype.ext h0
  apply det_gram1_ne_zero m q hq
  simpa [h2] using h1.symm

theorem denBound1_eq_zero (m p : ℕ) (hm : 1 ≤ m) (hp : 6 * m + 1 < p) : denBound1 m p = 0 := by
  unfold denBound1
  rw [if_neg (show ¬ p = 2 by omega), if_neg (show ¬ p ≤ 2 * m by omega)]
  simp only [mul_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_Icc]
  right
  intro j hj
  omega

/-- **Infinitely many primes are not Wieferich primes to base `2`.** -/
theorem infinite_nonWieferich : {p : ℕ | p.Prime ∧ ¬ IsWief p}.Infinite := by
  intro hfin
  obtain ⟨P0, hP0⟩ := hfin.bddAbove
  have hWall : ∀ p, p.Prime → P0 < p → IsWief p := fun p hp hlt => by
    by_contra h
    exact absurd (hP0 ⟨hp, h⟩) (not_le.2 hlt)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((lower_sum1 (1 / 20) (by norm_num)).and ((upper_sum1 (1 / 20) (by norm_num)).and arch_small1))
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 24) (a := 1) isUnit_one (24 * (M + P0 + 2))
  have hq24 : q % 24 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' q 1 24).1 (by simpa using hqmod)
    simpa using this
  set m := q / 24 with hmdef
  have hq : q = 24 * m + 1 := by omega
  have hmM : M ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmP : P0 < 6 * m + 1 := by omega
  obtain ⟨hL, hU, hA⟩ := hM m hmM
  have : Fact q.Prime := ⟨hqp⟩
  set Δ := (K1q m).det
  have hΔ : Δ ≠ 0 := det_K1q_ne_zero m q hq (by omega) (hWall q hqp (by omega))
  set S := (Ioo (6 * m + 6) (24 * m)).filter Nat.Prime
  set T := (Iic (6 * m + 1)).filter Nat.Prime
  set d : ℕ → ℕ := fun p => 2 * m - (p / 4 - p / 6)
  have hdS : ∀ p ∈ S, ((d p : ℕ) : ℤ) = (2 * m : ℤ) - (((p / 4 : ℕ) : ℤ) - ((p / 6 : ℕ) : ℤ)) := by
    intro p hp
    simp only [S, mem_filter, mem_Ioo] at hp
    simp only [d]
    omega
  have key := log_bound Δ hΔ S T (fun p hp => (mem_filter.1 hp).2) d (denBound1 m)
    (fun p hp _ => by
      have hp' := mem_filter.1 hp
      have h := padicNorm_det_K1q_W m p (by omega) (by simp at hp'; omega)
        (hWall p hp'.2 (by simp at hp'; omega))
      convert h using 2
      have := hdS p hp
      have h46 : p / 6 ≤ p / 4 := Nat.div_le_div_left (by norm_num) (by norm_num)
      push_cast [h46]
      omega)
    (fun p _ => padicNorm_det_K1q_le m p hm2)
    (fun p hpp hpT => denBound1_eq_zero m p (by omega) (by
      by_contra h
      exact hpT (mem_filter.2 ⟨mem_Iic.2 (by omega), hpp⟩)))
  have hLd : ∑ p ∈ S, (d p : ℝ) * Real.log p =
      ∑ p ∈ S, (((2 * m : ℤ) - (((p / 4 : ℕ) : ℤ) - ((p / 6 : ℕ) : ℤ))) : ℝ) * Real.log p := by
    refine sum_congr rfl fun p hp => ?_
    congr 1
    have h := hdS p hp
    have h' : ((d p : ℕ) : ℝ) = (((d p : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h', h]
    push_cast
    ring
  have harch : Real.log |(Δ : ℝ)| ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 2 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hA
    have := abs_det_K1q_le m (by omega)
    have h' : ((|Δ| : ℚ) : ℝ) ≤ ((((2 * m : ℕ) : ℚ) ^ (2 * m) * (1000 * m) ^ (2 * m) : ℚ) : ℝ) :=
      by exact_mod_cast this
    simpa using h'
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  linarith [hLd ▸ key]

end NonWolstenholme.Wieferich

end

open OMA.S_mo_435208 in
theorem OMA.solution : type_of% @OMA.S_mo_435208.main := by
  intro hfin
  exfalso
  apply NonWolstenholme.Wieferich.infinite_nonWieferich
  refine (hfin.insert 2).subset ?_
  rintro p ⟨hp, hn⟩
  by_cases h : p = 2
  · exact Or.inl h
  · refine Or.inr ⟨hp, h, ?_⟩
    simpa only [IsWieferich, Nat.totient_prime hp, NonWolstenholme.Wieferich.IsWief] using hn
