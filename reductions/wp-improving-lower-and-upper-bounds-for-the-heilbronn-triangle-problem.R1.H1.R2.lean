import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1
import Mathlib

/-!
Adapted under Apache License 2.0 from OpenAI, "Heilbronn's triangle problem" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/Geometry/HeilbronnTriangle, license Apache-2.0.
Statement wp-improving-lower-and-upper-bounds-for-the-heilbronn-triangle-problem credited to @whiteblueman;
reduction R1 credited to @queelius (Alexander Richard Towell).
This closed atomic reduction tree packages the 195-module (1.01 MB) formal proof of
Heilbronn's power-law lower bound together with a Bertrand-postulate interpolation bridge
for all sufficiently large n into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/


-- === MOD: OAI.Geometry.HeilbronnTriangle.AlterationAsymptotics ===
section

namespace OAI


noncomputable section

open Filter
open scoped Topology

namespace Problem355

theorem tendsto_log_sq_div_pow_nine :
    Tendsto (fun r : ℝ => (Real.log r) ^ 2 / r ^ 9) atTop (𝓝 0) := by
  simpa only [Real.rpow_ofNat] using
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show 0 < (9 : ℝ) by norm_num)).tendsto_div_nhds_zero

theorem log_two_mul_le_of_polynomial_bound
    {r N A : ℝ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hbound : N ≤ Real.rpow r A) :
    Real.log (2 * N) ≤ (A + 1) * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hN0 : 0 < N := by linarith
  calc
    Real.log (2 * N) ≤ Real.log (r * Real.rpow r A) := by
      apply Real.log_le_log (by positivity)
      exact mul_le_mul hr hbound hN0.le hr0.le
    _ = (A + 1) * Real.log r := by
      simp only [Real.rpow_eq_pow]
      rw [Real.log_mul hr0.ne' (Real.rpow_pos_of_pos hr0 A).ne']
      simp only [Real.log_rpow hr0]
      ring

theorem tendsto_box_log_sq_div_pow_nine
    {α : Type*} {l : Filter α} {r N : α → ℝ} {A : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A) :
    Tendsto (fun i => (Real.log (2 * N i)) ^ 2 / (r i) ^ 9) l (𝓝 0) := by
  have hmajor : Tendsto (fun i => (A + 1) ^ 2 *
      ((Real.log (r i)) ^ 2 / (r i) ^ 9)) l (𝓝 0) := by
    simpa using (tendsto_log_sq_div_pow_nine.comp hr).const_mul ((A + 1) ^ 2)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [hr.eventually_ge_atTop 2] with i hi
    positivity
  · filter_upwards [hr.eventually_ge_atTop 2, hbound] with i hi hNi
    have hlog0 : 0 ≤ Real.log (2 * N i) := Real.log_nonneg (by linarith [hNi.1])
    have hlog := log_two_mul_le_of_polynomial_bound hi hNi.1 hNi.2
    have hsq : (Real.log (2 * N i)) ^ 2 ≤
        ((A + 1) * Real.log (r i)) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog)
        (add_nonneg hlog0 (hlog0.trans hlog))]
    calc
      (Real.log (2 * N i)) ^ 2 / (r i) ^ 9 ≤
          ((A + 1) * Real.log (r i)) ^ 2 / (r i) ^ 9 :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = (A + 1) ^ 2 * ((Real.log (r i)) ^ 2 / (r i) ^ 9) := by ring

theorem sample_half_le_nat_floor {a : ℝ} (ha : 2 ≤ a) :
    a / 2 ≤ (⌊a⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one a
  linarith

theorem floor_sample_properties {α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) :
    Tendsto (fun i => ⌊a i⌋₊) l atTop ∧
      (∀ᶠ i in l, 3 ≤ ⌊a i⌋₊ ∧ a i / 2 ≤ (⌊a i⌋₊ : ℝ)) := by
  have hf : Tendsto (fun i => ⌊a i⌋₊) l atTop := tendsto_nat_floor_atTop.comp ha
  refine ⟨hf, ?_⟩
  filter_upwards [hf.eventually_ge_atTop 3, ha.eventually_ge_atTop 2] with i hi hi'
  exact ⟨hi, sample_half_le_nat_floor hi'⟩

theorem tendsto_real_sample_atTop
    {α : Type*} {l : Filter α} {r N τ : α → ℝ}
    (hr : Tendsto r l atTop)
    (hscale : ∀ᶠ i in l, 0 < τ i ∧ τ i ≤ (N i) ^ 3) :
    Tendsto (fun i => r i * Real.sqrt ((N i) ^ 3 / τ i)) l atTop := by
  apply tendsto_atTop_mono' l ?_ hr
  filter_upwards [hr.eventually_ge_atTop 0, hscale] with i hri hi
  have hratio : (1 : ℝ) ≤ (N i) ^ 3 / τ i :=
    (le_div_iff₀ hi.1).2 (by simpa using hi.2)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((N i) ^ 3 / τ i) := by
    simpa using Real.sqrt_le_sqrt hratio
  simpa using mul_le_mul_of_nonneg_left hsqrt hri

theorem sample_floor_le_polynomial
    {r H τ : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) (hτ : 1 ≤ τ) :
    (⌊r * Real.sqrt ((H ^ 10) ^ 3 / τ)⌋₊ : ℝ) ≤ r * H ^ 15 := by
  have hdiv : (H ^ 10) ^ 3 / τ ≤ (H ^ 10) ^ 3 :=
    div_le_self (by positivity) hτ
  calc
    (⌊r * Real.sqrt ((H ^ 10) ^ 3 / τ)⌋₊ : ℝ) ≤
        r * Real.sqrt ((H ^ 10) ^ 3 / τ) := Nat.floor_le (by positivity)
    _ ≤ r * Real.sqrt ((H ^ 10) ^ 3) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hr
    _ = r * H ^ 15 := by
      rw [show (H ^ 10) ^ 3 = (H ^ 15) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem pair_error_le_inverse_pow
    {n r H : ℝ} (hr : 0 < r) (hH : r ≤ H)
    (hn : n ≤ r * H ^ 15) :
    n * H ^ 6 / (H ^ 10) ^ 3 ≤ 1 / r ^ 8 := by
  have hH0 : 0 < H := hr.trans_le hH
  calc
    n * H ^ 6 / (H ^ 10) ^ 3 ≤
        (r * H ^ 15) * H ^ 6 / (H ^ 10) ^ 3 := by gcongr
    _ = r / H ^ 9 := by field_simp
    _ ≤ r / r ^ 9 := by gcongr
    _ = 1 / r ^ 8 := by field_simp

theorem sample_floor_square_bound
    {r N τ : ℝ} (hr : 0 ≤ r) (hN : 0 ≤ N) (hτ : 0 < τ) :
    (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 * τ ≤ r ^ 2 * N ^ 3 := by
  have ha : 0 ≤ r * Real.sqrt (N ^ 3 / τ) := by positivity
  have hf := Nat.floor_le ha
  have hf0 : 0 ≤ (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hsq : (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 ≤
      (r * Real.sqrt (N ^ 3 / τ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg ha hf0)]
  calc
    (⌊r * Real.sqrt (N ^ 3 / τ)⌋₊ : ℝ) ^ 2 * τ ≤
        (r * Real.sqrt (N ^ 3 / τ)) ^ 2 * τ :=
      mul_le_mul_of_nonneg_right hsq hτ.le
    _ = r ^ 2 * N ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N ^ 3 / τ)]
      field_simp

theorem triple_error_le_log_majorant
    {n r N τ h C L : ℝ} (hr : 0 < r) (hN : 0 < N) (hτ : 0 < τ)
    (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hsample : n ^ 2 * τ ≤ r ^ 2 * N ^ 3)
    (hmodulus : h ≤ C * τ * r ^ 30) :
    n ^ 2 * L * h / (N ^ 3 * r ^ 41) ≤ C * L / r ^ 9 := by
  have hnratio : n ^ 2 * τ / N ^ 3 ≤ r ^ 2 :=
    (div_le_iff₀ (pow_pos hN 3)).2 hsample
  have hhratio : h / τ ≤ C * r ^ 30 :=
    (div_le_iff₀ hτ).2 (by nlinarith [hmodulus])
  calc
    n ^ 2 * L * h / (N ^ 3 * r ^ 41) =
        (n ^ 2 * τ / N ^ 3) * (h / τ) * L / r ^ 41 := by
      field_simp
    _ ≤ r ^ 2 * (C * r ^ 30) * L / r ^ 41 := by gcongr
    _ = C * L / r ^ 9 := by field_simp

theorem tendsto_alteration_error_majorant
    {α : Type*} {l : Filter α} {r N : α → ℝ} {A : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A)
    (Cpair Ctriple : ℝ) :
    Tendsto (fun i => Cpair / (r i) ^ 8 +
      Ctriple * ((Real.log (2 * N i)) ^ 2 / (r i) ^ 9)) l (𝓝 0) := by
  have hpair : Tendsto (fun i => Cpair / (r i) ^ 8) l (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      ((tendsto_inv_atTop_zero.comp hr).pow 8).const_mul Cpair
  simpa using hpair.add
    ((tendsto_box_log_sq_div_pow_nine hr hbound).const_mul Ctriple)

theorem alteration_error_eventually_lt_one
    {α : Type*} {l : Filter α} {r N Z : α → ℝ} {A Cpair Ctriple : ℝ}
    (hr : Tendsto r l atTop)
    (hbound : ∀ᶠ i in l, 1 ≤ N i ∧ N i ≤ Real.rpow (r i) A)
    (hZ : ∀ᶠ i in l, Z i ≤ Cpair / (r i) ^ 8 +
      Ctriple * ((Real.log (2 * N i)) ^ 2 / (r i) ^ 9)) :
    ∀ᶠ i in l, Z i < 1 := by
  have hsmall := (tendsto_alteration_error_majorant hr hbound Cpair Ctriple).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hZ, hsmall] with i hi hi'
  exact hi.trans_lt hi'

end Problem355

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.Definitions ===
section

namespace OAI


noncomputable section

namespace Problem355

public abbrev Point := ℝ × ℝ

public def triangleArea (p q r : Point) : ℝ :=
  abs ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) / 2

public def pointInUnitSquare (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

public def pointsInUnitSquare (P : Finset Point) : Prop := by
  classical
  exact ∀ p, p ∈ P → pointInUnitSquare p

public def triangleAreasAtLeast (P : Finset Point) (a : ℝ) : Prop := by
  classical
  exact ∀ p, p ∈ P → ∀ q, q ∈ P → ∀ r, r ∈ P →
    p ≠ q → p ≠ r → q ≠ r → a ≤ triangleArea p q r

public def hasTriangleAreaAtMost (P : Finset Point) (a : ℝ) : Prop := by
  classical
  exact ∃ p, p ∈ P ∧ ∃ q, q ∈ P ∧ ∃ r, r ∈ P ∧
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ triangleArea p q r ≤ a

public def heilbronnD : ℕ := 41

public def heilbronnM : ℕ := Nat.choose (4 * heilbronnD - 1) heilbronnD

public def heilbronnT : ℕ := Nat.choose heilbronnM 3

public noncomputable def heilbronnK : ℕ := Classical.choose (⟨heilbronnT ^ 2 + 1, rfl⟩ : ∃ n : ℕ, n = heilbronnT ^ 2 + 1)

public def heilbronnExponent : ℝ :=
  1 / (100000 * (heilbronnK : ℝ))

public def eventualAlmostUpperBound (epsilon : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 3 ≤ n →
    ∀ P : Finset Point, P.card = n → pointsInUnitSquare P →
      hasTriangleAreaAtMost P
        (C * Real.rpow (n : ℝ) (-2 + epsilon))

end Problem355

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FinalScaling ===
section

namespace OAI


noncomputable section

namespace Problem355

theorem scaled_area_implies_power_bound
    {n r a A : ℝ} (hn : 0 < n) (hr : 64 ≤ r) (hA : 0 < A)
    (hnA : n ≤ Real.rpow r A) (harea : r ^ 2 / 64 ≤ n ^ 2 * a) :
    Real.rpow n (-2 + 1 / A) ≤ a := by
  simp only [Real.rpow_eq_pow] at hnA ⊢
  have hr0 : 0 ≤ r := by linarith
  have hroot : n ^ (1 / A) ≤ r := by
    have h := Real.rpow_le_rpow (le_of_lt hn) hnA (le_of_lt (one_div_pos.mpr hA))
    rw [← Real.rpow_mul hr0, mul_one_div_cancel (ne_of_gt hA), Real.rpow_one] at h
    exact h
  have hrsq : r ≤ r ^ 2 / 64 := by nlinarith
  rw [show -2 + 1 / A = 1 / A - 2 by ring,
    Real.rpow_sub hn, Real.rpow_two]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  calc
    n ^ (1 / A) ≤ r := hroot
    _ ≤ r ^ 2 / 64 := hrsq
    _ ≤ n ^ 2 * a := harea
    _ = a * n ^ 2 := mul_comm _ _

theorem scaled_area_implies_heilbronn_power
    {n r a K : ℝ} (hn : 0 < n) (hr : 64 ≤ r) (hK : 0 < K)
    (hnK : n ≤ Real.rpow r (100000 * K))
    (harea : r ^ 2 / 64 ≤ n ^ 2 * a) :
    Real.rpow n (-2 + 1 / (100000 * K)) ≤ a := by
  apply scaled_area_implies_power_bound hn hr (mul_pos (by norm_num) hK) hnK harea

theorem sample_size_scaled_area
    {n r N τ a : ℝ} (hr : 0 ≤ r) (hN : 0 < N) (hτ : 0 < τ)
    (hsample : r * Real.sqrt (N ^ 3 / τ) / 2 ≤ n)
    (harea : τ / (16 * N ^ 3) ≤ a) :
    r ^ 2 / 64 ≤ n ^ 2 * a := by
  have hsize : 0 ≤ r * Real.sqrt (N ^ 3 / τ) / 2 := by positivity
  have hsq : (r * Real.sqrt (N ^ 3 / τ) / 2) ^ 2 ≤ n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsample) (add_nonneg hsize (hsize.trans hsample))]
  have hscale : 0 ≤ τ / (16 * N ^ 3) := by positivity
  calc
    r ^ 2 / 64 = (r * Real.sqrt (N ^ 3 / τ) / 2) ^ 2 *
        (τ / (16 * N ^ 3)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ N ^ 3 / τ)]
      field_simp
      ring
    _ ≤ n ^ 2 * (τ / (16 * N ^ 3)) := mul_le_mul_of_nonneg_right hsq hscale
    _ ≤ n ^ 2 * a := mul_le_mul_of_nonneg_left harea (sq_nonneg n)

end Problem355

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FinalScalingBridge ===
section

namespace OAI


noncomputable section

namespace Problem355

theorem triangleAreasAtLeast_of_scaled
    {P : Finset Point} {n : ℕ} {r : ℝ} (hn : 3 ≤ n) (hr : 64 ≤ r)
    (hsize : (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)))
    (harea : ∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
      p ≠ q → p ≠ s → q ≠ s →
        r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s) :
    triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra h
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hp : Real.rpow r (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  intro p hp q hq s hs hpq hps hqs
  exact scaled_area_implies_heilbronn_power hn0 hr hK hsize
    (harea p hp q hq s hs hpq hps hqs)

theorem heilbronn_power_lower_bound_of_scaled_configurations
    (hconfig : ∀ m : ℕ, ∃ n : ℕ, ∃ P : Finset Point, ∃ r : ℝ,
      m ≤ n ∧ 3 ≤ n ∧ P.card = n ∧ pointsInUnitSquare P ∧
      64 ≤ r ∧ (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)) ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
        p ≠ q → p ≠ s → q ≠ s →
          r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s)) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨n₀, P₀, r₀, _, hn₀, _, _, hr₀, hsize₀, _⟩ := hconfig 0
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra h
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)
    have hp : Real.rpow r₀ (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
    have hn' : (3 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  refine ⟨one_div_pos.mpr (mul_pos (by norm_num) hK), ?_⟩
  choose n P r hlarge hthree hcard hsquare hr hsize harea using hconfig
  refine ⟨n, P, Filter.tendsto_atTop_mono hlarge Filter.tendsto_id, ?_⟩
  intro j
  refine ⟨hthree j, hcard j, hsquare j, ?_⟩
  exact triangleAreasAtLeast_of_scaled (hthree j) (hr j) (hsize j) (harea j)

theorem heilbronn_power_lower_bound_of_floor_configurations
    (r N τ : ℕ → ℝ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hscale : ∀ᶠ j in Filter.atTop, 0 < N j ∧ 0 < τ j ∧ τ j ≤ (N j) ^ 3)
    (hsize : ∀ᶠ j in Filter.atTop,
      (⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊ : ℝ) ≤
        Real.rpow (r j) (100000 * (heilbronnK : ℝ)))
    (hconfig : ∀ᶠ j in Filter.atTop, ∃ P : Finset Point,
      P.card = ⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊ ∧
      pointsInUnitSquare P ∧ triangleAreasAtLeast P (τ j / (16 * (N j) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  have ha : Filter.Tendsto (fun j => r j * Real.sqrt ((N j) ^ 3 / τ j))
      Filter.atTop Filter.atTop := tendsto_real_sample_atTop hr (hscale.mono fun _ hj => hj.2)
  obtain ⟨hn, hfloor⟩ := floor_sample_properties ha
  apply heilbronn_power_lower_bound_of_scaled_configurations
  intro m
  have hevent := (hn.eventually_ge_atTop m).and
    (hfloor.and ((hr.eventually_ge_atTop 64).and (hscale.and (hsize.and hconfig))))
  obtain ⟨j, hm, ⟨hthree, hhalf⟩, hr64, ⟨hN, hτ, hτN⟩, hbound, P, hcard,
      hsquare, harea⟩ := hevent.exists
  refine ⟨⌊r j * Real.sqrt ((N j) ^ 3 / τ j)⌋₊, P, r j,
    hm, hthree, hcard, hsquare, hr64, hbound, ?_⟩
  intro p hp q hq s hs hpq hps hqs
  exact sample_size_scaled_area (by linarith) hN hτ hhalf
    (harea p hp q hq s hs hpq hps hqs)

end Problem355

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.Parameters ===
section

namespace OAI


namespace Problem355

lemma heilbronnM_ge_three : 3 ≤ heilbronnM := by
  have h : Nat.choose (41 + 1) 41 ≤ Nat.choose (4 * 41 - 1) 41 :=
    Nat.choose_le_choose 41 (by norm_num)
  rw [Nat.choose_succ_self_right] at h
  exact le_trans (by norm_num : 3 ≤ 42) h

lemma heilbronnT_pos : 0 < heilbronnT := by
  exact Nat.choose_pos (n := heilbronnM) (k := 3) heilbronnM_ge_three

private def squareAddOne (t : ℕ) : ℕ := t ^ 2 + 1

private lemma squareAddOne_def (t : ℕ) : squareAddOne t = t ^ 2 + 1 := rfl

lemma heilbronnK_eq : heilbronnK = heilbronnT ^ 2 + 1 := by
  exact Classical.choose_spec (⟨heilbronnT ^ 2 + 1, rfl⟩ : ∃ n : ℕ, n = heilbronnT ^ 2 + 1)

private lemma squareAddOne_ge {t : ℕ} (ht : 0 < t) : 2 ≤ squareAddOne t := by
  unfold squareAddOne
  nlinarith

lemma heilbronnK_ge_two : 2 ≤ heilbronnK := by
  rw [heilbronnK_eq, ← squareAddOne_def]; exact squareAddOne_ge (t := heilbronnT) heilbronnT_pos

lemma heilbronnK_pos : 0 < heilbronnK :=
  lt_of_lt_of_le (by norm_num : 0 < 2) heilbronnK_ge_two

private noncomputable def exponentOf (k : ℕ) : ℝ := 1 / (100000 * (k : ℝ))

private lemma exponentOf_pos {k : ℕ} (hk : 0 < k) : 0 < exponentOf k := by
  unfold exponentOf
  positivity

private lemma exponentOf_le {k : ℕ} (hk : 2 ≤ k) : exponentOf k ≤ 1 / 200000 := by
  unfold exponentOf
  have h : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

lemma heilbronnExponent_pos : 0 < heilbronnExponent :=
  exponentOf_pos (k := heilbronnK) heilbronnK_pos

lemma heilbronnExponent_le : heilbronnExponent ≤ 1 / 200000 :=
  exponentOf_le (k := heilbronnK) heilbronnK_ge_two

end Problem355

namespace Problem355.Parameters

public def threshold (B k : ℕ) : ℕ := B ^ (k - 1) / 2

lemma base_le_previous_power {B k : ℕ} (hB : 1 ≤ B) (hk : 2 ≤ k) :
    B ≤ B ^ (k - 1) := by
  have h : 1 ≤ k - 1 := by omega
  simpa using (pow_le_pow_right' hB h)

lemma threshold_pos {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    0 < threshold B k := by
  have h := base_le_previous_power (by omega : 1 ≤ B) hk
  unfold threshold
  omega

lemma previous_power_le_three_threshold {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    B ^ (k - 1) ≤ 3 * threshold B k := by
  have h := base_le_previous_power (by omega : 1 ≤ B) hk
  unfold threshold
  omega

lemma twice_threshold_lt_power {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    2 * threshold B k < B ^ k := by
  have hm := base_le_previous_power (by omega : 1 ≤ B) hk
  have he : k = (k - 1) + 1 := by omega
  have hpowe : B ^ k = B ^ (k - 1) * B := by nth_rw 1 [he]; rw [pow_succ]
  rw [hpowe]
  unfold threshold
  have hd : 2 * (B ^ (k - 1) / 2) ≤ B ^ (k - 1) := by omega
  have hp : 0 < B ^ (k - 1) := by omega
  nlinarith

lemma power_le_three_base_threshold {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    B ^ k ≤ 3 * B * threshold B k := by
  have h := previous_power_le_three_threshold hB hk
  have he : k = (k - 1) + 1 := by omega
  calc
    B ^ k = B ^ (k - 1) * B := by nth_rw 1 [he]; rw [pow_succ]
    _ ≤ (3 * threshold B k) * B := Nat.mul_le_mul_right B h
    _ = 3 * B * threshold B k := by ring

lemma ratio_bound {B k : ℕ} (hB : 3 ≤ B) (hk : 2 ≤ k) :
    ((B ^ k : ℕ) : ℝ) / (threshold B k : ℝ) ≤ 3 * (B : ℝ) := by
  have ht : (0 : ℝ) < (threshold B k : ℝ) := by exact_mod_cast threshold_pos hB hk
  apply (div_le_iff₀ ht).2
  exact_mod_cast power_le_three_base_threshold hB hk

lemma base_polynomial_bound {B r k : ℕ}
    (hB : B ≤ 200 * k ^ 2 * r ^ 30) (hr : 200 * k ^ 2 ≤ r) :
    B ≤ r ^ 31 := by
  calc
    B ≤ 200 * k ^ 2 * r ^ 30 := hB
    _ ≤ r * r ^ 30 := Nat.mul_le_mul_right _ hr
    _ = r ^ 31 := by ring

lemma auxiliary_polynomial_bound {q h : ℕ} (hh : 2 ≤ h)
    (hq : q ≤ 2 * h ^ 100) : q ≤ h ^ 101 := by
  calc
    q ≤ 2 * h ^ 100 := hq
    _ ≤ h * h ^ 100 := Nat.mul_le_mul_right _ hh
    _ = h ^ 101 := by ring

lemma box_polynomial_bound {B r q k : ℕ}
    (hB : B ≤ r ^ 31) (hq : q ≤ (B ^ k) ^ 101) :
    (B ^ k * q) ^ 10 ≤ r ^ (31620 * k) := by
  calc
    (B ^ k * q) ^ 10 ≤ (B ^ k * (B ^ k) ^ 101) ^ 10 := by gcongr
    _ = B ^ (1020 * k) := by ring
    _ ≤ (r ^ 31) ^ (1020 * k) := Nat.pow_le_pow_left hB _
    _ = r ^ (31620 * k) := by rw [← pow_mul]; congr 1; ring

end Problem355.Parameters

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimeParameters ===
section

namespace OAI


noncomputable section

namespace Problem355.PrimeParameters

theorem exists_base_prime (k r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 := by
  obtain ⟨B, hB, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (100 * k ^ 2 * r ^ 30) (by positivity)
  refine ⟨B, hB, hlo, ?_⟩
  nlinarith only [hhi]

theorem exists_base_prime_le_pow (k r : ℕ) (hk : 0 < k)
    (hr : 200 * k ^ 2 ≤ r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 ∧ B ≤ r ^ 31 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨B, hB, hlo, hhi⟩ := exists_base_prime k r hk hr0
  refine ⟨B, hB, hlo, hhi, hhi.trans ?_⟩
  calc
    200 * k ^ 2 * r ^ 30 ≤ r * r ^ 30 := Nat.mul_le_mul_right _ hr
    _ = r ^ 31 := by ring

theorem exists_auxiliary_prime (h : ℕ) (hh : 2 ≤ h) :
    ∃ q : ℕ, q.Prime ∧ h ^ 100 < q ∧ q ≤ 2 * h ^ 100 ∧
      q ≤ h ^ 101 ∧ h.Coprime q := by
  have hh0 : 0 < h := by omega
  obtain ⟨q, hq, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (h ^ 100) (by positivity)
  have hhpow : h ≤ h ^ 100 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < h) (by norm_num : 1 ≤ 100))
  refine ⟨q, hq, hlo, hhi, ?_, ?_⟩
  · calc
      q ≤ 2 * h ^ 100 := hhi
      _ ≤ h * h ^ 100 := Nat.mul_le_mul_right _ hh
      _ = h ^ 101 := by ring
  · exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh0 (hhpow.trans_lt hlo))).symm

theorem auxiliary_prime_large (h q : ℕ) (hh : 2 ≤ h) (hq : h ^ 100 < q) :
    2000 * (h ^ 2) ^ 2 ≤ q := by
  have hpow : 2000 ≤ h ^ 96 := by
    calc
      2000 ≤ 2 ^ 96 := by norm_num
      _ ≤ h ^ 96 := Nat.pow_le_pow_left hh 96
  have hprod : 2000 * h ^ 4 ≤ h ^ 96 * h ^ 4 :=
    Nat.mul_le_mul_right _ hpow
  have heq : h ^ 96 * h ^ 4 = h ^ 100 := by ring
  have heq' : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [heq']
  exact (hprod.trans_eq heq).trans hq.le

theorem exists_prime_parameters (k r : ℕ) (hk : 0 < k)
    (hr : 200 * k ^ 2 ≤ r) :
    ∃ B q : ℕ, B.Prime ∧ q.Prime ∧
      100 * k ^ 2 * r ^ 30 < B ∧ B ≤ 200 * k ^ 2 * r ^ 30 ∧
      B ≤ r ^ 31 ∧ (B ^ k) ^ 100 < q ∧ q ≤ 2 * (B ^ k) ^ 100 ∧
      q ≤ (B ^ k) ^ 101 ∧ (B ^ k).Coprime q ∧
      2000 * ((B ^ k) ^ 2) ^ 2 ≤ q := by
  obtain ⟨B, hB, hlo, hhi, hpoly⟩ := exists_base_prime_le_pow k r hk hr
  have hBk : 2 ≤ B ^ k := by
    calc
      2 ≤ B := hB.two_le
      _ ≤ B ^ k := by
        simpa using Nat.pow_le_pow_right hB.pos hk
  obtain ⟨q, hq, hqlo, hqhi, hqpoly, hcop⟩ := exists_auxiliary_prime (B ^ k) hBk
  exact ⟨B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop,
    auxiliary_prime_large (B ^ k) q hBk hqlo⟩

theorem digit_moment_parameter_le_half (k r B : ℕ) (hk : 0 < k)
    (hr : 400 * k ^ 2 ≤ r) (hB : B ≤ 200 * k ^ 2 * r ^ 30) :
    (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hrpos
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hrpos
  have hc : (400 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) ^ 6 := by
    calc
      (400 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
      _ ≤ (r : ℝ) ^ 6 := by
        simpa using pow_le_pow_right₀ hr1 (by norm_num : 1 ≤ 6)
  have hb : (B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by exact_mod_cast hB
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (r : ℝ) ^ 30)
  have heq : (r : ℝ) ^ 6 * (r : ℝ) ^ 30 = (r : ℝ) ^ 36 := by ring
  rw [heq] at hm
  have hid : (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 =
      (B : ℝ) / (r : ℝ) ^ 36 := by
    field_simp
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < (r : ℝ) ^ 36)).2
  nlinarith only [hb, hm]

theorem exists_base_for_sampling (k r : ℕ) (hk : 0 < k)
    (hr : 400 * k ^ 2 ≤ r) :
    ∃ B : ℕ, B.Prime ∧ 100 * k ^ 2 * r ^ 30 < B ∧
      B ≤ 200 * k ^ 2 * r ^ 30 ∧ B ≤ r ^ 31 ∧ r ^ 10 < B ∧
      (B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr' : 200 * k ^ 2 ≤ r := by nlinarith only [hr]
  obtain ⟨B, hB, hlo, hhi, hpoly⟩ := exists_base_prime_le_pow k r hk hr'
  refine ⟨B, hB, hlo, hhi, hpoly, ?_, digit_moment_parameter_le_half k r B hk hr hhi⟩
  apply lt_of_le_of_lt _ hlo
  calc
    r ^ 10 ≤ r ^ 30 := Nat.pow_le_pow_right hrpos (by norm_num)
    _ ≤ 100 * k ^ 2 * r ^ 30 := by
      have hc : 1 ≤ 100 * k ^ 2 := by
        have hpos : 0 < 100 * k ^ 2 := by positivity
        omega
      simpa using Nat.mul_le_mul_right (r ^ 30) hc

theorem exists_odd_prime_sequence :
    ∃ r : ℕ → ℕ, Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j := by
  choose r hr using fun j : ℕ => Nat.exists_infinite_primes (max j 3)
  refine ⟨r, ?_, ?_⟩
  · exact Filter.tendsto_atTop_mono (fun j => (Nat.le_max_left j 3).trans (hr j).1)
      Filter.tendsto_id
  · intro j
    have hthree : 3 ≤ r j := (Nat.le_max_right j 3).trans (hr j).1
    exact ⟨(hr j).2, (hr j).2.odd_of_ne_two (by omega),
      (Nat.le_max_left j 3).trans (hr j).1⟩

end Problem355.PrimeParameters

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ParameterSequence ===
section

namespace OAI


noncomputable section

namespace Problem355.Parameters

public structure PrimeParameterData (k r : ℕ) where
  two_le_k : 2 ≤ k
  large_r : 200 * k ^ 2 ≤ r
  large_for_moment : 400 * k ^ 2 ≤ r
  B : ℕ
  q : ℕ
  base_prime : B.Prime
  auxiliary_prime : q.Prime
  base_lower : 100 * k ^ 2 * r ^ 30 < B
  base_upper : B ≤ 200 * k ^ 2 * r ^ 30
  base_polynomial : B ≤ r ^ 31
  auxiliary_lower : (B ^ k) ^ 100 < q
  auxiliary_upper : q ≤ 2 * (B ^ k) ^ 100
  auxiliary_polynomial : q ≤ (B ^ k) ^ 101
  coprime : (B ^ k).Coprime q
  auxiliary_large : 2000 * ((B ^ k) ^ 2) ^ 2 ≤ q

lemma exists_primeParameterData {k r : ℕ} (hk : 2 ≤ k)
    (hr : 400 * k ^ 2 ≤ r) : Nonempty (PrimeParameterData k r) := by
  have hr' : 200 * k ^ 2 ≤ r := by nlinarith only [hr]
  obtain ⟨B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop, hlarge⟩ :=
    PrimeParameters.exists_prime_parameters k r (by omega) hr'
  exact ⟨⟨hk, hr', hr, B, q, hB, hq, hlo, hhi, hpoly, hqlo, hqhi, hqpoly, hcop, hlarge⟩⟩

namespace PrimeParameterData

variable {k r : ℕ} (P : PrimeParameterData k r)

public def h : ℕ := P.B ^ k
public def M : ℕ := P.h * P.q
public def N : ℕ := P.M ^ 10
public def tau : ℕ := threshold P.B k

include P in
lemma r_pos : 0 < r := by
  have hk := P.two_le_k
  have hp : 0 < 200 * k ^ 2 := by positivity
  exact lt_of_lt_of_le hp P.large_r

lemma base_ge_three : 3 ≤ P.B := by
  have hk : 0 < k := by have := P.two_le_k; omega
  have hr := P.r_pos
  have hp : 1 ≤ k ^ 2 * r ^ 30 := Nat.succ_le_of_lt (by positivity)
  have hc : 100 ≤ 100 * k ^ 2 * r ^ 30 := by
    calc
      100 = 100 * 1 := by norm_num
      _ ≤ 100 * (k ^ 2 * r ^ 30) := Nat.mul_le_mul_left 100 hp
      _ = 100 * k ^ 2 * r ^ 30 := by ring
  have := P.base_lower
  omega

lemma base_le_h : P.B ≤ P.h := by
  unfold h
  simpa using (Nat.pow_le_pow_right P.base_prime.pos (show 1 ≤ k by have := P.two_le_k; omega))

lemma h_ge_three : 3 ≤ P.h := P.base_ge_three.trans P.base_le_h

lemma h_le_M : P.h ≤ P.M := by
  unfold M
  exact Nat.le_mul_of_pos_right _ P.auxiliary_prime.pos

lemma r_le_M : r ≤ P.M := by
  have hr := P.r_pos
  have hk : 0 < k := by have := P.two_le_k; omega
  have hc : 1 ≤ 100 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hpow : r ≤ r ^ 30 := by
    simpa using Nat.pow_le_pow_right hr (by norm_num : 1 ≤ 30)
  calc
    r ≤ r ^ 30 := hpow
    _ ≤ 100 * k ^ 2 * r ^ 30 := Nat.le_mul_of_pos_left _ hc
    _ ≤ P.B := P.base_lower.le
    _ ≤ P.h := P.base_le_h
    _ ≤ P.M := P.h_le_M

lemma M_pos : 0 < P.M := lt_of_lt_of_le P.r_pos P.r_le_M

lemma M_le_N : P.M ≤ P.N := by
  unfold N
  simpa using Nat.pow_le_pow_right P.M_pos (by norm_num : 1 ≤ 10)

lemma N_pos : 0 < P.N := lt_of_lt_of_le P.M_pos P.M_le_N

lemma tau_pos : 0 < P.tau := threshold_pos P.base_ge_three P.two_le_k

lemma twice_tau_lt_h : 2 * P.tau < P.h :=
  twice_threshold_lt_power P.base_ge_three P.two_le_k

lemma tau_lt_h : P.tau < P.h := by
  have h := P.twice_tau_lt_h
  omega

lemma tau_le_cube : P.tau ≤ P.N ^ 3 := by
  calc
    P.tau ≤ P.h := P.tau_lt_h.le
    _ ≤ P.M := P.h_le_M
    _ ≤ P.N := P.M_le_N
    _ ≤ P.N ^ 3 := by
      simpa using Nat.pow_le_pow_right P.N_pos (by norm_num : 1 ≤ 3)

lemma box_polynomial : P.N ≤ r ^ (31620 * k) :=
  box_polynomial_bound P.base_polynomial P.auxiliary_polynomial

lemma ratio_polynomial : (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (r : ℝ) ^ 31 := by
  have hb : (P.B : ℝ) ≤ (r : ℝ) ^ 31 := by exact_mod_cast P.base_polynomial
  calc
    (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (P.B : ℝ) := ratio_bound P.base_ge_three P.two_le_k
    _ ≤ 3 * (r : ℝ) ^ 31 := mul_le_mul_of_nonneg_left hb (by norm_num)

lemma ratio_degree_thirty :
    (P.h : ℝ) / (P.tau : ℝ) ≤ 600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
  have hb : (P.B : ℝ) ≤ 200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by
    exact_mod_cast P.base_upper
  calc
    (P.h : ℝ) / (P.tau : ℝ) ≤ 3 * (P.B : ℝ) := ratio_bound P.base_ge_three P.two_le_k
    _ ≤ 3 * (200 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30 := by ring

lemma modulus_degree_thirty :
    (P.h : ℝ) ≤ (600 * (k : ℝ) ^ 2) * (P.tau : ℝ) * (r : ℝ) ^ 30 := by
  have ht : (0 : ℝ) < (P.tau : ℝ) := by exact_mod_cast P.tau_pos
  have hh := (div_le_iff₀ ht).mp P.ratio_degree_thirty
  calc
    (P.h : ℝ) ≤ (600 * (k : ℝ) ^ 2 * (r : ℝ) ^ 30) * (P.tau : ℝ) := hh
    _ = (600 * (k : ℝ) ^ 2) * (P.tau : ℝ) * (r : ℝ) ^ 30 := by ring

lemma base_lower_original : 100 * k ^ 2 * (r ^ 10) ^ 3 < P.B := by
  convert P.base_lower using 1; ring

lemma tau_lt_q : P.tau < P.q := by
  calc
    P.tau < P.h := P.tau_lt_h
    _ ≤ P.h ^ 100 := by
      simpa using Nat.pow_le_pow_right (by have := P.h_ge_three; omega : 0 < P.h)
        (by norm_num : 1 ≤ 100)
    _ < P.q := P.auxiliary_lower

lemma alphabet_lt_base : r ^ 10 < P.B := by
  have hk : 0 < k := by have := P.two_le_k; omega
  have hc : 1 ≤ 100 * k ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc
    r ^ 10 ≤ r ^ 30 := Nat.pow_le_pow_right P.r_pos (by norm_num)
    _ ≤ 100 * k ^ 2 * r ^ 30 := Nat.le_mul_of_pos_left _ hc
    _ < P.B := P.base_lower

lemma digit_moment_bound :
    (P.B : ℝ) * ((r : ℝ) / (r : ℝ) ^ 10) ^ 4 ≤ 1 / 2 :=
  PrimeParameters.digit_moment_parameter_le_half k r P.B
    (by have := P.two_le_k; omega) P.large_for_moment P.base_upper

lemma real_bounds :
    (1 : ℝ) ≤ (P.N : ℝ) ∧ (1 : ℝ) ≤ (P.tau : ℝ) ∧
      (P.tau : ℝ) ≤ (P.N : ℝ) ^ 3 ∧ (r : ℝ) ≤ (P.M : ℝ) ∧
      (P.N : ℝ) ≤ (r : ℝ) ^ (31620 * k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast P.N_pos
  · exact_mod_cast P.tau_pos
  · exact_mod_cast P.tau_le_cube
  · exact_mod_cast P.r_le_M
  · exact_mod_cast P.box_polynomial

end PrimeParameterData

lemma exists_parameter_sequence {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ → ℕ, ∃ _P : (j : ℕ) → PrimeParameterData k (r j),
      Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j := by
  classical
  obtain ⟨r0, hr0, hprime⟩ := PrimeParameters.exists_odd_prime_sequence
  let r : ℕ → ℕ := fun j => r0 (j + 400 * k ^ 2)
  have hj (j : ℕ) : j ≤ r j := by
    exact (Nat.le_add_right j (400 * k ^ 2)).trans (hprime (j + 400 * k ^ 2)).2.2
  have hlarge (j : ℕ) : 400 * k ^ 2 ≤ r j := by
    exact (Nat.le_add_left (400 * k ^ 2) j).trans (hprime (j + 400 * k ^ 2)).2.2
  let P : (j : ℕ) → PrimeParameterData k (r j) :=
    fun j => Classical.choice (exists_primeParameterData hk (hlarge j))
  refine ⟨r, P, Filter.tendsto_atTop_mono hj Filter.tendsto_id, ?_⟩
  intro j
  exact ⟨(hprime (j + 400 * k ^ 2)).1, (hprime (j + 400 * k ^ 2)).2.1, hj j⟩

lemma exists_heilbronn_parameter_sequence :
    ∃ r : ℕ → ℕ, ∃ _P : (j : ℕ) → PrimeParameterData heilbronnK (r j),
      Filter.Tendsto r Filter.atTop Filter.atTop ∧
      ∀ j, (r j).Prime ∧ Odd (r j) ∧ j ≤ r j :=
  exists_parameter_sequence (k := heilbronnK) heilbronnK_ge_two

end Problem355.Parameters

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SampleUpper ===
section

namespace OAI


namespace Problem355.Parameters

lemma sqrt_cube_div_le_square {N tau : ℝ} (hN : 1 ≤ N) (htau : 1 ≤ tau) :
    Real.sqrt (N ^ 3 / tau) ≤ N ^ 2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg N, ?_⟩
  calc
    N ^ 3 / tau ≤ N ^ 3 := div_le_self (by positivity) htau
    _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
    _ = (N ^ 2) ^ 2 := by ring

lemma sample_size_le_nat_power {n r N tau : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (htau : 1 ≤ tau) (hk : 1 ≤ k)
    (hbox : N ≤ r ^ (31620 * k))
    (hsample : n ≤ r * Real.sqrt (N ^ 3 / tau)) :
    n ≤ r ^ (100000 * k) := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  calc
    n ≤ r * Real.sqrt (N ^ 3 / tau) := hsample
    _ ≤ r * N ^ 2 := mul_le_mul_of_nonneg_left (sqrt_cube_div_le_square hN htau) hr0
    _ ≤ r * (r ^ (31620 * k)) ^ 2 := by gcongr
    _ = r ^ (63240 * k + 1) := by
      rw [← pow_mul]
      have he : 31620 * k * 2 = 63240 * k := by omega
      rw [he, pow_succ]
      ring
    _ ≤ r ^ (100000 * k) := pow_le_pow_right₀ hr (by omega)

lemma sample_size_le_real_power {n r N tau : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hN : 1 ≤ N) (htau : 1 ≤ tau) (hk : 1 ≤ k)
    (hbox : N ≤ r ^ (31620 * k))
    (hsample : n ≤ r * Real.sqrt (N ^ 3 / tau)) :
    n ≤ Real.rpow r (100000 * (k : ℝ)) := by
  have he : (100000 : ℝ) * (k : ℝ) = ((100000 * k : ℕ) : ℝ) := by norm_cast
  simp only [Real.rpow_eq_pow]
  rw [he, Real.rpow_natCast]
  exact sample_size_le_nat_power hr hN htau hk hbox hsample

end Problem355.Parameters

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ParameterConclusion ===
section

namespace OAI


noncomputable section

namespace Problem355.Parameters

namespace PrimeParameterData

variable {k r : ℕ}

public def sampleCard (P : PrimeParameterData k r) : ℕ :=
  ⌊(r : ℝ) * Real.sqrt ((P.N : ℝ) ^ 3 / (P.tau : ℝ))⌋₊

lemma sampleCard_le_power (P : PrimeParameterData k r) :
    (P.sampleCard : ℝ) ≤ Real.rpow (r : ℝ) (100000 * (k : ℝ)) := by
  have hr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast P.r_pos
  obtain ⟨hN, ht, _, _, hbox⟩ := P.real_bounds
  apply sample_size_le_real_power hr hN ht (by have := P.two_le_k; omega) hbox
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _))

end PrimeParameterData

theorem heilbronn_power_lower_bound_of_parameter_configurations
    {r : ℕ → ℕ} (D : (j : ℕ) → PrimeParameterData heilbronnK (r j))
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hconfig : ∀ᶠ j in Filter.atTop, ∃ P : Finset Point,
      P.card = (D j).sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P ((D j).tau / (16 * ((D j).N : ℝ) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  have hrR : Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  apply heilbronn_power_lower_bound_of_floor_configurations
    (fun j => (r j : ℝ)) (fun j => ((D j).N : ℝ))
    (fun j => ((D j).tau : ℝ)) hrR
  · exact Filter.Eventually.of_forall fun j =>
      ⟨Nat.cast_pos.mpr (D j).N_pos, Nat.cast_pos.mpr (D j).tau_pos,
        (D j).real_bounds.2.2.1⟩
  · exact Filter.Eventually.of_forall fun j => (D j).sampleCard_le_power
  · exact hconfig

theorem heilbronn_power_lower_bound_of_large_prime_configurations
    (hconstruction : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ P : Finset Point,
        P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
        triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨r0, hconstruction⟩ := hconstruction
  obtain ⟨r, D, hr, hprime⟩ := exists_heilbronn_parameter_sequence
  apply heilbronn_power_lower_bound_of_parameter_configurations D hr
  filter_upwards [hr.eventually_ge_atTop r0] with j hj
  exact hconstruction (r j) hj (hprime j).1 (hprime j).2.1 (D j)

end Problem355.Parameters

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AffineTripleOrbit ===
section

namespace OAI


namespace Problem355.AffineTripleOrbit
open Affine

variable {F V P ι : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem exists_linearEquiv_map [Finite ι] {u v : ι → V}
    (hu : LinearIndependent F u) (hv : LinearIndependent F v) :
    ∃ g : V ≃ₗ[F] V, ∀ i, g (u i) = v i := by
  classical
  let f := hu.linearCombinationEquiv.symm.trans hv.linearCombinationEquiv
  let : FiniteDimensional F (Submodule.span F (Set.range u)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range u)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have hi := hg (hu.linearCombinationEquiv (Finsupp.single i 1))
  simpa [f] using hi.symm

public instance linearTupleMulAction :
    MulAction (V ≃ₗ[F] V) {u : ι → V // LinearIndependent F u} where
  smul g u := ⟨g ∘ u.1, u.2.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem linearTuple_smul_apply
    (g : V ≃ₗ[F] V) (u : {u : ι → V // LinearIndependent F u}) (i : ι) :
    (g • u).1 i = g (u.1 i) := rfl

public instance linearTuplePretransitive [Finite ι] :
    MulAction.IsPretransitive (V ≃ₗ[F] V) {u : ι → V // LinearIndependent F u} where
  exists_smul_eq u v := by
    obtain ⟨g, hg⟩ := exists_linearEquiv_map u.2 v.2
    exact ⟨g, Subtype.ext (funext hg)⟩

theorem exists_affineEquiv_map [Finite ι] [AffineSpace V P]
    {p q : ι → P} (hp : AffineIndependent F p) (hq : AffineIndependent F q)
    (i0 : ι) : ∃ g : P ≃ᵃ[F] P, ∀ i, g (p i) = q i := by
  classical
  have hp' := (affineIndependent_iff_linearIndependent_vsub F p i0).mp hp
  have hq' := (affineIndependent_iff_linearIndependent_vsub F q i0).mp hq
  obtain ⟨g, hg⟩ := exists_linearEquiv_map hp' hq'
  refine ⟨AffineEquiv.ofLinearEquiv g (p i0) (q i0), ?_⟩
  intro i
  by_cases hi : i = i0
  · subst i
    simp [AffineEquiv.ofLinearEquiv_apply]
  · rw [AffineEquiv.ofLinearEquiv_apply, hg ⟨i, hi⟩]
    exact vsub_vadd (q i) (q i0)

theorem exists_affineEquiv_map_triple [AffineSpace V P]
    {p q : Fin 3 → P} (hp : AffineIndependent F p) (hq : AffineIndependent F q) :
    ∃ g : P ≃ᵃ[F] P, ∀ i, g (p i) = q i :=
  exists_affineEquiv_map hp hq 0

public instance affineTupleMulAction [AffineSpace V P] :
    MulAction (P ≃ᵃ[F] P) {p : ι → P // AffineIndependent F p} where
  smul g p := ⟨g ∘ p.1, g.affineIndependent_iff.mpr p.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem affineTuple_smul_apply [AffineSpace V P]
    (g : P ≃ᵃ[F] P) (p : {p : ι → P // AffineIndependent F p}) (i : ι) :
    (g • p).1 i = g (p.1 i) := rfl

public instance affineTuplePretransitive [Finite ι] [Nonempty ι] [AffineSpace V P] :
    MulAction.IsPretransitive (P ≃ᵃ[F] P) {p : ι → P // AffineIndependent F p} where
  exists_smul_eq p q := by
    classical
    obtain ⟨g, hg⟩ := exists_affineEquiv_map p.2 q.2 (Classical.arbitrary ι)
    exact ⟨g, Subtype.ext (funext hg)⟩

theorem affineIndependent_iff_succ_vsub {n : ℕ} (p : Fin (n + 1) → V) :
    AffineIndependent F p ↔
      LinearIndependent F (fun i : Fin n => p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub F p 0]
  simpa [Function.comp_def, finSuccAboveEquiv_apply] using
    (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))
      (f := fun i : {i : Fin (n + 1) // i ≠ 0} => p i - p 0)).symm

public noncomputable def affineIndependentEquiv (n : ℕ) :
    {p : Fin (n + 1) → V // AffineIndependent F p} ≃
      V × {u : Fin n → V // LinearIndependent F u} where
  toFun p := (p.1 0, ⟨fun i => p.1 i.succ - p.1 0,
    (affineIndependent_iff_succ_vsub p.1).mp p.2⟩)
  invFun u := ⟨Fin.cons u.1 (fun i => u.2.1 i + u.1), by
    rw [affineIndependent_iff_succ_vsub]
    simpa using u.2.2⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      simp

theorem card_affineIndependent_triple [Fintype F] :
    Nat.card {p : Fin 3 → (Fin 3 → F) // AffineIndependent F p} =
      Fintype.card F ^ 3 * (Fintype.card F ^ 3 - 1) *
        (Fintype.card F ^ 3 - Fintype.card F) := by
  rw [Nat.card_congr (affineIndependentEquiv (F := F) (V := Fin 3 → F) 2),
    Nat.card_prod, card_linearIndependent (by simp)]
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_succ, mul_assoc]

public noncomputable def inputShiftEquiv :
    (V ≃ᵃ[F] V) ≃ (V ≃ₗ[F] V) × V where
  toFun e := (e.linear, e.linear.symm (e 0))
  invFun u := AffineEquiv.ofLinearEquiv u.1 0 (u.1 u.2)
  left_inv e := by
    apply AffineEquiv.ext
    intro x
    simp only [AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero,
      vadd_eq_add, LinearEquiv.apply_symm_apply]
    simpa using (e.map_vadd 0 x).symm
  right_inv u := by
    apply Prod.ext
    · rfl
    · simp [AffineEquiv.ofLinearEquiv_apply]

@[simp] theorem inputShiftEquiv_symm_apply (g : V ≃ₗ[F] V) (a x : V) :
    (inputShiftEquiv.symm (g, a)) x = g (a + x) := by
  simp [inputShiftEquiv, AffineEquiv.ofLinearEquiv_apply, map_add, add_comm]

public noncomputable def restrictedInputShiftEquiv (A : Set V) :
    {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} ≃ (V ≃ₗ[F] V) × A where
  toFun e := ((inputShiftEquiv e.1).1, ⟨(inputShiftEquiv e.1).2, e.2⟩)
  invFun u := ⟨inputShiftEquiv.symm (u.1, u.2.1), by simp⟩
  left_inv e := by
    apply Subtype.ext
    exact inputShiftEquiv.symm_apply_apply e.1
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [inputShiftEquiv, AffineEquiv.ofLinearEquiv_apply]

theorem card_restrictedInputShift (A : Set V) :
    Nat.card {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} =
      Nat.card (V ≃ₗ[F] V) * Nat.card A := by
  rw [Nat.card_congr (restrictedInputShiftEquiv A), Nat.card_prod]

theorem card_affineEquiv :
    Nat.card (V ≃ᵃ[F] V) = Nat.card (V ≃ₗ[F] V) * Nat.card V := by
  rw [Nat.card_congr (inputShiftEquiv (F := F) (V := V)), Nat.card_prod]

theorem card_affineEquiv_le_two_restricted (A : Set V)
    (hA : Nat.card V ≤ 2 * Nat.card A) :
    Nat.card (V ≃ᵃ[F] V) ≤
      2 * Nat.card {e : V ≃ᵃ[F] V // (inputShiftEquiv e).2 ∈ A} := by
  rw [card_affineEquiv, card_restrictedInputShift]
  simpa [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (Nat.card (V ≃ₗ[F] V)) hA

end Problem355.AffineTripleOrbit

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IndependentTupleCard ===
section

namespace OAI


open scoped BigOperators

namespace Problem355.IndependentTupleCard

variable (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]

theorem affineIndependent_fin_iff {n : ℕ} (p : Fin (n+1) → V) :
    AffineIndependent K p ↔
      LinearIndependent K (fun i : Fin n => p i.succ - p 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub K p 0]
  simpa [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_zero] using
    (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n+1)))
      (f := fun i : {x : Fin (n+1) // x ≠ 0} => p i -ᵥ p 0)).symm

public def affineTupleEquiv (n : ℕ) :
    {p : Fin (n+1) → V // AffineIndependent K p} ≃
      V × {v : Fin n → V // LinearIndependent K v} where
  toFun p := (p.val 0, ⟨fun i => p.val i.succ - p.val 0,
    (affineIndependent_fin_iff K V p.val).mp p.property⟩)
  invFun xv := ⟨Fin.cons xv.1 (fun i => xv.2.val i + xv.1), by
    apply (affineIndependent_fin_iff K V _).mpr
    simpa using xv.2.property⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv xv := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      simp

variable [Fintype K] [Finite V]

theorem card_affineIndependent {n : ℕ} (hn : n ≤ Module.finrank K V) :
    Nat.card {p : Fin (n+1) → V // AffineIndependent K p} =
      Nat.card V * ∏ i : Fin n,
        (Fintype.card K ^ Module.finrank K V - Fintype.card K ^ i.val) := by
  rw [Nat.card_congr (affineTupleEquiv K V n), Nat.card_prod, card_linearIndependent hn]

theorem card_independent_pairs :
    Nat.card {p : Fin 2 → (Fin 3 → K) // LinearIndependent K p} =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) := by
  have hn : 2 ≤ Module.finrank K (Fin 3 → K) := by simp
  rw [card_linearIndependent hn]
  simp [Fin.prod_univ_two]

theorem card_affineIndependent_triples :
    Nat.card {p : Fin 3 → (Fin 3 → K) // AffineIndependent K p} =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) *
        (Fintype.card K ^ 3 - Fintype.card K) := by
  have hn : 2 ≤ Module.finrank K (Fin 3 → K) := by simp
  rw [card_affineIndependent K (Fin 3 → K) hn]
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_two, mul_assoc]

end Problem355.IndependentTupleCard

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.UniformAction ===
section

namespace OAI

namespace Problem355.UniformAction

open scoped BigOperators

section Action

variable {G X : Type*} [Group G] [Fintype G] [finiteAction : Fintype X] [DecidableEq X]
  [MulAction G X] [MulAction.IsPretransitive G X]

theorem transporter_card_eq {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X] (x y z : X) :
    Fintype.card {g : G // g • x = y} =
      Fintype.card {g : G // g • x = z} := by
  classical
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G y z
  apply Fintype.card_congr
  exact
    { toFun := fun g => ⟨h * g.1, by rw [mul_smul, g.2, hh]⟩
      invFun := fun g => ⟨h⁻¹ * g.1, by
        rw [mul_smul, g.2, ← hh, inv_smul_smul]⟩
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }

theorem card_smul_mem (x : X) (S : Finset X) :
    (Finset.univ.filter (fun g : G => g • x ∈ S)).card * Fintype.card X =
      Fintype.card G * S.card := by
  classical
  let c := (Finset.univ.filter (fun g : G => g • x = x)).card
  have hc (y : X) :
      (Finset.univ.filter (fun g : G => g • x = y)).card = c := by
    simpa only [Fintype.card_subtype] using transporter_card_eq (G := G) x y x
  have hs := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) S (fun g => g • x)
  simp_rw [hc] at hs
  simp only [Finset.sum_const, smul_eq_mul] at hs
  have ht := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) (Finset.univ : Finset X) (fun g => g • x)
  simp_rw [hc] at ht
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Finset.mem_univ, Finset.filter_true] at ht
  rw [← hs, ← ht]
  ring

theorem smul_probability (x : X) (S : Finset X) :
    ((Finset.univ.filter (fun g : G => g • x ∈ S)).card : ℝ) /
        Fintype.card G = (S.card : ℝ) / Fintype.card X := by
  classical
  let : Nonempty X := ⟨x⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hX : (Fintype.card X : ℝ) ≠ 0 := by positivity
  apply (div_eq_div_iff hG hX).2
  exact_mod_cast (card_smul_mem (G := G) x S).trans (Nat.mul_comm _ _)

end Action

section Conditioning

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem conditional_density_le (A E : Finset Ω) (hA : A.Nonempty)
    (K : ℝ) (hsize : (Fintype.card Ω : ℝ) ≤ K * A.card) :
    ((A ∩ E).card : ℝ) / A.card ≤
      K * ((E.card : ℝ) / Fintype.card Ω) := by
  let : Nonempty Ω := ⟨hA.choose⟩
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hNp : (0 : ℝ) < Fintype.card Ω := by positivity
  have hi : ((A ∩ E).card : ℝ) ≤ E.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : A ∩ E ⊆ E)
  have h1 := mul_le_mul_of_nonneg_right hi hNp.le
  have h2 := mul_le_mul_of_nonneg_left hsize (show (0 : ℝ) ≤ E.card by positivity)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hAp hNp).2
  nlinarith

theorem conditional_density_le_two (A E : Finset Ω) (hA : A.Nonempty)
    (hsize : Fintype.card Ω ≤ 2 * A.card) :
    ((A ∩ E).card : ℝ) / A.card ≤
      2 * ((E.card : ℝ) / Fintype.card Ω) := by
  apply conditional_density_le A E hA 2
  exact_mod_cast hsize

end Conditioning

variable {G X : Type*} [Group G] [Fintype G] [Fintype X]
  [DecidableEq G] [DecidableEq X] [MulAction G X]
  [MulAction.IsPretransitive G X]

theorem restricted_smul_probability (x : X) (S : Finset X) (A : Finset G)
    (hA : A.Nonempty) (hsize : Fintype.card G ≤ 2 * A.card) :
    ((A.filter (fun g => g • x ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have h := conditional_density_le_two A
    (Finset.univ.filter (fun g : G => g • x ∈ S)) hA hsize
  simpa only [Finset.inter_filter, Finset.inter_univ, smul_probability] using h

open scoped Pointwise in

theorem restricted_inv_smul_probability (x : X) (S : Finset X) (A : Finset G)
    (hA : A.Nonempty) (hsize : Fintype.card G ≤ 2 * A.card) :
    ((A.filter (fun g => g⁻¹ • x ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) / Fintype.card X) := by
  have hAi : A⁻¹.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a⁻¹, Finset.inv_mem_inv ha⟩
  have h := restricted_smul_probability x S A⁻¹ hAi (by simpa using hsize)
  have hc : (A⁻¹.filter (fun g => g • x ∈ S)).card =
      (A.filter (fun g => g⁻¹ • x ∈ S)).card := by
    rw [← Finset.card_inv (A.filter (fun g => g⁻¹ • x ∈ S))]
    congr 1
    ext g
    simp
  simpa only [hc, Finset.card_inv] using h

end Problem355.UniformAction

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryWeights ===
section

namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

open scoped Classical

section Families

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

theorem card_families_mem_le (Q : (ι → V) → Prop) (S : Finset V) :
    Fintype.card {p : {v : ι → V // Q v} // ∀ i, p.1 i ∈ S} ≤
      S.card ^ Fintype.card ι := by
  let f : {p : {v : ι → V // Q v} // ∀ i, p.1 i ∈ S} → (ι → S) :=
    fun p i => ⟨p.1.1 i, p.2 i⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hpq i)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fun, Fintype.card_coe] using h

end Families

section Affine

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

public abbrev AffineFamily (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {p : ι → V // AffineIndependent K p}

theorem affine_family_probability_le [Fintype V] [Fintype ι] [Nonempty ι]
    [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]
    (p : AffineFamily K V ι) (S : Finset V) (A : Finset (V ≃ᵃ[K] V))
    (hA : A.Nonempty) (hsize : Fintype.card (V ≃ᵃ[K] V) ≤ 2 * A.card) :
    ((A.filter (fun e => ∀ i, e (p.1 i) ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
  classical
  let T : Finset (AffineFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.restricted_smul_probability p T A hA hsize
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (AffineIndependent K) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    ((A.filter (fun e => ∀ i, e (p.1 i) ∈ S)).card : ℝ) / A.card ≤
        2 * ((T.card : ℝ) / Fintype.card (AffineFamily K V ι)) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.affineTuple_smul_apply] using h
    _ ≤ 2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
      rw [Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hTr (by positivity)) (by norm_num)

end Affine

section AffineInverse

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem affine_family_inverse_probability_le [Fintype V] [Fintype ι] [Nonempty ι]
    [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]
    (p : AffineFamily K V ι) (S : Finset V) (A : Finset (V ≃ᵃ[K] V))
    (hA : A.Nonempty) (hsize : Fintype.card (V ≃ᵃ[K] V) ≤ 2 * A.card) :
    ((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card ≤
      2 * ((S.card : ℝ) ^ Fintype.card ι /
        Nat.card (AffineFamily K V ι)) := by
  classical
  let T : Finset (AffineFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.restricted_inv_smul_probability p T A hA hsize
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (AffineIndependent K) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    _ ≤ 2 * ((T.card : ℝ) / Fintype.card (AffineFamily K V ι)) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.affineTuple_smul_apply, AffineEquiv.inv_def] using h
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hTr (by positivity)) (by norm_num)

end AffineInverse

section Linear

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

public abbrev LinearFamily (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {p : ι → V // LinearIndependent K p}

theorem linear_family_probability_le [Fintype V] [Fintype ι]
    [DecidableEq V] [Fintype (V ≃ₗ[K] V)]
    (p : LinearFamily K V ι) (S : Finset V) :
    ((Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S)).card : ℝ) /
        Fintype.card (V ≃ₗ[K] V) ≤
      (S.card : ℝ) ^ Fintype.card ι / Nat.card (LinearFamily K V ι) := by
  classical
  let T : Finset (LinearFamily K V ι) :=
    Finset.univ.filter (fun q => ∀ i, q.1 i ∈ S)
  have h := UniformAction.smul_probability (G := V ≃ₗ[K] V) p T
  have hT : T.card ≤ S.card ^ Fintype.card ι := by
    simpa only [T, Fintype.card_subtype] using
      card_families_mem_le (ι := ι) (fun p : ι → V => LinearIndependent K p) S
  have hTr : (T.card : ℝ) ≤ (S.card : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hT
  calc
    _ = (T.card : ℝ) / Fintype.card (LinearFamily K V ι) := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        AffineTripleOrbit.linearTuple_smul_apply] using h
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card]
      exact div_le_div_of_nonneg_right hTr (by positivity)

open scoped Pointwise in
theorem linear_family_inverse_probability_le [Fintype V] [Fintype ι]
    [DecidableEq V] [Fintype (V ≃ₗ[K] V)]
    (p : LinearFamily K V ι) (S : Finset V) :
    ((Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
        Fintype.card (V ≃ₗ[K] V) ≤
      (S.card : ℝ) ^ Fintype.card ι / Nat.card (LinearFamily K V ι) := by
  classical
  have hc :
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e.symm (p.1 i) ∈ S)).card =
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S)).card := by
    rw [← Finset.card_inv
      (Finset.univ.filter (fun e : V ≃ₗ[K] V => ∀ i, e (p.1 i) ∈ S))]
    congr 1
    ext e
    simp
  rw [hc]
  exact linear_family_probability_le p S

end Linear

section Normalization

theorem cubic_space_denominators {q : ℝ} (hq : 2 ≤ q) :
    0 < q ^ 3 - 1 ∧ 0 < q ^ 3 - q ∧
      q ^ 3 ≤ 2 * (q ^ 3 - 1) ∧
      (q ^ 3) ^ 2 ≤ 4 * ((q ^ 3 - 1) * (q ^ 3 - q)) ∧
      (q ^ 3) ^ 3 ≤ 4 * (q ^ 3 * ((q ^ 3 - 1) * (q ^ 3 - q))) := by
  have hq0 : 0 ≤ q := by linarith
  have hsq : 4 ≤ q ^ 2 := by nlinarith [sq_nonneg (q - 2)]
  have hcub : 4 * q ≤ q ^ 3 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hsq)]
  have hQ : 0 ≤ q ^ 3 := by positivity
  have h1 : q ^ 3 ≤ 2 * (q ^ 3 - 1) := by nlinarith
  have h2 : q ^ 3 ≤ 2 * (q ^ 3 - q) := by nlinarith
  have hp : (q ^ 3) ^ 2 ≤ 4 * ((q ^ 3 - 1) * (q ^ 3 - q)) := by
    have h := mul_le_mul h1 h2 hQ (by nlinarith : 0 ≤ 2 * (q ^ 3 - 1))
    nlinarith
  refine ⟨by nlinarith, by nlinarith, h1, hp, ?_⟩
  have h := mul_le_mul_of_nonneg_left hp hQ
  nlinarith

theorem affine_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ 2 * s ^ 3 / D) (hden : Q ^ 3 ≤ C * D) :
    (Q / s) ^ 3 * p ≤ 2 * C := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s ^ 3 / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * Q ^ 3 / D := by field_simp
    _ ≤ 2 * C := by
      apply (div_le_iff₀ hD).2
      nlinarith

theorem pair_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ s ^ 2 / D) (hden : Q ^ 2 ≤ C * D) :
    (Q / s) ^ 3 * p ≤ C * (Q / s) := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (s ^ 2 / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Q / s) * (Q ^ 2 / D) := by field_simp
    _ ≤ (Q / s) * C := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hD).2 hden) (by positivity)
    _ = C * (Q / s) := mul_comm _ _

theorem singleton_weight_le {Q s D p C : ℝ}
    (hQ : 0 ≤ Q) (hs : 0 < s) (hD : 0 < D)
    (hp : p ≤ s / D) (hden : Q ≤ C * D) :
    (Q / s) ^ 3 * p ≤ C * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (s / D) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Q / s) ^ 2 * (Q / D) := by field_simp
    _ ≤ (Q / s) ^ 2 * C := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hD).2 hden) (by positivity)
    _ = C * (Q / s) ^ 2 := mul_comm _ _

theorem affine_weight_le_eight {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 3 /
      (q ^ 3 * ((q ^ 3 - 1) * (q ^ 3 - q)))) :
    (q ^ 3 / s) ^ 3 * p ≤ 8 := by
  obtain ⟨h1, h2, -, -, hden⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  convert (affine_weight_le (by positivity) hs (by positivity) hp hden) using 1 ; norm_num

theorem pair_weight_le_four {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ s ^ 2 / ((q ^ 3 - 1) * (q ^ 3 - q))) :
    (q ^ 3 / s) ^ 3 * p ≤ 4 * (q ^ 3 / s) := by
  obtain ⟨h1, h2, -, hden, -⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  exact pair_weight_le (by positivity) hs (by positivity) hp hden

theorem singleton_weight_le_two {q s p : ℝ} (hq : 2 ≤ q) (hs : 0 < s)
    (hp : p ≤ s / (q ^ 3 - 1)) :
    (q ^ 3 / s) ^ 3 * p ≤ 2 * (q ^ 3 / s) ^ 2 := by
  obtain ⟨h1, -, hden, -, -⟩ := cubic_space_denominators hq
  have hq0 : 0 < q := by linarith
  exact singleton_weight_le (by positivity) hs h1 hp hden

end Normalization

section FiniteFieldWeights

variable {K : Type*} [Field K] [Fintype K]

theorem affine_triple_weight_le_eight
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (p : AffineFamily K (Fin 3 → K) (Fin 3))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤ 8 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hcard :
      (Nat.card (AffineFamily K (Fin 3 → K) (Fin 3)) : ℝ) =
        (Fintype.card K : ℝ) ^ 3 *
          (((Fintype.card K : ℝ) ^ 3 - 1) *
            ((Fintype.card K : ℝ) ^ 3 - Fintype.card K)) := by
    change (Nat.card {p : Fin 3 → (Fin 3 → K) // AffineIndependent K p} : ℝ) = _
    rw [IndependentTupleCard.card_affineIndependent_triples K]
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hqpow,
      Nat.cast_pow, Nat.cast_one, mul_assoc]
  simp only [Fintype.card_fin, hcard] at hp
  apply affine_weight_le_eight (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem linear_pair_weight_le_four
    [Fintype ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))]
    (p : LinearFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((Finset.univ.filter (fun e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) =>
        ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
          Fintype.card ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := linear_family_inverse_probability_le p S
  have hcard :
      (Nat.card (LinearFamily K (Fin 3 → K) (Fin 2)) : ℝ) =
        ((Fintype.card K : ℝ) ^ 3 - 1) *
          ((Fintype.card K : ℝ) ^ 3 - Fintype.card K) := by
    change (Nat.card {p : Fin 2 → (Fin 3 → K) // LinearIndependent K p} : ℝ) = _
    rw [IndependentTupleCard.card_independent_pairs K]
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hqpow,
      Nat.cast_pow, Nat.cast_one]
  simp only [Fintype.card_fin, hcard] at hp
  apply pair_weight_le_four (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 ; try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem nonzero_vector_weight_le_two
    [Fintype ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))]
    (x : Fin 3 → K) (hx : x ≠ 0)
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((Finset.univ.filter (fun e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) =>
        e.symm x ∈ S)).card : ℝ) /
          Fintype.card ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : LinearFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, linearIndependent_unique_iff.mpr hx⟩
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h1 : 1 ≤ Fintype.card K ^ 3 :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hp := linear_family_inverse_probability_le p S
  have hcard :
      (Nat.card (LinearFamily K (Fin 3 → K) (Fin 1)) : ℝ) =
        (Fintype.card K : ℝ) ^ 3 - 1 := by
    change (Nat.card {p : Fin 1 → (Fin 3 → K) // LinearIndependent K p} : ℝ) = _
    rw [card_linearIndependent (by simp)]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fin.prod_univ_one, Fin.val_zero, pow_zero, Nat.cast_sub h1,
      Nat.cast_pow, Nat.cast_one]
  simp only [Fintype.card_fin, hcard, pow_one] at hp
  apply singleton_weight_le_two (by exact_mod_cast hq)
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 ; try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteFieldWeights

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype V] [DecidableEq V] [Fintype (V ≃ᵃ[K] V)]

public def affineMapsWithInputShift (A : Finset V) : Finset (V ≃ᵃ[K] V) :=
  Finset.univ.filter (fun e => (AffineTripleOrbit.inputShiftEquiv e).2 ∈ A)

theorem affineMapsWithInputShift_halfDensity (A : Finset V)
    (hA : Fintype.card V ≤ 2 * A.card) :
    Fintype.card (V ≃ᵃ[K] V) ≤ 2 * (affineMapsWithInputShift (K := K) A).card := by
  classical
  have h := AffineTripleOrbit.card_affineEquiv_le_two_restricted (F := K)
    (A : Set V) (by simpa [Nat.card_eq_fintype_card] using hA)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.mem_coe, affineMapsWithInputShift] using h

theorem affineMapsWithInputShift_nonempty (A : Finset V)
    (hA : Fintype.card V ≤ 2 * A.card) :
    (affineMapsWithInputShift (K := K) A).Nonempty := by
  have h := affineMapsWithInputShift_halfDensity (K := K) A hA
  have hp : 0 < Fintype.card (V ≃ᵃ[K] V) := Fintype.card_pos
  apply Finset.card_pos.mp
  omega

theorem allowed_shift_affine_weight_le_eight
    {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (p : AffineFamily F (Fin 3 → F) (Fin 3))
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (A : Finset (Fin 3 → F))
    (hA : Fintype.card F ^ 3 ≤ 2 * A.card) :
    ((Fintype.card F : ℝ) ^ 3 / S.card) ^ 3 *
      ((((affineMapsWithInputShift (K := F) A).filter
        (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) /
          (affineMapsWithInputShift (K := F) A).card) ≤ 8 := by
  have hA' : Fintype.card (Fin 3 → F) ≤ 2 * A.card := by simpa using hA
  exact affine_triple_weight_le_eight p S hS (affineMapsWithInputShift A)
    (affineMapsWithInputShift_nonempty A hA')
    (affineMapsWithInputShift_halfDensity A hA')

end Problem355.AuxiliaryWeights

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryAffineWeights ===
section

namespace OAI

noncomputable section

namespace Problem355.AuxiliaryWeights

open scoped BigOperators

open scoped Classical

theorem sum_uniform_indicator {Ω : Type*} (A : Finset Ω) (P : Ω → Prop) :
    (∑ a : A, (A.card : ℝ)⁻¹ * (if P a.1 then 1 else 0)) =
      ((A.filter P).card : ℝ) / A.card := by
  classical
  rw [Finset.sum_coe_sort A (fun a : Ω => (A.card : ℝ)⁻¹ * (if P a then 1 else 0)),
    ← Finset.mul_sum, Finset.sum_boole]
  ring

theorem affine_pair_normalization {Q s p : ℝ} (hQ : 2 ≤ Q) (hs : 0 < s)
    (hp : p ≤ 2 * s ^ 2 / (Q * (Q - 1))) :
    (Q / s) ^ 3 * p ≤ 4 * (Q / s) := by
  have hQ0 : 0 < Q := by linarith
  have hD : 0 < Q * (Q - 1) := mul_pos hQ0 (by linarith)
  have hp' : p / 2 ≤ s ^ 2 / (Q * (Q - 1)) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      p ≤ 2 * s ^ 2 / (Q * (Q - 1)) := hp
      _ = (s ^ 2 / (Q * (Q - 1))) * 2 := by ring
  have hd : Q ^ 2 ≤ 2 * (Q * (Q - 1)) := by nlinarith
  have h := pair_weight_le hQ0.le hs hD hp' hd
  nlinarith

theorem affine_singleton_normalization {Q s p : ℝ} (hQ : 0 < Q) (hs : 0 < s)
    (hp : p ≤ 2 * s / Q) :
    (Q / s) ^ 3 * p ≤ 2 * (Q / s) ^ 2 := by
  calc
    (Q / s) ^ 3 * p ≤ (Q / s) ^ 3 * (2 * s / Q) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * (Q / s) ^ 2 := by field_simp

section FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

theorem affine_pair_weight_le_four
    (p : AffineFamily K (Fin 3 → K) (Fin 2))
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => ∀ i, e.symm (p.1 i) ∈ S)).card : ℝ) / A.card) ≤
      4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqpow : Fintype.card K ≤ Fintype.card K ^ 3 :=
    Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ Fintype.card K ^ 3 := by omega
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 2)) =
      Fintype.card K ^ 3 * (Fintype.card K ^ 3 - 1) := by
    change Nat.card {p : Fin (1 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_mul, Nat.cast_sub h1,
    Nat.cast_pow, Nat.cast_one] at hp
  apply affine_pair_normalization
    (by exact_mod_cast (show 2 ≤ Fintype.card K ^ 3 by omega))
    (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp

theorem affine_singleton_weight_le_two
    (x : Fin 3 → K) (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card) :
    ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
      (((A.filter (fun e => e.symm x ∈ S)).card : ℝ) / A.card) ≤
      2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  let p : AffineFamily K (Fin 3 → K) (Fin 1) :=
    ⟨fun _ => x, affineIndependent_of_subsingleton K _⟩
  have hp := affine_family_inverse_probability_le p S A hA hsize
  have hc : Nat.card (AffineFamily K (Fin 3 → K) (Fin 1)) = Fintype.card K ^ 3 := by
    change Nat.card {p : Fin (0 + 1) → (Fin 3 → K) // AffineIndependent K p} = _
    rw [IndependentTupleCard.card_affineIndependent K (Fin 3 → K) (by simp)]
    simp [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, hc, Nat.cast_pow, pow_one] at hp
  apply affine_singleton_normalization (by positivity) (by exact_mod_cast hS.card_pos)
  convert hp using 1 <;> try ring_nf
  rw [mul_comm]
  congr 2
  congr 1
  ext e
  simp [p]

end FiniteField

variable {K : Type*} [Field K] [Fintype K]
  [finiteEquivalences : Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]

public def affineInclusionWeight
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : ℝ :=
  ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
    (((A.filter (fun e => ∀ i, e.symm (p i) ∈ S)).card : ℝ) / A.card)

theorem affineInclusionWeight_nonneg {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) : 0 ≤ affineInclusionWeight S A p := by
  unfold affineInclusionWeight
  positivity

theorem affineInclusionWeight_eq_uniform_sum {K : Type*} [Field K] [Fintype K]
    [Fintype ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))]
    (S : Finset (Fin 3 → K))
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)))
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p =
      ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
        (∑ e : A, (A.card : ℝ)⁻¹ *
          (if ∀ i, p i ∈ S.image (fun x => e.1 x) then 1 else 0)) := by
  classical
  have he (e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) :
      (∀ i, p i ∈ S.image e) ↔ (∀ i, e.symm (p i) ∈ S) := by
    constructor
    · intro h i
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (h i)
      simpa only [← hxe, e.symm_apply_apply] using hx
    · intro h i
      exact Finset.mem_image.mpr ⟨e.symm (p i), h i, e.apply_symm_apply (p i)⟩
  have hf : A.filter (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, p i ∈ S.image (fun x => e x)) =
      A.filter (fun e => ∀ i, e.symm (p i) ∈ S) := by
    ext e
    simp only [Finset.mem_filter, he]
  simp_rw [he]
  unfold affineInclusionWeight
  congr 1
  convert (sum_uniform_indicator A
    (fun e : (Fin 3 → K) ≃ᵃ[K] (Fin 3 → K) =>
      ∀ i, e.symm (p i) ∈ S)).symm using 4 ; try simp
  ext e
  simp

theorem affineInclusionWeight_le_eight
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (hp : AffineIndependent K p) :
    affineInclusionWeight S A p ≤ 8 := by
  exact affine_triple_weight_le_eight ⟨p, hp⟩ S hS A hA hsize

theorem affineInclusionWeight_le_four_of_ne
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) (i j : Fin 3) (hp : p i ≠ p j) :
    affineInclusionWeight S A p ≤ 4 * ((Fintype.card K : ℝ) ^ 3 / S.card) := by
  classical
  let t : AffineFamily K (Fin 3 → K) (Fin 2) :=
    ⟨![p i, p j], affineIndependent_of_ne K hp⟩
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    refine ⟨hea, ?_⟩
    simpa only [Fin.forall_fin_two, t, Matrix.cons_val_zero,
      Matrix.cons_val_one] using And.intro (he i) (he j)
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => ∀ k, e.symm (t.1 k) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_pair_weight_le_four t S hS A hA hsize

theorem affineInclusionWeight_le_two
    (S : Finset (Fin 3 → K)) (hS : S.Nonempty)
    (A : Finset ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K))) (hA : A.Nonempty)
    (hsize : Fintype.card ((Fin 3 → K) ≃ᵃ[K] (Fin 3 → K)) ≤ 2 * A.card)
    (p : Fin 3 → (Fin 3 → K)) :
    affineInclusionWeight S A p ≤ 2 * ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 2 := by
  classical
  have hsub : A.filter (fun e => ∀ k, e.symm (p k) ∈ S) ⊆
      A.filter (fun e => e.symm (p 0) ∈ S) := by
    intro e he
    obtain ⟨hea, he⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hea, he 0⟩
  have hc : ((A.filter (fun e => ∀ k, e.symm (p k) ∈ S)).card : ℝ) ≤
      (A.filter (fun e => e.symm (p 0) ∈ S)).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    affineInclusionWeight S A p ≤
        ((Fintype.card K : ℝ) ^ 3 / S.card) ^ 3 *
          (((A.filter (fun e => e.symm (p 0) ∈ S)).card : ℝ) / A.card) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc (by positivity)) (by positivity)
    _ ≤ _ := affine_singleton_weight_le_two (p 0) S hS A hA hsize

end Problem355.AuxiliaryWeights

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AllowedShifts ===
section

namespace OAI


noncomputable section

namespace Problem355.Auxiliary

open Finset

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

public def badShifts (M S : Finset F) : Finset F :=
  M.biUnion fun m => S.image fun x => m⁻¹ * x

public def allowedShifts (M S : Finset F) : Finset F :=
  univ \ badShifts M S

omit [Fintype F] in
lemma mem_badShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ badShifts M S ↔ ∃ m ∈ M, m * a ∈ S := by
  simp only [badShifts, mem_biUnion, mem_image]
  constructor
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨m, hm, by simpa only [mul_inv_cancel_left₀ (hM m hm)] using hx⟩
  · rintro ⟨m, hm, hma⟩
    exact ⟨m, hm, m * a, hma, inv_mul_cancel_left₀ (hM m hm) a⟩

lemma mem_allowedShifts_iff (M S : Finset F)
    (hM : ∀ m ∈ M, m ≠ 0) (a : F) :
    a ∈ allowedShifts M S ↔ ∀ m ∈ M, m * a ∉ S := by
  simp [allowedShifts, mem_badShifts_iff M S hM a]

omit [Fintype F] in
lemma card_badShifts_le (M S : Finset F) :
    (badShifts M S).card ≤ M.card * S.card := by
  exact card_biUnion_le_card_mul M _ S.card fun _ _ => card_image_le

lemma card_le_allowedShifts_add (M S : Finset F) :
    Fintype.card F ≤ (allowedShifts M S).card + M.card * S.card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (badShifts M S))
  rw [card_univ] at h
  calc
    Fintype.card F = (allowedShifts M S).card + (badShifts M S).card := h.symm
    _ ≤ _ := Nat.add_le_add_left (card_badShifts_le M S) _

end FiniteField

public def integerWindow (q R : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc (-(R : ℤ)) (R : ℤ)).image fun z : ℤ => (z : ZMod q)

lemma card_integerWindow_le (q R : ℕ) :
    (integerWindow q R).card ≤ 2 * R + 1 := by
  classical
  calc
    (integerWindow q R).card ≤ (Icc (-(R : ℤ)) (R : ℤ)).card := by
      unfold integerWindow
      exact card_image_le
    _ = 2 * R + 1 := by rw [Int.card_Icc]; omega

lemma intCast_mem_integerWindow (q R : ℕ) (z : ℤ)
    (hz : |z| ≤ (R : ℤ)) : (z : ZMod q) ∈ integerWindow q R := by
  classical
  unfold integerWindow
  apply mem_image.mpr
  exact ⟨z, mem_Icc.mpr (abs_le.mp hz), rfl⟩

public def positiveMultipliers (q H : ℕ) : Finset (ZMod q) := by
  classical
  exact (Icc 1 (3 * H)).image fun m : ℕ => (m : ZMod q)

lemma card_positiveMultipliers_le (q H : ℕ) :
    (positiveMultipliers q H).card ≤ 3 * H := by
  classical
  calc
    (positiveMultipliers q H).card ≤ (Icc 1 (3 * H)).card := by
      unfold positiveMultipliers
      exact card_image_le
    _ = 3 * H := by simp

lemma positiveMultipliers_ne_zero (q H : ℕ) (hq : 3 * H < q) :
    ∀ m ∈ positiveMultipliers q H, m ≠ 0 := by
  classical
  intro m hm
  unfold positiveMultipliers at hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  intro hz
  exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hn).1
    (lt_of_le_of_lt (mem_Icc.mp hn).2 hq) ((ZMod.natCast_eq_zero_iff n q).mp hz)

lemma card_allowed_auxiliary_shifts (q H w : ℕ) [Fact q.Prime] :
    q ≤ (allowedShifts (positiveMultipliers q H) (integerWindow q (3 * H * w))).card +
      3 * H * (6 * H * w + 1) := by
  classical
  have h := card_le_allowedShifts_add (positiveMultipliers q H)
    (integerWindow q (3 * H * w))
  rw [ZMod.card] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    (positiveMultipliers q H).card * (integerWindow q (3 * H * w)).card
        ≤ (3 * H) * (2 * (3 * H * w) + 1) :=
      Nat.mul_le_mul (card_positiveMultipliers_le q H)
        (card_integerWindow_le q (3 * H * w))
    _ = _ := by ring

lemma auxiliary_bad_count_lt_half (q H w : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q) :
    2 * (3 * H * (6 * H * w + 1)) < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  have hprod : 0 ≤ H ^ 2 * w := Nat.zero_le _
  nlinarith

lemma auxiliary_multiplier_range (q H : ℕ) (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) : 3 * H < q := by
  have hsq : H ≤ H ^ 2 := by nlinarith
  nlinarith

lemma auxiliary_allowed_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q < 2 * (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by
  have hc := card_allowed_auxiliary_shifts q H w
  have hb := auxiliary_bad_count_lt_half q H w hH hq hw
  omega

lemma exists_auxiliary_allowed_shift (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉ integerWindow q (3 * H * w) := by
  classical
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hp : 0 < (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w))).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hp
  refine ⟨a, ?_⟩
  have ha' := (mem_allowedShifts_iff _ _
    (positiveMultipliers_ne_zero q H (auxiliary_multiplier_range q H hH hq)) a).mp ha
  intro m hm1 hmH
  apply ha'
  unfold positiveMultipliers
  exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmH⟩, rfl⟩

lemma neg_mem_integerWindow {q R : ℕ} {a : ZMod q}
    (ha : a ∈ integerWindow q R) : -a ∈ integerWindow q R := by
  classical
  unfold integerWindow at *
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
  refine mem_image.mpr ⟨-z, ?_, by simp⟩
  apply mem_Icc.mpr
  have hz' := abs_le.mpr (mem_Icc.mp hz)
  exact abs_le.mp (by simpa only [abs_neg] using hz')

lemma int_mul_not_mem_integerWindow (q H R : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q R)
    (m : ℤ) (hm0 : m ≠ 0) (hm : |m| ≤ (3 * H : ℕ)) :
    (m : ZMod q) * a ∉ integerWindow q R := by
  have hn0 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
  have hnH : m.natAbs ≤ 3 * H := by
    have h : (m.natAbs : ℤ) ≤ (3 * H : ℕ) := by
      simpa only [Int.natCast_natAbs] using hm
    exact_mod_cast h
  have hne := ha m.natAbs hn0 hnH
  by_cases hnonneg : 0 ≤ m
  · have heq : (m.natAbs : ZMod q) = (m : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) (Int.natAbs_of_nonneg hnonneg)
      simpa using h
    simpa only [heq] using hne
  · have heq : (m.natAbs : ZMod q) = -(m : ZMod q) := by
      have h : (m.natAbs : ℤ) = -m := by
        rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hnonneg)]
      have h' := congrArg (fun z : ℤ => (z : ZMod q)) h
      simpa using h'
    intro hmem
    apply hne
    rw [heq, neg_mul]
    exact neg_mem_integerWindow hmem

lemma abs_sum_three_le (f : Fin 3 → ℤ) (B : ℤ)
    (hf : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ 3 * B := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, B := sum_le_sum fun i _ => hf i
    _ = 3 * B := by simp

lemma shifted_scalar_short_relation_ne_zero (q H w : ℕ) (a : ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a ∉ integerWindow q (3 * H * w))
    (x v : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0) :
    (∑ i, (x i : ZMod q) * (a + (v i : ZMod q))) ≠ 0 := by
  intro hrel
  have hm : |∑ i, x i| ≤ (3 * H : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_sum_three_le x (H : ℤ) hx
  have hforbid := int_mul_not_mem_integerWindow q H (3 * H * w) a ha
    (∑ i, x i) hsum hm
  have hb : |∑ i, x i * v i| ≤ (3 * H * w : ℕ) := by
    have hb' := abs_sum_three_le (fun i => x i * v i) ((H : ℤ) * w) (by
      intro i
      rw [abs_mul, abs_of_nonneg (hv i).1]
      exact mul_le_mul (hx i) (hv i).2 (hv i).1 (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hb'
  have heq : ((∑ i, x i : ℤ) : ZMod q) * a =
      ((-(∑ i, x i * v i) : ℤ) : ZMod q) := by
    push_cast
    rw [eq_neg_iff_add_eq_zero]
    simpa only [sum_mul, mul_add, sum_add_distrib] using hrel
  apply hforbid
  rw [heq]
  apply intCast_mem_integerWindow
  simpa only [abs_neg] using hb

lemma exists_auxiliary_allowed_shift_div (q H : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ a : ZMod q, ∀ m : ℕ, 1 ≤ m → m ≤ 3 * H →
      (m : ZMod q) * a ∉
        integerWindow q (3 * H * (q / (1000 * H ^ 2))) := by
  exact exists_auxiliary_allowed_shift q H _ hH hq (Nat.mul_div_le _ _)

lemma shifted_vector_short_relation_ne_zero (q H w : ℕ)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ integerWindow q (3 * H * w))
    (x : Fin 3 → ℤ) (v : Fin 3 → Fin 3 → ℤ)
    (hx : ∀ i, |x i| ≤ (H : ℤ))
    (hv : ∀ i, 0 ≤ v i 0 ∧ v i 0 ≤ (w : ℤ))
    (hsum : ∑ i, x i ≠ 0)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (∑ i, (x i : ZMod q) • G (a + fun j => (v i j : ZMod q))) ≠ 0 := by
  intro hrel
  have hrel' : (∑ i, (x i : ZMod q) • (a + fun j => (v i j : ZMod q))) = 0 := by
    apply G.injective
    simpa only [map_sum, map_smul, map_zero] using hrel
  have hzero := congrFun hrel' 0
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hzero
  exact shifted_scalar_short_relation_ne_zero q H w (a 0) ha x (fun i => v i 0)
    hx hv hsum hzero

section VectorShifts

variable {F : Type*} [Fintype F] [DecidableEq F]

public def vectorShifts (S : Finset F) : Finset (Fin 3 → F) :=
  (S.product (univ.product univ)).image fun p : F × F × F => ![p.1, p.2.1, p.2.2]

lemma mem_vectorShifts_iff (S : Finset F) (a : Fin 3 → F) :
    a ∈ vectorShifts S ↔ a 0 ∈ S := by
  unfold vectorShifts
  constructor
  · rintro h
    obtain ⟨⟨x, y, z⟩, hxyz, rfl⟩ := mem_image.mp h
    exact (mem_product.mp hxyz).1
  · intro ha
    refine mem_image.mpr ⟨(a 0, a 1, a 2), by simp [ha], ?_⟩
    funext i
    fin_cases i <;> rfl

lemma card_vectorShifts (S : Finset F) :
    (vectorShifts S).card = S.card * Fintype.card F ^ 2 := by
  unfold vectorShifts
  rw [card_image_of_injective]
  · simp [pow_two]
  · intro p r h
    apply Prod.ext
    · simpa using congrFun h (0 : Fin 3)
    · apply Prod.ext
      · simpa using congrFun h (1 : Fin 3)
      · simpa using congrFun h (2 : Fin 3)

end VectorShifts

lemma auxiliary_allowed_vector_card_gt_half (q H w : ℕ) [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q)
    (hw : 1000 * H ^ 2 * w ≤ q) :
    q ^ 3 < 2 * (vectorShifts (allowedShifts (positiveMultipliers q H)
      (integerWindow q (3 * H * w)))).card := by
  rw [card_vectorShifts, ZMod.card]
  have hc := auxiliary_allowed_card_gt_half q H w hH hq hw
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have h := Nat.mul_lt_mul_of_pos_right hc (pow_pos hqpos 2)
  nlinarith

end Problem355.Auxiliary

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryCap ===
section

namespace OAI


namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F]

public def quad (η x y : F) : F := x ^ 2 - η * y ^ 2

theorem quad_eq_zero_iff {η : F} (hη : ¬ IsSquare η) (x y : F) :
    quad η x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      apply hη
      refine ⟨x / y, ?_⟩
      have hxy : x ^ 2 = η * y ^ 2 := sub_eq_zero.mp h
      have heq : η = (x / y) ^ 2 := by
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hy)]
        exact hxy.symm
      simpa [pow_two] using heq
    refine ⟨?_, hy⟩
    simpa [quad, hy] using h
  · rintro ⟨rfl, rfl⟩
    simp [quad]

public def graph (η : F) : Set (Fin 3 → F) :=
  {p | p 2 = quad η (p 0) (p 1)}

public def linePoint (p q : Fin 3 → F) (t : F) : Fin 3 → F :=
  fun i => p i + t * (q i - p i)

theorem linePoint_mem_graph_iff {η : F} (hη : ¬ IsSquare η)
    {p q : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hpq : p ≠ q) (t : F) :
    linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro ht
    have hqdiff : quad η (q 0 - p 0) (q 1 - p 1) ≠ 0 := by
      intro hzero
      obtain ⟨hx, hy⟩ := (quad_eq_zero_iff hη _ _).mp hzero
      have hx' : p 0 = q 0 := (sub_eq_zero.mp hx).symm
      have hy' : p 1 = q 1 := (sub_eq_zero.mp hy).symm
      apply hpq
      funext i
      fin_cases i
      · exact hx'
      · exact hy'
      · exact hp.trans ((congrArg₂ (quad η) hx' hy').trans hq.symm)
    have hprod : t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) = 0 := by
      calc
        t * (t - 1) * quad η (q 0 - p 0) (q 1 - p 1) =
            quad η (linePoint p q t 0) (linePoint p q t 1) -
              linePoint p q t 2 := by
                change p 2 = quad η (p 0) (p 1) at hp
                change q 2 = quad η (q 0) (q 1) at hq
                dsimp [linePoint]
                rw [hp, hq]
                dsimp [quad]
                ring
        _ = 0 := sub_eq_zero.mpr ht.symm
    rcases (mul_eq_zero.mp hprod).resolve_right hqdiff with h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · simpa [graph, linePoint] using hp
    · simpa [graph, linePoint] using hq

theorem linePoint_eq_lineMap (p q : Fin 3 → F) (t : F) :
    linePoint p q t = AffineMap.lineMap p q t := by
  ext i
  simp [linePoint, AffineMap.lineMap_apply, add_comm]

theorem not_collinear_graph {η : F} (hη : ¬ IsSquare η)
    {p q r : Fin 3 → F} (hp : p ∈ graph η) (hq : q ∈ graph η)
    (hr : r ∈ graph η) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F)) := by
  intro hcol
  have hrline := hcol.mem_affineSpan_of_mem_of_ne
    (by simp : p ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : q ∈ ({p, q, r} : Set (Fin 3 → F)))
    (by simp : r ∈ ({p, q, r} : Set (Fin 3 → F))) hpq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrline
  have htgraph : linePoint p q t ∈ graph η := by
    rw [linePoint_eq_lineMap, ht]
    exact hr
  rcases (linePoint_mem_graph_iff hη hp hq hpq t).mp htgraph with ht0 | ht1
  · subst t
    exact hpr (by simpa using ht)
  · subst t
    exact hqr (by simpa using ht)

public def graphEquiv (η : F) : (F × F) ≃ graph η where
  toFun xy := ⟨![xy.1, xy.2, quad η xy.1 xy.2], by simp [graph]⟩
  invFun p := (p.val 0, p.val 1)
  left_inv xy := by simp
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact p.property.symm

theorem card_graph [Fintype F] (η : F) :
    Nat.card (graph η) = Fintype.card F ^ 2 := by
  rw [Nat.card_congr (graphEquiv η).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, pow_two]

public def IsCap (S : Set (Fin 3 → F)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear F ({p, q, r} : Set (Fin 3 → F))

theorem IsCap.mono {S T : Set (Fin 3 → F)} (hS : IsCap S) (hTS : T ⊆ S) :
    IsCap T := by
  intro p hp q hq r hr hpq hpr hqr
  exact hS p (hTS hp) q (hTS hq) r (hTS hr) hpq hpr hqr

theorem IsCap.image {S : Set (Fin 3 → F)} (hS : IsCap S)
    (f : (Fin 3 → F) →ᵃ[F] (Fin 3 → F)) (hf : Function.Injective f) :
    IsCap (f '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
  have hcol := hS p hp q hq r hr
    (fun h => hpq (congrArg f h)) (fun h => hpr (congrArg f h))
    (fun h => hqr (congrArg f h))
  have hai := (affineIndependent_iff_not_collinear_set).mpr hcol
  have himage := hai.map' f hf
  apply (affineIndependent_iff_not_collinear_set).mp
  convert himage using 1
  funext i
  fin_cases i <;> rfl

theorem IsCap.translate {S : Set (Fin 3 → F)} (hS : IsCap S) (a : Fin 3 → F) :
    IsCap ((fun p => a + p) '' S) := by
  exact hS.image (AffineEquiv.constVAdd F (Fin 3 → F) a).toAffineMap
    (AffineEquiv.constVAdd F (Fin 3 → F) a).injective

theorem isCap_graph {η : F} (hη : ¬ IsSquare η) : IsCap (graph η) := by
  intro p hp q hq r hr hpq hpr hqr
  exact not_collinear_graph hη hp hq hr hpq hpr hqr

public noncomputable def graphFinset [Fintype F] (η : F) : Finset (Fin 3 → F) :=
  (Set.toFinite (graph η)).toFinset

@[simp] theorem mem_graphFinset [Fintype F] (η : F) (p : Fin 3 → F) :
    p ∈ graphFinset η ↔ p ∈ graph η := by
  simp [graphFinset]

@[simp] theorem card_graphFinset [Fintype F] (η : F) :
    (graphFinset η).card = Fintype.card F ^ 2 := by
  rw [graphFinset, ← Set.ncard_eq_toFinset_card]
  exact card_graph η

theorem exists_finset_cap [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ S : Finset (Fin 3 → F), S.card = Fintype.card F ^ 2 ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  refine ⟨graphFinset η, card_graphFinset η, ?_⟩
  simpa [graphFinset] using isCap_graph hη

theorem exists_graph_cap [Finite F] (hF : ringChar F ≠ 2) :
    ∃ η : F, ∀ p ∈ graph η, ∀ q ∈ graph η, p ≠ q →
      ∀ t : F, linePoint p q t ∈ graph η ↔ t = 0 ∨ t = 1 := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hF
  exact ⟨η, fun _ hp _ hq hpq t => linePoint_mem_graph_iff hη hp hq hpq t⟩

end Problem355.AuxiliaryCap

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.TranslateAverage ===
section

namespace OAI


open scoped BigOperators

namespace Problem355.TranslateAverage

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in

theorem image_inter_card (S B : Finset G) (a : G) :
    ((S.image (a + ·)) ∩ B).card = (S.filter (fun x => a + x ∈ B)).card := by
  have hset : (S.image (a + ·)) ∩ B =
      (S.filter (fun x => a + x ∈ B)).image (a + ·) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hB⟩
      exact ⟨y, ⟨hy, hB⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hB⟩
  rw [hset, Finset.card_image_of_injective]
  exact (Equiv.addLeft a).injective

theorem sum_image_inter_card (S B : Finset G) :
    ∑ a : G, ((S.image (a + ·)) ∩ B).card = S.card * B.card := by
  simp_rw [image_inter_card, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hin : ∀ x : G, (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) = B.card := by
    intro x
    calc
      (∑ a : G, if a + x ∈ B then 1 else 0 : ℕ) =
          ∑ a : G, if a ∈ B then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => if a ∈ B then (1 : ℕ) else 0)
      _ = B.card := by simp
  simp_rw [hin]
  simp

theorem exists_large_image_inter (S B : Finset G) :
    ∃ a : G, S.card * B.card ≤ Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
  have hsum : (∑ _a : G, S.card * B.card) ≤
      ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
    calc
      (∑ _a : G, S.card * B.card) = Fintype.card G * (S.card * B.card) := by simp
      _ = Fintype.card G * (∑ a : G, ((S.image (a + ·)) ∩ B).card) := by
        rw [sum_image_inter_card]
      _ ≤ ∑ a : G, Fintype.card G * ((S.image (a + ·)) ∩ B).card := by
        rw [Finset.mul_sum]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨a, ha⟩

theorem exists_large_image_inter_real (S B : Finset G) :
    ∃ a : G, (S.card : ℝ) * B.card / Fintype.card G ≤
      (((S.image (a + ·)) ∩ B).card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter S B
  refine ⟨a, (div_le_iff₀ ?_).2 ?_⟩
  · exact_mod_cast Fintype.card_pos
  · have h : (S.card : ℝ) * B.card ≤
        (Fintype.card G : ℝ) * ((S.image (a + ·)) ∩ B).card := by
      exact_mod_cast ha
    simpa only [mul_comm] using h

theorem exists_subset_image_inter (S B : Finset G) :
    ∃ (a : G) (T : Finset G), T ⊆ B ∧ T ⊆ S.image (a + ·) ∧
      (S.card : ℝ) * B.card / Fintype.card G ≤ (T.card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_large_image_inter_real S B
  exact ⟨a, (S.image (a + ·)) ∩ B, Finset.inter_subset_right,
    Finset.inter_subset_left, ha⟩

end Problem355.TranslateAverage

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.CapInBox ===
section

namespace OAI


namespace Problem355.AuxiliaryCap

variable {F : Type*} [Field F] [Fintype F]

theorem exists_cap_subset (hF : ringChar F ≠ 2) (B : Finset (Fin 3 → F)) :
    ∃ S : Finset (Fin 3 → F), S ⊆ B ∧
      B.card ≤ Fintype.card F * S.card ∧ IsCap (S : Set (Fin 3 → F)) := by
  classical
  obtain ⟨G, hG, hcap⟩ := exists_finset_cap hF
  obtain ⟨a, ha⟩ := TranslateAverage.exists_large_image_inter G B
  refine ⟨G.image (a + ·) ∩ B, Finset.inter_subset_right, ?_, ?_⟩
  · rw [hG, Fintype.card_fun, Fintype.card_fin] at ha
    have hmul : Fintype.card F ^ 2 * B.card ≤
        Fintype.card F ^ 2 *
          (Fintype.card F * (G.image (a + ·) ∩ B).card) := by
      simpa [pow_succ, mul_assoc] using ha
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos Fintype.card_pos 2)
  · apply (hcap.translate a).mono
    intro p hp
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp).1
    exact ⟨q, hq, heq⟩

theorem exists_cap_subset_real (hF : ringChar F ≠ 2) (B : Finset (Fin 3 → F)) :
    ∃ S : Finset (Fin 3 → F), S ⊆ B ∧
      (B.card : ℝ) / Fintype.card F ≤ S.card ∧ IsCap (S : Set (Fin 3 → F)) := by
  obtain ⟨S, hS, hcard, hcap⟩ := exists_cap_subset hF B
  refine ⟨S, hS, ?_, hcap⟩
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := F))).mpr
  exact_mod_cast (by simpa [mul_comm] using hcard : B.card ≤ S.card * Fintype.card F)

public noncomputable def residueInterval (q w : ℕ) : Finset (ZMod q) := by
  classical
  exact (Finset.range w).image (fun x : ℕ => (x : ZMod q))

theorem card_residueInterval {q w : ℕ} (hw : w ≤ q) :
    (residueInterval q w).card = w := by
  classical
  calc
    (residueInterval q w).card = (Finset.range w).card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      have hav : a < q := lt_of_lt_of_le (Finset.mem_range.mp ha) hw
      have hbv : b < q := lt_of_lt_of_le (Finset.mem_range.mp hb) hw
      have hv := congrArg ZMod.val hab
      simpa [ZMod.val_natCast_of_lt hav, ZMod.val_natCast_of_lt hbv] using hv
    _ = w := Finset.card_range w

@[simp] theorem mem_residueInterval {q w : ℕ} [NeZero q] (hw : w ≤ q) (x : ZMod q) :
    x ∈ residueInterval q w ↔ x.val < w := by
  classical
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have haw := Finset.mem_range.mp ha
    simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le haw hw)] using haw
  · intro hx
    exact Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr hx, ZMod.natCast_zmod_val x⟩

public noncomputable def residueBox (q w : ℕ) : Finset (Fin 3 → ZMod q) :=
  Fintype.piFinset (fun _ => residueInterval q w)

@[simp] theorem card_residueBox {q w : ℕ} (hw : w ≤ q) :
    (residueBox q w).card = w ^ 3 := by
  rw [residueBox, Fintype.card_piFinset_const, card_residueInterval hw]

@[simp] theorem mem_residueBox {q w : ℕ} [NeZero q] (hw : w ≤ q)
    (p : Fin 3 → ZMod q) : p ∈ residueBox q w ↔ ∀ i, (p i).val < w := by
  simp [residueBox, Fintype.mem_piFinset, mem_residueInterval hw]

theorem exists_cap_in_residueBox {q w : ℕ} [Fact q.Prime]
    (hq : q ≠ 2) (hw : w ≤ q) :
    ∃ S : Finset (Fin 3 → ZMod q),
      (∀ p ∈ S, ∀ i, (p i).val < w) ∧ w ^ 3 ≤ q * S.card ∧
      IsCap (S : Set (Fin 3 → ZMod q)) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hq
  obtain ⟨S, hSB, hcard, hcap⟩ := exists_cap_subset hchar (residueBox q w)
  refine ⟨S, ?_, ?_, hcap⟩
  · intro p hp
    exact (mem_residueBox hw p).mp (hSB hp)
  · simpa [card_residueBox hw, ZMod.card] using hcard

theorem exists_cap_in_residueBox_real {q w : ℕ} [Fact q.Prime]
    (hq : q ≠ 2) (hw : w ≤ q) :
    ∃ S : Finset (Fin 3 → ZMod q),
      (∀ p ∈ S, ∀ i, (p i).val < w) ∧ (w : ℝ) ^ 3 / q ≤ S.card ∧
      IsCap (S : Set (Fin 3 → ZMod q)) := by
  obtain ⟨S, hS, hcard, hcap⟩ := exists_cap_in_residueBox hq hw
  refine ⟨S, hS, ?_, hcap⟩
  apply (div_le_iff₀ (by exact_mod_cast (Fact.out : q.Prime).pos)).mpr
  exact_mod_cast (by simpa [mul_comm] using hcard : w ^ 3 ≤ S.card * q)

end Problem355.AuxiliaryCap

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ShortRelations ===
section

namespace OAI


namespace Problem355.ShortRelations

open scoped BigOperators

theorem intCast_ne_zero_of_abs_lt {q : ℕ} {x : ℤ}
    (hx : x ≠ 0) (hbound : |x| < (q : ℤ)) : (x : ZMod q) ≠ 0 := by
  intro hcast
  exact hx (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).1 hcast) hbound)

theorem sum_smul_ne_zero_of_sum_eq_zero
    {ι V : Type*} [Fintype ι] {q : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| < (q : ℤ)) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  intro hrel
  have hsum' : ∑ i, (x i : ZMod q) = 0 := by
    simpa only [Int.cast_sum, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ZMod q)) hsum
  have hz : ∀ i, (x i : ZMod q) = 0 := by
    intro i
    exact hp.eq_zero_of_sum_eq_zero hsum' hrel i (Finset.mem_univ i)
  apply hne
  funext i
  exact Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) q).1 (hz i)) (hshort i)

theorem sum_smul_ne_zero_of_bounded_coefficients
    {ι V : Type*} [Fintype ι] {q H : ℕ}
    [AddCommGroup V] [Module (ZMod q) V]
    {p : ι → V} (hp : AffineIndependent (ZMod q) p)
    {x : ι → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  apply sum_smul_ne_zero_of_sum_eq_zero hp hsum ?_ hne
  intro i
  exact lt_of_le_of_lt (hshort i) (by exact_mod_cast hHq)

theorem mulVec_ne_zero_of_sum_eq_zero
    {m ι : Type*} [Fintype ι] {q : ℕ}
    {A : Matrix m ι (ZMod q)}
    (hA : AffineIndependent (ZMod q) (fun j => fun i => A i j))
    {x : ι → ℤ} (hsum : ∑ j, x j = 0)
    (hshort : ∀ j, |x j| < (q : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun j => (x j : ZMod q)) ≠ 0 := by
  have h := sum_smul_ne_zero_of_sum_eq_zero hA hsum hshort hne
  convert h using 1
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Problem355.ShortRelations

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliarySet ===
section

namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

variable {F : Type*} [Field F]

theorem affineIndependent_of_mem_cap
    {S : Set (Fin 3 → F)} (hS : AuxiliaryCap.IsCap S)
    {p : Fin 3 → (Fin 3 → F)} (hp : ∀ i, p i ∈ S)
    (hinj : Function.Injective p) : AffineIndependent F p := by
  have hcol := hS (p 0) (hp 0) (p 1) (hp 1) (p 2) (hp 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have h := affineIndependent_iff_not_collinear_set.mpr hcol
  convert h using 1
  funext i
  fin_cases i <;> rfl

public noncomputable def transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : Finset (Fin 3 → F) := by
  classical
  exact S.image (fun v => G (a + v))

@[simp] theorem mem_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → F) :
    u ∈ transformed S a G ↔ ∃ v ∈ S, G (a + v) = u := by
  classical
  simp [transformed]

@[simp] theorem card_transformed (S : Finset (Fin 3 → F)) (a : Fin 3 → F)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (transformed S a G).card = S.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro v hv w hw heq
  exact add_left_cancel (G.injective heq)

theorem isCap_transformed {S : Finset (Fin 3 → F)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → F)))
    (a : Fin 3 → F) (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → F)) := by
  have h := (hS.translate a).image G.toAffineEquiv.toAffineMap G.injective
  convert h using 1
  ext v
  simp only [Finset.mem_coe, mem_transformed, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨a + w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem zero_not_mem_transformed {S : Finset (Fin 3 → F)} {a : Fin 3 → F}
    (ha : ∀ v ∈ S, a + v ≠ 0)
    (G : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (0 : Fin 3 → F) ∉ transformed S a G := by
  rintro h
  obtain ⟨v, hv, hzero⟩ := (mem_transformed S a G 0).mp h
  exact ha v hv (G.map_eq_zero_iff.mp hzero)

theorem short_sum_zero_relation_excluded
    {q H : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (a : Fin 3 → ZMod q)
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i = 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  exact ShortRelations.sum_smul_ne_zero_of_bounded_coefficients
    (affineIndependent_of_mem_cap (isCap_transformed hS a G) hp hinj)
    hsum hshort hHq hne

theorem short_nonzero_sum_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G)
    {x : Fin 3 → ℤ} (hsum : ∑ i, x i ≠ 0)
    (hshort : ∀ i, |x i| ≤ (H : ℤ)) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  classical
  choose v hv heq using fun i => (mem_transformed S a G (p i)).mp (hp i)
  let z : Fin 3 → Fin 3 → ℤ := fun i j => (v i j).val
  have hz : ∀ i, (fun j => (z i j : ZMod q)) = v i := by
    intro i
    funext j
    simp [z]
  have hb : ∀ i, 0 ≤ z i 0 ∧ z i 0 ≤ (w : ℤ) := by
    intro i
    constructor
    · exact Int.natCast_nonneg _
    · dsimp [z]
      exact_mod_cast (hbox (v i) (hv i)).le
  have h := Auxiliary.shifted_vector_short_relation_ne_zero q H w a ha x z
    hshort hb hsum G
  simpa only [hz, heq] using h

theorem zero_not_mem_of_allowed
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    {S : Finset (Fin 3 → ZMod q)}
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (0 : Fin 3 → ZMod q) ∉ transformed S a G := by
  intro hzero
  have h := short_nonzero_sum_relation_excluded hbox a ha G
    (p := fun _ => 0) (fun _ => hzero) (x := ![1, 0, 0])
    (by norm_num [Fin.sum_univ_succ])
    (by
      intro i
      fin_cases i
      · simpa using (show (1 : ℤ) ≤ H by exact_mod_cast hH)
      · simp
      · simp)
  exact h (by simp)

theorem short_relation_excluded
    {q H w : ℕ} [Fact q.Prime]
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q))
    {p : Fin 3 → (Fin 3 → ZMod q)}
    (hp : ∀ i, p i ∈ transformed S a G) (hinj : Function.Injective p)
    {x : Fin 3 → ℤ} (hshort : ∀ i, |x i| ≤ (H : ℤ))
    (hHq : H < q) (hne : x ≠ 0) :
    (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  by_cases hsum : ∑ i, x i = 0
  · exact short_sum_zero_relation_excluded hS a G hp hinj hsum hshort hHq hne
  · exact short_nonzero_sum_relation_excluded hbox a ha G hp hsum hshort

theorem transformed_properties
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (a : Fin 3 → ZMod q)
    (ha : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (G : (Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)) :
    (transformed S a G).card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ transformed S a G ∧
      AuxiliaryCap.IsCap (transformed S a G : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ transformed S a G) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  refine ⟨card_transformed S a G, zero_not_mem_of_allowed hH hbox a ha G,
    isCap_transformed hS a G, ?_⟩
  intro p hp hinj x hx hne
  exact short_relation_excluded hS hbox a ha G hp hinj hx hHq hne

theorem exists_set_excluding_short_relations
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H)
    (hq : 2000 * H ^ 2 ≤ q) (hw : 1000 * H ^ 2 * w ≤ q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w) :
    ∃ V : Finset (Fin 3 → ZMod q), V.card = S.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := Auxiliary.exists_auxiliary_allowed_shift q H w hH hq hw
  let a : Fin 3 → ZMod q := ![a₀, 0, 0]
  let G := LinearEquiv.refl (ZMod q) (Fin 3 → ZMod q)
  refine ⟨transformed S a G, transformed_properties hH ?_ hS hbox a ?_ G⟩
  · have h := Auxiliary.auxiliary_multiplier_range q H hH hq
    omega
  · simpa only [a, Matrix.cons_val_zero] using ha₀

theorem le_twice_mul_div {q d : ℕ} (hd : 0 < d) (hdq : d ≤ q) :
    q ≤ 2 * d * (q / d) := by
  have hquot : 1 ≤ q / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdq)
  have hrem := Nat.mod_lt q hd
  have hsplit := Nat.mod_add_div q d
  have hprod : d ≤ d * (q / d) := by
    simpa using Nat.mul_le_mul_left d hquot
  nlinarith

theorem exists_large_auxiliary_set
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * V.card ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  let w := q / (1000 * H ^ 2)
  have hHsq : 1 ≤ H ^ 2 := by nlinarith
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hq2 : q ≠ 2 := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  obtain ⟨V, hcard, hzero, hVcap, hrel⟩ :=
    exists_set_excluding_short_relations hH hq hw hcap (fun v hv => hbox v hv 0)
  refine ⟨V, ?_, hzero, hVcap, hrel⟩
  rw [hcard]
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
  have hmul : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
    calc
      q * q ^ 2 = q ^ 3 := by ring
      _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
      _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
      _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
      _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Fact.out : q.Prime).pos

theorem exists_large_auxiliary_set_real
    {q H : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) :
    ∃ V : Finset (Fin 3 → ZMod q),
      (q : ℝ) ^ 2 / (2000 ^ 3 * (H : ℝ) ^ 6) ≤ V.card ∧ V.Nonempty ∧
      (0 : Fin 3 → ZMod q) ∉ V ∧
      AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)) ∧
      ∀ p : Fin 3 → (Fin 3 → ZMod q),
        (∀ i, p i ∈ V) → Function.Injective p →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0 := by
  obtain ⟨V, hsize, hzero, hcap, hrel⟩ := exists_large_auxiliary_set hH hq
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsizeR : (q : ℝ) ^ 2 ≤ (2000 ^ 3 * (H : ℝ) ^ 6) * V.card := by
    exact_mod_cast hsize
  have hVpos : 0 < V.card := by
    by_contra hnot
    have hv : V.card = 0 := by omega
    have hqp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hv, mul_zero] at hsize
    omega
  refine ⟨V, ?_, Finset.card_pos.mp hVpos, hzero, hcap, hrel⟩
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsizeR)

end Problem355.AuxiliarySet

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LiftingProbability ===
section

namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.LiftingProbability

theorem sum_comp_of_constant_fibres {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (M : ℕ)
    (hf : ∀ y, (Finset.univ.filter (fun x => f x = y)).card = M)
    (p : Y → ℝ) :
    (∑ x, p (f x)) = (M : ℝ) * ∑ y, p y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => p (f x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    (∑ x ∈ Finset.univ.filter (fun x => f x = y), p (f x)) =
        ∑ _x ∈ Finset.univ.filter (fun x => f x = y), p y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = (M : ℝ) * p y := by simp [hf]

theorem sum_uniform_lift {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (M : ℕ) (hM : 0 < M)
    (hf : ∀ y, (Finset.univ.filter (fun x => f x = y)).card = M)
    (p : Y → ℝ) (hp : ∑ y, p y = 1) :
    (∑ x, p (f x) / (M : ℝ)) = 1 := by
  classical
  rw [← Finset.sum_div, sum_comp_of_constant_fibres f M hf p, hp, mul_one]
  exact div_self (by exact_mod_cast Nat.ne_of_gt hM)

public abbrev TripleIn {B : Type*} (V : Finset B) (b : Fin 3 → B) : Prop :=
  ∀ i, b i ∈ V

theorem card_triples {B : Type*} [Fintype B] [DecidableEq B] (V : Finset B) :
    (Finset.univ.filter (TripleIn V)).card = V.card ^ 3 := by
  classical
  calc
    (Finset.univ.filter (TripleIn V)).card = Fintype.card {b : Fin 3 → B // TripleIn V b} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin 3 → V) := by
      exact Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin 3 => B) (p := fun _ b => b ∈ V))
    _ = V.card ^ 3 := by simp

public def inclusionMass {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (b : Fin 3 → B) : ℝ := by
  classical
  exact ∑ ω, if TripleIn (V ω) b then w ω else 0

 theorem inclusionMass_nonneg {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ inclusionMass w V b := by
  classical
  unfold inclusionMass
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp_all

theorem sum_inclusionMass {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ b : Fin 3 → B, inclusionMass w V b) = (s : ℝ) ^ 3 := by
  classical
  simp only [inclusionMass]
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ b : Fin 3 → B, if TripleIn (V ω) b then w ω else 0) =
        ∑ ω, (s : ℝ) ^ 3 * w ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [← Finset.sum_filter]
      simp [card_triples, hV]
    _ = (s : ℝ) ^ 3 := by rw [← Finset.mul_sum, hw, mul_one]

public def mainMass {A : Type*} (O : Finset A) (a : A) : ℝ := by
  classical
  exact if a ∈ O then 1 / (O.card : ℝ) else 0

theorem mainMass_nonneg {A : Type*} (O : Finset A) (a : A) : 0 ≤ mainMass O a := by
  classical
  unfold mainMass
  split_ifs <;> positivity

theorem sum_mainMass {A : Type*} [Fintype A] (O : Finset A) (hO : O.Nonempty) :
    (∑ a, mainMass O a) = 1 := by
  classical
  unfold mainMass
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hc : (O.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hO
  exact mul_one_div_cancel hc

public def auxiliaryMass {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (b : Fin 3 → B) : ℝ :=
  inclusionMass w V b / (s : ℝ) ^ 3

theorem auxiliaryMass_nonneg {Ω B : Type*} [Fintype Ω]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryMass w V s b :=
  div_nonneg (inclusionMass_nonneg w V hw b) (pow_nonneg (Nat.cast_nonneg _) _)

theorem sum_auxiliaryMass {Ω B : Type*} [Fintype Ω] [Fintype B]
    (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ) (hs : 0 < s)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ b : Fin 3 → B, auxiliaryMass w V s b) = 1 := by
  classical
  unfold auxiliaryMass
  rw [← Finset.sum_div, sum_inclusionMass w V s hV hw]
  exact div_self (pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hs))

public def residueMass {A Ω B : Type*} [Fintype Ω]
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s : ℕ)
    (r : A × (Fin 3 → B)) : ℝ :=
  mainMass O r.1 * auxiliaryMass w V s r.2

theorem sum_residueMass {A Ω B : Type*} [Fintype A] [Fintype Ω] [Fintype B]
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s : ℕ) (hs : 0 < s) (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ r, residueMass O w V s r) = 1 := by
  classical
  simp only [residueMass, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_auxiliaryMass w V s hs hV hw, mul_one]
  exact sum_mainMass O hO

public def liftedMass {X A Ω B : Type*} [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s M : ℕ) (x : X) : ℝ :=
  residueMass O w V s (f x, g x) / (M : ℝ)

theorem liftedMass_nonneg {X A Ω B : Type*} [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B) (s M : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (x : X) :
    0 ≤ liftedMass f g O w V s M x :=
  div_nonneg (mul_nonneg (mainMass_nonneg O (f x))
    (auxiliaryMass_nonneg w V s hw (g x))) (Nat.cast_nonneg _)

theorem sum_liftedMass {X A Ω B : Type*} [Fintype X] [Fintype A] [Fintype Ω]
    [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (hs : 0 < s) (hM : 0 < M)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1)
    (hf : ∀ r : A × (Fin 3 → B),
      (Finset.univ.filter (fun x => (f x, g x) = r)).card = M) :
    (∑ x, liftedMass f g O w V s M x) = 1 := by
  classical
  exact sum_uniform_lift (fun x => (f x, g x)) M hM hf
    (residueMass O w V s) (sum_residueMass O hO w V s hs hV hw)

public def auxiliaryWeight {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B) (b : Fin 3 → B) : ℝ :=
  (((q : ℝ) ^ 3) / (s : ℝ)) ^ 3 * inclusionMass w V b

theorem lifting_normalization (h q L s o : ℝ) (z : ℝ)
    (hh : h ≠ 0) (hq : q ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0) (ho : o ≠ 0) :
    (1 / o) * (z / s ^ 3) / L ^ 9 =
      h ^ 9 / ((L * (h * q)) ^ 9 * o) * ((q ^ 3 / s) ^ 3 * z) := by
  field_simp

theorem liftedMass_eq_weight {X A Ω B : Type*} [Fintype Ω] [DecidableEq A]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (x : X) :
    liftedMass f g O w V s (L ^ 9) x =
      if f x ∈ O then
        (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * (O.card : ℝ)) *
          auxiliaryWeight q s w V (g x)
      else 0 := by
  classical
  unfold liftedMass residueMass mainMass auxiliaryMass auxiliaryWeight
  split_ifs with hx
  · simp only [Nat.cast_pow, Nat.cast_mul]
    apply lifting_normalization
    · exact_mod_cast Nat.ne_of_gt hh
    · exact_mod_cast Nat.ne_of_gt hq
    · exact_mod_cast Nat.ne_of_gt hL
    · exact_mod_cast Nat.ne_of_gt hs
    · exact_mod_cast Finset.card_ne_zero.mpr hO
  · simp

theorem exact_lifting_identity {X A Ω B : Type*} [Fintype Ω] [DecidableEq A]
    (f : X → A) (g : X → (Fin 3 → B))
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (E : Finset X) :
    (∑ x ∈ E, liftedMass f g O w V s (L ^ 9) x) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * (O.card : ℝ)) *
        ∑ x ∈ E.filter (fun x => f x ∈ O), auxiliaryWeight q s w V (g x) := by
  classical
  simp_rw [liftedMass_eq_weight f g O hO w V s h q L hs hh hq hL]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

public def conditionalColumnMass {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ) (x : X) : ℝ := by
  classical
  exact if f x = a ∧ g x ∈ V then 1 / ((s : ℝ) * (L : ℝ) ^ 3) else 0

theorem conditionalColumnMass_nonneg {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ) (x : X) :
    0 ≤ conditionalColumnMass f g a V s L x := by
  classical
  unfold conditionalColumnMass
  split_ifs <;> positivity

theorem sum_conditionalColumnMass {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : A) (V : Finset B) (s L : ℕ)
    (hs : 0 < s) (hL : 0 < L) (hV : V.card = s)
    (hf : ∀ r : A × B, (Finset.univ.filter (fun x => (f x, g x) = r)).card = L ^ 3) :
    (∑ x, conditionalColumnMass f g a V s L x) = 1 := by
  classical
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  let p : A × B → ℝ := fun r => (if r.1 = a then 1 else 0) * mainMass V r.2
  have hp : (∑ r, p r) = 1 := by
    dsimp [p]
    rw [Fintype.sum_prod_type]
    change (∑ x : A, ∑ y : B, ((if x = a then 1 else 0) : ℝ) * mainMass V y) = 1
    simp_rw [← Finset.mul_sum]
    simp_rw [sum_mainMass V hVne]
    simp only [mul_one]
    simp
  have hnormal := sum_uniform_lift (fun x => (f x, g x)) (L ^ 3)
    (pow_pos hL _) hf p hp
  calc
    (∑ x, conditionalColumnMass f g a V s L x) =
        ∑ x, p (f x, g x) / ((L ^ 3 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [p]
      by_cases hfa : f x = a <;> by_cases hgv : g x ∈ V <;>
        simp [conditionalColumnMass, mainMass, hfa, hgv, hV, div_eq_mul_inv, mul_inv_rev,
          mul_comm]
    _ = 1 := hnormal

theorem product_conditionalColumnMass {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : X → B) (a : Fin 3 → A) (V : Finset B) (s L : ℕ)
    (x : Fin 3 → X) :
    (∏ i, conditionalColumnMass f g (a i) V s L (x i)) =
      if (fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i)) then
        1 / ((s : ℝ) ^ 3 * (L : ℝ) ^ 9) else 0 := by
  classical
  have hp : (∀ i, f (x i) = a i ∧ g (x i) ∈ V) ↔
      (fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i)) := by
    simp only [TripleIn, funext_iff, forall_and]
  by_cases hall : ∀ i, f (x i) = a i ∧ g (x i) ∈ V
  · calc
      (∏ i, conditionalColumnMass f g (a i) V s L (x i)) =
          ∏ _i : Fin 3, (1 : ℝ) / ((s : ℝ) * (L : ℝ) ^ 3) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [conditionalColumnMass, hall i]
      _ = _ := by simp [hp.mp hall, mul_pow, ← pow_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hz : conditionalColumnMass f g (a i) V s L (x i) = 0 := by
      simp [conditionalColumnMass, hi]
    have hzero : (∏ i, conditionalColumnMass f g (a i) V s L (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hnot : ¬ ((fun i => f (x i)) = a ∧ TripleIn V (fun i => g (x i))) :=
      fun h => hall (hp.mpr h)
    rw [hzero]
    simp [hnot]

theorem sum_independent_indicators {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (ρ : Θ → ℝ) (w : Ω → ℝ) (P : Θ → Prop) (Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (K : ℝ) :
    (∑ θ, ρ θ * ∑ ω, w ω * (if P θ ∧ Q ω then K else 0)) =
      (∑ θ, if P θ then ρ θ else 0) * (∑ ω, if Q ω then w ω else 0) * K := by
  classical
  calc
    (∑ θ, ρ θ * ∑ ω, w ω * (if P θ ∧ Q ω then K else 0)) =
        ∑ θ, (if P θ then ρ θ else 0) * ((∑ ω, if Q ω then w ω else 0) * K) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      by_cases hP : P θ
      · simp only [hP, true_and, ite_true]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω hω
        by_cases hQ : Q ω <;> simp [hQ]
      · simp [hP]
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

public def pushforwardMass {Θ A : Type*} [Fintype Θ]
    (ρ : Θ → ℝ) (F : Θ → A) (a : A) : ℝ := by
  classical
  exact ∑ θ, if a = F θ then ρ θ else 0

theorem averaged_columns_eq_liftedMass
    {X A B Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (f : X → A) (g : X → B) (F : Θ → (Fin 3 → A))
    (ρ : Θ → ℝ) (w : Ω → ℝ) (V : Ω → Finset B)
    (O : Finset (Fin 3 → A)) (s L : ℕ)
    (hpush : ∀ a, pushforwardMass ρ F a = mainMass O a)
    (x : Fin 3 → X) :
    (∑ θ, ρ θ * ∑ ω, w ω *
      ∏ i, conditionalColumnMass f g (F θ i) (V ω) s L (x i)) =
      liftedMass (fun x i => f (x i)) (fun x i => g (x i))
        O w V s (L ^ 9) x := by
  classical
  simp_rw [product_conditionalColumnMass]
  rw [sum_independent_indicators]
  have hmain : (∑ θ, if (fun i => f (x i)) = F θ then ρ θ else 0) =
      mainMass O (fun i => f (x i)) := by
    calc
      (∑ θ, if (fun i => f (x i)) = F θ then ρ θ else 0) =
          pushforwardMass ρ F (fun i => f (x i)) := by
        unfold pushforwardMass
        apply Finset.sum_congr rfl
        intro θ hθ
        by_cases h : (fun i => f (x i)) = F θ <;> simp [h]
      _ = _ := hpush _
  rw [hmain]
  unfold liftedMass residueMass auxiliaryMass inclusionMass
  simp only [Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end Problem355.LiftingProbability

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliarySamplingLaw ===
section

namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators

public structure Law (q H : ℕ) [Fact q.Prime] where
  Outcome : Type
  outcomeFintype : Fintype Outcome
  weight : Outcome → ℝ
  sets : Outcome → Finset (Fin 3 → ZMod q)
  size : ℕ
  size_pos : 0 < size
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : @Finset.sum Outcome ℝ _ (@Finset.univ Outcome outcomeFintype) weight = 1
  sets_card : ∀ ω, (sets ω).card = size
  size_lower : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * size
  zero_not_mem : ∀ ω, (0 : Fin 3 → ZMod q) ∉ sets ω
  isCap : ∀ ω, AuxiliaryCap.IsCap (sets ω : Set (Fin 3 → ZMod q))
  short_relation : ∀ ω (p : Fin 3 → (Fin 3 → ZMod q)),
    (∀ i, p i ∈ sets ω) → Function.Injective p →
    ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
      (∑ i, (x i : ZMod q) • p i) ≠ 0
  weight_le_eight : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    AffineIndependent (ZMod q) p →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 8
  weight_le_four : ∀ (p : Fin 3 → (Fin 3 → ZMod q)) (i j : Fin 3), p i ≠ p j →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 4 * ((q : ℝ) ^ 3 / size)
  weight_le_two : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 2 * ((q : ℝ) ^ 3 / size) ^ 2

public instance {q H : ℕ} [Fact q.Prime] (L : Law q H) : Fintype L.Outcome := L.outcomeFintype

private theorem affine_apply_inputShift {q : ℕ} [Fact q.Prime]
    (e : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))
    (x : Fin 3 → ZMod q) :
    e x = (AffineTripleOrbit.inputShiftEquiv e).1
      ((AffineTripleOrbit.inputShiftEquiv e).2 + x) := by
  have h := congrArg
    (fun f : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q) => f x)
    (AffineTripleOrbit.inputShiftEquiv.symm_apply_apply e)
  exact h.symm.trans (AffineTripleOrbit.inputShiftEquiv_symm_apply
    (AffineTripleOrbit.inputShiftEquiv e).1 (AffineTripleOrbit.inputShiftEquiv e).2 x)

theorem nonempty_law_of_cap {q H w : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hHq : H < q)
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (hcap : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (hsize : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * S.card)
    (A : Finset (Fin 3 → ZMod q)) (hA : q ^ 3 ≤ 2 * A.card)
    (hallowed : ∀ a ∈ A, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w)) :
    Nonempty (Law q H) := by
  classical
  let Aff := (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)
  let : Finite Aff := Finite.of_injective
    (fun e : Aff => (e : (Fin 3 → ZMod q) → (Fin 3 → ZMod q)))
    DFunLike.coe_injective
  let : Fintype Aff := Fintype.ofFinite Aff
  let T : Finset Aff := AuxiliaryWeights.affineMapsWithInputShift A
  have hA' : Fintype.card (Fin 3 → ZMod q) ≤ 2 * A.card := by
    simpa using hA
  have hT : T.Nonempty := AuxiliaryWeights.affineMapsWithInputShift_nonempty A hA'
  have hTsize : Fintype.card Aff ≤ 2 * T.card :=
    AuxiliaryWeights.affineMapsWithInputShift_halfDensity A hA'
  let μ : T → ℝ := fun _ => (T.card : ℝ)⁻¹
  let V : T → Finset (Fin 3 → ZMod q) := fun e => S.image e.1
  have hV (e : T) : V e = AuxiliarySet.transformed S
      (AffineTripleOrbit.inputShiftEquiv e.1).2
      (AffineTripleOrbit.inputShiftEquiv e.1).1 := by
    ext y
    simp only [V, Finset.mem_image, AuxiliarySet.mem_transformed]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (affine_apply_inputShift e.1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, affine_apply_inputShift e.1 x⟩
  have hall (e : T) : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * (AffineTripleOrbit.inputShiftEquiv e.1).2 0 ∉
        Auxiliary.integerWindow q (3 * H * w) := by
    apply hallowed
    exact (Finset.mem_filter.mp e.2).2
  have hprops (e : T) := AuxiliarySet.transformed_properties hH hHq hcap hbox
    (AffineTripleOrbit.inputShiftEquiv e.1).2 (hall e)
    (AffineTripleOrbit.inputShiftEquiv e.1).1
  have hW (p : Fin 3 → (Fin 3 → ZMod q)) :
      LiftingProbability.auxiliaryWeight q S.card μ V p =
        AuxiliaryWeights.affineInclusionWeight S T p := by
    rw [AuxiliaryWeights.affineInclusionWeight_eq_uniform_sum]
    simp only [LiftingProbability.auxiliaryWeight, LiftingProbability.inclusionMass,
      ZMod.card]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp only [LiftingProbability.TripleIn, μ, V, Finset.mem_image]
    split_ifs <;> simp_all
  refine ⟨{
    Outcome := T
    outcomeFintype := inferInstance
    weight := μ
    sets := V
    size := S.card
    size_pos := hS.card_pos
    weight_nonneg := ?_
    weight_sum := ?_
    sets_card := ?_
    size_lower := hsize
    zero_not_mem := ?_
    isCap := ?_
    short_relation := ?_
    weight_le_eight := ?_
    weight_le_four := ?_
    weight_le_two := ?_ }⟩
  · intro e
    dsimp [μ]
    positivity
  · simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hT.card_pos.ne')
  · intro e
    rw [hV]
    exact (hprops e).1
  · intro e
    rw [hV]
    exact (hprops e).2.1
  · intro e
    rw [hV]
    exact (hprops e).2.2.1
  · intro e p hp hinj x hx hne
    exact (hprops e).2.2.2 p (fun i => hV e ▸ hp i) hinj x hx hne
  · intro p hp
    rw [hW]
    exact AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hTsize p hp
  · intro p i j hp
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hTsize p i j hp
  · intro p
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_two S hS T hT hTsize p

theorem nonempty_law {q H : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) : Nonempty (Law q H) := by
  classical
  let w := q / (1000 * H ^ 2)
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  have hq2 : q ≠ 2 := by
    have hHsq : 1 ≤ H ^ 2 := by nlinarith
    omega
  obtain ⟨S, hbox, hsize, hcap⟩ := AuxiliaryCap.exists_cap_in_residueBox hq2 hwq
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := AuxiliarySet.le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hc : q ^ 2 ≤ 2000 ^ 3 * H ^ 6 * S.card := by
    have hcube : q ^ 3 ≤ (2000 * H ^ 2 * w) ^ 3 := by gcongr
    have hm : q * q ^ 2 ≤ q * (2000 ^ 3 * H ^ 6 * S.card) := by
      calc
        q * q ^ 2 = q ^ 3 := by ring
        _ ≤ (2000 * H ^ 2 * w) ^ 3 := hcube
        _ = (2000 ^ 3 * H ^ 6) * w ^ 3 := by ring
        _ ≤ (2000 ^ 3 * H ^ 6) * (q * S.card) := Nat.mul_le_mul_left _ hsize
        _ = q * (2000 ^ 3 * H ^ 6 * S.card) := by ring
    exact Nat.le_of_mul_le_mul_left hm (Fact.out : q.Prime).pos
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    by_contra hn
    have hz : S.card = 0 := by omega
    have hp : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
    simp only [hz, mul_zero] at hc
    omega
  let A := Auxiliary.vectorShifts (Auxiliary.allowedShifts
    (Auxiliary.positiveMultipliers q H) (Auxiliary.integerWindow q (3 * H * w)))
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  have hA : q ^ 3 ≤ 2 * A.card :=
    (Auxiliary.auxiliary_allowed_vector_card_gt_half q H w hH hq hw).le
  have hmult : 3 * H < q := Auxiliary.auxiliary_multiplier_range q H hH hq
  apply nonempty_law_of_cap hH (by omega) S hS hcap (fun v hv => hbox v hv 0) hc A hA
  intro a ha n hn hnH
  have ha' := (Auxiliary.mem_vectorShifts_iff _ a).mp ha
  have ha'' := (Auxiliary.mem_allowedShifts_iff _ _
    (Auxiliary.positiveMultipliers_ne_zero q H hmult) (a 0)).mp ha'
  apply ha''
  exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, hnH⟩, rfl⟩

end Problem355.AuxiliarySampling

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DigitUniqueness ===
section

namespace OAI


namespace Problem355.Digits

theorem take_eq_of_ofDigits_mod_eq {b j : ℕ} (hb : 1 < b)
    {A B : List ℕ} (hlen : A.length = B.length)
    (hA : ∀ a ∈ A, a < b) (hB : ∀ a ∈ B, a < b)
    (hmod : Nat.ofDigits b A % b ^ j = Nat.ofDigits b B % b ^ j) :
    A.take j = B.take j := by
  apply Nat.ofDigits_inj_of_len_eq hb
  · simp [hlen]
  · exact fun a ha => hA a (List.mem_of_mem_take ha)
  · exact fun a ha => hB a (List.mem_of_mem_take ha)
  · simpa only [Nat.ofDigits_mod_pow_eq_ofDigits_take j (by omega) A hA,
      Nat.ofDigits_mod_pow_eq_ofDigits_take j (by omega) B hB] using hmod

theorem ofDigits_ofFn_eq_sum (b : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    Nat.ofDigits b (List.ofFn d) = ∑ i : Fin k, d i * b ^ i.val := by
  simp [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn,
    List.length_ofFn, Fin.val_cast, List.sum_ofFn]

theorem initial_digits_eq_of_sum_mod_eq {b k j : ℕ} (hb : 1 < b)
    {d e : Fin k → ℕ} (hd : ∀ i, d i < b) (he : ∀ i, e i < b)
    (hmod : (∑ i : Fin k, d i * b ^ i.val) % b ^ j =
      (∑ i : Fin k, e i * b ^ i.val) % b ^ j) :
    ∀ i : Fin k, i.val < j → d i = e i := by
  have htake : (List.ofFn d).take j = (List.ofFn e).take j := by
    apply take_eq_of_ofDigits_mod_eq hb (by simp)
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hd i
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact he i
    · simpa only [ofDigits_ofFn_eq_sum] using hmod
  intro i hi
  have hget := congrArg (fun l : List ℕ => l[i.val]?) htake
  simpa [List.getElem?_take, hi] using hget

theorem card_residue_fiber_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card
      ≤ Fintype.card X ^ k := by
  classical
  let tail : (Fin (j + k) → X) → (Fin k → X) :=
    fun x i => x (Fin.natAdd j i)
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r))
    (t := Finset.univ) tail (by intro x hx; exact Finset.mem_univ _)
  have htail : Set.InjOn tail
      ↑(Finset.univ.filter (fun x : Fin (j + k) → X =>
        (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)) := by
    intro x hx y hy hxy
    have hmod :
        (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j =
        (∑ i : Fin (j + k), (digit i (y i)).val * b ^ i.val) % b ^ j :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hfirst := initial_digits_eq_of_sum_mod_eq hb
      (fun i => (digit i (x i)).isLt) (fun i => (digit i (y i)).isLt) hmod
    funext i
    refine Fin.addCases (fun u => ?_) (fun v => ?_) i
    · apply hinj (Fin.castAdd k u)
      apply Fin.ext
      exact hfirst (Fin.castAdd k u) u.isLt
    · exact congrFun hxy v
  simpa using hcard htail

theorem card_residue_fiber_mul_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card *
        Fintype.card X ^ j ≤ Fintype.card X ^ (j + k) := by
  classical
  calc
    _ ≤ Fintype.card X ^ k * Fintype.card X ^ j :=
      Nat.mul_le_mul_right _ (card_residue_fiber_le hb digit hinj r)
    _ = _ := by rw [← pow_add, Nat.add_comm k j]

theorem residue_fiber_fraction_le {X : Type*} [Fintype X]
    {b j k : ℕ} (hb : 1 < b) (hX : 0 < Fintype.card X)
    (digit : Fin (j + k) → X → Fin b)
    (hinj : ∀ i, Function.Injective (digit i)) (r : ℕ) :
    ((Finset.univ.filter (fun x : Fin (j + k) → X =>
      (∑ i : Fin (j + k), (digit i (x i)).val * b ^ i.val) % b ^ j = r)).card : ℝ) /
        (Fintype.card X : ℝ) ^ (j + k) ≤ 1 / (Fintype.card X : ℝ) ^ j := by
  classical
  have hX' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  apply (div_le_div_iff₀ (pow_pos hX' _) (pow_pos hX' _)).2
  simp only [one_mul]
  exact_mod_cast card_residue_fiber_mul_le hb digit hinj r

end Problem355.Digits

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DivisorMoment ===
section

namespace OAI


open scoped BigOperators

namespace Problem355.DivisorMoment

theorem weighted_power_moment_le_geom_sum
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hB : 0 ≤ B)
    (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j) :
    (∑ ω, p ω * B ^ b ω) ≤
      ∑ j ∈ Finset.range (k + 1), (B * ρ) ^ j := by
  classical
  calc
    (∑ ω, p ω * B ^ b ω) ≤
        ∑ ω, p ω * (∑ j ∈ Finset.range (k + 1),
          if j ≤ b ω then B ^ j else 0) := by
      apply Finset.sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      have hsingle := Finset.single_le_sum
        (s := Finset.range (k + 1))
        (f := fun j => if j ≤ b ω then B ^ j else 0)
        (fun j _ => by split_ifs <;> positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb ω)))
      simpa using hsingle
    _ = ∑ j ∈ Finset.range (k + 1),
        B ^ j * (∑ ω, if j ≤ b ω then p ω else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (k + 1), B ^ j * ρ ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (htail j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (pow_nonneg hB j)
    _ = ∑ j ∈ Finset.range (k + 1), (B * ρ) ^ j := by
      simp_rw [mul_pow]

theorem weighted_power_moment_le_inv
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ < 1) :
    (∑ ω, p ω * B ^ b ω) ≤ 1 / (1 - B * ρ) := by
  apply (weighted_power_moment_le_geom_sum p b B ρ k hp hB hb htail).trans
  simpa using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1)
      (mul_nonneg hB hρ) hsmall)

theorem normalized_power_moment_le_inv
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : ∑ ω, p ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ < 1) :
    (∑ ω, p ω * B ^ b ω) ≤ 1 / (1 - B * ρ) := by
  apply weighted_power_moment_le_inv p b B ρ k hp hB hρ hb _ hsmall
  intro j hj
  rcases j with _ | j
  · simp [hmass]
  · exact htail (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj

theorem normalized_power_moment_le_two
    {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (b : Ω → ℕ)
    (B ρ : ℝ) (k : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : ∑ ω, p ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ω, b ω ≤ k)
    (htail : ∀ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ω then p ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ ≤ 1 / 2) :
    (∑ ω, p ω * B ^ b ω) ≤ 2 := by
  have heta : B * ρ < 1 := lt_of_le_of_lt hsmall (by norm_num)
  apply (normalized_power_moment_le_inv p b B ρ k hp hmass hB hρ hb
    htail heta).trans
  apply (div_le_iff₀ (sub_pos.mpr heta)).mpr
  nlinarith

theorem exceptional_weighted_moment_le
    {Λ : Type*} [Fintype Λ] (q M : Λ → ℝ) (E : Λ → Prop)
    [DecidablePred E] (C δ : ℝ)
    (hq : ∀ ℓ, 0 ≤ q ℓ) (hC : 0 ≤ C) (hM : ∀ ℓ, M ℓ ≤ C)
    (hE : (∑ ℓ, if E ℓ then q ℓ else 0) ≤ δ) :
    (∑ ℓ, if E ℓ then q ℓ * M ℓ else 0) ≤ C * δ := by
  calc
    (∑ ℓ, if E ℓ then q ℓ * M ℓ else 0) ≤
        ∑ ℓ, if E ℓ then q ℓ * C else 0 := by
      apply Finset.sum_le_sum
      intro ℓ _
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hM ℓ) (hq ℓ)
      · exact le_rfl
    _ = C * (∑ ℓ, if E ℓ then q ℓ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      split_ifs <;> simp [mul_comm]
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hE hC

theorem exceptional_divisor_moment_le
    {Λ Ω : Type*} [Fintype Λ] [Fintype Ω]
    (q : Λ → ℝ) (p : Λ → Ω → ℝ) (b : Λ → Ω → ℕ)
    (E : Λ → Prop) [DecidablePred E] (B ρ δ : ℝ) (k : ℕ)
    (hq : ∀ ℓ, 0 ≤ q ℓ) (hp : ∀ ℓ ω, 0 ≤ p ℓ ω)
    (hmass : ∀ ℓ, ∑ ω, p ℓ ω = 1)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hb : ∀ ℓ ω, b ℓ ω ≤ k)
    (htail : ∀ ℓ j, 1 ≤ j → j ≤ k →
      (∑ ω, if j ≤ b ℓ ω then p ℓ ω else 0) ≤ ρ ^ j)
    (hsmall : B * ρ ≤ 1 / 2)
    (hE : (∑ ℓ, if E ℓ then q ℓ else 0) ≤ δ) :
    (∑ ℓ, if E ℓ then q ℓ * (∑ ω, p ℓ ω * B ^ b ℓ ω) else 0)
      ≤ 2 * δ := by
  apply exceptional_weighted_moment_le q
    (fun ℓ => ∑ ω, p ℓ ω * B ^ b ℓ ω) E 2 δ hq (by norm_num) _ hE
  intro ℓ
  exact normalized_power_moment_le_two (p ℓ) (b ℓ) B ρ k
    (hp ℓ) (hmass ℓ) hB hρ (hb ℓ) (htail ℓ) hsmall

end Problem355.DivisorMoment

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ConditionalDigits ===
section

namespace OAI


namespace Problem355.ConditionalDigits

open scoped BigOperators

theorem encoded_digits_injective {B j m : ℕ} (hB : 1 < B)
    (digit : Fin j → Fin m → ℕ)
    (hdigit : ∀ u a, digit u a < B)
    (hinj : ∀ u, Function.Injective (digit u)) :
    Function.Injective (fun a : Fin j → Fin m =>
      Nat.ofDigits B (List.ofFn (fun u => digit u (a u))) % B ^ j) := by
  intro a c hac
  have hlist := Digits.take_eq_of_ofDigits_mod_eq hB
    (A := List.ofFn (fun u => digit u (a u)))
    (B := List.ofFn (fun u => digit u (c u)))
    (by simp)
    (by simpa only [List.mem_ofFn] using fun x ⟨u, hu⟩ => hu ▸ hdigit u (a u))
    (by simpa only [List.mem_ofFn] using fun x ⟨u, hu⟩ => hu ▸ hdigit u (c u))
    hac
  have hfun : (fun u => digit u (a u)) = (fun u => digit u (c u)) :=
    by
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hlist
      exact List.ofFn_injective hlist
  funext u
  exact hinj u (congrFun hfun u)

theorem card_prefix_event_le {α ι : Type*} [Fintype α] [Fintype ι]
    {B j m : ℕ} (hB : 1 < B)
    (digit : ι → Fin j → Fin m → ℕ)
    (hdigit : ∀ i u a, digit i u a < B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin j → Fin m)))
    (hbad : ∀ z ∈ bad, ∀ i,
      Nat.ofDigits B (List.ofFn (fun u => digit i u (z.2 i u))) % B ^ j =
        target z.1 i) :
    bad.card ≤ Fintype.card α := by
  classical
  calc
    bad.card ≤ (Finset.univ : Finset α).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro z hz
        exact Finset.mem_univ z.1
      · intro z hz z' hz' hzz'
        apply Prod.ext hzz'
        funext i
        apply encoded_digits_injective hB (digit i) (hdigit i) (hinj i)
        dsimp only
        rw [hbad z hz i, hbad z' hz' i, hzz']
    _ = Fintype.card α := Finset.card_univ

theorem prefix_probability_le {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]
    {B j m : ℕ} (hB : 1 < B) (hm : 0 < m)
    (digit : ι → Fin j → Fin m → ℕ)
    (hdigit : ∀ i u a, digit i u a < B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin j → Fin m)))
    (hbad : ∀ z ∈ bad, ∀ i,
      Nat.ofDigits B (List.ofFn (fun u => digit i u (z.2 i u))) % B ^ j =
        target z.1 i) :
    (bad.card : ℝ) / Fintype.card (α × (ι → Fin j → Fin m)) ≤
      (1 / (m : ℝ)) ^ (Fintype.card ι * j) := by
  have hcard := card_prefix_event_le hB digit hdigit hinj target bad hbad
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (Fintype.card (α × (ι → Fin j → Fin m)) : ℝ) =
      (Fintype.card α : ℝ) * (m : ℝ) ^ (Fintype.card ι * j) := by
    simp [← pow_mul, Nat.mul_comm]
  rw [hden]
  calc
    (bad.card : ℝ) / ((Fintype.card α : ℝ) * (m : ℝ) ^ (Fintype.card ι * j)) ≤
        (Fintype.card α : ℝ) /
          ((Fintype.card α : ℝ) * (m : ℝ) ^ (Fintype.card ι * j)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (1 / (m : ℝ)) ^ (Fintype.card ι * j) := by
      rw [one_div_pow]
      field_simp

theorem card_residue_event_le {α ι X : Type*} [Fintype α] [Fintype ι] [Fintype X]
    {B j k : ℕ} (hB : 1 < B) (hj : j ≤ k)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin k → X)))
    (hbad : ∀ z ∈ bad, ∀ i,
      (∑ u : Fin k, (digit i u (z.2 i u)).val * B ^ u.val) % B ^ j =
        target z.1 i) :
    bad.card ≤ Fintype.card α * Fintype.card X ^ (Fintype.card ι * (k - j)) := by
  classical
  let lift : Fin (k - j) → Fin k := fun u => ⟨j + u.val, by omega⟩
  let tail : (α × (ι → Fin k → X)) → (α × (ι → Fin (k - j) → X)) :=
    fun z => (z.1, fun i u => z.2 i (lift u))
  have hcard := Finset.card_le_card_of_injOn
    (s := bad) (t := Finset.univ) tail
    (by intro z hz; exact Finset.mem_univ _)
  have htail : Set.InjOn tail (bad : Set (α × (ι → Fin k → X))) := by
    intro z hz z' hz' hzz'
    have hfst : z.1 = z'.1 :=
      congrArg (fun y : α × (ι → Fin (k - j) → X) => y.1) hzz'
    have hsnd := congrArg (fun y : α × (ι → Fin (k - j) → X) => y.2) hzz'
    apply Prod.ext hfst
    funext i
    have hmod :
        (∑ u : Fin k, (digit i u (z.2 i u)).val * B ^ u.val) % B ^ j =
        (∑ u : Fin k, (digit i u (z'.2 i u)).val * B ^ u.val) % B ^ j := by
      rw [hbad z hz i, hbad z' hz' i, hfst]
    have hfirst := Digits.initial_digits_eq_of_sum_mod_eq hB
      (fun u => (digit i u (z.2 i u)).isLt)
      (fun u => (digit i u (z'.2 i u)).isLt) hmod
    funext u
    by_cases hu : u.val < j
    · apply hinj i u
      apply Fin.ext
      exact hfirst u hu
    · let v : Fin (k - j) := ⟨u.val - j, by omega⟩
      have hlift : lift v = u := by
        apply Fin.ext
        dsimp [lift, v]
        omega
      have hv := congrFun (congrFun hsnd i) v
      change z.2 i (lift v) = z'.2 i (lift v) at hv
      simpa only [hlift] using hv
  simpa [← pow_mul, Nat.mul_comm] using hcard htail

theorem residue_event_probability_le {α ι X : Type*}
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {B j k : ℕ} (hB : 1 < B) (hj : j ≤ k)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i u, Function.Injective (digit i u))
    (target : α → ι → ℕ)
    (bad : Finset (α × (ι → Fin k → X)))
    (hbad : ∀ z ∈ bad, ∀ i,
      (∑ u : Fin k, (digit i u (z.2 i u)).val * B ^ u.val) % B ^ j =
        target z.1 i) :
    (bad.card : ℝ) / Fintype.card (α × (ι → Fin k → X)) ≤
      1 / (Fintype.card X : ℝ) ^ (Fintype.card ι * j) := by
  have hcard := card_residue_event_le hB hj digit hinj target bad hbad
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hden : (Fintype.card (α × (ι → Fin k → X)) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card X : ℝ) ^ (Fintype.card ι * k) := by
    simp [← pow_mul, Nat.mul_comm]
  rw [hden]
  apply (div_le_div_iff₀ (by positivity) (pow_pos hX _)).mpr
  simp only [one_mul]
  calc
    (bad.card : ℝ) * (Fintype.card X : ℝ) ^ (Fintype.card ι * j) ≤
        ((Fintype.card α : ℝ) *
          (Fintype.card X : ℝ) ^ (Fintype.card ι * (k - j))) *
            (Fintype.card X : ℝ) ^ (Fintype.card ι * j) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (Fintype.card α : ℝ) * (Fintype.card X : ℝ) ^ (Fintype.card ι * k) := by
      rw [mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

theorem unit_equation_event_probability_le {α ι X : Type*}
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {B j k : ℕ} (hB : 1 < B) (hj : j ≤ k)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i v, Function.Injective (digit i v))
    (pivot : α → (ZMod (B ^ j))ˣ) (rhs : α → ι → ZMod (B ^ j))
    (bad : Finset (α × (ι → Fin k → X)))
    (hbad : ∀ z ∈ bad, ∀ i,
      (pivot z.1 : ZMod (B ^ j)) *
        ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
          rhs z.1 i) :
    (bad.card : ℝ) / Fintype.card (α × (ι → Fin k → X)) ≤
      1 / (Fintype.card X : ℝ) ^ (Fintype.card ι * j) := by
  apply residue_event_probability_le hB hj digit hinj
    (fun a i => ((↑((pivot a)⁻¹) : ZMod (B ^ j)) * rhs a i).val) bad
  intro z hz i
  have heq :
      ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
        (↑((pivot z.1)⁻¹) : ZMod (B ^ j)) * rhs z.1 i := by
    calc
      _ = (↑((pivot z.1)⁻¹) : ZMod (B ^ j)) *
          ((pivot z.1 : ZMod (B ^ j)) *
            ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j))) := by
        simp
      _ = _ := by rw [hbad z hz i]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val heq

theorem conditional_divisor_moment_le_two {α ι X : Type*}
    [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : 1 < B)
    (digit : ι → Fin k → X → Fin B)
    (hinj : ∀ i v, Function.Injective (digit i v))
    (b : (α × (ι → Fin k → X)) → ℕ) (hb : ∀ z, b z ≤ k)
    (hconstraints : ∀ j, 1 ≤ j → j ≤ k →
      ∃ pivot : α → (ZMod (B ^ j))ˣ, ∃ rhs : α → ι → ZMod (B ^ j),
        ∀ z, j ≤ b z → ∀ i,
          (pivot z.1 : ZMod (B ^ j)) *
            ((∑ v : Fin k, (digit i v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
              rhs z.1 i)
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ Fintype.card ι ≤ 1 / 2) :
    (∑ z : α × (ι → Fin k → X),
      (1 / (Fintype.card (α × (ι → Fin k → X)) : ℝ)) * (B : ℝ) ^ b z) ≤ 2 := by
  classical
  have hcard : (0 : ℝ) < Fintype.card (α × (ι → Fin k → X)) := by
    exact_mod_cast Fintype.card_pos
  apply DivisorMoment.normalized_power_moment_le_two
    (fun _ : α × (ι → Fin k → X) => 1 / (Fintype.card (α × (ι → Fin k → X)) : ℝ))
    b (B : ℝ) ((1 / (Fintype.card X : ℝ)) ^ Fintype.card ι) k
  · intro z
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hcard.ne'
  · positivity
  · positivity
  · exact hb
  · intro j hjpos hj
    obtain ⟨pivot, rhs, hequations⟩ := hconstraints j hjpos hj
    let bad : Finset (α × (ι → Fin k → X)) := Finset.univ.filter (fun z => j ≤ b z)
    have hprob := unit_equation_event_probability_le hB hj digit hinj pivot rhs bad
      (by intro z hz; exact hequations z (Finset.mem_filter.mp hz).2)
    have hsum :
        (∑ z : α × (ι → Fin k → X),
          if j ≤ b z then 1 / (Fintype.card (α × (ι → Fin k → X)) : ℝ) else 0) =
        (bad.card : ℝ) / Fintype.card (α × (ι → Fin k → X)) := by
      rw [← Finset.sum_filter]
      simp [bad, div_eq_mul_inv]
    rw [hsum]
    simpa only [← pow_mul, one_div_pow] using hprob
  · exact hsmall

end Problem355.ConditionalDigits

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DigitUnits ===
section

namespace OAI


namespace Problem355.DigitUnits

open scoped BigOperators

public def baseValue (B k : ℕ) (digit : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, digit i * B ^ i

lemma baseValue_succ (B k : ℕ) (digit : ℕ → ℕ) :
    baseValue B (k + 1) digit =
      digit 0 + B * baseValue B k (fun i => digit (i + 1)) := by
  unfold baseValue
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma baseValue_mod (B k : ℕ) (digit : ℕ → ℕ) (hk : 0 < k) :
    baseValue B k digit % B = digit 0 % B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [baseValue_succ]
  simp

theorem baseValue_isUnit {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : ℕ → ℕ) (hzero : 0 < digit 0) (hsmall : digit 0 < B) :
    IsUnit (baseValue B k digit : ZMod (B ^ k)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hB hk).2
  intro hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  rw [baseValue_mod B k digit hk, Nat.mod_eq_of_lt hsmall] at hm
  omega

theorem baseValue_isUnit_of_digit_bounds {B k L : ℕ} (hB : B.Prime)
    (hk : 0 < k) (hLB : L < B) (digit : ℕ → ℕ)
    (hdigit : ∀ i < k, 1 ≤ digit i ∧ digit i ≤ L) :
    IsUnit (baseValue B k digit : ZMod (B ^ k)) := by
  exact baseValue_isUnit hB hk digit (hdigit 0 hk).1
    (lt_of_le_of_lt (hdigit 0 hk).2 hLB)

lemma count_mod_period {r a : ℕ} (ha : a < r) :
    Nat.count (fun n => n % r = a) r = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range r).filter (fun n => n % r = a) = {a} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, he⟩
      simpa [Nat.mod_eq_of_lt hn] using he
    · rintro rfl
      exact ⟨ha, Nat.mod_eq_of_lt ha⟩
  rw [hset]
  simp

lemma count_mod_mul {r a : ℕ} (ha : a < r) (m : ℕ) :
    Nat.count (fun n => n % r = a) (r * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Nat.count_add, ih]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [count_mod_period ha]

theorem card_positive_residue_fiber {r a : ℕ} (ha : a < r) (m : ℕ) :
    ((Finset.Icc 1 (r * m)).filter (fun n => n % r = a)).card = m := by
  have hperiod : Function.Periodic (fun n : ℕ => n % r = a) (r * m) := by
    intro n
    simp [Nat.add_mod]
  have hinterval : Finset.Icc 1 (r * m) = Finset.Ico 1 (1 + r * m) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval, Nat.filter_Ico_card_eq_of_periodic 1 (r * m)
    (fun n => n % r = a) hperiod, count_mod_mul ha]

theorem card_positive_residue_fiber_pow {r a : ℕ} (ha : a < r) :
    ((Finset.Icc 1 (r ^ 10)).filter (fun n => n % r = a)).card = r ^ 9 := by
  rw [show r ^ 10 = r * r ^ 9 by ring]
  exact card_positive_residue_fiber ha (r ^ 9)

theorem card_positive_zmod_fiber {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) :
    ((Finset.Icc 1 (r * m)).filter (fun n : ℕ => (n : ZMod r) = a)).card = m := by
  have heq (n : ℕ) : (n : ZMod r) = a ↔ n % r = a.val := by
    constructor
    · intro h
      simpa using congrArg ZMod.val h
    · intro h
      apply ZMod.val_injective r
      simpa using h
  simp_rw [heq]
  exact card_positive_residue_fiber a.val_lt m

public def digitFiber (r m : ℕ) (a : ZMod r) : Finset ℕ :=
  (Finset.Icc 1 (r * m)).filter (fun n : ℕ => (n : ZMod r) = a)

public noncomputable def digitFiberEquiv {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) :
    Fin m ≃ ↥(digitFiber r m a) :=
  (Fintype.equivFinOfCardEq (by
    exact (Fintype.card_coe (digitFiber r m a)).trans (card_positive_zmod_fiber a m))).symm

lemma digitFiberEquiv_bounds {r : ℕ} [NeZero r] (a : ZMod r) (m : ℕ) (i : Fin m) :
    1 ≤ (digitFiberEquiv a m i).val ∧ (digitFiberEquiv a m i).val ≤ r * m ∧
      ((digitFiberEquiv a m i).val : ZMod r) = a := by
  have h := (digitFiberEquiv a m i).property
  simpa only [digitFiber, Finset.mem_filter, Finset.mem_Icc, and_assoc] using h

end Problem355.DigitUnits

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.RankOneMinors ===
section

namespace OAI


namespace Problem355.UnitPivot

variable {R : Type*} [CommRing R]
variable {m n : Type*}

public def MinorsVanish (A : Matrix m n R) : Prop :=
  ∀ i k j l, A i j * A k l = A i l * A k j

theorem entry_eq_of_pivot_minor (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) (i : m) (j : n)
    (hminor : A p q * A i j = A i q * A p j) :
    A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  calc
    A i j = (↑(u⁻¹) : R) * ((u : R) * A i j) := by simp
    _ = (↑(u⁻¹) : R) * (A i q * A p j) := by rw [← hp, hminor]
    _ = A i q * (↑(u⁻¹) : R) * A p j := by ring

theorem minorsVanish_iff_pivot (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔ ∀ i j, A p q * A i j = A i q * A p j := by
  constructor
  · intro h i j
    simpa [mul_comm] using h p i q j
  · intro h i k j l
    rw [entry_eq_of_pivot_minor A p q u hp i j (h i j),
      entry_eq_of_pivot_minor A p q u hp k l (h k l),
      entry_eq_of_pivot_minor A p q u hp i l (h i l),
      entry_eq_of_pivot_minor A p q u hp k j (h k j)]
    ring

theorem minorsVanish_iff_entries (A : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R)) :
    MinorsVanish A ↔
      ∀ i j, A i j = A i q * (↑(u⁻¹) : R) * A p j := by
  constructor
  · intro h i j
    exact entry_eq_of_pivot_minor A p q u hp i j
      ((minorsVanish_iff_pivot A p q u hp).mp h i j)
  · intro h i k j l
    rw [h i j, h k l, h i l, h k j]
    ring

theorem eq_of_pivot_row_column (A C : Matrix m n R) (p : m) (q : n)
    (u : Rˣ) (hp : A p q = (u : R))
    (hA : MinorsVanish A) (hC : MinorsVanish C)
    (hrow : ∀ j, A p j = C p j) (hcol : ∀ i, A i q = C i q) :
    A = C := by
  have hpC : C p q = (u : R) := (hrow q).symm.trans hp
  ext i j
  rw [(minorsVanish_iff_entries A p q u hp).mp hA i j,
    (minorsVanish_iff_entries C p q u hpC).mp hC i j,
    hcol i, hrow j]

end Problem355.UnitPivot

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ConditionalMatrix ===
section

namespace OAI


namespace Problem355.ConditionalMatrix

open scoped BigOperators

public abbrev Header (X : Type*) (k : ℕ) :=
  (Fin 3 → Fin k → X) × (Fin 2 → Fin k → X)

public abbrev Draw (X : Type*) (k : ℕ) :=
  Header X k × ((Fin 2 × Fin 2) → Fin k → X)

public def picked {X : Type*} {k : ℕ} (z : Draw X k) (a c : Fin 3) (v : Fin k) : X :=
  Fin.cases (z.1.1 c v)
    (fun i => Fin.cases (z.1.2 i v) (fun l => z.2 (i, l) v) c) a

public def drawEquiv {X : Type*} {k : ℕ} : Draw X k ≃ (Fin 3 → Fin 3 → Fin k → X) where
  toFun z := picked z
  invFun f := ((fun c v => f 0 c v, fun i v => f i.succ 0 v),
    fun i v => f i.1.succ i.2.succ v)
  left_inv z := by
    apply Prod.ext
    · apply Prod.ext <;> rfl
    · funext i v
      rfl
  right_inv f := by
    funext a c v
    refine Fin.cases ?_ (fun i => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) c <;> rfl

public def entryValue {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (z : Draw X k) (a c : Fin 3) : ℕ :=
  ∑ v : Fin k, (digit a c v (picked z a c v)).val * B ^ v.val

public def residueMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (z : Draw X k) (j : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)) :=
  fun a c => (entryValue digit z a c : ZMod (B ^ j))

public def arrayMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (f : Fin 3 → Fin 3 → Fin k → X) (j : ℕ) :
    Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)) :=
  fun a c => ((∑ v : Fin k, (digit a c v (f a c v)).val * B ^ v.val : ℕ) : ZMod (B ^ j))

lemma residueMatrix_eq_arrayMatrix {X : Type*} {B k : ℕ}
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B) (z : Draw X k) (j : ℕ) :
    residueMatrix digit z j = arrayMatrix digit (drawEquiv z) j := rfl

theorem encoded_isUnit {B k j : ℕ} (hB : B.Prime) (hk : 0 < k) (hj : 0 < j)
    (d : Fin k → Fin B) (hpos : ∀ v, 0 < (d v).val) :
    IsUnit (((∑ v : Fin k, (d v).val * B ^ v.val : ℕ)) : ZMod (B ^ j)) := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hB hj).mpr
  intro hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  cases k with
  | zero => omega
  | succ k =>
    rw [← Digits.ofDigits_ofFn_eq_sum, Nat.ofDigits_mod_eq_head!, List.ofFn_succ] at hm
    have heq : (d 0).val % B = 0 := by simpa using hm
    rw [Nat.mod_eq_of_lt (d 0).isLt] at heq
    exact (Nat.ne_of_gt (hpos 0)) heq

theorem moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b : Draw X k → ℕ) (hb : ∀ z, b z ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ z, j ≤ b z →
      UnitPivot.MinorsVanish (residueMatrix digit z j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ z : Draw X k, (1 / (Fintype.card (Draw X k) : ℝ)) * (B : ℝ) ^ b z) ≤ 2 := by
  classical
  apply ConditionalDigits.conditional_divisor_moment_le_two hB.one_lt
    (fun i v x => digit i.1.succ i.2.succ v x)
    (fun i v => hinj i.1.succ i.2.succ v) b hb
  · intro j hjpos hj
    let row : Header X k → Fin 3 → ℕ :=
      fun a c => ∑ v : Fin k, (digit 0 c v (a.1 c v)).val * B ^ v.val
    let col : Header X k → Fin 2 → ℕ :=
      fun a i => ∑ v : Fin k, (digit i.succ 0 v (a.2 i v)).val * B ^ v.val
    have hunit (a : Header X k) : IsUnit ((row a 0 : ℕ) : ZMod (B ^ j)) :=
      encoded_isUnit hB hk hjpos (fun v => digit 0 0 v (a.1 0 v))
        (fun v => hpos 0 0 v (a.1 0 v))
    let pivot : Header X k → (ZMod (B ^ j))ˣ := fun a => (hunit a).unit
    refine ⟨pivot, fun a i =>
      (col a i.1 : ZMod (B ^ j)) * (row a i.2.succ : ZMod (B ^ j)), ?_⟩
    intro z hz i
    have hpivot : (pivot z.1 : ZMod (B ^ j)) = (row z.1 0 : ZMod (B ^ j)) :=
      (hunit z.1).unit_spec
    rw [hpivot]
    have h := hminor j hjpos hj z hz 0 i.1.succ 0 i.2.succ
    change (row z.1 0 : ZMod (B ^ j)) *
        ((∑ v : Fin k, (digit i.1.succ i.2.succ v (z.2 i v)).val * B ^ v.val : ℕ) : ZMod (B ^ j)) =
      (row z.1 i.2.succ : ZMod (B ^ j)) * (col z.1 i.1 : ZMod (B ^ j)) at h
    exact h.trans (mul_comm _ _)
  · simpa using hsmall

theorem array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b : (Fin 3 → Fin 3 → Fin k → X) → ℕ) (hb : ∀ f, b f ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ f, j ≤ b f →
      UnitPivot.MinorsVanish (arrayMatrix digit f j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f) ≤ 2 := by
  have h := moment_le_two hB hk digit hinj hpos (fun z => b (drawEquiv z))
    (fun z => hb (drawEquiv z))
    (fun j hj hk z hz => hminor j hj hk (drawEquiv z) hz) hsmall
  have hcard := Fintype.card_congr (drawEquiv (X := X) (k := k))
  rw [hcard] at h
  have hsum := (drawEquiv (X := X) (k := k)).sum_comp
    (fun f => (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f)
  rw [← hsum]
  exact h

public noncomputable def prescribedDigit {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r)
    (a c : Fin 3) (v : Fin k) (x : Fin m) : Fin B :=
  ⟨(DigitUnits.digitFiberEquiv (residue a c v) m x).val,
    lt_of_le_of_lt (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).2.1 hbound⟩

lemma prescribedDigit_injective {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) :
    Function.Injective (prescribedDigit hbound residue a c v) := by
  intro x y hxy
  apply (DigitUnits.digitFiberEquiv (residue a c v) m).injective
  apply Subtype.ext
  exact congrArg Fin.val hxy

lemma prescribedDigit_positive {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) (x : Fin m) :
    0 < (prescribedDigit hbound residue a c v x).val :=
  (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).1

lemma prescribedDigit_residue {r m B k : ℕ} [NeZero r] (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r) (a c : Fin 3) (v : Fin k) (x : Fin m) :
    ((prescribedDigit hbound residue a c v x).val : ZMod r) = residue a c v :=
  (DigitUnits.digitFiberEquiv_bounds (residue a c v) m x).2.2

theorem prescribed_moment_le_two {r m B k : ℕ} [NeZero r] [NeZero m]
    (hB : B.Prime) (hk : 0 < k) (hbound : r * m < B)
    (residue : Fin 3 → Fin 3 → Fin k → ZMod r)
    (b : Draw (Fin m) k → ℕ) (hb : ∀ z, b z ≤ k)
    (hminor : ∀ j, 1 ≤ j → j ≤ k → ∀ z, j ≤ b z →
      UnitPivot.MinorsVanish (residueMatrix (prescribedDigit hbound residue) z j))
    (hsmall : (B : ℝ) * (1 / (m : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ z : Draw (Fin m) k, (1 / (Fintype.card (Draw (Fin m) k) : ℝ)) *
      (B : ℝ) ^ b z) ≤ 2 := by
  exact moment_le_two hB hk (prescribedDigit hbound residue)
    (prescribedDigit_injective hbound residue) (prescribedDigit_positive hbound residue)
    b hb hminor (by simpa using hsmall)

end Problem355.ConditionalMatrix

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ConditionalSamples ===
section

namespace OAI


namespace Problem355.ConditionalSamples

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

public def productWeight (μ : α → ℝ) (x : ι → α) : ℝ := ∏ i, μ (x i)

lemma sum_productWeight (μ : α → ℝ) (hμ : ∑ a, μ a = 1) :
    ∑ x : ι → α, productWeight μ x = 1 := by
  classical
  have h := (Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun _ a => μ a)).symm
  simpa [productWeight, hμ] using h

omit [Fintype α] [DecidableEq ι] in
lemma productWeight_nonneg (μ : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (x : ι → α) :
    0 ≤ productWeight μ x :=
  Finset.prod_nonneg fun i _ => hμ (x i)

omit [Fintype α] [DecidableEq ι] in
lemma productWeight_split (μ : α → ℝ) (p : ι → Prop) [DecidablePred p]
    (x : ι → α) : productWeight μ x =
      productWeight μ (fun i : {i // p i} => x i) *
        productWeight μ (fun i : {i // ¬p i} => x i) := by
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun i => μ (x i))).symm

lemma sum_productWeight_restrict (μ : α → ℝ) (hμ : ∑ a, μ a = 1)
    (p : ι → Prop) [DecidablePred p] (F : ({i // p i} → α) → ℝ) :
    (∑ x : ι → α, productWeight μ x * F (fun i => x i)) =
      ∑ y : {i // p i} → α, productWeight μ y * F y := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _ : ι => α)
  calc
    (∑ x : ι → α, productWeight μ x * F (fun i => x i)) =
        ∑ yz : ({i // p i} → α) × ({i // ¬p i} → α),
          (productWeight μ yz.1 * productWeight μ yz.2) * F yz.1 := by
      apply Fintype.sum_equiv e
      intro x
      rw [productWeight_split μ p x]
      rfl
    _ = ∑ y : {i // p i} → α, productWeight μ y * F y := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ z : {i // ¬p i} → α,
            (productWeight μ y * productWeight μ z) * F y) =
            ∑ z : {i // ¬p i} → α,
              (productWeight μ y * F y) * productWeight μ z := by
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = productWeight μ y * F y := by
          rw [← Finset.mul_sum, sum_productWeight μ hμ, mul_one]

lemma sum_productWeight_comp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : α → ℝ) (hμ : ∑ a, μ a = 1) (e : κ → ι)
    (he : Function.Injective e) (F : (κ → α) → ℝ) :
    (∑ x : ι → α, productWeight μ x * F (x ∘ e)) =
      ∑ y : κ → α, productWeight μ y * F y := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype _
  let er : κ ≃ Set.range e := Equiv.ofInjective e he
  let ar := Equiv.piCongrLeft (fun _ : Set.range e => α) er
  have hrestrict := sum_productWeight_restrict μ hμ
    (fun i => i ∈ Set.range e) (fun y => F (fun j => y (er j)))
  change (∑ x : ι → α, productWeight μ x * F (x ∘ e)) = _ at hrestrict
  rw [hrestrict]
  apply Fintype.sum_equiv ar.symm
  intro y
  have hprod : productWeight μ y = productWeight μ (ar.symm y) := by
    exact (er.prod_comp (fun i => μ (y i))).symm
  rw [hprod]
  rfl

variable {Θ : Type*}

public def sharedWeight (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (z : Θ × (ι → α)) : ℝ :=
  ρ z.1 * productWeight (μ z.1) z.2

omit [Fintype α] [DecidableEq ι] in
lemma sharedWeight_nonneg (ρ : Θ → ℝ) (μ : Θ → α → ℝ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hμ : ∀ θ a, 0 ≤ μ θ a) (z : Θ × (ι → α)) :
    0 ≤ sharedWeight ρ μ z :=
  mul_nonneg (hρ z.1) (productWeight_nonneg (μ z.1) (hμ z.1) z.2)

lemma sum_sharedWeight [Fintype Θ] (ρ : Θ → ℝ) (μ : Θ → α → ℝ)
    (hρ : ∑ θ, ρ θ = 1) (hμ : ∀ θ, ∑ a, μ θ a = 1) :
    ∑ z : Θ × (ι → α), sharedWeight ρ μ z = 1 := by
  classical
  simp only [sharedWeight, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_productWeight _ (hμ _), mul_one]
  exact hρ

lemma shared_marginal [Fintype Θ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    (e : κ → ι) (he : Function.Injective e) (F : Θ → (κ → α) → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 ∘ e)) =
      ∑ z : Θ × (κ → α), sharedWeight ρ μ z * F z.1 z.2 := by
  classical
  simp only [sharedWeight, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [sum_productWeight_comp (μ θ) (hμ θ) e he (F θ)]

lemma shared_pair_marginal [Fintype Θ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    {i j : ι} (hij : i ≠ j) (F : Θ → α → α → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 i) (z.2 j)) =
      ∑ z : Θ × (Fin 2 → α), sharedWeight ρ μ z * F z.1 (z.2 0) (z.2 1) := by
  have he : Function.Injective (![i, j] : Fin 2 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using shared_marginal ρ μ hμ (![i, j] : Fin 2 → ι) he
    (fun θ x => F θ (x 0) (x 1))

lemma shared_triple_marginal [Fintype Θ]
    (ρ : Θ → ℝ) (μ : Θ → α → ℝ) (hμ : ∀ θ, ∑ a, μ θ a = 1)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Θ → α → α → α → ℝ) :
    (∑ z : Θ × (ι → α), sharedWeight ρ μ z * F z.1 (z.2 i) (z.2 j) (z.2 k)) =
      ∑ z : Θ × (Fin 3 → α),
        sharedWeight ρ μ z * F z.1 (z.2 0) (z.2 1) (z.2 2) := by
  have he : Function.Injective (![i, j, k] : Fin 3 → ι) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  simpa using shared_marginal ρ μ hμ (![i, j, k] : Fin 3 → ι) he
    (fun θ x => F θ (x 0) (x 1) (x 2))

end
end Problem355.ConditionalSamples

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DigitColumnLaw ===
section

namespace OAI


namespace Problem355.DigitColumnLaw

noncomputable section
open scoped BigOperators

public abbrev Column (X : Type*) (k : ℕ) := Fin 3 → Fin k → X
public abbrev Latent (Λ X : Type*) (k : ℕ) := Λ × Column X k
public abbrev Array (X : Type*) (k : ℕ) := Fin 3 → Fin 3 → Fin k → X

public def uniformWeight (α : Type*) [Fintype α] (_ : α) : ℝ := 1 / Fintype.card α

lemma uniformWeight_nonneg (α : Type*) [Fintype α] (a : α) :
    0 ≤ uniformWeight α a := by unfold uniformWeight; positivity

lemma sum_uniformWeight (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, uniformWeight α a = 1 := by
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hcard.ne'

lemma productWeight_uniform {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (s : ι → α) :
    ConditionalSamples.productWeight (uniformWeight α) s = uniformWeight (ι → α) s := by
  simp [ConditionalSamples.productWeight, uniformWeight]

public def tripleEquiv {Λ X : Type*} {k : ℕ} :
    (Fin 3 → Latent Λ X k) ≃ ((Fin 3 → Λ) × Array X k) where
  toFun s := (fun c => (s c).1, fun a c v => (s c).2 a v)
  invFun t := fun c => (t.1 c, fun a v => t.2 a c v)
  left_inv s := by funext c; rfl
  right_inv t := by cases t; rfl

theorem expectation_triple {Λ X : Type*} [Fintype Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) =
      ∑ labels : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) labels *
        ∑ f : Array X k, uniformWeight (Array X k) f * F labels f := by
  simp_rw [productWeight_uniform]
  have hcard := Fintype.card_congr (tripleEquiv (Λ := Λ) (X := X) (k := k))
  have hsum := (tripleEquiv (Λ := Λ) (X := X) (k := k)).sum_comp
    (fun t => (1 / (Fintype.card (Fin 3 → Latent Λ X k) : ℝ)) * F t.1 t.2)
  change (∑ s : Fin 3 → Latent Λ X k,
    (1 / (Fintype.card (Fin 3 → Latent Λ X k) : ℝ)) *
      F (tripleEquiv s).1 (tripleEquiv s).2) = _
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro labels _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [hcard]
  simp only [uniformWeight, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv_rev]
  ring

theorem expectation_triple_le {Λ X : Type*} [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) (M : ℝ)
    (hF : ∀ labels, (∑ f : Array X k, uniformWeight (Array X k) f * F labels f) ≤ M) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) ≤ M := by
  rw [expectation_triple]
  calc
    _ ≤ ∑ labels : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) labels * M := by
      apply Finset.sum_le_sum
      intro labels _
      exact mul_le_mul_of_nonneg_left (hF labels) (uniformWeight_nonneg _ labels)
    _ = M := by rw [← Finset.sum_mul, sum_uniformWeight, one_mul]

public def residueColumn {Λ X : Type*} {B k : ℕ}
    (digit : Λ → Fin 3 → Fin k → X → Fin B)
    (x : Latent Λ X k) : Fin 3 → ZMod (B ^ k) :=
  fun a => ((∑ v : Fin k, (digit x.1 a v (x.2 a v)).val * B ^ v.val : ℕ) : ZMod (B ^ k))

theorem residueColumn_matrix {Λ X : Type*} {B k : ℕ}
    (digit : Λ → Fin 3 → Fin k → X → Fin B) (s : Fin 3 → Latent Λ X k) :
    (fun a c => residueColumn digit (s c) a) =
      ConditionalMatrix.arrayMatrix
        (fun a c v x => digit ((tripleEquiv s).1 c) a v x) (tripleEquiv s).2 k := rfl

end
end Problem355.DigitColumnLaw

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DigitObstruction ===
section

namespace OAI


namespace Problem355.DigitEncoding

open Finset

theorem no_small_representative {h τ s x : ℤ}
    (hh : 0 < h) (hτ : 2 * τ < h)
    (hs : 2 * |s| < h) (hsτ : τ < |s|)
    (hx : x ≡ s [ZMOD h]) : τ < |x| := by
  by_contra hn
  have hxτ : |x| ≤ τ := le_of_not_gt hn
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hx
  by_cases hm0 : m = 0
  · subst m
    simp only [mul_zero, sub_eq_zero] at hm
    subst s
    omega
  · have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
    have htri : |s - x| ≤ |s| + |x| := abs_sub s x
    rw [hm, abs_mul, abs_of_pos hh] at htri
    have hsmall : 2 * |x| < h :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxτ (by omega)) hτ
    nlinarith only [hsmall, hs, htri, hm1, hh]

theorem partial_sum_bound (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k, 50 * |E i| ≤ 3 * (B - 1)) :
    50 * |∑ i ∈ range k, E i * B ^ i| ≤ 3 * (B ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => hE i (Nat.lt_succ_of_lt hi))
    have hk := hE k (Nat.lt_succ_self k)
    have hpow : 0 ≤ B ^ k := pow_nonneg (by omega) k
    have htri := abs_add_le (∑ i ∈ range k, E i * B ^ i) (E k * B ^ k)
    rw [abs_mul, abs_of_nonneg hpow] at htri
    rw [sum_range_succ, pow_succ]
    nlinarith

theorem distinguished_digit_bound (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k, 50 * |E i| ≤ 3 * (B - 1))
    (hk : E k ≠ 0) :
    47 * B ^ k + 3 ≤ 50 * |∑ i ∈ range (k + 1), E i * B ^ i| := by
  have hprev := partial_sum_bound B hB E k hE
  have hpow : 0 ≤ B ^ k := pow_nonneg (by omega) k
  have hk1 : 1 ≤ |E k| := Int.one_le_abs hk
  have htri := abs_sub (∑ i ∈ range (k + 1), E i * B ^ i)
    (∑ i ∈ range k, E i * B ^ i)
  rw [sum_range_succ, add_sub_cancel_left, abs_mul, abs_of_nonneg hpow] at htri
  rw [sum_range_succ]
  nlinarith

theorem digit_obstruction (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k + 1, 50 * |E i| ≤ 3 * (B - 1))
    (hk : E k ≠ 0) {x : ℤ}
    (hx : x ≡ ∑ i ∈ range (k + 1), E i * B ^ i [ZMOD B ^ (k + 1)]) :
    B ^ k / 2 < |x| := by
  have hfull := partial_sum_bound B hB E (k + 1) hE
  have hlead := distinguished_digit_bound B hB E k
    (fun i hi => hE i (Nat.lt_succ_of_lt hi)) hk
  have hp : 0 < B ^ k := pow_pos (by omega) k
  have hh : 0 < B ^ (k + 1) := pow_pos (by omega) (k + 1)
  have hdiv : 2 * (B ^ k / 2) ≤ B ^ k := by omega
  have hsmall : 2 * (B ^ k / 2) < B ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  apply no_small_representative hh hsmall _ _ hx
  · nlinarith
  · nlinarith

theorem small_residue_forces_zero (B : ℤ) (hB : 2 ≤ B) (E : ℕ → ℤ)
    (k : ℕ) (hE : ∀ i < k + 1, 50 * |E i| ≤ 3 * (B - 1))
    {x : ℤ} (hx : x ≡ ∑ i ∈ range (k + 1), E i * B ^ i [ZMOD B ^ (k + 1)])
    (hxsmall : |x| ≤ B ^ k / 2) : E k = 0 := by
  by_contra hk
  exact (not_lt_of_ge hxsmall) (digit_obstruction B hB E k hE hk hx)

theorem sum_modEq_prefix (B : ℤ) (E : ℕ → ℤ) (k m : ℕ) (hkm : k ≤ m) :
    (∑ i ∈ range m, E i * B ^ i) ≡
      (∑ i ∈ range k, E i * B ^ i) [ZMOD B ^ k] := by
  induction m, hkm using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ m hkm ih =>
    rw [sum_range_succ]
    have hdvd : B ^ k ∣ E m * B ^ m :=
      dvd_mul_of_dvd_right (pow_dvd_pow B hkm) _
    simpa using ih.add hdvd.modEq_zero_int

theorem polynomial_eval_modEq_prefix (p : Polynomial ℤ) (B : ℤ) (k : ℕ) :
    p.eval B ≡ (∑ i ∈ range k, p.coeff i * B ^ i) [ZMOD B ^ k] := by
  rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) k)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  exact sum_modEq_prefix B p.coeff k _ (le_max_right _ _)

theorem polynomial_obstruction (p : Polynomial ℤ) (B : ℤ) (hB : 2 ≤ B)
    (k : ℕ) (hE : ∀ i ≤ k, 50 * |p.coeff i| ≤ 3 * (B - 1))
    (hk : p.coeff k ≠ 0) {x : ℤ}
    (hx : x ≡ p.eval B [ZMOD B ^ (k + 1)]) : B ^ k / 2 < |x| := by
  exact digit_obstruction B hB p.coeff k
    (fun i hi => hE i (Nat.lt_succ_iff.mp hi)) hk
    (hx.trans (polynomial_eval_modEq_prefix p B (k + 1)))

theorem coefficient_bound_normalized {B L k e : ℤ}
    (hbase : 100 * k ^ 2 * L ^ 3 < B)
    (he : |e| ≤ 6 * k ^ 2 * L ^ 3) :
    50 * |e| ≤ 3 * (B - 1) := by
  have hbase' : 100 * k ^ 2 * L ^ 3 ≤ B - 1 := by omega
  nlinarith

theorem determinant_modEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℤ} {h : ℤ}
    (hAC : ∀ i j, A i j ≡ C i j [ZMOD h]) :
    A.det ≡ C.det [ZMOD h] := by
  simp only [Matrix.det_apply']
  apply Int.ModEq.sum
  intro σ _
  apply (Int.ModEq.refl _).mul
  exact Int.ModEq.prod (fun i _ => hAC (σ i) i)

theorem determinant_obstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι (Polynomial ℤ)) (B : ℤ) (hB : 2 ≤ B) (k : ℕ)
    (hcoeff : ∀ i ≤ k, 50 * |C.det.coeff i| ≤ 3 * (B - 1))
    (hk : C.det.coeff k ≠ 0) (A : Matrix ι ι ℤ)
    (hAC : ∀ i j, A i j ≡ (C i j).eval B [ZMOD B ^ (k + 1)]) :
    B ^ k / 2 < |A.det| := by
  apply polynomial_obstruction C.det B hB k hcoeff hk
  have heval := (Polynomial.evalRingHom B).map_det C
  change C.det.eval B = (C.map (Polynomial.eval B)).det at heval
  rw [heval]
  exact determinant_modEq hAC

theorem determinant_modEq_of_specialLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℕ) (G : Matrix.SpecialLinearGroup ι (ZMod h))
    (A C : Matrix ι ι ℤ)
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      (G : Matrix ι ι (ZMod h)) * C.map (Int.castRingHom (ZMod h))) :
    A.det ≡ C.det [ZMOD h] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_det, Int.cast_det]
  change (A.map (Int.castRingHom (ZMod h))).det =
    (C.map (Int.castRingHom (ZMod h))).det
  rw [hAC, Matrix.det_mul, G.det_coe, one_mul]

end Problem355.DigitEncoding

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DigitEncoding ===
section

namespace OAI


namespace Problem355.DigitEncoding

theorem matched_indices {T a b c : ℕ} (ha : a < T) (hc : c < T)
    (h : a + T * b = (T + 1) * c) : a = c ∧ b = c := by
  have h' : a + T * b = c + T * c := by nlinarith
  have hmod := congrArg (fun x : ℕ => x % T) h'
  have hac : a = c := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using hmod
  subst a
  constructor
  · rfl
  · have hT : 0 < T := Nat.zero_lt_of_lt hc
    nlinarith

theorem no_small_congruent {h τ s t : ℤ} (hs : τ < |s|)
    (hcenter : 2 * |s| < h) (hcong : t ≡ s [ZMOD h]) : τ < |t| := by
  by_contra ht
  have ht' : |t| ≤ τ := le_of_not_gt ht
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hcong
  by_cases hm0 : m = 0
  · simp only [hm0, mul_zero, add_zero] at hm
    subst s
    omega
  · have hmabs : 1 ≤ |m| := by
      have := abs_pos.mpr hm0
      omega
    have hh : 0 < h := lt_of_le_of_lt (by positivity : 0 ≤ 2 * |s|) hcenter
    have hprod : h ≤ |h * m| := by
      rw [abs_mul, abs_of_pos hh]
      nlinarith
    have htri : |s - t| ≤ |s| + |t| := abs_sub s t
    have heq : s - t = h * m := by omega
    rw [heq] at htri
    omega

end Problem355.DigitEncoding

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DesignatedCoefficient ===
section

namespace OAI


noncomputable section

namespace Problem355.DesignatedCoefficient

open Polynomial

public def position (T : ℕ) (i : Fin 3) (a : Fin T) : ℕ :=
  ![a.val, T * a.val, T ^ 2 - (T + 1) * a.val] i

theorem position_sum_matching (T : ℕ) (v : Fin 3 → Fin T) :
    position T 0 (v 0) + position T 1 (v 1) + position T 2 (v 2) = T ^ 2 ↔
      v 0 = v 1 ∧ v 1 = v 2 := by
  have hle : (T + 1) * (v 2).val ≤ T ^ 2 := by
    have hv : (v 2).val + 1 ≤ T := (v 2).isLt
    have hh := Nat.mul_le_mul_left (T + 1) hv
    nlinarith
  have hsub := Nat.sub_add_cancel hle
  change (v 0).val + T * (v 1).val + (T ^ 2 - (T + 1) * (v 2).val) = T ^ 2 ↔
    v 0 = v 1 ∧ v 1 = v 2
  constructor
  · intro h
    have hm := DigitEncoding.matched_indices (v 0).isLt (v 2).isLt
      (show (v 0).val + T * (v 1).val = (T + 1) * (v 2).val by omega)
    exact ⟨Fin.ext (hm.1.trans hm.2.symm), Fin.ext hm.2⟩
  · rintro ⟨h01, h12⟩
    have hv0 : (v 0).val = (v 2).val := congrArg Fin.val (h01.trans h12)
    have hv1 : (v 1).val = (v 2).val := congrArg Fin.val h12
    rw [hv0, hv1]
    nlinarith

theorem sum_diagonal {R : Type*} [AddCommMonoid R] (T : ℕ)
    (F : (Fin 3 → Fin T) → R) :
    (∑ v : Fin 3 → Fin T, if v 0 = v 1 ∧ v 1 = v 2 then F v else 0) =
      ∑ a : Fin T, F (fun _ => a) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => fun _ : Fin 3 => a)
  · intro a ha
    simp
  · intro a ha b hb hab
    exact congrFun hab 0
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨_, h01, h12⟩
    refine ⟨v 0, Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i <;> simp_all
  · intro a ha
    rfl

theorem det_monomial_rows {R : Type*} [CommRing R]
    (v : Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.of (fun i j => monomial (v i) (A i j))) =
      monomial (v 0 + v 1 + v 2) A.det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Polynomial.monomial_mul_monomial, map_add, map_sub]

public def polynomialMatrix {R : Type*} [CommRing R] (T : ℕ)
    (f : Fin 3 → Fin T → Fin 3 → R) : Matrix (Fin 3) (Fin 3) R[X] :=
  fun i j => ∑ a : Fin T, monomial (position T i a) (f i a j)

theorem designated_coefficient {R : Type*} [CommRing R] (T : ℕ)
    (f : Fin 3 → Fin T → Fin 3 → R) :
    (Matrix.det (polynomialMatrix T f)).coeff (T ^ 2) =
      ∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j)) := by
  classical
  have hm := (Matrix.detRowAlternating (n := Fin 3) (R := R[X])).toMultilinearMap.map_sum_finset
    (fun i (a : Fin T) j => monomial (position T i a) (f i a j))
    (fun _ => Finset.univ)
  change Matrix.det (Matrix.of (fun i => ∑ a : Fin T, fun j =>
    monomial (position T i a) (f i a j))) = _ at hm
  have hrows : (fun i => ∑ a : Fin T, fun j =>
      monomial (position T i a) (f i a j)) = polynomialMatrix T f := by
    funext i j
    simp only [Finset.sum_apply, polynomialMatrix]
  rw [hrows, Fintype.piFinset_univ] at hm
  change (polynomialMatrix T f).det = _ at hm
  rw [hm, Polynomial.finsetSum_coeff]
  change (∑ v : Fin 3 → Fin T,
    (Matrix.det (Matrix.of (fun i j => monomial (position T i (v i)) (f i (v i) j)))).coeff
      (T ^ 2)) = _
  calc
    _ = ∑ v : Fin 3 → Fin T,
        if v 0 = v 1 ∧ v 1 = v 2 then Matrix.det (Matrix.of (fun i j => f i (v i) j)) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have hdet := det_monomial_rows (fun i => position T i (v i))
        (Matrix.of (fun i j => f i (v i) j))
      simp only [Matrix.of_apply] at hdet
      rw [hdet, Polynomial.coeff_monomial]
      by_cases h : v 0 = v 1 ∧ v 1 = v 2
      · have hp := (position_sum_matching T v).mpr h
        rw [if_pos hp, if_pos h]
      · have hp : ¬ (position T 0 (v 0) + position T 1 (v 1) +
            position T 2 (v 2) = T ^ 2) := fun hp => h ((position_sum_matching T v).mp hp)
        rw [if_neg hp, if_neg h]
    _ = _ := sum_diagonal T (fun v => Matrix.det (Matrix.of (fun i j => f i (v i) j)))

theorem map_designated_coefficient {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hmap : ∀ i j, (P i j).map φ = polynomialMatrix T f i j) :
    φ (P.det.coeff (T ^ 2)) = ∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j)) := by
  have hm : P.det.map φ = Matrix.det (Matrix.of (fun i j => (P i j).map φ)) :=
    (Polynomial.mapRingHom φ).map_det P
  have hmatrix : (fun i j => (P i j).map φ) = polynomialMatrix T f := by
    funext i j
    exact hmap i j
  rw [hmatrix] at hm
  rw [← Polynomial.coeff_map, hm]
  exact designated_coefficient T f

theorem designated_coefficient_ne_zero {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hmap : ∀ i j, (P i j).map φ = polynomialMatrix T f i j)
    (hne : (∑ a : Fin T, Matrix.det (Matrix.of (fun i j => f i a j))) ≠ 0) :
    P.det.coeff (T ^ 2) ≠ 0 := by
  intro hz
  apply hne
  rw [← map_designated_coefficient φ T P f hmap, hz, map_zero]

end Problem355.DesignatedCoefficient

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DeterminantCoefficients ===
section

namespace OAI


namespace Problem355.DigitCoefficients
noncomputable section
open scoped BigOperators
open Polynomial

public def digitPolynomial (k : ℕ) (a : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range k, monomial i (a i)

lemma coeff_digitPolynomial (k u : ℕ) (a : ℕ → ℤ) :
    (digitPolynomial k a).coeff u = if u < k then a u else 0 := by
  classical
  simp [digitPolynomial, Polynomial.coeff_monomial]

lemma abs_coeff_digitPolynomial_le (k : ℕ) (a : ℕ → ℤ) (L : ℤ)
    (hL : 0 ≤ L) (ha : ∀ i < k, |a i| ≤ L) (u : ℕ) :
    |(digitPolynomial k a).coeff u| ≤ L := by
  rw [coeff_digitPolynomial]
  split_ifs with h
  · exact ha u h
  · simpa using hL

lemma abs_coeff_digitPolynomial_mul_le (k : ℕ) (a : ℕ → ℤ)
    (q : ℤ[X]) (L M : ℤ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ha : ∀ i < k, |a i| ≤ L) (hq : ∀ i, |q.coeff i| ≤ M) (u : ℕ) :
    |(digitPolynomial k a * q).coeff u| ≤ (k : ℤ) * L * M := by
  classical
  unfold digitPolynomial
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  calc
    |∑ i ∈ Finset.range k, ((monomial i (a i)) * q).coeff u| ≤
        ∑ i ∈ Finset.range k, |((monomial i (a i)) * q).coeff u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, L * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with h
      · rw [abs_mul]
        exact mul_le_mul (ha i (Finset.mem_range.mp hi)) (hq (u-i))
          (abs_nonneg _) hL
      · simp only [mul_zero, abs_zero]
        exact mul_nonneg hL hM
    _ = (k : ℤ) * L * M := by simp; ring

lemma abs_coeff_triple_digitPolynomial_le (k : ℕ) (a b c : ℕ → ℤ)
    (L : ℤ) (hL : 0 ≤ L)
    (ha : ∀ i < k, |a i| ≤ L) (hb : ∀ i < k, |b i| ≤ L)
    (hc : ∀ i < k, |c i| ≤ L) (u : ℕ) :
    |(digitPolynomial k a * digitPolynomial k b * digitPolynomial k c).coeff u|
      ≤ (k : ℤ)^2 * L^3 := by
  rw [mul_assoc]
  have hbc : ∀ i, |(digitPolynomial k b * digitPolynomial k c).coeff i|
      ≤ (k : ℤ) * L * L :=
    abs_coeff_digitPolynomial_mul_le k b (digitPolynomial k c) L L hL hL hb
      (abs_coeff_digitPolynomial_le k c L hL hc)
  have h := abs_coeff_digitPolynomial_mul_le k a
    (digitPolynomial k b * digitPolynomial k c) L ((k : ℤ) * L * L)
    hL (by positivity) ha hbc u
  convert h using 1; ring

public def determinantPolynomial (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) : ℤ[X] :=
  Matrix.det (Matrix.of (fun i j => digitPolynomial k (d i j)))

theorem abs_coeff_determinantPolynomial_le (k : ℕ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (L : ℤ) (hL : 0 ≤ L)
    (hd : ∀ i j v, v < k → |d i j v| ≤ L) (u : ℕ) :
    |(determinantPolynomial k d).coeff u| ≤ 6 * (k : ℤ)^2 * L^3 := by
  have ht (i j m n s t : Fin 3) := abs_le.mp
    (abs_coeff_triple_digitPolynomial_le k (d i j) (d m n) (d s t)
      L hL (hd i j) (hd m n) (hd s t) u)
  have h₁ := ht 0 0 1 1 2 2
  have h₂ := ht 0 0 1 2 2 1
  have h₃ := ht 0 1 1 0 2 2
  have h₄ := ht 0 1 1 2 2 0
  have h₅ := ht 0 2 1 0 2 1
  have h₆ := ht 0 2 1 1 2 0
  unfold determinantPolynomial
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  apply abs_le.mpr
  constructor <;> nlinarith

lemma eval_digitPolynomial (k : ℕ) (a : ℕ → ℤ) (B : ℤ) :
    (digitPolynomial k a).eval B = ∑ i ∈ Finset.range k, a i * B^i := by
  simp [digitPolynomial, Polynomial.eval_finsetSum]

lemma eval_determinantPolynomial (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) (B : ℤ) :
    (determinantPolynomial k d).eval B =
      Matrix.det (Matrix.of (fun i j => ∑ v ∈ Finset.range k, d i j v * B^v)) := by
  simp only [determinantPolynomial, Matrix.det_fin_three, Matrix.of_apply, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, eval_digitPolynomial]

lemma det_monomial_rows {R : Type*} [CommRing R]
    (v : Fin 3 → ℕ) (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.of (fun i j => monomial (v i) (A i j))) =
      monomial (v 0 + v 1 + v 2) A.det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Polynomial.monomial_mul_monomial, map_add, map_sub]

lemma determinantPolynomial_eq_sum (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    determinantPolynomial k d =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range k),
        monomial (v 0 + v 1 + v 2) (Matrix.det (Matrix.of (fun i j => d i j (v i)))) := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin 3) (R := ℤ[X])).toMultilinearMap.map_sum_finset
    (fun i v j => monomial v (d i j v)) (fun _ => Finset.range k)
  change Matrix.det (Matrix.of (fun i => ∑ v ∈ Finset.range k, fun j => monomial v (d i j v))) = _ at h
  have hrows : (fun i => ∑ v ∈ Finset.range k, fun j => monomial v (d i j v)) =
      (fun i j => digitPolynomial k (d i j)) := by
    funext i j
    simp only [Finset.sum_apply, digitPolynomial]
  rw [hrows] at h
  change determinantPolynomial k d = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro v hv
  exact det_monomial_rows v (fun i j => d i j (v i))

lemma coeff_determinantPolynomial_eq_sum (k u : ℕ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    (determinantPolynomial k d).coeff u =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range k),
        if v 0 + v 1 + v 2 = u then Matrix.det (Matrix.of (fun i j => d i j (v i))) else 0 := by
  rw [determinantPolynomial_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]

lemma coeff_det_sum_monomial {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (pos : Fin 3 → α → ℕ) (d : Fin 3 → Fin 3 → α → R) (u : ℕ) :
    (Matrix.det (Matrix.of (fun i j => ∑ a ∈ s, monomial (pos i a) (d i j a)))).coeff u =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => s),
        if pos 0 (v 0) + pos 1 (v 1) + pos 2 (v 2) = u
        then Matrix.det (Matrix.of (fun i j => d i j (v i))) else 0 := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin 3) (R := R[X])).toMultilinearMap.map_sum_finset
    (fun i a j => monomial (pos i a) (d i j a)) (fun _ => s)
  change Matrix.det (Matrix.of (fun i => ∑ a ∈ s, fun j => monomial (pos i a) (d i j a))) = _ at h
  have hrows : (fun i => ∑ a ∈ s, fun j => monomial (pos i a) (d i j a)) =
      (fun i j => ∑ a ∈ s, monomial (pos i a) (d i j a)) := by
    funext i j
    simp only [Finset.sum_apply]
  rw [hrows] at h
  rw [h, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro v hv
  change (Matrix.det (Matrix.of (fun i j => monomial (pos i (v i)) (d i j (v i))))).coeff u = _
  have hdet := det_monomial_rows (fun i => pos i (v i))
    (Matrix.of (fun i j => d i j (v i)))
  simp only [Matrix.of_apply] at hdet
  rw [hdet]
  simp only [Polynomial.coeff_monomial]

end
end Problem355.DigitCoefficients

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrescribedDigits ===
section

namespace OAI


noncomputable section
namespace Problem355.DesignatedCoefficient
open Polynomial

lemma last_position_product_le (T : ℕ) (a : Fin T) :
    (T + 1) * a.val ≤ T ^ 2 := by
  have ha : a.val + 1 ≤ T := a.isLt
  have h := Nat.mul_le_mul_left (T + 1) ha
  nlinarith

lemma position_injective (T : ℕ) (i : Fin 3) :
    Function.Injective (position T i) := by
  intro a b hab
  apply Fin.ext
  have hT : 0 < T := Nat.zero_lt_of_lt a.isLt
  fin_cases i
  · exact hab
  · change T * a.val = T * b.val at hab
    nlinarith
  · change T ^ 2 - (T + 1) * a.val = T ^ 2 - (T + 1) * b.val at hab
    have ha := Nat.sub_add_cancel (last_position_product_le T a)
    have hb := Nat.sub_add_cancel (last_position_product_le T b)
    nlinarith

lemma position_lt (T : ℕ) (i : Fin 3) (a : Fin T) :
    position T i a < T ^ 2 + 1 := by
  have hT : 0 < T := Nat.zero_lt_of_lt a.isLt
  fin_cases i
  · change a.val < T ^ 2 + 1
    have ha := a.isLt
    nlinarith
  · change T * a.val < T ^ 2 + 1
    have ha := Nat.mul_lt_mul_of_pos_left a.isLt hT
    nlinarith
  · change T ^ 2 - (T + 1) * a.val < T ^ 2 + 1
    exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem map_eq_polynomialMatrix_of_coefficients {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ ((P i j).coeff (position T i a)) = f i a j)
    (hzero : ∀ i j n, (∀ a : Fin T, position T i a ≠ n) →
      φ ((P i j).coeff n) = 0) :
    ∀ i j, (P i j).map φ = polynomialMatrix T f i j := by
  classical
  intro i j
  ext n
  rw [Polynomial.coeff_map]
  change φ ((P i j).coeff n) =
    (∑ a : Fin T, monomial (position T i a) (f i a j)).coeff n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : ∃ a : Fin T, position T i a = n
  · obtain ⟨a, rfl⟩ := hn
    rw [hdesignated]
    symm
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hba
      rw [Polynomial.coeff_monomial, if_neg]
      exact fun h => hba (position_injective T i h)
    · simp
  · have hn' : ∀ a : Fin T, position T i a ≠ n := by simpa using hn
    rw [hzero i j n hn']
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [Polynomial.coeff_monomial, if_neg (hn' a)]

theorem digitPolynomial_map_eq {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (T : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0) :
    ∀ i j, (DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)).map φ =
      polynomialMatrix T f i j := by
  apply map_eq_polynomialMatrix_of_coefficients φ T
    (fun i j => DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)) f
  · intro i j a
    rw [DigitCoefficients.coeff_digitPolynomial, if_pos (position_lt T i a)]
    exact hdesignated i j a
  · intro i j n hn
    rw [DigitCoefficients.coeff_digitPolynomial]
    split_ifs with hnk
    · exact hzero i j n hnk hn
    · exact map_zero φ

theorem digit_det_designated_coefficient_ne_zero {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (f : Fin 3 → Fin T → Fin 3 → R)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0) :
    (DigitCoefficients.determinantPolynomial (T ^ 2 + 1) d).coeff (T ^ 2) ≠ 0 := by
  exact designated_coefficient_ne_zero φ T
    (fun i j => DigitCoefficients.digitPolynomial (T ^ 2 + 1) (d i j)) f
    (digitPolynomial_map_eq φ T d f hdesignated hzero) hne

end Problem355.DesignatedCoefficient

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.EncodedDeterminant ===
section

namespace OAI


noncomputable section
namespace Problem355.EncodedDeterminant

open Polynomial DigitCoefficients DesignatedCoefficient DigitEncoding

theorem encoded_polynomial_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    {x : ℤ}
    (hx : x ≡ (determinantPolynomial (T ^ 2 + 1) d).eval B
      [ZMOD B ^ (T ^ 2 + 1)]) :
    B ^ (T ^ 2) / 2 < |x| := by
  apply polynomial_obstruction (determinantPolynomial (T ^ 2 + 1) d)
    B hB (T ^ 2) _ _ hx
  · intro n hn
    exact coefficient_bound_normalized hbase
      (abs_coeff_determinantPolynomial_le (T ^ 2 + 1) d L hL hd n)
  · exact digit_det_designated_coefficient_ne_zero φ T d f hdesignated hzero hne

theorem encoded_integer_determinant_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hAC : ∀ i j, A i j ≡ ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * B ^ v
      [ZMOD B ^ (T ^ 2 + 1)]) :
    B ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_polynomial_obstruction φ T B L hB hL hbase d f hd hdesignated hzero hne
  rw [eval_determinantPolynomial]
  exact determinant_modEq hAC

theorem encoded_mixed_determinant_obstruction {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) (f : Fin 3 → Fin T → Fin 3 → R)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hdesignated : ∀ i j a, φ (d i j (position T i a)) = f i a j)
    (hzero : ∀ i j n, n < T ^ 2 + 1 →
      (∀ a : Fin T, position T i a ≠ n) → φ (d i j n) = 0)
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a j)) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))))) :
    (B : ℤ) ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_polynomial_obstruction φ T (B : ℤ) L (by exact_mod_cast hB)
    hL hbase d f hd hdesignated hzero hne
  rw [eval_determinantPolynomial]
  have hm := determinant_modEq_of_specialLinear (B ^ (T ^ 2 + 1)) G A
    (Matrix.of fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v) hAC
  simpa only [Nat.cast_pow] using hm

end Problem355.EncodedDeterminant

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LabelResidues ===
section

namespace OAI


noncomputable section
namespace Problem355.LabelResidues

open DesignatedCoefficient EncodedDeterminant

public def residue {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (v : ℕ) (x : Λ) : R :=
  ∑ a : Fin T, if position T i a = v then f i a x else 0

@[simp]
theorem residue_at_position {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (a : Fin T) (x : Λ) :
    residue T f i (position T i a) x = f i a x := by
  classical
  unfold residue
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact if_neg (fun h => hba (position_injective T i h))
  · simp

theorem residue_eq_zero {R Λ : Type*} [AddCommMonoid R] (T : ℕ)
    (f : Fin 3 → Fin T → Λ → R) (i : Fin 3) (v : ℕ) (x : Λ)
    (hv : ∀ a : Fin T, position T i a ≠ v) : residue T f i v x = 0 := by
  simp [residue, hv]

theorem labeled_polynomial_obstruction {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T : ℕ) (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 → φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    {x : ℤ} (hx : x ≡ (DigitCoefficients.determinantPolynomial (T ^ 2 + 1) d).eval B
      [ZMOD B ^ (T ^ 2 + 1)]) : B ^ (T ^ 2) / 2 < |x| := by
  apply encoded_polynomial_obstruction φ T B L hB hL hbase d
    (fun i a j => f i a (labels j)) hd _ _ hne hx
  · intro i j a
    rw [hresidue i j (position T i a) (position_lt T i a), residue_at_position]
  · intro i j v hv hn
    rw [hresidue i j v hv, residue_eq_zero T f i v (labels j) hn]

theorem labeled_polynomial_obstruction_of_length {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T K : ℕ) (hK : K = T ^ 2 + 1)
    (B L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (K : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < K → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < K → φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    {x : ℤ} (hx : x ≡ (DigitCoefficients.determinantPolynomial K d).eval B
      [ZMOD B ^ K]) : B ^ (K - 1) / 2 < |x| := by
  subst K
  simpa only [Nat.add_sub_cancel] using
    labeled_polynomial_obstruction φ T B L hB hL hbase f labels d hd hresidue hne hx

theorem labeled_mixed_determinant_obstruction {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R) (labels : Fin 3 → Λ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 →
      φ (d i j v) = residue T f i v (labels j))
    (hne : (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))))) :
    (B : ℤ) ^ (T ^ 2) / 2 < |A.det| := by
  apply encoded_mixed_determinant_obstruction φ T B L hB hL hbase d
    (fun i a j => f i a (labels j)) hd _ _ hne A G hAC
  · intro i j a
    rw [hresidue i j (position T i a) (position_lt T i a), residue_at_position]
  · intro i j v hv hn
    rw [hresidue i j v hv, residue_eq_zero T f i v (labels j) hn]

theorem small_determinant_forces_repeated_labels {R Λ : Type*} [CommRing R]
    (φ : ℤ →+* R) (T B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * ((T ^ 2 + 1 : ℕ) : ℤ) ^ 2 * L ^ 3 < B)
    (f : Fin 3 → Fin T → Λ → R)
    (hseparates : ∀ labels : Fin 3 → Λ, Function.Injective labels →
      (∑ a : Fin T, Matrix.det (fun i j => f i a (labels j))) ≠ 0)
    (labels : Fin 3 → Λ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < T ^ 2 + 1 → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < T ^ 2 + 1 →
      φ (d i j v) = residue T f i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod (B ^ (T ^ 2 + 1))))
    (hAC : A.map (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1)))) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod (B ^ (T ^ 2 + 1)))) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range (T ^ 2 + 1), d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod (B ^ (T ^ 2 + 1))))))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (T ^ 2) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  classical
  by_contra h
  have hinj : Function.Injective labels := by
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  exact (not_lt_of_ge hsmall)
    (labeled_mixed_determinant_obstruction φ T B L hB hL hbase f labels d hd hresidue
      (hseparates labels hinj) A G hAC)

end Problem355.LabelResidues

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormFoundation ===
section

namespace OAI


noncomputable section

namespace Problem355.NormFoundation

open Matrix

public def momentColumn {K : Type*} [CommRing K] (x : K) : Fin 3 → K :=
  ![1, x, x ^ 2]

public def momentMatrix {K : Type*} [CommRing K] (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 1, 1; x, y, z; x ^ 2, y ^ 2, z ^ 2]

theorem det_momentMatrix {K : Type*} [CommRing K] (x y z : K) :
    (momentMatrix x y z).det = (y - x) * (z - x) * (z - y) := by
  rw [Matrix.det_fin_three]
  simp [momentMatrix]
  ring

theorem det_momentMatrix_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (momentMatrix x y z).det ≠ 0 := by
  rw [det_momentMatrix]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy.symm)
    (sub_ne_zero.mpr hxz.symm)) (sub_ne_zero.mpr hyz.symm)

theorem norm_det_momentMatrix_ne_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Algebra.norm F (momentMatrix x y z).det ≠ 0 := by
  exact Algebra.norm_ne_zero_iff.mpr (det_momentMatrix_ne_zero hxy hxz hyz)

theorem norm_det_momentMatrix_eq_prod {F K : Type*} [Field F] [Field K]
    [Finite K] [Algebra F K] (x y z : K) :
    algebraMap F K (Algebra.norm F (momentMatrix x y z).det) =
      ∏ j ∈ Finset.range (Module.finrank F K),
        ((y - x) * (z - x) * (z - y)) ^ (Nat.card F ^ j) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, det_momentMatrix]

end Problem355.NormFoundation

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormPolynomial ===
section

namespace OAI


noncomputable section

namespace Problem355.NormPolynomial

open scoped BigOperators

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K]

public def galoisProduct (P : MvPolynomial V K) : MvPolynomial V K :=
  ∏ σ : K ≃ₐ[F] K, MvPolynomial.map σ.toRingHom P

omit [FiniteDimensional F K] in

theorem eval_conjugate (P : MvPolynomial V K) (x : V → F) (σ : K ≃ₐ[F] K) :
    MvPolynomial.eval (algebraMap F K ∘ x) (MvPolynomial.map σ.toRingHom P) =
      σ (MvPolynomial.eval (algebraMap F K ∘ x) P) := by
  simpa [Function.comp_def] using
    (MvPolynomial.map_eval σ.toRingHom (algebraMap F K ∘ x) P).symm

theorem eval_galoisProduct [IsGalois F K] (P : MvPolynomial V K) (x : V → F) :
    MvPolynomial.eval (algebraMap F K ∘ x) (galoisProduct (F := F) P) =
      algebraMap F K (Algebra.norm F (MvPolynomial.eval (algebraMap F K ∘ x) P)) := by
  rw [galoisProduct, map_prod, Algebra.norm_eq_prod_automorphisms]
  exact Finset.prod_congr rfl (fun σ _ => eval_conjugate P x σ)

theorem map_galoisProduct (P : MvPolynomial V K) (τ : K ≃ₐ[F] K) :
    MvPolynomial.map τ.toRingHom (galoisProduct (F := F) P) =
      galoisProduct (F := F) P := by
  classical
  rw [galoisProduct, map_prod]
  change (∏ σ : K ≃ₐ[F] K, MvPolynomial.map τ.toRingHom
    (MvPolynomial.map σ.toRingHom P)) = _
  simp_rw [MvPolynomial.map_map]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

theorem coeff_galoisProduct_mem_range [IsGalois F K]
    (P : MvPolynomial V K) (m : V →₀ ℕ) :
    (galoisProduct (F := F) P).coeff m ∈ Set.range (algebraMap F K) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  have h := congrArg (fun polynomial : MvPolynomial V K => polynomial.coeff m) (map_galoisProduct P τ)
  simpa [MvPolynomial.coeff_map] using h

theorem exists_map_of_coeff_mem_range {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial V S)
    (h : ∀ m, P.coeff m ∈ Set.range f) :
    ∃ Q : MvPolynomial V R, MvPolynomial.map f Q = P := by
  classical
  choose c hc using h
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (c m), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial, hc]
  exact MvPolynomial.support_sum_monomial_coeff P

theorem exists_normPolynomial [IsGalois F K] (P : MvPolynomial V K) :
    ∃ Q : MvPolynomial V F,
      MvPolynomial.map (algebraMap F K) Q = galoisProduct (F := F) P :=
  exists_map_of_coeff_mem_range _ _ (coeff_galoisProduct_mem_range P)

public def normPolynomial [IsGalois F K] (P : MvPolynomial V K) : MvPolynomial V F :=
  Classical.choose (exists_normPolynomial P)

@[simp] theorem map_normPolynomial [IsGalois F K] (P : MvPolynomial V K) :
    MvPolynomial.map (algebraMap F K) (normPolynomial (F := F) P) =
      galoisProduct (F := F) P :=
  Classical.choose_spec (exists_normPolynomial P)

theorem eval_normPolynomial [IsGalois F K] (P : MvPolynomial V K) (x : V → F) :
    MvPolynomial.eval x (normPolynomial (F := F) P) =
      Algebra.norm F (MvPolynomial.eval (algebraMap F K ∘ x) P) := by
  apply (algebraMap F K).injective
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, map_normPolynomial,
    eval_galoisProduct]

theorem rename_galoisProduct_of_odd [IsGalois F K]
    (hodd : Odd (Module.finrank F K)) (P : MvPolynomial V K) (f : V → V)
    (hP : MvPolynomial.rename f P = -P) :
    MvPolynomial.rename f (galoisProduct (F := F) P) =
      -galoisProduct (F := F) P := by
  classical
  rw [galoisProduct, map_prod]
  simp_rw [← MvPolynomial.map_rename, hP, map_neg]
  rw [Finset.prod_neg]
  have hcard : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank F K
  simp only [Finset.card_univ, hcard, hodd.neg_one_pow, neg_one_mul]

theorem rename_normPolynomial_of_odd [IsGalois F K]
    (hodd : Odd (Module.finrank F K)) (P : MvPolynomial V K) (f : V → V)
    (hP : MvPolynomial.rename f P = -P) :
    MvPolynomial.rename f (normPolynomial (F := F) P) =
      -normPolynomial (F := F) P := by
  apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [MvPolynomial.map_rename, map_normPolynomial, map_neg, map_normPolynomial]
  exact rename_galoisProduct_of_odd hodd P f hP

end Problem355.NormPolynomial

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormDeterminant ===
section

namespace OAI

noncomputable section

namespace Problem355.NormDeterminant

open Matrix
open scoped BigOperators

public abbrev Variables (ι : Type*) := Fin 3 × Fin 3 × ι

variable {ι K : Type*} [Fintype ι] [Field K]

public def coordinateForm (β : ι → K) (j i : Fin 3) : MvPolynomial (Variables ι) K :=
  ∑ ν, MvPolynomial.C (β ν) * MvPolynomial.X (j, i, ν)

public def determinantPolynomial (β : ι → K) : MvPolynomial (Variables ι) K :=
  Matrix.det (Matrix.of (fun i j => coordinateForm β j i))

public def groupRename (e : Equiv.Perm (Fin 3)) (v : Variables ι) : Variables ι :=
  (e v.1, v.2)

@[simp] theorem rename_coordinateForm (β : ι → K) (e : Equiv.Perm (Fin 3))
    (j i : Fin 3) :
    MvPolynomial.rename (groupRename (ι := ι) e) (coordinateForm β j i) =
      coordinateForm β (e j) i := by
  simp [coordinateForm, groupRename]

theorem rename_determinantPolynomial (β : ι → K) (e : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename (groupRename (ι := ι) e) (determinantPolynomial β) =
      Equiv.Perm.sign e * determinantPolynomial β := by
  rw [determinantPolynomial, AlgHom.map_det]
  change Matrix.det (Matrix.of (fun i j =>
    MvPolynomial.rename (groupRename (ι := ι) e) (coordinateForm β j i))) = _
  simp_rw [rename_coordinateForm]
  exact Matrix.det_permute' e (Matrix.of (fun i j => coordinateForm β j i))

theorem swap_determinantPolynomial (β : ι → K) {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (groupRename (ι := ι) (Equiv.swap a b))
      (determinantPolynomial β) = -determinantPolynomial β := by
  rw [rename_determinantPolynomial, Equiv.Perm.sign_swap hab]
  simp

theorem eval_determinantPolynomial (β : ι → K) (x : Variables ι → K) :
    MvPolynomial.eval x (determinantPolynomial β) =
      Matrix.det (Matrix.of (fun i j => ∑ ν, β ν * x (j, i, ν))) := by
  rw [determinantPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [coordinateForm, RingHom.mapMatrix_apply]

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]

public def normDeterminantPolynomial (β : ι → K) : MvPolynomial (Variables ι) F :=
  NormPolynomial.normPolynomial (F := F) (determinantPolynomial β)

theorem swap_normDeterminantPolynomial (β : ι → K)
    (hodd : Odd (Module.finrank F K)) {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (groupRename (ι := ι) (Equiv.swap a b))
      (normDeterminantPolynomial (F := F) β) =
        -normDeterminantPolynomial (F := F) β :=
  NormPolynomial.rename_normPolynomial_of_odd hodd _ _
    (swap_determinantPolynomial β hab)

public def matrixCoordinates (b : Module.Basis ι F K) (A : Matrix (Fin 3) (Fin 3) K)
    (v : Variables ι) : F :=
  b.repr (A v.2.1 v.1) v.2.2

omit [FiniteDimensional F K] [IsGalois F K] in

theorem eval_determinantPolynomial_matrixCoordinates (b : Module.Basis ι F K)
    (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial.eval (algebraMap F K ∘ matrixCoordinates b A)
      (determinantPolynomial b) = A.det := by
  rw [eval_determinantPolynomial]
  congr 1
  ext i j
  simpa [matrixCoordinates, Function.comp_def, Algebra.smul_def, mul_comm] using
    b.sum_repr (A i j)

theorem eval_normDeterminantPolynomial_matrixCoordinates (b : Module.Basis ι F K)
    (A : Matrix (Fin 3) (Fin 3) K) :
    MvPolynomial.eval (matrixCoordinates b A)
      (normDeterminantPolynomial (F := F) b) = Algebra.norm F A.det := by
  rw [normDeterminantPolynomial, NormPolynomial.eval_normPolynomial,
    eval_determinantPolynomial_matrixCoordinates]

theorem eval_normDeterminantPolynomial_ne_zero (b : Module.Basis ι F K)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (matrixCoordinates b (NormFoundation.momentMatrix x y z))
      (normDeterminantPolynomial (F := F) b) ≠ 0 := by
  rw [eval_normDeterminantPolynomial_matrixCoordinates]
  exact NormFoundation.norm_det_momentMatrix_ne_zero hxy hxz hyz

public def labelCoordinates (b : Module.Basis ι F K) (x : K) (v : Fin 3 × ι) : F :=
  b.repr (NormFoundation.momentColumn x v.1) v.2

public def labelTriple (b : Module.Basis ι F K) (x y z : K) (v : Variables ι) : F :=
  labelCoordinates b (![x, y, z] v.1) v.2

omit [Fintype ι] [FiniteDimensional F K] [IsGalois F K] in
theorem labelTriple_eq_matrixCoordinates (b : Module.Basis ι F K) (x y z : K) :
    labelTriple b x y z = matrixCoordinates b (NormFoundation.momentMatrix x y z) := by
  funext v
  rcases v with ⟨j, i, ν⟩
  fin_cases j <;> fin_cases i <;>
    simp [labelTriple, labelCoordinates, matrixCoordinates,
      NormFoundation.momentColumn, NormFoundation.momentMatrix]

theorem eval_normDeterminantPolynomial_labels_ne_zero (b : Module.Basis ι F K)
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (labelTriple b x y z)
      (normDeterminantPolynomial (F := F) b) ≠ 0 := by
  rw [labelTriple_eq_matrixCoordinates]
  exact eval_normDeterminantPolynomial_ne_zero b hxy hxz hyz

end Problem355.NormDeterminant

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FiniteFieldLabels ===
section

namespace OAI


noncomputable section

namespace Problem355.FiniteFieldLabels

variable (p : ℕ) [Fact p.Prime]

public abbrev Label := GaloisField p heilbronnD

public def labelBasis : Module.Basis (Fin heilbronnD) (ZMod p) (Label p) :=
  (Module.finBasis (ZMod p) (Label p)).reindex
    (finCongr (GaloisField.finrank p (by norm_num [heilbronnD])))

theorem card_label : Nat.card (Label p) = p ^ heilbronnD :=
  GaloisField.card p heilbronnD (by norm_num [heilbronnD])

theorem finrank_label : Module.finrank (ZMod p) (Label p) = heilbronnD :=
  GaloisField.finrank p (by norm_num [heilbronnD])

public def labelNormPolynomial :
    MvPolynomial (NormDeterminant.Variables (Fin heilbronnD)) (ZMod p) :=
  NormDeterminant.normDeterminantPolynomial (F := ZMod p) (labelBasis p)

public def labelVector (x : Label p) : Fin 3 × Fin heilbronnD → ZMod p :=
  NormDeterminant.labelCoordinates (labelBasis p) x

theorem swap_labelNormPolynomial {a b : Fin 3} (hab : a ≠ b) :
    MvPolynomial.rename (NormDeterminant.groupRename (Equiv.swap a b))
      (labelNormPolynomial p) = -labelNormPolynomial p := by
  apply NormDeterminant.swap_normDeterminantPolynomial _ _ hab
  rw [finrank_label]
  norm_num [heilbronnD]

theorem eval_labelNormPolynomial_ne_zero {x y z : Label p}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    MvPolynomial.eval (fun v => labelVector p (![x, y, z] v.1) v.2)
      (labelNormPolynomial p) ≠ 0 :=
  NormDeterminant.eval_normDeterminantPolynomial_labels_ne_zero (labelBasis p)
    hxy hxz hyz

end Problem355.FiniteFieldLabels

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MonomialCount ===
section

namespace OAI


noncomputable section

namespace Problem355.Monomials

public abbrev DegreeIndex (α : Type*) (d : ℕ) :=
  {m : α →₀ ℕ // m.degree = d}

public instance degreeIndexFintype (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :
    Fintype (DegreeIndex α d) :=
  Fintype.ofEquiv (Sym α d) (Sym.equivNatSum α d)

theorem card_degreeIndex (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :
    Fintype.card (DegreeIndex α d) = Nat.choose (Fintype.card α + d - 1) d := by
  let e : Sym α d ≃ DegreeIndex α d := Sym.equivNatSum α d
  rw [← Fintype.card_congr e, Sym.card_sym_eq_choose]

theorem card_three_groups (d : ℕ) :
    Fintype.card (DegreeIndex (Fin (3 * d)) d) = Nat.choose (4 * d - 1) d := by
  rw [card_degreeIndex, Fintype.card_fin]
  congr 2
  omega

public def degreeEquivFin (d : ℕ) :
    DegreeIndex (Fin (3 * d)) d ≃ Fin (Nat.choose (4 * d - 1) d) :=
  Fintype.equivFinOfCardEq (card_three_groups d)

public def coordinateDegreeEquivFin (d : ℕ) :
    DegreeIndex (Fin 3 × Fin d) d ≃ Fin (Nat.choose (4 * d - 1) d) :=
  Fintype.equivFinOfCardEq (by
    rw [card_degreeIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 2
    omega)

public def heilbronnMonomialEquiv :
    DegreeIndex (Fin (3 * heilbronnD)) heilbronnD ≃ Fin heilbronnM :=
  degreeEquivFin heilbronnD

public def heilbronnCoordinateMonomialEquiv :
    DegreeIndex (Fin 3 × Fin heilbronnD) heilbronnD ≃ Fin heilbronnM :=
  coordinateDegreeEquivFin heilbronnD

theorem card_heilbronn_triples :
    Fintype.card {s : Finset (DegreeIndex (Fin (3 * heilbronnD)) heilbronnD) //
      s.card = 3} = heilbronnT := by
  rw [Fintype.card_finset_len, card_three_groups]
  rfl

public def heilbronnTripleEquiv :
    {s : Finset (DegreeIndex (Fin (3 * heilbronnD)) heilbronnD) // s.card = 3} ≃
      Fin heilbronnT :=
  Fintype.equivFinOfCardEq card_heilbronn_triples

theorem card_increasing_triples (M : ℕ) :
    Fintype.card (Fin 3 ↪o Fin M) = Nat.choose M 3 := by
  let e : (Fin 3 ↪o Fin M) ≃ {s : Finset (Fin M) // s.card = 3} :=
    Set.powersetCard.ofFinEmbEquiv
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

public def heilbronnIncreasingTripleEquiv : (Fin 3 ↪o Fin heilbronnM) ≃ Fin heilbronnT :=
  Fintype.equivFinOfCardEq (card_increasing_triples heilbronnM)

public abbrev IncreasingTriple (α : Type*) [LT α] :=
  {t : α × α × α // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

public def increasingTripleEquivEmbedding (α : Type*) [LinearOrder α] :
    IncreasingTriple α ≃ (Fin 3 ↪o α) where
  toFun t := OrderEmbedding.ofStrictMono ![t.val.1, t.val.2.1, t.val.2.2] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    · exact t.property.1
    · exact lt_trans t.property.1 t.property.2
    · exact t.property.2)
  invFun f := ⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide)⟩
  left_inv t := by cases t; rfl
  right_inv f := by ext i; fin_cases i <;> rfl

public def heilbronnIncreasingTupleEquiv : IncreasingTriple (Fin heilbronnM) ≃ Fin heilbronnT :=
  (increasingTripleEquivEmbedding _).trans heilbronnIncreasingTripleEquiv

theorem homogeneous_expansion {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {d : ℕ} (p : MvPolynomial α R) (hp : p.IsHomogeneous d) :
    p = ∑ m : DegreeIndex α d, MvPolynomial.monomial m.val (p.coeff m.val) := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.degree = d
  · let x : DegreeIndex α d := ⟨m, hm⟩
    rw [Finset.sum_eq_single x]
    · simp [x]
    · intro b _ hbx
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact False.elim (hbx (Subtype.ext h))
      · rfl
    · simp
  · rw [hp.coeff_eq_zero hm]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact False.elim (hm (h ▸ b.property))
    · rfl

theorem homogeneous_expansion_fin {R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial (Fin (3 * d)) R) (hp : p.IsHomogeneous d) :
    p = ∑ i : Fin (Nat.choose (4 * d - 1) d),
      MvPolynomial.monomial ((degreeEquivFin d).symm i).val
        (p.coeff ((degreeEquivFin d).symm i).val) := by
  calc
    p = ∑ m : DegreeIndex (Fin (3 * d)) d,
        MvPolynomial.monomial m.val (p.coeff m.val) :=
      homogeneous_expansion p hp
    _ = _ := (Equiv.sum_comp (degreeEquivFin d).symm
      (fun m : DegreeIndex (Fin (3 * d)) d =>
        MvPolynomial.monomial m.val (p.coeff m.val))).symm

theorem homogeneous_eval_expansion {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] {d : ℕ} (p : MvPolynomial α R) (hp : p.IsHomogeneous d)
    (x : α → R) :
    MvPolynomial.eval x p = ∑ m : DegreeIndex α d,
      p.coeff m.val * m.val.prod (fun a n => x a ^ n) := by
  conv_lhs => rw [homogeneous_expansion p hp]
  simp only [map_sum, MvPolynomial.eval_monomial]

end Problem355.Monomials

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormHomogeneity ===
section

namespace OAI

noncomputable section
namespace Problem355.NormHomogeneity
open scoped BigOperators
open MvPolynomial

lemma isWeightedHomogeneous_map {R S V M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (f : R →+* S) {w : V → M} {P : MvPolynomial V R} {d : M}
    (hP : P.IsWeightedHomogeneous w d) : (P.map f).IsWeightedHomogeneous w d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  simp [MvPolynomial.coeff_map, hz]

lemma isWeightedHomogeneous_of_map {R S V M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (f : R →+* S) (hf : Function.Injective f)
    {w : V → M} {P : MvPolynomial V R} {d : M}
    (hP : (P.map f).IsWeightedHomogeneous w d) : P.IsWeightedHomogeneous w d := by
  intro m hm
  apply hP
  intro hz
  apply hm
  apply hf
  simpa only [MvPolynomial.coeff_map, map_zero] using hz

open NormDeterminant
variable {ι K : Type*} [Fintype ι] [Field K]

public def groupWeight (g : Fin 3) (v : Variables ι) : ℕ := if v.1 = g then 1 else 0

lemma groupWeight_eq_sum (g : Fin 3) (m : Variables ι →₀ ℕ) :
    Finsupp.weight (groupWeight g) m = ∑ i : Fin 3, ∑ ν : ι, m (g, i, ν) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [groupWeight, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · simp
  · intro j hj hjg
    simp [hjg]
  · simp

lemma coordinateForm_isWeightedHomogeneous (β : ι → K) (g j i : Fin 3) :
    (coordinateForm β j i).IsWeightedHomogeneous (groupWeight g)
      (if j = g then 1 else 0) := by
  classical
  apply IsWeightedHomogeneous.sum
  intro ν hν
  simpa only [groupWeight] using
    (isWeightedHomogeneous_X (R := K) (groupWeight g) (j, i, ν)).C_mul (β ν)

theorem determinantPolynomial_isWeightedHomogeneous (β : ι → K) (g : Fin 3) :
    (determinantPolynomial β).IsWeightedHomogeneous (groupWeight g) 1 := by
  classical
  rw [determinantPolynomial, Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ hσ
  have hp : (∏ j : Fin 3, coordinateForm β j (σ j)).IsWeightedHomogeneous
      (groupWeight g) 1 := by
    simpa using IsWeightedHomogeneous.prod Finset.univ
      (fun j : Fin 3 => coordinateForm β j (σ j))
      (fun j : Fin 3 => if j = g then 1 else 0)
      (fun j _ => coordinateForm_isWeightedHomogeneous β g j (σ j))
  simpa using hp.C_mul ((Equiv.Perm.sign σ : ℤ) : K)

variable {F : Type*} [Field F] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]

theorem galoisProduct_isWeightedHomogeneous {V M : Type*} [AddCommMonoid M]
    {w : V → M} {P : MvPolynomial V K} {d : M}
    (hP : P.IsWeightedHomogeneous w d) :
    (NormPolynomial.galoisProduct (F := F) P).IsWeightedHomogeneous w
      (Module.finrank F K • d) := by
  classical
  have hcard : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    simpa only [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank F K
  unfold NormPolynomial.galoisProduct
  simpa only [Finset.sum_const, Finset.card_univ, hcard] using
    IsWeightedHomogeneous.prod Finset.univ
      (fun σ : K ≃ₐ[F] K => MvPolynomial.map σ.toRingHom P)
      (fun _ => d) (fun σ _ => isWeightedHomogeneous_map σ.toRingHom hP)

theorem normPolynomial_isWeightedHomogeneous {V M : Type*} [AddCommMonoid M]
    {w : V → M} {P : MvPolynomial V K} {d : M}
    (hP : P.IsWeightedHomogeneous w d) :
    (NormPolynomial.normPolynomial (F := F) P).IsWeightedHomogeneous w
      (Module.finrank F K • d) := by
  apply isWeightedHomogeneous_of_map (algebraMap F K) (algebraMap F K).injective
  rw [NormPolynomial.map_normPolynomial]
  exact galoisProduct_isWeightedHomogeneous hP

theorem normDeterminantPolynomial_isWeightedHomogeneous (β : ι → K) (g : Fin 3) :
    (normDeterminantPolynomial (F := F) β).IsWeightedHomogeneous
      (groupWeight g) (Module.finrank F K) := by
  simpa [normDeterminantPolynomial] using
    normPolynomial_isWeightedHomogeneous (F := F)
      (determinantPolynomial_isWeightedHomogeneous β g)

theorem normDeterminantPolynomial_support_degree (β : ι → K)
    (m : Variables ι →₀ ℕ)
    (hm : (normDeterminantPolynomial (F := F) β).coeff m ≠ 0) (g : Fin 3) :
    (∑ i : Fin 3, ∑ ν : ι, m (g, i, ν)) = Module.finrank F K := by
  rw [← groupWeight_eq_sum]
  exact normDeterminantPolynomial_isWeightedHomogeneous β g hm

end Problem355.NormHomogeneity

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PolynomialCoefficients ===
section

namespace OAI

noncomputable section

namespace Problem355.PolynomialCoefficients

open MvPolynomial

variable {σ R : Type*}

public def combine (a b c : σ →₀ ℕ) : (Fin 3 × σ) →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm ![a, b, c]).uncurry

@[simp] lemma combine_apply_zero (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (0, i) = a i := rfl

@[simp] lemma combine_apply_one (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (1, i) = b i := rfl

@[simp] lemma combine_apply_two (a b c : σ →₀ ℕ) (i : σ) :
    combine a b c (2, i) = c i := rfl

lemma combine_injective : Function.Injective
    (fun t : (σ →₀ ℕ) × (σ →₀ ℕ) × (σ →₀ ℕ) => combine t.1 t.2.1 t.2.2) := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have ha : a = a' := by
    ext i
    exact congrArg (fun d => d (0, i)) h
  have hb : b = b' := by
    ext i
    exact congrArg (fun d => d (1, i)) h
  have hc : c = c' := by
    ext i
    exact congrArg (fun d => d (2, i)) h
  simp only [Prod.mk.injEq]
  exact ⟨ha, hb, hc⟩

public def groupSwap (i j : Fin 3) : Equiv.Perm (Fin 3 × σ) :=
  Equiv.prodCongr (Equiv.swap i j) (Equiv.refl σ)

@[simp] lemma combine_map_swap01 (a b c : σ →₀ ℕ) :
    (combine a b c).mapDomain (groupSwap (σ := σ) 0 1) = combine b a c := by
  ext ⟨i, s⟩
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp [groupSwap, combine, Finsupp.uncurry_apply, Equiv.swap_apply_def]

@[simp] lemma combine_map_swap12 (a b c : σ →₀ ℕ) :
    (combine a b c).mapDomain (groupSwap (σ := σ) 1 2) = combine a c b := by
  ext ⟨i, s⟩
  rw [Finsupp.mapDomain_equiv_apply]
  fin_cases i <;> simp [groupSwap, combine, Finsupp.uncurry_apply, Equiv.swap_apply_def]

lemma combine_curry (d : (Fin 3 × σ) →₀ ℕ) :
    combine (d.curry 0) (d.curry 1) (d.curry 2) = d := by
  ext ⟨i, s⟩
  fin_cases i <;> rfl

lemma combine_index_injective {ι : Type*} (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) : Function.Injective
      (fun t : ι × ι × ι => combine (e t.1) (e t.2.1) (e t.2.2)) := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h' : (e a, e b, e c) = (e a', e b', e c') :=
    @combine_injective σ (e a, e b, e c) (e a', e b', e c') h
  simp only [Prod.mk.injEq] at h' ⊢
  exact ⟨he h'.1, he h'.2.1, he h'.2.2⟩

lemma curry_degree_eq_weight [Fintype σ] (d : (Fin 3 × σ) →₀ ℕ) (j : Fin 3) :
    (d.curry j).degree =
      Finsupp.weight (fun v : Fin 3 × σ => if v.1 = j then (1 : ℕ) else 0) d := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by intro i; simp), Fintype.sum_prod_type]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

section Expansion

variable [CommSemiring R]

lemma expansion_of_support {ι : Type*} [Fintype ι]
    (P : MvPolynomial σ R) (e : ι → σ →₀ ℕ) (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, d ∈ Set.range e) :
    P = ∑ i, monomial (e i) (P.coeff (e i)) := by
  classical
  calc
    P = ∑ d ∈ P.support, monomial d (P.coeff d) := P.as_sum
    _ = ∑ d ∈ Finset.univ.image e, monomial d (P.coeff d) := by
      apply Finset.sum_subset
      · intro d hd
        obtain ⟨i, rfl⟩ := hP d hd
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · intro d _ hd
        simp [MvPolynomial.notMem_support_iff.mp hd]
    _ = _ := Finset.sum_image (fun i _ j _ hij => he hij)

lemma three_group_expansion {ι : Type*} [Fintype ι]
    (P : MvPolynomial (Fin 3 × σ) R) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, ∀ j : Fin 3, d.curry j ∈ Set.range e) :
    P = ∑ a, ∑ b, ∑ c,
      monomial (combine (e a) (e b) (e c))
        (P.coeff (combine (e a) (e b) (e c))) := by
  classical
  have hsupport : ∀ d ∈ P.support, d ∈ Set.range
      (fun t : ι × ι × ι => combine (e t.1) (e t.2.1) (e t.2.2)) := by
    intro d hd
    obtain ⟨a, ha⟩ := hP d hd 0
    obtain ⟨b, hb⟩ := hP d hd 1
    obtain ⟨c, hc⟩ := hP d hd 2
    refine ⟨(a, b, c), ?_⟩
    simp only [ha, hb, hc]
    exact combine_curry d
  simpa only [Fintype.sum_prod_type] using
    expansion_of_support P _ (combine_index_injective e he) hsupport

lemma three_group_expansion_of_degree {ι : Type*} [Fintype ι] (d : ℕ)
    (P : MvPolynomial (Fin 3 × σ) R)
    (e : ι ≃ {a : σ →₀ ℕ // a.degree = d})
    (hP : ∀ a ∈ P.support, ∀ j : Fin 3, (a.curry j).degree = d) :
    P = ∑ a, ∑ b, ∑ c,
      monomial (combine (e a).val (e b).val (e c).val)
        (P.coeff (combine (e a).val (e b).val (e c).val)) := by
  apply three_group_expansion P (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)
  intro a ha j
  obtain ⟨i, hi⟩ := e.surjective ⟨a.curry j, hP a ha j⟩
  exact ⟨i, congrArg Subtype.val hi⟩

public def inGroup (j : Fin 3) (a : σ →₀ ℕ) : (Fin 3 × σ) →₀ ℕ :=
  a.mapDomain (fun s => (j, s))

@[simp] lemma inGroup_apply_same (j : Fin 3) (a : σ →₀ ℕ) (s : σ) :
    inGroup j a (j, s) = a s :=
  Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2) _ _

lemma inGroup_apply_ne (i j : Fin 3) (hij : i ≠ j) (a : σ →₀ ℕ) (s : σ) :
    inGroup i a (j, s) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨t, ht⟩
  exact hij (Prod.mk.inj ht).1

lemma combine_eq_add (a b c : σ →₀ ℕ) :
    combine a b c = inGroup 0 a + inGroup 1 b + inGroup 2 c := by
  ext ⟨i, s⟩
  fin_cases i <;>
    simp [inGroup_apply_ne, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

public def groupMonomial (j : Fin 3) (a : σ →₀ ℕ) : MvPolynomial (Fin 3 × σ) R :=
  rename (fun s => (j, s)) (monomial a 1)

lemma groupMonomial_eq (j : Fin 3) (a : σ →₀ ℕ) :
    groupMonomial (R := R) j a = monomial (inGroup j a) 1 := by
  rw [groupMonomial, rename_monomial, inGroup]

lemma monomial_combine (a b c : σ →₀ ℕ) (r : R) :
    monomial (combine a b c) r =
      C r * groupMonomial 0 a * groupMonomial 1 b * groupMonomial 2 c := by
  rw [combine_eq_add]
  simp only [groupMonomial_eq, C_mul_monomial, monomial_mul, mul_one]

lemma eval_monomial_combine (a b c : σ →₀ ℕ) (r : R)
    (x : Fin 3 × σ → R) :
    eval x (monomial (combine a b c) r) =
      r * eval (fun s => x (0, s)) (monomial a 1) *
        eval (fun s => x (1, s)) (monomial b 1) *
        eval (fun s => x (2, s)) (monomial c 1) := by
  rw [monomial_combine]
  simp [groupMonomial, eval_rename, Function.comp_def]

lemma eval_three_group_expansion {ι : Type*} [Fintype ι]
    (P : MvPolynomial (Fin 3 × σ) R) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e)
    (hP : ∀ d ∈ P.support, ∀ j : Fin 3, d.curry j ∈ Set.range e)
    (x : Fin 3 × σ → R) :
    eval x P = ∑ a, ∑ b, ∑ c,
      P.coeff (combine (e a) (e b) (e c)) *
        eval (fun s => x (0, s)) (monomial (e a) 1) *
        eval (fun s => x (1, s)) (monomial (e b) 1) *
        eval (fun s => x (2, s)) (monomial (e c) 1) := by
  conv_lhs => rw [three_group_expansion P e he hP]
  simp only [map_sum, eval_monomial_combine]

end Expansion

variable [CommRing R]

lemma coeff_mapDomain_eq_neg (e : Equiv.Perm σ) (P : MvPolynomial σ R)
    (hP : rename e P = -P) (d : σ →₀ ℕ) :
    P.coeff (d.mapDomain e) = -P.coeff d := by
  have h := coeff_rename_mapDomain e e.injective P d
  rw [hP, coeff_neg] at h
  exact neg_eq_iff_eq_neg.mp h

public def tensorCoeff (P : MvPolynomial (Fin 3 × σ) R) (a b c : σ →₀ ℕ) : R :=
  P.coeff (combine a b c)

lemma tensorCoeff_swap01 (P : MvPolynomial (Fin 3 × σ) R)
    (hP : rename (groupSwap (σ := σ) 0 1) P = -P) (a b c : σ →₀ ℕ) :
    tensorCoeff P b a c = -tensorCoeff P a b c := by
  simpa [tensorCoeff] using
    coeff_mapDomain_eq_neg (groupSwap 0 1) P hP (combine a b c)

lemma tensorCoeff_swap12 (P : MvPolynomial (Fin 3 × σ) R)
    (hP : rename (groupSwap (σ := σ) 1 2) P = -P) (a b c : σ →₀ ℕ) :
    tensorCoeff P a c b = -tensorCoeff P a b c := by
  simpa [tensorCoeff] using
    coeff_mapDomain_eq_neg (groupSwap 1 2) P hP (combine a b c)

end Problem355.PolynomialCoefficients

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormDecomposition ===
section

namespace OAI


namespace Problem355.NormDecomposition

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]

private theorem sum_swap_first (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f j i k) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]

private theorem sum_swap_last (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f i k j) = ∑ i, ∑ j, ∑ k, f i j k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem sum_rotate (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f j i k :=
      sum_swap_last (fun i j k => f j i k)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_swap_first f

private theorem sum_rotate' (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i k j :=
      sum_swap_first (fun i j k => f i k j)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_swap_last f

private theorem sum_reverse (f : ι → ι → ι → R) :
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f j k i :=
      sum_swap_last (fun i j k => f j k i)
    _ = ∑ i, ∑ j, ∑ k, f i j k := sum_rotate' f

variable [LinearOrder ι]

public def increasingSum (f : ι → ι → ι → R) : R :=
  ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0

omit [Fintype ι] in
private theorem partition_pointwise (f : ι → ι → ι → R)
    (h12 : ∀ i k, f i i k = 0) (h13 : ∀ i j, f i j i = 0)
    (h23 : ∀ i j, f i j j = 0) (i j k : ι) :
    f i j k =
      (if i < j ∧ j < k then f i j k else 0) +
      (if i < k ∧ k < j then f i j k else 0) +
      (if j < i ∧ i < k then f i j k else 0) +
      (if j < k ∧ k < i then f i j k else 0) +
      (if k < i ∧ i < j then f i j k else 0) +
      (if k < j ∧ j < i then f i j k else 0) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · simp only [hij, hjk, lt_trans hij hjk, and_self, ite_true,
        not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt (lt_trans hij hjk),
        false_and, and_false, ite_false, add_zero]
    · subst k
      simp [h23]
    · rcases lt_trichotomy i k with hik | hik | hik
      · simp [hij, hjk, hik, not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt hik]
      · subst k
        simp [h13]
      · simp [hij, hjk, hik, not_lt_of_gt hij, not_lt_of_gt hjk, not_lt_of_gt hik]
  · subst j
    simp [h12]
  · rcases lt_trichotomy i k with hik | hik | hik
    · simp [hij, hik, lt_trans hij hik, not_lt_of_gt hij, not_lt_of_gt hik,
        not_lt_of_gt (lt_trans hij hik)]
    · subst k
      simp [h13]
    · rcases lt_trichotomy j k with hjk | hjk | hjk
      · simp [hij, hik, hjk, not_lt_of_gt hij, not_lt_of_gt hik, not_lt_of_gt hjk]
      · subst k
        simp [h23]
      · simp [hij, hik, hjk, not_lt_of_gt hij, not_lt_of_gt hik, not_lt_of_gt hjk]

theorem sum_eq_six_increasing (f : ι → ι → ι → R)
    (h12 : ∀ i k, f i i k = 0) (h13 : ∀ i j, f i j i = 0)
    (h23 : ∀ i j, f i j j = 0) :
    (∑ i, ∑ j, ∑ k, f i j k) =
      increasingSum f + increasingSum (fun i j k => f i k j) +
      increasingSum (fun i j k => f j i k) +
      increasingSum (fun i j k => f k i j) +
      increasingSum (fun i j k => f j k i) +
      increasingSum (fun i j k => f k j i) := by
  have h132 : increasingSum (fun i j k => f i k j) =
      ∑ i, ∑ j, ∑ k, if i < k ∧ k < j then f i j k else 0 :=
    sum_swap_last (fun i j k => if i < k ∧ k < j then f i j k else 0)
  have h213 : increasingSum (fun i j k => f j i k) =
      ∑ i, ∑ j, ∑ k, if j < i ∧ i < k then f i j k else 0 :=
    sum_swap_first (fun i j k => if j < i ∧ i < k then f i j k else 0)
  have h312 : increasingSum (fun i j k => f k i j) =
      ∑ i, ∑ j, ∑ k, if j < k ∧ k < i then f i j k else 0 :=
    sum_rotate (fun i j k => if j < k ∧ k < i then f i j k else 0)
  have h231 : increasingSum (fun i j k => f j k i) =
      ∑ i, ∑ j, ∑ k, if k < i ∧ i < j then f i j k else 0 :=
    sum_rotate' (fun i j k => if k < i ∧ i < j then f i j k else 0)
  have h321 : increasingSum (fun i j k => f k j i) =
      ∑ i, ∑ j, ∑ k, if k < j ∧ j < i then f i j k else 0 :=
    sum_reverse (fun i j k => if k < j ∧ j < i then f i j k else 0)
  rw [h132, h213, h312, h231, h321]
  unfold increasingSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact partition_pointwise f h12 h13 h23 i j k

theorem alternating_triple_sum (c : ι → ι → ι → R)
    (h12 : ∀ i k, c i i k = 0) (h13 : ∀ i j, c i j i = 0)
    (h23 : ∀ i j, c i j j = 0)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k)
    (x y z : ι → R) :
    (∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k) =
      increasingSum (fun i j k => c i j k *
        Matrix.det !![x i, y i, z i; x j, y j, z j; x k, y k, z k]) := by
  rw [sum_eq_six_increasing
    (fun i j k => c i j k * x i * y j * z k)
    (by intro i k; simp [h12])
    (by intro i j; simp [h13])
    (by intro i j; simp [h23])]
  unfold increasingSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i < j ∧ j < k
  · simp [h, Matrix.det_fin_three]
    have h132 := hs23 i j k
    have h213 := hs12 i j k
    have h312 : c k i j = c i j k := by rw [hs12, h132, neg_neg]
    have h231 : c j k i = c i j k := by rw [hs23, h213, neg_neg]
    have h321 : c k j i = -c i j k := by rw [hs12, h231]
    rw [h132, h213, h312, h231, h321]
    ring
  · simp [h]

theorem alternating_triple_sum_of_two_ne_zero [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (c : ι → ι → ι → R)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k)
    (x y z : ι → R) :
    (∑ i, ∑ j, ∑ k, c i j k * x i * y j * z k) =
      increasingSum (fun i j k => c i j k *
        Matrix.det !![x i, y i, z i; x j, y j, z j; x k, y k, z k]) := by
  have hz (a : R) (ha : a = -a) : a = 0 := by
    have hh : (2 : R) * a = 0 := by linear_combination ha
    exact (mul_eq_zero.mp hh).resolve_left h2
  have h12 : ∀ i k, c i i k = 0 := fun i k => hz _ (hs12 i i k)
  have h23 : ∀ i j, c i j j = 0 := fun i j => hz _ (hs23 i j j)
  have h13 : ∀ i j, c i j i = 0 := by
    intro i j
    rw [hs12, h23, neg_zero]
  exact alternating_triple_sum c h12 h13 h23 hs12 hs23 x y z

end Problem355.NormDecomposition

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.TripleEnumeration ===
section

namespace OAI


noncomputable section

namespace Problem355.NormDecomposition

open scoped BigOperators

variable {ι : Type*} [LinearOrder ι]

public abbrev IncreasingTriple (ι : Type*) [LinearOrder ι] :=
  {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

public def tripleToSet (t : IncreasingTriple ι) : {s : Finset ι // s.card = 3} :=
  ⟨{t.val.1, t.val.2.1, t.val.2.2},
    Finset.card_eq_three.mpr ⟨_, _, _, ne_of_lt t.property.1,
      ne_of_lt (lt_trans t.property.1 t.property.2), ne_of_lt t.property.2, rfl⟩⟩

public def tripleFromSet (s : {s : Finset ι // s.card = 3}) : IncreasingTriple ι :=
  ⟨(s.val.orderEmbOfFin s.property 0, s.val.orderEmbOfFin s.property 1,
      s.val.orderEmbOfFin s.property 2),
    (s.val.orderEmbOfFin s.property).strictMono (by decide),
    (s.val.orderEmbOfFin s.property).strictMono (by decide)⟩

private theorem triple_vector_strictMono (t : IncreasingTriple ι) :
    StrictMono (![t.val.1, t.val.2.1, t.val.2.2] : Fin 3 → ι) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact t.property.1
  · exact t.property.2

@[simp] theorem tripleFromSet_tripleToSet (t : IncreasingTriple ι) :
    tripleFromSet (tripleToSet t) = t := by
  have h : (![t.val.1, t.val.2.1, t.val.2.2] : Fin 3 → ι) =
      (tripleToSet t).val.orderEmbOfFin (tripleToSet t).property := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      fin_cases i <;> simp [tripleToSet]
    · exact triple_vector_strictMono t
  apply Subtype.ext
  apply Prod.ext
  · exact (congrFun h 0).symm
  · apply Prod.ext
    · exact (congrFun h 1).symm
    · exact (congrFun h 2).symm

@[simp] theorem tripleToSet_tripleFromSet (s : {s : Finset ι // s.card = 3}) :
    tripleToSet (tripleFromSet s) = s := by
  apply Subtype.ext
  have h := Finset.image_orderEmbOfFin_univ s.val s.property
  simpa [tripleToSet, tripleFromSet, Fin.univ_succ] using h

public def tripleSetEquiv : IncreasingTriple ι ≃ {s : Finset ι // s.card = 3} where
  toFun := tripleToSet
  invFun := tripleFromSet
  left_inv := tripleFromSet_tripleToSet
  right_inv := tripleToSet_tripleFromSet

variable [Fintype ι]

theorem card_increasingTriple :
    Fintype.card (IncreasingTriple ι) = Nat.choose (Fintype.card ι) 3 := by
  rw [Fintype.card_congr tripleSetEquiv, Fintype.card_finset_len]

public def increasingTripleEquivFin :
    IncreasingTriple ι ≃ Fin (Nat.choose (Fintype.card ι) 3) :=
  Fintype.equivFinOfCardEq card_increasingTriple

variable {R : Type*} [CommRing R]

theorem increasingSum_eq_sum_triples (f : ι → ι → ι → R) :
    increasingSum f = ∑ t : IncreasingTriple ι, f t.val.1 t.val.2.1 t.val.2.2 := by
  unfold increasingSum
  simpa only [Finset.sum_filter, Fintype.sum_prod_type] using
    (Finset.sum_subtype
      (Finset.univ.filter (fun t : ι × ι × ι => t.1 < t.2.1 ∧ t.2.1 < t.2.2))
      (fun _ => by simp)
      (fun t : ι × ι × ι => f t.1 t.2.1 t.2.2))

theorem increasingSum_eq_sum_fin (f : ι → ι → ι → R) :
    increasingSum f = ∑ a : Fin (Nat.choose (Fintype.card ι) 3),
      let t := (increasingTripleEquivFin (ι := ι)).symm a
      f t.val.1 t.val.2.1 t.val.2.2 := by
  rw [increasingSum_eq_sum_triples]
  exact ((increasingTripleEquivFin (ι := ι)).symm.sum_comp
    (fun t : IncreasingTriple ι => f t.val.1 t.val.2.1 t.val.2.2)).symm

public def decompositionRows {X : Type*} (c : ι → ι → ι → R) (m : ι → X → R)
    (a : Fin (Nat.choose (Fintype.card ι) 3)) : Fin 3 → X → R :=
  let t := (increasingTripleEquivFin (ι := ι)).symm a
  ![fun x => c t.val.1 t.val.2.1 t.val.2.2 * m t.val.1 x,
    m t.val.2.1, m t.val.2.2]

theorem alternating_sum_eq_sum_determinants {X : Type*}
    (c : ι → ι → ι → R) (m : ι → X → R)
    (h12 : ∀ i k, c i i k = 0) (h13 : ∀ i j, c i j i = 0)
    (h23 : ∀ i j, c i j j = 0)
    (hs12 : ∀ i j k, c j i k = -c i j k)
    (hs23 : ∀ i j k, c i k j = -c i j k) (x y z : X) :
    (∑ i, ∑ j, ∑ k, c i j k * m i x * m j y * m k z) =
      ∑ a : Fin (Nat.choose (Fintype.card ι) 3),
        Matrix.det !![
          decompositionRows c m a 0 x, decompositionRows c m a 0 y,
            decompositionRows c m a 0 z;
          decompositionRows c m a 1 x, decompositionRows c m a 1 y,
            decompositionRows c m a 1 z;
          decompositionRows c m a 2 x, decompositionRows c m a 2 y,
            decompositionRows c m a 2 z] := by
  rw [alternating_triple_sum c h12 h13 h23 hs12 hs23
    (fun i => m i x) (fun i => m i y) (fun i => m i z),
    increasingSum_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro a _
  simp [decompositionRows, Matrix.det_fin_three]
  ring

end Problem355.NormDecomposition

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.NormEncoding ===
section

namespace OAI


noncomputable section

namespace Problem355.NormEncoding

open scoped BigOperators
open MvPolynomial

public abbrev Coordinate := Fin 3 × Fin heilbronnD

public def monomialExponent (i : Fin heilbronnM) : Coordinate →₀ ℕ :=
  (Monomials.heilbronnCoordinateMonomialEquiv.symm i).val

theorem monomialExponent_injective : Function.Injective monomialExponent :=
  Subtype.val_injective.comp Monomials.heilbronnCoordinateMonomialEquiv.symm.injective

variable (p : ℕ) [Fact p.Prime]

theorem monomialExponent_covers (d : (Fin 3 × Coordinate) →₀ ℕ)
    (hd : d ∈ (FiniteFieldLabels.labelNormPolynomial p).support) (j : Fin 3) :
    d.curry j ∈ Set.range monomialExponent := by
  have hdegree : (d.curry j).degree = heilbronnD := by
    rw [PolynomialCoefficients.curry_degree_eq_weight]
    change Finsupp.weight (NormHomogeneity.groupWeight j) d = heilbronnD
    have h := NormHomogeneity.normDeterminantPolynomial_isWeightedHomogeneous
      (FiniteFieldLabels.labelBasis p) j
      (MvPolynomial.mem_support_iff.mp hd)
    simpa only [FiniteFieldLabels.finrank_label] using h
  let m : Monomials.DegreeIndex Coordinate heilbronnD := ⟨d.curry j, hdegree⟩
  refine ⟨Monomials.heilbronnCoordinateMonomialEquiv m, ?_⟩
  simp [monomialExponent, m]

public def normCoefficient (i j k : Fin heilbronnM) : ZMod p :=
  PolynomialCoefficients.tensorCoeff (FiniteFieldLabels.labelNormPolynomial p)
    (monomialExponent i) (monomialExponent j) (monomialExponent k)

public def monomialValue (i : Fin heilbronnM) (x : FiniteFieldLabels.Label p) : ZMod p :=
  MvPolynomial.eval (FiniteFieldLabels.labelVector p x) (monomial (monomialExponent i) 1)

theorem normCoefficient_swap01 (i j k : Fin heilbronnM) :
    normCoefficient p j i k = -normCoefficient p i j k := by
  apply PolynomialCoefficients.tensorCoeff_swap01
  exact FiniteFieldLabels.swap_labelNormPolynomial p (by decide : (0 : Fin 3) ≠ 1)

theorem normCoefficient_swap12 (i j k : Fin heilbronnM) :
    normCoefficient p i k j = -normCoefficient p i j k := by
  apply PolynomialCoefficients.tensorCoeff_swap12
  exact FiniteFieldLabels.swap_labelNormPolynomial p (by decide : (1 : Fin 3) ≠ 2)

theorem eval_labelNormPolynomial_eq_sum (x y z : FiniteFieldLabels.Label p) :
    MvPolynomial.eval (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)
      (FiniteFieldLabels.labelNormPolynomial p) =
      ∑ i, ∑ j, ∑ k, normCoefficient p i j k * monomialValue p i x *
        monomialValue p j y * monomialValue p k z := by
  simpa [normCoefficient, PolynomialCoefficients.tensorCoeff, monomialValue] using
    PolynomialCoefficients.eval_three_group_expansion
      (FiniteFieldLabels.labelNormPolynomial p) monomialExponent monomialExponent_injective
      (monomialExponent_covers p)
      (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)

theorem two_ne_zero (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)

private theorem eq_zero_of_eq_neg {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (a : R) (ha : a = -a) : a = 0 := by
  have h : (2 : R) * a = 0 := by linear_combination ha
  exact (mul_eq_zero.mp h).resolve_left h2

theorem normCoefficient_diag01 (hp : 2 < p) (i k : Fin heilbronnM) :
    normCoefficient p i i k = 0 :=
  eq_zero_of_eq_neg (two_ne_zero p hp) _ (normCoefficient_swap01 p i i k)

theorem normCoefficient_diag12 (hp : 2 < p) (i j : Fin heilbronnM) :
    normCoefficient p i j j = 0 :=
  eq_zero_of_eq_neg (two_ne_zero p hp) _ (normCoefficient_swap12 p i j j)

theorem normCoefficient_diag02 (hp : 2 < p) (i j : Fin heilbronnM) :
    normCoefficient p i j i = 0 := by
  rw [normCoefficient_swap01, normCoefficient_diag12 p hp, neg_zero]

public def determinantIndexEquiv :
    Fin (Nat.choose (Fintype.card (Fin heilbronnM)) 3) ≃ Fin heilbronnT :=
  finCongr (by rw [Fintype.card_fin]; rfl)

public def normRowFunctions (i : Fin 3) (a : Fin heilbronnT)
    (x : FiniteFieldLabels.Label p) : ZMod p :=
  NormDecomposition.decompositionRows (normCoefficient p) (monomialValue p)
    (determinantIndexEquiv.symm a) i x

private theorem matrix_of_label_values {R X : Type*} (f : Fin 3 → X → R) (x y z : X) :
    (fun i j => f i (![x, y, z] j)) =
      !![f 0 x, f 0 y, f 0 z; f 1 x, f 1 y, f 1 z; f 2 x, f 2 y, f 2 z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sum_normRowFunctions_eq_eval (hp : 2 < p) (x y z : FiniteFieldLabels.Label p) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => normRowFunctions p i a (![x, y, z] j))) =
      MvPolynomial.eval (fun v => FiniteFieldLabels.labelVector p (![x, y, z] v.1) v.2)
        (FiniteFieldLabels.labelNormPolynomial p) := by
  have h := NormDecomposition.alternating_sum_eq_sum_determinants
    (normCoefficient p) (monomialValue p)
    (normCoefficient_diag01 p hp) (normCoefficient_diag02 p hp)
    (normCoefficient_diag12 p hp) (normCoefficient_swap01 p)
    (normCoefficient_swap12 p) x y z
  rw [← eval_labelNormPolynomial_eq_sum p x y z] at h
  rw [h]
  simp_rw [normRowFunctions, matrix_of_label_values]
  apply Fintype.sum_equiv determinantIndexEquiv.symm
  intro a
  rfl

theorem sum_normRowFunctions_ne_zero (hp : 2 < p)
    {x y z : FiniteFieldLabels.Label p} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => normRowFunctions p i a (![x, y, z] j))) ≠ 0 := by
  rw [sum_normRowFunctions_eq_eval p hp]
  exact FiniteFieldLabels.eval_labelNormPolynomial_ne_zero p hxy hxz hyz

theorem exists_norm_summands (hp : 2 < p) :
    ∃ f : Fin 3 → Fin heilbronnT → FiniteFieldLabels.Label p → ZMod p,
      ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
        (∑ a : Fin heilbronnT, Matrix.det (fun i j => f i a (![x, y, z] j))) ≠ 0 := by
  exact ⟨normRowFunctions p, fun _ _ _ hxy hxz hyz =>
    sum_normRowFunctions_ne_zero p hp hxy hxz hyz⟩

end Problem355.NormEncoding

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MainResidueSystem ===
section

namespace OAI


noncomputable section
namespace Problem355.MainResidueSystem

open FiniteFieldLabels

variable (p : ℕ) [Fact p.Prime]

public def prescribedResidue (i : Fin 3) (v : ℕ) (x : Label p) : ZMod p :=
  LabelResidues.residue heilbronnT (NormEncoding.normRowFunctions p) i v x

theorem norm_rows_separate (hp : 2 < p) (labels : Fin 3 → Label p)
    (hinj : Function.Injective labels) :
    (∑ a : Fin heilbronnT,
      Matrix.det (fun i j => NormEncoding.normRowFunctions p i a (labels j))) ≠ 0 := by
  have h01 : labels 0 ≠ labels 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hinj h)
  have h02 : labels 0 ≠ labels 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hinj h)
  have h12 : labels 1 ≠ labels 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hinj h)
  have hlabels : (![labels 0, labels 1, labels 2] : Fin 3 → Label p) = labels := by
    funext i
    fin_cases i <;> rfl
  simpa only [hlabels] using NormEncoding.sum_normRowFunctions_ne_zero p hp h01 h02 h12

theorem small_det_forces_repeated_labels (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → Label p) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) = prescribedResidue p i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : ℕ) (hh : h = B ^ heilbronnK)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod h))
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      (G : Matrix (Fin 3) (Fin 3) (ZMod h)) *
        (Matrix.map (fun i j => ∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v)
          (Int.castRingHom (ZMod h))))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  classical
  by_contra hn
  have hinj : Function.Injective labels := by
    intro i j hij
    by_contra hne
    exact hn ⟨i, j, hne, hij⟩
  have hmod := DigitEncoding.determinant_modEq_of_specialLinear h G A
    (fun i j => ∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v) hAC
  have hpoly : A.det ≡ (DigitCoefficients.determinantPolynomial heilbronnK d).eval
      (B : ℤ) [ZMOD (B : ℤ) ^ heilbronnK] := by
    suffices ∀ (length modulus : ℕ), modulus = B ^ length →
        A.det ≡ Matrix.det (fun i j => ∑ v ∈ Finset.range length,
          d i j v * (B : ℤ) ^ v) [ZMOD modulus] →
        A.det ≡ (DigitCoefficients.determinantPolynomial length d).eval
          (B : ℤ) [ZMOD (B : ℤ) ^ length] from this heilbronnK h hh hmod
    intro length modulus hmodulus hdet
    rw [DigitCoefficients.eval_determinantPolynomial]
    change A.det ≡ Matrix.det (fun i j => ∑ v ∈ Finset.range length,
      d i j v * (B : ℤ) ^ v) [ZMOD (B : ℤ) ^ length]
    simpa only [hmodulus, Nat.cast_pow] using hdet
  have hout := LabelResidues.labeled_polynomial_obstruction_of_length
    (Int.castRingHom (ZMod p)) heilbronnT heilbronnK heilbronnK_eq (B : ℤ) L (by exact_mod_cast hB) hL hbase
    (NormEncoding.normRowFunctions p) labels d hd hresidue
    (norm_rows_separate p hp labels hinj) hpoly
  apply (not_lt_of_ge hsmall)
  exact hout

public def finiteResidue (i : Fin 3) (v : Fin heilbronnK) (x : Label p) : ZMod p :=
  prescribedResidue p i v.val x

end Problem355.MainResidueSystem

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MinorInvariant ===
section

namespace OAI


namespace Problem355.UnitPivot

open Matrix

variable {R : Type*} [CommRing R]
variable {m n l : Type*}

theorem MinorsVanish.mul_left [Fintype m]
    {A : Matrix m n R} (hA : MinorsVanish A) (P : Matrix l m R) :
    MinorsVanish (P * A) := by
  intro i k j t
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    (P i b * A b j) * (P k a * A a t) =
        (P i b * P k a) * (A b j * A a t) := by ring
    _ = (P i b * P k a) * (A b t * A a j) := by rw [hA b a j t]
    _ = (P i b * A b t) * (P k a * A a j) := by ring

theorem minorsVanish_transpose_iff (A : Matrix m n R) :
    MinorsVanish A.transpose ↔ MinorsVanish A := by
  constructor <;> intro h i k j t
  · simpa only [Matrix.transpose_apply, mul_comm] using h j t i k
  · simpa only [Matrix.transpose_apply, mul_comm] using h j t i k

theorem MinorsVanish.mul_right [Fintype n]
    {A : Matrix m n R} (hA : MinorsVanish A) (Q : Matrix n l R) :
    MinorsVanish (A * Q) := by
  apply (minorsVanish_transpose_iff _).mp
  rw [Matrix.transpose_mul]
  exact ((minorsVanish_transpose_iff A).mpr hA).mul_left Q.transpose

theorem minorsVanish_unit_mul_iff [Fintype m] [DecidableEq m]
    (P : Matrix.GeneralLinearGroup m R) (A : Matrix m n R) :
    MinorsVanish ((P : Matrix m m R) * A) ↔ MinorsVanish A := by
  constructor
  · intro h
    have hh := h.mul_left (↑(P⁻¹) : Matrix m m R)
    simpa only [← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul] using hh
  · exact fun h => h.mul_left _

theorem minorsVanish_mul_unit_iff [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (Q : Matrix.GeneralLinearGroup n R) :
    MinorsVanish (A * (Q : Matrix n n R)) ↔ MinorsVanish A := by
  constructor
  · intro h
    have hh := h.mul_right (↑(Q⁻¹) : Matrix n n R)
    simpa only [Matrix.mul_assoc, Q.mul_inv, Matrix.mul_one] using hh
  · exact fun h => h.mul_right _

theorem minorsVanish_equivalent_iff [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.GeneralLinearGroup m R) (Q : Matrix.GeneralLinearGroup n R)
    (A : Matrix m n R) :
    MinorsVanish ((P : Matrix m m R) * A * (Q : Matrix n n R)) ↔
      MinorsVanish A := by
  rw [minorsVanish_mul_unit_iff, minorsVanish_unit_mul_iff]

theorem minorsVanish_diagonal_three_iff (D E : R) :
    MinorsVanish (Matrix.diagonal ![1, D, E]) ↔ D = 0 ∧ E = 0 := by
  rw [minorsVanish_iff_pivot _ 0 0 (1 : Rˣ) (by simp)]
  constructor
  · intro h
    exact ⟨by simpa using h 1 1, by simpa using h 2 2⟩
  · rintro ⟨rfl, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp

theorem minorsVanish_diagonal_prime_power_iff
    {p b e j : ℕ} (hp : p.Prime) (hbe : b ≤ e) :
    MinorsVanish (Matrix.diagonal
      ![1, ((p ^ b : ℕ) : ZMod (p ^ j)), ((p ^ e : ℕ) : ZMod (p ^ j))]) ↔
      j ≤ b := by
  rw [minorsVanish_diagonal_three_iff]
  simp only [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

theorem minorsVanish_map_of_diagonal_form_iff
    {S : Type*} [CommRing S] (f : R →+* S)
    (D E : R) (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (C : Matrix (Fin 3) (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * Matrix.diagonal ![1, D, E] *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    MinorsVanish (C.map f) ↔ f D = 0 ∧ f E = 0 := by
  have hd : (Matrix.diagonal ![1, D, E]).map f = Matrix.diagonal ![1, f D, f E] := by
    rw [Matrix.diagonal_map (map_zero f)]
    congr 1
    funext i
    fin_cases i <;> simp
  have hmap : C.map f =
      (Matrix.GeneralLinearGroup.map f P : Matrix (Fin 3) (Fin 3) S) *
        Matrix.diagonal ![1, f D, f E] *
        (Matrix.GeneralLinearGroup.map f Q : Matrix (Fin 3) (Fin 3) S) := by
    rw [hC, Matrix.map_mul, Matrix.map_mul]
    rw [hd]
    rfl
  rw [hmap, minorsVanish_equivalent_iff, minorsVanish_diagonal_three_iff]

theorem minorsVanish_reduce_prime_power_iff
    {p k b e j : ℕ} (hp : p.Prime) (hbe : b ≤ e) (hjk : j ≤ k)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
        ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) :
    MinorsVanish (C.map (ZMod.castHom (Nat.pow_dvd_pow p hjk) (ZMod (p ^ j)))) ↔
      j ≤ b := by
  rw [minorsVanish_map_of_diagonal_form_iff _ _ _ P Q C hC]
  simp only [map_natCast, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

theorem smaller_exponent_eq_of_diagonal_forms
    {p k b₁ e₁ b₂ e₂ : ℕ} (hp : p.Prime)
    (hbe₁ : b₁ ≤ e₁) (he₁ : e₁ ≤ k) (hbe₂ : b₂ ≤ e₂) (he₂ : e₂ ≤ k)
    (P₁ Q₁ P₂ Q₂ : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC₁ : C = (P₁ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b₁ : ℕ) : ZMod (p ^ k)),
        ((p ^ e₁ : ℕ) : ZMod (p ^ k))] *
      (Q₁ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))))
    (hC₂ : C = (P₂ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      Matrix.diagonal ![1, ((p ^ b₂ : ℕ) : ZMod (p ^ k)),
        ((p ^ e₂ : ℕ) : ZMod (p ^ k))] *
      (Q₂ : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) : b₁ = b₂ := by
  apply Nat.le_antisymm
  · exact (minorsVanish_reduce_prime_power_iff hp hbe₂ (hbe₁.trans he₁)
      P₂ Q₂ C hC₂).mp
      ((minorsVanish_reduce_prime_power_iff hp hbe₁ (hbe₁.trans he₁)
        P₁ Q₁ C hC₁).mpr le_rfl)
  · exact (minorsVanish_reduce_prime_power_iff hp hbe₁ (hbe₂.trans he₂)
      P₁ Q₁ C hC₁).mp
      ((minorsVanish_reduce_prime_power_iff hp hbe₂ (hbe₂.trans he₂)
        P₂ Q₂ C hC₂).mpr le_rfl)

end Problem355.UnitPivot

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.RepeatedLabels ===
section

namespace OAI

namespace Problem355.Sampling

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_repeated_labels_le (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) ≤ 3 * (Fintype.card α : ℝ) ^ 2 * M := by
  have hpoint (a b c : α) : f a b c ≤
      (if a = b then M else 0) + (if a = c then M else 0) +
        (if b = c then M else 0) := by
    have hf := hbound a b c
    by_cases hab : a = b
    · simp only [if_pos hab]
      split_ifs <;> linarith
    by_cases hac : a = c
    · simp only [if_neg hab, if_pos hac, zero_add]
      split_ifs <;> linarith
    by_cases hbc : b = c
    · simp only [if_neg hab, if_neg hac, if_pos hbc, zero_add]
      exact hf
    simp only [if_neg hab, if_neg hac, if_neg hbc, add_zero,
      hzero a b c hab hac hbc, le_refl]
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        ∑ a : α, ∑ b : α, ∑ c : α,
          ((if a = b then M else 0) + (if a = c then M else 0) +
            (if b = c then M else 0)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.sum_le_sum fun c hc => hpoint a b c
    _ = 3 * (Fintype.card α : ℝ) ^ 2 * M := by
      simp only [Finset.sum_add_distrib]
      simp
      ring

theorem average_repeated_labels_le [Nonempty α]
    (f : α → α → α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ a b c, f a b c ≤ M)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0) :
    (∑ a, ∑ b, ∑ c, f a b c) / (Fintype.card α : ℝ) ^ 3 ≤
      3 * M / (Fintype.card α : ℝ) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    (∑ a, ∑ b, ∑ c, f a b c) ≤
        3 * (Fintype.card α : ℝ) ^ 2 * M :=
      sum_repeated_labels_le f M hM hbound hzero
    _ = 3 * M / (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 3 := by
      field_simp

theorem card_repeated_labels_le :
    (Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card ≤
        3 * Fintype.card α ^ 2 := by
  have h := sum_repeated_labels_le
    (fun a b c : α => if a = b ∨ a = c ∨ b = c then (1 : ℝ) else 0)
    1 (by norm_num)
    (by intro a b c; split_ifs <;> norm_num)
    (by intro a b c hab hac hbc; simp [hab, hac, hbc])
  have hid : ((Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) =
      ∑ a : α, ∑ b : α, ∑ c : α,
        if a = b ∨ a = c ∨ b = c then (1 : ℝ) else 0 := by
    rw [← Finset.sum_boole]
    simp only [Fintype.sum_prod_type]
  rw [← hid] at h
  norm_num only [mul_one] at h
  exact_mod_cast h

theorem repeated_labels_probability_le [Nonempty α] :
    ((Finset.univ.filter fun t : α × α × α =>
      t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) /
        (Fintype.card α : ℝ) ^ 3 ≤ 3 / (Fintype.card α : ℝ) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ (pow_pos hcard 3)).2
  calc
    ((Finset.univ.filter fun t : α × α × α =>
        t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2).card : ℝ) ≤
        3 * (Fintype.card α : ℝ) ^ 2 := by
      exact_mod_cast (card_repeated_labels_le (α := α))
    _ = 3 / (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ 3 := by
      field_simp

theorem conditional_collision_moment_le [Nonempty α]
    {Ω : Type*} [Fintype Ω]
    (weight D : α → α → α → Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ M) :
    (∑ a, ∑ b, ∑ c, ∑ ω,
      weight a b c ω *
        (if a = b ∨ a = c ∨ b = c then D a b c ω else 0)) /
          (Fintype.card α : ℝ) ^ 3 ≤ 3 * M / (Fintype.card α : ℝ) := by
  apply average_repeated_labels_le _ M hM
  · intro a b c
    by_cases h : a = b ∨ a = c ∨ b = c
    · simpa only [if_pos h] using hmoment a b c
    · simpa only [if_neg h, mul_zero, Finset.sum_const_zero] using hM
  · intro a b c hab hac hbc
    simp [hab, hac, hbc]

end Problem355.Sampling

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ConditionalSmith ===
section

namespace OAI


namespace Problem355.ConditionalMatrix

open scoped BigOperators

theorem arrayMatrix_map {X : Type*} {B k j : ℕ} (hjk : j ≤ k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (f : Fin 3 → Fin 3 → Fin k → X) :
    (arrayMatrix digit f k).map (ZMod.castHom (Nat.pow_dvd_pow B hjk) (ZMod (B ^ j))) =
      arrayMatrix digit f j := by
  ext a c
  simp only [Matrix.map_apply, arrayMatrix, map_natCast]

theorem array_moment_le_two_of_diagonal {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (b e : (Fin 3 → Fin 3 → Fin k → X) → ℕ)
    (hbe : ∀ f, b f ≤ e f) (hek : ∀ f, e f ≤ k)
    (P Q : (Fin 3 → Fin 3 → Fin k → X) →
      Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hdiag : ∀ f, arrayMatrix digit f k =
      (P f : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
        Matrix.diagonal ![1, ((B ^ b f : ℕ) : ZMod (B ^ k)),
          ((B ^ e f : ℕ) : ZMod (B ^ k))] *
      (Q f : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) * (B : ℝ) ^ b f) ≤ 2 := by
  apply array_moment_le_two hB hk digit hinj hpos b
    (fun f => (hbe f).trans (hek f)) _ hsmall
  intro j hjpos hj f hbf
  have h := (UnitPivot.minorsVanish_reduce_prime_power_iff hB (hbe f) hj
    (P f) (Q f) (arrayMatrix digit f k) (hdiag f)).mpr hbf
  simpa only [arrayMatrix_map hj] using h

theorem collision_moment_le_six_div {Λ X : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Λ → Λ → Λ → Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a b c i l v, Function.Injective (digit a b c i l v))
    (hpos : ∀ a b c i l v x, 0 < (digit a b c i l v x).val)
    (val : Λ → Λ → Λ → (Fin 3 → Fin 3 → Fin k → X) → ℕ)
    (hval : ∀ a b c f, val a b c f ≤ k)
    (hminor : ∀ a b c j, 1 ≤ j → j ≤ k → ∀ f, j ≤ val a b c f →
      UnitPivot.MinorsVanish (arrayMatrix (digit a b c) f j))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, ∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (if a = b ∨ a = c ∨ b = c then (B : ℝ) ^ val a b c f else 0)) /
          (Fintype.card Λ : ℝ) ^ 3 ≤ 6 / (Fintype.card Λ : ℝ) := by
  have h := Sampling.conditional_collision_moment_le
    (α := Λ) (Ω := Fin 3 → Fin 3 → Fin k → X)
    (fun _ _ _ _ => 1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ))
    (fun a b c f => (B : ℝ) ^ val a b c f) 2 (by norm_num)
    (fun a b c => array_moment_le_two hB hk (digit a b c) (hinj a b c)
      (hpos a b c) (val a b c) (hval a b c) (hminor a b c) hsmall)
  norm_num only [show (3 : ℝ) * 2 = 6 by norm_num] at h
  exact h

end Problem355.ConditionalMatrix

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZModAnnihilator ===
section

namespace OAI


namespace Problem355

theorem zmod_card_mul_eq_zero (m d : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // (d : ZMod m) * x = 0} = Nat.gcd m d := by
  simpa only [Nat.card_zmod, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply,
    nsmul_eq_mul] using IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) d

theorem zmod_card_mul_eq_zero_of_dvd (m d : ℕ) [NeZero m] (hd : d ∣ m) :
    Nat.card {x : ZMod m // (d : ZMod m) * x = 0} = d := by
  rw [zmod_card_mul_eq_zero, Nat.gcd_eq_right hd]

theorem zmod_card_pow_mul_eq_zero (B k e : ℕ) [NeZero B] (he : e ≤ k) :
    Nat.card {x : ZMod (B ^ k) // (B ^ e : ZMod (B ^ k)) * x = 0} = B ^ e := by
  simpa only [Nat.cast_pow] using
    zmod_card_mul_eq_zero_of_dvd (B ^ k) (B ^ e) (pow_dvd_pow B he)

public def matrixFixedDiagonalEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (d : ι → R) :
    {A : Matrix ι ι R // A * Matrix.diagonal d = Matrix.diagonal d} ≃
      (ι → (j : ι) → {x : R // x * d j = 0}) where
  toFun A i j := ⟨(A.1 - 1) i j, by
    have hzero : (A.1 - 1) * Matrix.diagonal d = 0 := by
      rw [Matrix.sub_mul, A.2, Matrix.one_mul, sub_self]
    simpa only [Matrix.mul_diagonal, Matrix.zero_apply] using
      congrArg (fun M : Matrix ι ι R => M i j) hzero⟩
  invFun f := ⟨(Matrix.of (fun i j => (f i j).1)) + 1, by
    have hzero : (Matrix.of (fun i j => (f i j).1)) * Matrix.diagonal d = 0 := by
      ext i j
      simpa only [Matrix.mul_diagonal, Matrix.zero_apply, Matrix.of_apply] using (f i j).2
    rw [Matrix.add_mul, hzero, Matrix.one_mul, zero_add]⟩
  left_inv A := by
    apply Subtype.ext
    exact sub_add_cancel A.1 1
  right_inv f := by
    funext i j
    apply Subtype.ext
    change ((Matrix.of (fun i j => (f i j).1)) + 1 - 1) i j = (f i j).1
    rw [add_sub_cancel_right]
    rfl

theorem card_matrix_fixed_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) [NeZero m] (d : ι → ℕ) :
    Nat.card {A : Matrix ι ι (ZMod m) //
      A * Matrix.diagonal (fun j => (d j : ZMod m)) =
        Matrix.diagonal (fun j => (d j : ZMod m))} =
      (∏ j, Nat.gcd m (d j)) ^ Fintype.card ι := by
  rw [Nat.card_congr (matrixFixedDiagonalEquiv (fun j => (d j : ZMod m)))]
  rw [Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simpa only [mul_comm] using zmod_card_mul_eq_zero m (d j)

theorem card_matrix_fixed_diagonal_three (m D E : ℕ) [NeZero m]
    (hD : D ∣ m) (hE : E ∣ m) :
    Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod m) //
      A * Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] =
        Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)]} = D ^ 3 * E ^ 3 := by
  have hv : (fun j : Fin 3 => (![1, D, E] j : ZMod m)) =
      ![1, (D : ZMod m), (E : ZMod m)] := by
    funext j
    fin_cases j <;> simp
  have hc := card_matrix_fixed_diagonal (ι := Fin 3) m ![1, D, E]
  rw [hv] at hc
  simpa [Fin.prod_univ_succ, Nat.gcd_eq_right hD, Nat.gcd_eq_right hE,
    mul_pow] using hc

theorem card_unit_matrix_fixed_diagonal_three_le (m D E : ℕ) [NeZero m]
    (hD : D ∣ m) (hE : E ∣ m) :
    Nat.card {A : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ //
      (A : Matrix (Fin 3) (Fin 3) (ZMod m)) *
          Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] =
        Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)]} ≤ D ^ 3 * E ^ 3 := by
  rw [← card_matrix_fixed_diagonal_three m D E hD hE]
  apply Nat.card_le_card_of_injective (fun A => ⟨(A.1 : Matrix _ _ _), A.2⟩)
  intro A B h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

end Problem355

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DiagonalDetImage ===
section

namespace OAI


noncomputable section

namespace Problem355.DiagonalDetImage

open Matrix

variable {R : Type*} [CommRing R]

public def diagonalThree (D E : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, D, E]

public def finalDiagonalUnit (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, 1, (u : R)]) (by
    simp [Matrix.det_diagonal, Fin.prod_univ_succ])

@[simp] theorem finalDiagonalUnit_val (u : Rˣ) :
    (finalDiagonalUnit u : Matrix (Fin 3) (Fin 3) R) =
      Matrix.diagonal ![1, 1, (u : R)] := by
  simp [finalDiagonalUnit]

@[simp] theorem finalDiagonalUnit_det (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (finalDiagonalUnit u) = u := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.det, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem finalDiagonalUnit_fixes (D E : R) (u : Rˣ)
    (hu : ((u : R) - 1) * E = 0) :
    (finalDiagonalUnit u : Matrix (Fin 3) (Fin 3) R) * diagonalThree D E =
      diagonalThree D E := by
  have huE : (u : R) * E = E := by
    simpa [sub_mul, sub_eq_zero] using hu
  rw [finalDiagonalUnit_val, diagonalThree, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [huE]

public def determinantValues (D E : R) : Set Rˣ :=
  {u | ∃ g : Matrix.GeneralLinearGroup (Fin 3) R,
    (g : Matrix (Fin 3) (Fin 3) R) * diagonalThree D E = diagonalThree D E ∧
      Matrix.GeneralLinearGroup.det g = u}

theorem mem_determinantValues (D E : R) (u : Rˣ)
    (hu : ((u : R) - 1) * E = 0) : u ∈ determinantValues D E :=
  ⟨finalDiagonalUnit u, finalDiagonalUnit_fixes D E u hu, finalDiagonalUnit_det u⟩

theorem card_determinantValues_lower [Fintype R] (D E : R) :
    Nat.card {u : Rˣ // ((u : R) - 1) * E = 0} ≤
      Nat.card (determinantValues D E) := by
  classical
  apply Nat.card_le_card_of_injective
    (fun u => (⟨u.val, mem_determinantValues D E u.val u.property⟩ : determinantValues D E))
  intro u v h
  apply Subtype.ext
  exact congrArg (fun w : determinantValues D E => w.val) h

public def annihilatorEquivCongruenceUnits (E : R)
    (hunit : ∀ x : R, x * E = 0 → IsUnit (1 + x)) :
    {x : R // x * E = 0} ≃ {u : Rˣ // ((u : R) - 1) * E = 0} where
  toFun x := ⟨(hunit x.val x.property).unit, by
    rw [IsUnit.unit_spec]
    simpa using x.property⟩
  invFun u := ⟨(u.val : R) - 1, u.property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [IsUnit.unit_spec, add_sub_cancel_left]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    simp only [IsUnit.unit_spec]
    ring

theorem isUnit_one_add_of_annihilates_prime_power
    {p k e : ℕ} (hp : p.Prime) (he : e < k)
    (x : ZMod (p ^ k)) (hx : x * (p ^ e : ℕ) = 0) :
    IsUnit (1 + x) := by
  have hp0 : 0 < p := hp.pos
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le e) he
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcast : ((x.val * p ^ e : ℕ) : ZMod (p ^ k)) = 0 := by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hx
  have hd : p ^ k ∣ x.val * p ^ e :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hd' : p ^ (k - e) ∣ x.val := by
    apply Nat.dvd_of_mul_dvd_mul_right (pow_pos hp0 e)
    simpa only [← pow_add, Nat.sub_add_cancel he.le] using hd
  have hpval : p ∣ x.val :=
    (dvd_pow_self p (by omega : k - e ≠ 0)).trans hd'
  have hpnot : ¬ p ∣ 1 + x.val := by
    intro h
    have hpone : p ∣ 1 := (Nat.dvd_add_iff_left hpval).mpr h
    exact hp.not_dvd_one hpone
  have hu : IsUnit ((1 + x.val : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hpnot
  simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using hu

theorem card_congruenceUnits_eq_annihilator
    {p k e : ℕ} (hp : p.Prime) (he : e < k) :
    Nat.card {u : (ZMod (p ^ k))ˣ //
      ((u : ZMod (p ^ k)) - 1) * (p ^ e : ℕ) = 0} =
    Nat.card {x : ZMod (p ^ k) // x * (p ^ e : ℕ) = 0} := by
  exact (Nat.card_congr (annihilatorEquivCongruenceUnits ((p ^ e : ℕ) : ZMod (p ^ k))
    (isUnit_one_add_of_annihilates_prime_power hp he))).symm

theorem card_congruenceUnits_prime_power
    {p k e : ℕ} (hp : p.Prime) (he : e < k) :
    Nat.card {u : (ZMod (p ^ k))ˣ //
      ((u : ZMod (p ^ k)) - 1) * (p ^ e : ℕ) = 0} = p ^ e := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [card_congruenceUnits_eq_annihilator hp he]
  simpa only [Nat.cast_pow, mul_comm] using
    Problem355.zmod_card_pow_mul_eq_zero p k e he.le

theorem determinantValues_zero (D : R) :
    determinantValues D 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  exact mem_determinantValues D 0 u (by simp)

theorem card_determinantValues_prime_power_zero
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (D : ZMod (p ^ k)) :
    Nat.card (determinantValues D ((p ^ k : ℕ) : ZMod (p ^ k))) =
      p ^ (k - 1) * (p - 1) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simp only [ZMod.natCast_self, determinantValues_zero]
  rw [Nat.card_congr (Equiv.Set.univ _)]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hk]

theorem card_determinantValues_prime_power_lower
    {p k e : ℕ} (hp : p.Prime) (he : e < k) (D : ZMod (p ^ k)) :
    p ^ e ≤ Nat.card (determinantValues D ((p ^ e : ℕ) : ZMod (p ^ k))) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simpa only [card_congruenceUnits_prime_power hp he] using
    card_determinantValues_lower D ((p ^ e : ℕ) : ZMod (p ^ k))

theorem card_determinantValues_ratio
    {p k e : ℕ} (hp : p.Prime) (he : e ≤ k) (D : ZMod (p ^ k)) :
    p ^ e * Nat.card (ZMod (p ^ k))ˣ ≤
      p ^ k * Nat.card (determinantValues D ((p ^ e : ℕ) : ZMod (p ^ k))) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases he.eq_or_lt with rfl | he
  · simp only [ZMod.natCast_self, determinantValues_zero]
    rw [Nat.card_congr (Equiv.Set.univ _)]
  · have h1 := card_determinantValues_prime_power_lower hp he D
    have h2 : Nat.card (ZMod (p ^ k))ˣ ≤ p ^ k := by
      simpa only [Nat.card_zmod] using
        Nat.card_le_card_of_injective
          (fun u : (ZMod (p ^ k))ˣ => (u : ZMod (p ^ k))) Units.val_injective
    exact (Nat.mul_le_mul_left (p ^ e) h2).trans
      (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (p ^ k) h1)

theorem determinantValues_eq_stabilizer_map (D E : R) :
    determinantValues D E =
      ((MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R)
        (diagonalThree D E)).map Matrix.GeneralLinearGroup.det : Set Rˣ) := by
  ext u
  simp only [determinantValues, Set.mem_ofPred_eq, SetLike.mem_coe,
    Subgroup.mem_map, MulAction.mem_stabilizer_iff]
  rfl

theorem determinant_mem_of_diagonal_form
    (D E : R) (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (C : Matrix (Fin 3) (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonalThree D E *
      (Q : Matrix (Fin 3) (Fin 3) R))
    (u : Rˣ) (hu : u ∈ determinantValues D E) :
    u ∈ (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R) C).map
      Matrix.GeneralLinearGroup.det := by
  rcases hu with ⟨g, hg, hdet⟩
  apply Subgroup.mem_map.mpr
  refine ⟨P * g * P⁻¹, ?_, ?_⟩
  · apply MulAction.mem_stabilizer_iff.mpr
    change (↑(P * g * P⁻¹) : Matrix (Fin 3) (Fin 3) R) * C = C
    rw [hC]
    simp only [Units.val_mul]
    calc
      ((P : Matrix (Fin 3) (Fin 3) R) * ↑g * ↑(P⁻¹)) *
          (↑P * diagonalThree D E * ↑Q) =
          (P : Matrix (Fin 3) (Fin 3) R) *
            (↑g * diagonalThree D E) * ↑Q := by
        have hc : (↑(P⁻¹) : Matrix (Fin 3) (Fin 3) R) *
            ((↑P : Matrix (Fin 3) (Fin 3) R) * (diagonalThree D E * (Q : Matrix (Fin 3) (Fin 3) R))) =
            diagonalThree D E * (Q : Matrix (Fin 3) (Fin 3) R) := by
          rw [← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]
        simpa only [Matrix.mul_assoc] using
          congrArg (fun M : Matrix (Fin 3) (Fin 3) R =>
            (P : Matrix (Fin 3) (Fin 3) R) * ((g : Matrix (Fin 3) (Fin 3) R) * M)) hc
      _ = _ := by rw [hg]
  · simp only [map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel, one_mul, hdet]

theorem card_stabilizer_det_image_ratio_of_diagonal_form
    {p k e : ℕ} (hp : p.Prime) (he : e ≤ k)
    (D : ZMod (p ^ k))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) *
      diagonalThree D ((p ^ e : ℕ) : ZMod (p ^ k)) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))) :
    p ^ e * Nat.card (ZMod (p ^ k))ˣ ≤
      p ^ k * Nat.card
        ((MulAction.stabilizer
          (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) C).map
            Matrix.GeneralLinearGroup.det) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply (card_determinantValues_ratio hp he D).trans
  apply Nat.mul_le_mul_left
  apply Nat.card_le_card_of_injective
    (fun u : determinantValues D ((p ^ e : ℕ) : ZMod (p ^ k)) =>
      (⟨u.val, determinant_mem_of_diagonal_form D _ P Q C hC u.val u.property⟩ :
        (MulAction.stabilizer
          (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) C).map
            Matrix.GeneralLinearGroup.det))
  intro u v h
  apply Subtype.ext
  exact congrArg (fun w :
    ((MulAction.stabilizer
      (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) C).map
        Matrix.GeneralLinearGroup.det) => w.val) h

end Problem355.DiagonalDetImage

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.OrbitCardinality ===
section

namespace OAI


namespace Problem355.OrbitCardinality

variable {G U X : Type*} [Group G] [Group U] [MulAction G X]

theorem relIndex_mul_index_comm (H N : Subgroup G) :
    H.relIndex N * N.index = H.index * N.relIndex H := by
  calc
    H.relIndex N * N.index = (H ⊓ N).index := by
      rw [← Subgroup.inf_relIndex_right H N]
      exact Subgroup.relIndex_mul_index inf_le_right
    _ = N.relIndex H * H.index := by
      rw [← Subgroup.inf_relIndex_left H N]
      exact (Subgroup.relIndex_mul_index inf_le_left).symm
    _ = H.index * N.relIndex H := Nat.mul_comm _ _

theorem stabilizer_subgroup (N : Subgroup G) (x : X) :
    (MulAction.stabilizer G x).subgroupOf N = MulAction.stabilizer N x := by
  ext g
  rfl

theorem kernel_orbit_card_mul_card (f : G →* U) (hf : Function.Surjective f) (x : X) :
    Nat.card (MulAction.orbit f.ker x) * Nat.card U =
      Nat.card (MulAction.orbit G x) * Nat.card ((MulAction.stabilizer G x).map f) := by
  have h := relIndex_mul_index_comm (MulAction.stabilizer G x) f.ker
  rw [Subgroup.relIndex, stabilizer_subgroup, MulAction.index_stabilizer,
    Subgroup.index_ker, f.range_eq_top_of_surjective hf,
    Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup U) ≃* U).toEquiv,
    MulAction.index_stabilizer, Subgroup.relIndex_ker] at h
  exact h

public def orbitFiberEquivStabilizer (x : X) (g : G) :
    {a : G // a • x = g • x} ≃ MulAction.stabilizer G x where
  toFun a := ⟨g⁻¹ * a.1, by
    change (g⁻¹ * a.1) • x = x
    rw [mul_smul, a.2, inv_smul_smul]⟩
  invFun a := ⟨g * a.1, by
    rw [mul_smul, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    simp
  right_inv a := by
    apply Subtype.ext
    simp

theorem card_orbit_fiber (x y : X) (hy : y ∈ MulAction.orbit G x) :
    Nat.card {g : G // g • x = y} = Nat.card (MulAction.stabilizer G x) := by
  obtain ⟨g, rfl⟩ := hy
  exact Nat.card_congr (orbitFiberEquivStabilizer x g)

theorem orbit_card_mul_stabilizer_card (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
      Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)

theorem orbit_bound_of_cardinal_estimates
    {o small total stab image u h D E c : ℝ}
    (ho : 0 ≤ o) (hu : 0 < u) (hh : 0 < h) (hD : 0 < D) (hE : 0 < E)
    (horbit : o * stab = total) (hkernel : small * u = o * image)
    (htotal : c * h ^ 9 ≤ total) (hstab : stab ≤ D ^ 3 * E ^ 3)
    (himage : E * u ≤ h * image) :
    c * h ^ 8 / (D ^ 3 * E ^ 2) ≤ small := by
  have hmul : (c * h ^ 8) * (h * E * u) ≤
      (small * (D ^ 3 * E ^ 2)) * (h * E * u) := by
    calc
      (c * h ^ 8) * (h * E * u) = c * h ^ 9 * (E * u) := by ring
      _ ≤ total * (E * u) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = o * stab * (E * u) := by rw [horbit]
      _ ≤ o * (D ^ 3 * E ^ 3) * (E * u) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hstab ho
        · positivity
      _ ≤ o * (D ^ 3 * E ^ 3) * (h * image) :=
        mul_le_mul_of_nonneg_left himage (by positivity)
      _ = (o * image) * (D ^ 3 * E ^ 3) * h := by ring
      _ = (small * u) * (D ^ 3 * E ^ 3) * h := by rw [hkernel]
      _ = (small * (D ^ 3 * E ^ 2)) * (h * E * u) := by ring
  apply (div_le_iff₀ (show 0 < D ^ 3 * E ^ 2 by positivity)).2
  exact le_of_mul_le_mul_right hmul (by positivity)

theorem kernel_orbit_bound [Finite G] [Finite U]
    (f : G →* U) (hf : Function.Surjective f) (x : X)
    {h D E c : ℝ} (hh : 0 < h) (hD : 0 < D) (hE : 0 < E)
    (htotal : c * h ^ 9 ≤ (Nat.card G : ℝ))
    (hstab : (Nat.card (MulAction.stabilizer G x) : ℝ) ≤ D ^ 3 * E ^ 3)
    (himage : E * (Nat.card U : ℝ) ≤
      h * (Nat.card ((MulAction.stabilizer G x).map f) : ℝ)) :
    c * h ^ 8 / (D ^ 3 * E ^ 2) ≤ (Nat.card (MulAction.orbit f.ker x) : ℝ) := by
  have hu : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos (α := U)
  have horbit : (Nat.card (MulAction.orbit G x) : ℝ) *
      Nat.card (MulAction.stabilizer G x) = Nat.card G := by
    exact_mod_cast orbit_card_mul_stabilizer_card (G := G) x
  have hkernel : (Nat.card (MulAction.orbit f.ker x) : ℝ) * Nat.card U =
      (Nat.card (MulAction.orbit G x) : ℝ) *
        Nat.card ((MulAction.stabilizer G x).map f) := by
    exact_mod_cast kernel_orbit_card_mul_card f hf x
  exact orbit_bound_of_cardinal_estimates (Nat.cast_nonneg _) hu hh hD hE
    horbit hkernel htotal hstab himage

end Problem355.OrbitCardinality

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimePowerGL ===
section

namespace OAI


namespace Problem355.PrimePowerGL

open Matrix

theorem map_GL_surjective {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n) f) := by
  classical
  intro A
  choose B hB using fun i j => hf (A i j)
  have hmap : Matrix.map (Matrix.of B) f = (A : Matrix n n S) := by
    ext i j
    exact hB i j
  have hdet : IsUnit (Matrix.det (Matrix.of B)) := hu _ (by
    rw [RingHom.map_det]
    change IsUnit (Matrix.det (Matrix.map (Matrix.of B) f))
    rw [hmap]
    exact A.det.isUnit)
  let U : GL n R := Matrix.GeneralLinearGroup.mk'' (Matrix.of B) hdet
  refine ⟨U, ?_⟩
  apply Units.ext
  exact hmap

theorem prime_power_reflects_units (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) :
    IsUnit (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p) x) ↔
      IsUnit x := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp0⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]
  rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hk]

theorem prime_power_GL_surjective (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := n)
      (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p))) := by
  apply map_GL_surjective
  · exact ZMod.castHom_surjective _
  · intro x hx
    exact (prime_power_reflects_units p k hp hk x).mp hx

public noncomputable def fiberEquivKer {R S : Type*} [AddGroup R] [AddGroup S]
    (f : R →+ S) (hf : Function.Surjective f) (y : S) :
    {x : R // f x = y} ≃ f.ker := by
  classical
  let r := Classical.choose (hf y)
  have hr : f r = y := Classical.choose_spec (hf y)
  refine
    { toFun := fun x => ⟨x.1 - r, ?_⟩
      invFun := fun x => ⟨x.1 + r, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change f (x.1 - r) = 0
    simp [map_sub, x.2, hr]
  · have hx : f x.1 = 0 := x.2
    simp [map_add, hx, hr]
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

public noncomputable def unitsEquivSigmaFiber {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Rˣ ≃ Σ y : Sˣ, {x : R // f x = (y : S)} where
  toFun x := ⟨Units.map f.toMonoidHom x, ⟨x, rfl⟩⟩
  invFun x := (hu x.2.1 (by rw [x.2.2]; exact x.1.isUnit)).unit
  left_inv x := by apply Units.ext; simp
  right_inv x := by
    rcases x with ⟨y, x, hx⟩
    apply Sigma.ext
    · apply Units.ext
      simp [hx]
    · apply (Subtype.heq_iff_coe_eq (fun z => by simp [hx])).mpr
      simp

theorem card_units_of_surjective {R S : Type*} [Ring R] [Ring S]
    [Fintype R] [Fintype S] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Nat.card Rˣ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
  classical
  let : Fintype Sˣ := Fintype.ofFinite _
  calc
    Nat.card Rˣ = ∑ y : Sˣ, Nat.card {x : R // f x = (y : S)} := by
      rw [Nat.card_congr (unitsEquivSigmaFiber f hu), Nat.card_sigma]
    _ = ∑ _ : Sˣ, Nat.card f.toAddMonoidHom.ker := by
      apply Finset.sum_congr rfl
      intro y hy
      exact Nat.card_congr (fiberEquivKer f.toAddMonoidHom hf y)
    _ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
      simp [Nat.card_eq_fintype_card]

public noncomputable def matrixKernelEquiv {R S n : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq n] (f : R →+* S) :
    (f.mapMatrix (m := n)).toAddMonoidHom.ker ≃
      (n → n → f.toAddMonoidHom.ker) where
  toFun A i j := ⟨A.1 i j, by
    have hA : f.mapMatrix A.1 = 0 := A.2
    exact congrFun (congrFun hA i) j⟩
  invFun A := ⟨fun i j => (A i j).1, by
    ext i j
    exact (A i j).2⟩
  left_inv A := by rfl
  right_inv A := by rfl

theorem card_matrix_kernel {R S n : Type*} [Ring R] [Ring S]
    [Fintype n] [DecidableEq n] (f : R →+* S) :
    Nat.card (f.mapMatrix (m := n)).toAddMonoidHom.ker =
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n * Fintype.card n) := by
  rw [Nat.card_congr (matrixKernelEquiv f), Nat.card_fun, Nat.card_fun,
    ← pow_mul, Nat.card_eq_fintype_card (α := n)]

theorem card_GL_of_surjective {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] [Fintype n] [DecidableEq n] (f : R →+* S)
    (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Nat.card (GL n R) = Nat.card (GL n S) *
      Nat.card f.toAddMonoidHom.ker ^ (Fintype.card n * Fintype.card n) := by
  have hfM : Function.Surjective (f.mapMatrix (m := n)) := by
    intro A
    choose B hB using fun i j => hf (A i j)
    exact ⟨B, by ext i j; exact hB i j⟩
  have huM : ∀ A : Matrix n n R, IsUnit (f.mapMatrix A) → IsUnit A := by
    intro A hA
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    apply hu
    rwa [RingHom.map_det]
  change Nat.card (Matrix n n R)ˣ = _
  rw [card_units_of_surjective (f.mapMatrix) hfM huM, card_matrix_kernel]

theorem card_prime_power_kernel (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk))
      (ZMod p)).toAddMonoidHom.ker = p ^ (k - 1) := by
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  have hf : Function.Surjective f := ZMod.castHom_surjective _
  have hrange : f.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr hf
  have h := f.toAddMonoidHom.ker.card_mul_index
  rw [AddSubgroup.index_ker, hrange] at h
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h
  simp only [Nat.card_zmod] at h
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  calc
    Nat.card f.toAddMonoidHom.ker * p = p ^ k := h
    _ = p ^ (k - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega

theorem card_GL_prime_power (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (n : Type*) [Fintype n] [DecidableEq n] :
    Nat.card (GL n (ZMod (p ^ k))) =
      Nat.card (GL n (ZMod p)) * p ^ ((k - 1) * (Fintype.card n * Fintype.card n)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  rw [card_GL_of_surjective f (ZMod.castHom_surjective _) (fun x hx =>
    (prime_power_reflects_units p k hp hk x).mp hx)]
  rw [card_prime_power_kernel p k hp hk, ← pow_mul]

theorem card_GL_three_field (F : Type*) [Field F] [Fintype F] :
    Nat.card (GL (Fin 3) F) =
      (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 3 - Fintype.card F) *
        (Fintype.card F ^ 3 - Fintype.card F ^ 2) := by
  simp [Matrix.card_GL_field, Fin.prod_univ_succ, mul_assoc]

theorem card_GL_three_field_lower (F : Type*) [Field F] [Fintype F] :
    (21 / 64 : ℝ) * (Fintype.card F : ℝ) ^ 9 ≤
      (Nat.card (GL (Fin 3) F) : ℝ) := by
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  have h1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq0
  have hq3 : q ≤ q ^ 3 := Nat.le_pow (by norm_num)
  have hq23 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq0 (by norm_num)
  rw [card_GL_three_field]
  change (21 / 64 : ℝ) * (q : ℝ) ^ 9 ≤
    (((q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) : ℕ) : ℝ)
  push_cast [Nat.cast_sub h1, Nat.cast_sub hq3, Nat.cast_sub hq23]
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hpow2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hpow3 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by
    nlinarith [mul_le_mul hpow2 hqr (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)]
  have ha : (7 / 8 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - 1 := by nlinarith
  have hb : (3 / 4 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - q := by
    nlinarith [mul_le_mul_of_nonneg_right hpow2 hqnonneg]
  have hc : (1 / 2 : ℝ) * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 - (q : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hqr (sq_nonneg (q : ℝ))]
  calc
    (21 / 64 : ℝ) * (q : ℝ) ^ 9 =
      ((7 / 8 : ℝ) * (q : ℝ) ^ 3) * ((3 / 4 : ℝ) * (q : ℝ) ^ 3) *
        ((1 / 2 : ℝ) * (q : ℝ) ^ 3) := by ring
    _ ≤ ((q : ℝ) ^ 3 - 1) * ((q : ℝ) ^ 3 - q) *
        ((q : ℝ) ^ 3 - (q : ℝ) ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul ha hb (by positivity) (by linarith [ha])
      · exact hc
      · positivity
      · exact mul_nonneg (by linarith [ha]) (by linarith [hb])

theorem card_GL_three_prime_power_lower (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 9 ≤
      (Nat.card (GL (Fin 3) (ZMod (p ^ k))) : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfield := card_GL_three_field_lower (ZMod p)
  simp only [ZMod.card] at hfield
  rw [card_GL_prime_power p k hp hk (Fin 3)]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  norm_num only [show 3 * 3 = 9 by norm_num]
  have hpow : ((p : ℝ) ^ k) ^ 9 =
      (p : ℝ) ^ 9 * (p : ℝ) ^ ((k - 1) * 9) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfield (by positivity)

end Problem355.PrimePowerGL

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.StabilizerConjugation ===
section

namespace OAI


namespace Problem355

public def unitLeftStabilizerEquiv {M : Type*} [Monoid M] (P Q : Mˣ) (D : M) :
    {A : Mˣ // (A : M) * D = D} ≃
      {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
        (P : M) * D * (Q : M)} :=
  (MulAut.conj P).toEquiv.subtypeEquiv fun A => by
    change (A : M) * D = D ↔
      ((P : M) * (A : M) * ((P⁻¹ : Mˣ) : M)) *
        ((P : M) * D * (Q : M)) = (P : M) * D * (Q : M)
    constructor
    · intro h
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using
        congrArg (fun x : M => (P : M) * x * (Q : M)) h
    · intro h
      have hh := congrArg (fun x : M => ((P⁻¹ : Mˣ) : M) * x * ((Q⁻¹ : Mˣ) : M)) h
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, one_mul, mul_one] using hh

theorem card_unit_left_stabilizer_eq {M : Type*} [Monoid M]
    (P Q : Mˣ) (D : M) :
    Nat.card {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
      (P : M) * D * (Q : M)} =
      Nat.card {A : Mˣ // (A : M) * D = D} :=
  (Nat.card_congr (unitLeftStabilizerEquiv P Q D)).symm

theorem unitLeftStabilizerEquiv_map {M G : Type*} [Monoid M] [CommGroup G]
    (P Q : Mˣ) (D : M) (φ : Mˣ →* G)
    (A : {A : Mˣ // (A : M) * D = D}) :
    φ (unitLeftStabilizerEquiv P Q D A).1 = φ A.1 := by
  change φ (P * A.1 * P⁻¹) = φ A.1
  simp [mul_assoc]

theorem range_unit_left_stabilizer_eq {M G : Type*} [Monoid M] [CommGroup G]
    (P Q : Mˣ) (D : M) (φ : Mˣ →* G) :
    Set.range (fun A : {A : Mˣ // (A : M) * ((P : M) * D * (Q : M)) =
      (P : M) * D * (Q : M)} => φ A.1) =
      Set.range (fun A : {A : Mˣ // (A : M) * D = D} => φ A.1) := by
  ext y
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨B, rfl⟩ := (unitLeftStabilizerEquiv P Q D).surjective A
    exact ⟨B, (unitLeftStabilizerEquiv_map P Q D φ B).symm.trans hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨unitLeftStabilizerEquiv P Q D A,
      (unitLeftStabilizerEquiv_map P Q D φ A).trans hA⟩

theorem card_unit_matrix_stabilizer_le_of_diagonalization
    (m D E : ℕ) [NeZero m] (hD : D ∣ m) (hE : E ∣ m)
    (C : Matrix (Fin 3) (Fin 3) (ZMod m))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (D : ZMod m), (E : ZMod m)] * (Q : Matrix _ _ _)) :
    Nat.card {A : (Matrix (Fin 3) (Fin 3) (ZMod m))ˣ //
      (A : Matrix (Fin 3) (Fin 3) (ZMod m)) * C = C} ≤ D ^ 3 * E ^ 3 := by
  subst C
  rw [card_unit_left_stabilizer_eq]
  exact card_unit_matrix_fixed_diagonal_three_le m D E hD hE

end Problem355

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.OrbitEstimate ===
section

namespace OAI


namespace Problem355.Section04Orbit

open Matrix

variable {R : Type*} [CommRing R]

public def slOrbit (C : Matrix (Fin 3) (Fin 3) R) : Set (Matrix (Fin 3) (Fin 3) R) :=
  Set.range fun g : Matrix.SpecialLinearGroup (Fin 3) R => (g : Matrix _ _ _) * C

theorem slOrbit_eq_kernel_orbit (C : Matrix (Fin 3) (Fin 3) R) :
    slOrbit C = MulAction.orbit
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 3) R →* Rˣ).ker C := by
  ext M
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨Matrix.SpecialLinearGroup.toGL g, ?_⟩, rfl⟩
    exact Matrix.SpecialLinearGroup.coeToGL_det g
  · rintro ⟨g, rfl⟩
    have hd : (g.1 : Matrix (Fin 3) (Fin 3) R).det = 1 := by
      exact congrArg Units.val g.2
    exact ⟨⟨g.1.val, hd⟩, rfl⟩

theorem slOrbit_lower_bound_of_diagonal_form
    {p k b e : ℕ} (hp : p.Prime) (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)), ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix _ _ _))
    {c : ℝ}
    (hGL : c * ((p ^ k : ℕ) : ℝ) ^ 9 ≤
      (Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) : ℝ)) :
    c * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ b : ℕ) : ℝ) ^ 3 * ((p ^ e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (slOrbit C) : ℝ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs := Problem355.card_unit_matrix_stabilizer_le_of_diagonalization
    (p ^ k) (p ^ b) (p ^ e) (pow_dvd_pow p hb) (pow_dvd_pow p he) C P Q hC
  have hi := DiagonalDetImage.card_stabilizer_det_image_ratio_of_diagonal_form
    hp he ((p ^ b : ℕ) : ZMod (p ^ k)) P Q C hC
  rw [slOrbit_eq_kernel_orbit]
  apply OrbitCardinality.kernel_orbit_bound Matrix.GeneralLinearGroup.det
      Matrix.GeneralLinearGroup.det_surjective C
      (by exact_mod_cast pow_pos hp.pos k)
      (by exact_mod_cast pow_pos hp.pos b)
      (by exact_mod_cast pow_pos hp.pos e) hGL
  · exact_mod_cast hs
  · exact_mod_cast hi

theorem slOrbit_lower_bound
    {p k b e : ℕ} (hp : p.Prime) (hk : 0 < k) (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)), ((p ^ e : ℕ) : ZMod (p ^ k))] *
      (Q : Matrix _ _ _)) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ b : ℕ) : ℝ) ^ 3 * ((p ^ e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (slOrbit C) : ℝ) :=
  slOrbit_lower_bound_of_diagonal_form hp hb he C P Q hC
    (PrimePowerGL.card_GL_three_prime_power_lower p k hp hk)

end Problem355.Section04Orbit

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PivotAssembly ===
section

namespace OAI


namespace Problem355.PivotAssembly

open Matrix

variable {R : Type*} [CommRing R]

theorem exists_unit_pivot_reduction
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∃ a b c d : R, P * C * Q = !![1, 0, 0; 0, a, b; 0, c, d] := by
  obtain ⟨u, hu⟩ := h
  let v : R := ↑u⁻¹
  have huv : C 0 0 * v = 1 := by simp [v, ← hu]
  have hvu : v * C 0 0 = 1 := by simp [v, ← hu]
  have hvux (x : R) : v * (C 0 0 * x) = x := by rw [← mul_assoc, hvu, one_mul]
  let P : Matrix (Fin 3) (Fin 3) R :=
    !![v, 0, 0; -(C 1 0 * v), 1, 0; -(C 2 0 * v), 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) R :=
    !![1, -(v * C 0 1), -(v * C 0 2); 0, 1, 0; 0, 0, 1]
  refine ⟨P, Q, ?_, ?_,
    C 1 1 - C 1 0 * v * C 0 1,
    C 1 2 - C 1 0 * v * C 0 2,
    C 2 1 - C 2 0 * v * C 0 1,
    C 2 2 - C 2 0 * v * C 0 2, ?_⟩
  · simp [P, v, Matrix.det_fin_three]
  · simp [Q, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, add_mul,
        mul_assoc, hvu] <;> ring_nf <;>
      simp [pow_two, mul_assoc, hvux] <;> ring

public def embedTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1]

theorem embedTwo_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (A * B) = embedTwo A * embedTwo B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedTwo, Matrix.mul_apply, Fin.sum_univ_succ]

theorem det_embedTwo (A : Matrix (Fin 2) (Fin 2) R) :
    (embedTwo A).det = A.det := by
  simp [embedTwo, Matrix.det_fin_three, Matrix.det_fin_two]

theorem embedTwo_diagonal (a b : R) :
    embedTwo (Matrix.diagonal ![a, b]) = Matrix.diagonal ![1, a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedTwo, Matrix.diagonal]

theorem exists_diagonal_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) R,
      IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
        rel a b ∧ P * C * Q = Matrix.diagonal ![1, a, b] := by
  obtain ⟨P, Q, hP, hQ, a, b, c, d, hblock⟩ := exists_unit_pivot_reduction C h
  let A : Matrix (Fin 2) (Fin 2) R := !![a, b; c, d]
  obtain ⟨P', Q', hP', hQ', x, y, hxy, heq⟩ := hdiag A
  refine ⟨embedTwo P' * P, Q * embedTwo Q', ?_, ?_, x, y, hxy, ?_⟩
  · rw [Matrix.det_mul, det_embedTwo]
    exact hP'.mul hP
  · rw [Matrix.det_mul, det_embedTwo]
    exact hQ.mul hQ'
  · calc
      (embedTwo P' * P) * C * (Q * embedTwo Q') =
          embedTwo P' * (P * C * Q) * embedTwo Q' := by noncomm_ring
      _ = embedTwo P' * embedTwo A * embedTwo Q' := by rw [hblock]; rfl
      _ = embedTwo (P' * A * Q') := by rw [embedTwo_mul, embedTwo_mul]
      _ = Matrix.diagonal ![1, x, y] := by rw [heq, embedTwo_diagonal]

theorem factorization_of_reduction {n : Type*} [Fintype n] [DecidableEq n]
    (C D P Q : Matrix n n R) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : P * C * Q = D) :
    ∃ U V : Matrix.GeneralLinearGroup n R,
      C = (U : Matrix n n R) * D * (V : Matrix n n R) := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  obtain ⟨v, rfl⟩ := (Matrix.isUnit_iff_isUnit_det Q).2 hQ
  refine ⟨u⁻¹, v⁻¹, ?_⟩
  rw [← h]
  calc
    C = ((↑u⁻¹ : Matrix n n R) * ↑u) * C * (↑v * ↑v⁻¹) := by simp
    _ = ↑u⁻¹ * (↑u * C * ↑v) * ↑v⁻¹ := by noncomm_ring

theorem exists_factorization_of_two_by_two (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix (Fin 2) (Fin 2) R,
        IsUnit P.det ∧ IsUnit Q.det ∧ ∃ a b : R,
          rel a b ∧ P * A * Q = Matrix.diagonal ![a, b])
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  obtain ⟨P, Q, hP, hQ, a, b, hab, heq⟩ :=
    exists_diagonal_of_two_by_two rel hdiag C h
  obtain ⟨U, V, hUV⟩ := factorization_of_reduction C _ P Q hP hQ heq
  exact ⟨U, V, a, b, hab, hUV⟩

theorem exists_factorization_of_two_by_two_units (rel : R → R → Prop)
    (hdiag : ∀ A : Matrix (Fin 2) (Fin 2) R,
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) R, ∃ a b : R,
        rel a b ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
          Matrix.diagonal ![a, b] * (Q : Matrix (Fin 2) (Fin 2) R))
    (C : Matrix (Fin 3) (Fin 3) R) (h : IsUnit (C 0 0)) :
    ∃ U V : Matrix.GeneralLinearGroup (Fin 3) R, ∃ a b : R,
      rel a b ∧ C = (U : Matrix (Fin 3) (Fin 3) R) *
        Matrix.diagonal ![1, a, b] * (V : Matrix (Fin 3) (Fin 3) R) := by
  apply exists_factorization_of_two_by_two rel ?_ C h
  intro A
  obtain ⟨P, Q, a, b, hab, heq⟩ := hdiag A
  refine ⟨↑P⁻¹, ↑Q⁻¹, Matrix.isUnits_det_units P⁻¹,
    Matrix.isUnits_det_units Q⁻¹, a, b, hab, ?_⟩
  rw [heq]
  simp [← Matrix.mul_assoc]

end Problem355.PivotAssembly

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DiagonalStabilizer ===
section

namespace OAI


noncomputable section

namespace Problem355.DiagonalStabilizer

open Matrix

variable {R : Type*} [CommRing R]

public def diagonal3 (D E : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, D, E]

public abbrev Ann (a : R) := {x : R // x * a = 0}

public abbrev FixingMatrices (D E : R) :=
  {A : Matrix (Fin 3) (Fin 3) R // A * diagonal3 D E = diagonal3 D E}

lemma fixing_entry {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    A.val i j * ![1, D, E] j = if i = j then ![1, D, E] j else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j) A.property
  by_cases hij : i = j
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h
  · simpa [diagonal3, Matrix.mul_diagonal, Matrix.diagonal_apply, hij] using h

lemma fixing_first_column {D E : R} (A : FixingMatrices D E) (i : Fin 3) :
    A.val i 0 = if i = 0 then 1 else 0 := by
  simpa using fixing_entry A i 0

lemma fixing_other_column {D E : R} (A : FixingMatrices D E) (i j : Fin 3) :
    (A.val i j - if i = j then 1 else 0) * ![1, D, E] j = 0 := by
  have h := fixing_entry A i j
  by_cases hij : i = j
  · simpa [hij, sub_mul] using sub_eq_zero.mpr h
  · simpa [hij] using h

public def encode {D E : R} (A : FixingMatrices D E) :
    (Fin 3 → Ann D) × (Fin 3 → Ann E) :=
  (fun i => ⟨A.val i 1 - if i = 1 then 1 else 0,
      by simpa using fixing_other_column A i 1⟩,
   fun i => ⟨A.val i 2 - if i = 2 then 1 else 0,
      by simpa using fixing_other_column A i 2⟩)

lemma encode_injective {D E : R} : Function.Injective (encode (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases j
  · change A.val i 0 = A'.val i 0
    exact (fixing_first_column A i).trans (fixing_first_column A' i).symm
  · change A.val i 1 = A'.val i 1
    have hv := congrArg (fun z => ((Prod.fst z) i).val) h
    simpa only [encode, sub_left_inj] using hv
  · change A.val i 2 = A'.val i 2
    have hv := congrArg (fun z => ((Prod.snd z) i).val) h
    simpa only [encode, sub_left_inj] using hv

theorem card_fixingMatrices_le [Finite R] (D E : R) :
    Nat.card (FixingMatrices D E) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective (encode (D := D) (E := E)) encode_injective

public abbrev FixingUnits (C : Matrix (Fin 3) (Fin 3) R) :=
  {A : Matrix.GeneralLinearGroup (Fin 3) R // (A.val : Matrix (Fin 3) (Fin 3) R) * C = C}

public def forgetUnits {D E : R} (A : FixingUnits (diagonal3 D E)) : FixingMatrices D E :=
  ⟨A.val.val, A.property⟩

lemma forgetUnits_injective {D E : R} :
    Function.Injective (forgetUnits (D := D) (E := E)) := by
  intro A A' h
  apply Subtype.ext
  apply Units.ext
  exact congrArg Subtype.val h

theorem card_fixingUnits_diagonal_le [Finite R] (D E : R) :
    Nat.card (FixingUnits (diagonal3 D E)) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective forgetUnits forgetUnits_injective).trans
    (card_fixingMatrices_le D E)

public def conjugateFixing {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R))
    (A : FixingUnits C) : FixingUnits D := by
  refine ⟨P⁻¹ * A.val * P, ?_⟩
  have h := A.property
  simp only [hC] at h
  have h' : (A.val.val * P.val * D) * Q.val = (P.val * D) * Q.val := by
    simpa only [Matrix.mul_assoc] using h
  have h'' : A.val.val * P.val * D = P.val * D := Q.isUnit.mul_right_cancel h'
  apply P.isUnit.mul_left_cancel
  simpa only [Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv, one_mul] using h''

lemma conjugateFixing_injective {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D * (Q : Matrix (Fin 3) (Fin 3) R)) :
    Function.Injective (conjugateFixing P Q hC) := by
  intro A A' h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change P⁻¹ * A.val * P = P⁻¹ * A'.val * P at h'
  exact mul_left_cancel (mul_right_cancel h')

theorem card_fixingUnits_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (FixingUnits C) ≤ Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  exact (Nat.card_le_card_of_injective (conjugateFixing P Q hC)
    (conjugateFixing_injective P Q hC)).trans (card_fixingUnits_diagonal_le D E)

theorem card_stabilizer_of_diagonal_form_le [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    Nat.card (MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 3) R) C) ≤
      Nat.card (Ann D) ^ 3 * Nat.card (Ann E) ^ 3 := by
  change Nat.card (FixingUnits C) ≤ _
  exact card_fixingUnits_of_diagonal_form_le C D E P Q hC

end Problem355.DiagonalStabilizer

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.RowLattice ===
section

namespace OAI


noncomputable section

namespace Problem355.RowLattice

open Matrix DiagonalStabilizer

variable {R : Type*} [CommRing R]

public abbrev RowKernel (C : Matrix (Fin 3) (Fin 3) R) :=
  {v : Fin 3 → R // v ᵥ* C = 0}

public def rowImage (C : Matrix (Fin 3) (Fin 3) R) : AddSubgroup (Fin 3 → R) :=
  C.vecMulLinear.toAddMonoidHom.range

lemma rowImage_index_eq_card_kernel [Finite R] (C : Matrix (Fin 3) (Fin 3) R) :
    (rowImage C).index = Nat.card (RowKernel C) := by
  exact AddSubgroup.index_range

public def diagonalKernelEquiv (D E : R) :
    RowKernel (diagonal3 D E) ≃ Ann D × Ann E where
  toFun v :=
    (⟨v.val 1, by
      have h := congrFun v.property 1
      simpa [diagonal3, Matrix.vecMul_diagonal] using h⟩,
     ⟨v.val 2, by
      have h := congrFun v.property 2
      simpa [diagonal3, Matrix.vecMul_diagonal] using h⟩)
  invFun v := ⟨![0, v.1.val, v.2.val], by
    funext i
    fin_cases i
    · simp [diagonal3, Matrix.vecMul_diagonal]
    · simpa [diagonal3, Matrix.vecMul_diagonal] using v.1.property
    · simpa [diagonal3, Matrix.vecMul_diagonal] using v.2.property⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · have h := congrFun v.property 0
      simpa [diagonal3, Matrix.vecMul_diagonal] using h.symm
    · rfl
    · rfl
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

lemma card_diagonal_kernel (D E : R) :
    Nat.card (RowKernel (diagonal3 D E)) = Nat.card (Ann D) * Nat.card (Ann E) := by
  rw [Nat.card_congr (diagonalKernelEquiv D E), Nat.card_prod]

public def kernelEquivOfDiagonalForm {C D : Matrix (Fin 3) (Fin 3) R}
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * D *
      (Q : Matrix (Fin 3) (Fin 3) R)) : RowKernel C ≃ RowKernel D where
  toFun v := ⟨v.val ᵥ* P.val, by
    apply Matrix.vecMul_injective_of_isUnit Q.isUnit
    simpa only [Matrix.vecMul_vecMul, hC, Matrix.zero_vecMul] using v.property⟩
  invFun v := ⟨v.val ᵥ* (P⁻¹).val, by
    calc
      (v.val ᵥ* (P⁻¹).val) ᵥ* C =
          (((v.val ᵥ* (P⁻¹).val) ᵥ* P.val) ᵥ* D) ᵥ* Q.val := by
        simp only [Matrix.vecMul_vecMul, hC, Matrix.mul_assoc]
      _ = 0 := by
        have hp : (v.val ᵥ* (P⁻¹).val) ᵥ* P.val = v.val := by
          rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
        rw [hp, v.property, Matrix.zero_vecMul]⟩
  left_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

lemma rowImage_index_of_diagonal_form [Finite R]
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) :
    (rowImage C).index = Nat.card (Ann D) * Nat.card (Ann E) := by
  rw [rowImage_index_eq_card_kernel,
    Nat.card_congr (kernelEquivOfDiagonalForm P Q hC), card_diagonal_kernel]

public def reduction (h : ℕ) : (Fin 3 → ℤ) →+ (Fin 3 → ZMod h) where
  toFun v i := (v i : ZMod h)
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

lemma reduction_surjective (h : ℕ) : Function.Surjective (reduction h) := by
  intro v
  choose w hw using fun i : Fin 3 => ZMod.intCast_surjective (v i)
  exact ⟨w, funext hw⟩

public def integerRowLattice (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    AddSubgroup (Fin 3 → ℤ) :=
  (rowImage C).comap (reduction h)

lemma integerRowLattice_index (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    (integerRowLattice h C).index = (rowImage C).index := by
  exact AddSubgroup.index_comap_of_surjective _ (reduction_surjective h)

theorem integerRowLattice_index_prime_power
    (B k b e : ℕ) [NeZero B] (hb : b ≤ k) (he : e ≤ k)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))) :
    (integerRowLattice (B ^ k) C).index = B ^ b * B ^ e := by
  have hD : Nat.card (Ann (R := ZMod (B ^ k)) (B ^ b)) = B ^ b := by
    simpa only [Ann, mul_comm] using zmod_card_pow_mul_eq_zero B k b hb
  have hE : Nat.card (Ann (R := ZMod (B ^ k)) (B ^ e)) = B ^ e := by
    simpa only [Ann, mul_comm] using zmod_card_pow_mul_eq_zero B k e he
  rw [integerRowLattice_index, rowImage_index_of_diagonal_form C _ _ P Q hC, hD, hE]

lemma smul_mem_rowImage_diagonal (D E : R) (hDE : D ∣ E) (v : Fin 3 → R) :
    E • v ∈ rowImage (diagonal3 D E) := by
  obtain ⟨a, ha⟩ := hDE
  refine ⟨![E * v 0, a * v 1, v 2], ?_⟩
  change ![E * v 0, a * v 1, v 2] ᵥ* diagonal3 D E = E • v
  funext i
  fin_cases i <;> simp [diagonal3, Matrix.vecMul_diagonal, ha] <;> ring

lemma smul_mem_rowImage_of_diagonal_form
    (C : Matrix (Fin 3) (Fin 3) R) (D E : R) (hDE : D ∣ E)
    (P Q : Matrix.GeneralLinearGroup (Fin 3) R)
    (hC : C = (P : Matrix (Fin 3) (Fin 3) R) * diagonal3 D E *
      (Q : Matrix (Fin 3) (Fin 3) R)) (v : Fin 3 → R) :
    E • v ∈ rowImage C := by
  obtain ⟨w, hw⟩ := smul_mem_rowImage_diagonal D E hDE (v ᵥ* (Q⁻¹).val)
  change w ᵥ* diagonal3 D E = E • (v ᵥ* (Q⁻¹).val) at hw
  refine ⟨w ᵥ* (P⁻¹).val, ?_⟩
  change (w ᵥ* (P⁻¹).val) ᵥ* C = E • v
  calc
    (w ᵥ* (P⁻¹).val) ᵥ* C = (w ᵥ* diagonal3 D E) ᵥ* Q.val := by
      simp only [hC, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
    _ = (E • (v ᵥ* (Q⁻¹).val)) ᵥ* Q.val := by rw [hw]
    _ = E • v := by
      rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

lemma rowImage_eq_rowSpan (C : Matrix (Fin 3) (Fin 3) R) :
    rowImage C = (Submodule.span R (Set.range C.row)).toAddSubgroup := by
  exact congrArg Submodule.toAddSubgroup (range_vecMulLinear C)

theorem nsmul_mem_integerRowLattice_prime_power
    (B k b e : ℕ) (hbe : b ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : Matrix.GeneralLinearGroup (Fin 3) (ZMod (B ^ k)))
    (hC : C = (P : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k))) *
      diagonal3 (R := ZMod (B ^ k)) (B ^ b) (B ^ e) *
      (Q : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))) (v : Fin 3 → ℤ) :
    (B ^ e) • v ∈ integerRowLattice (B ^ k) C := by
  change reduction (B ^ k) ((B ^ e) • v) ∈ rowImage C
  have hv := smul_mem_rowImage_of_diagonal_form C
    (B ^ b : ZMod (B ^ k)) (B ^ e : ZMod (B ^ k))
    (pow_dvd_pow (B : ZMod (B ^ k)) hbe) P Q hC (reduction (B ^ k) v)
  have hcast : reduction (B ^ k) ((B ^ e) • v) =
      (B ^ e : ZMod (B ^ k)) • reduction (B ^ k) v := by
    ext i
    simp [reduction, nsmul_eq_mul]
  rw [hcast]
  exact hv

public instance integerRowLattice_finiteIndex (h : ℕ) [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) : (integerRowLattice h C).FiniteIndex where
  index_ne_zero := by
    rw [integerRowLattice_index]
    exact AddSubgroup.FiniteIndex.index_ne_zero

theorem integerRowLattice_finrank (h : ℕ) [NeZero h]
    (C : Matrix (Fin 3) (Fin 3) (ZMod h)) :
    Module.finrank ℤ (integerRowLattice h C) = 3 := by
  simpa using AddSubgroup.finrank_eq_of_finiteIndex (integerRowLattice h C)

lemma rowImage_left_unit (C : Matrix (Fin 3) (Fin 3) R)
    (P : Matrix.GeneralLinearGroup (Fin 3) R) :
    rowImage ((P : Matrix (Fin 3) (Fin 3) R) * C) = rowImage C := by
  ext v
  constructor
  · rintro ⟨w, hw⟩
    change w ᵥ* (P.val * C) = v at hw
    refine ⟨w ᵥ* P.val, ?_⟩
    change (w ᵥ* P.val) ᵥ* C = v
    simpa only [Matrix.vecMul_vecMul] using hw
  · rintro ⟨w, hw⟩
    change w ᵥ* C = v at hw
    refine ⟨w ᵥ* (P⁻¹).val, ?_⟩
    change (w ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v
    simpa only [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, one_mul] using hw

lemma row_mem_integerRowLattice_of_reduction_eq (h : ℕ)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (C G : Matrix (Fin 3) (Fin 3) (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = G * C) (i : Fin 3) :
    A.row i ∈ integerRowLattice h C := by
  change reduction h (A.row i) ∈ rowImage C
  refine ⟨G.row i, ?_⟩
  have hrow := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod h) => M.row i) hA
  exact hrow.symm

end Problem355.RowLattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DividingPivot ===
section

namespace OAI


namespace Problem355.DividingPivot

variable {R : Type*} [CommRing R]

public def lowerShear (t : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; -t, 1]
  inv := !![1, 0; t, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

public def upperShear (s : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, -s; 0, 1]
  inv := !![1, s; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem reduce_dividing_pivot (C : Matrix (Fin 2) (Fin 2) R) (s t : R)
    (hs : C 0 1 = C 0 0 * s) (ht : C 1 0 = t * C 0 0) :
    (lowerShear t : Matrix (Fin 2) (Fin 2) R) * C *
      (upperShear s : Matrix (Fin 2) (Fin 2) R) =
        Matrix.diagonal ![C 0 0, C 1 1 - t * C 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ, hs, ht]
  ring

theorem divides_remaining_pivot (C : Matrix (Fin 2) (Fin 2) R) (t : R)
    (hb : C 0 0 ∣ C 0 1) (hd : C 0 0 ∣ C 1 1) :
    C 0 0 ∣ C 1 1 - t * C 0 1 :=
  dvd_sub hd (dvd_mul_of_dvd_right hb t)

theorem undo_reduction {M : Type*} [Monoid M] (P Q : Mˣ) (C D : M)
    (h : (P : M) * C * (Q : M) = D) :
    C = (P⁻¹ : Mˣ) * D * (Q⁻¹ : Mˣ) := by
  rw [← h]
  simp [← mul_assoc]

theorem exists_dividing_pivot_factorization (C : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ i j, C 0 0 ∣ C i j) :
    ∃ (d : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      C 0 0 ∣ d ∧
      C = (P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] *
        (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨s, hs⟩ := h 0 1
  obtain ⟨t, ht⟩ := h 1 0
  refine ⟨C 1 1 - t * C 0 1, (lowerShear t)⁻¹, (upperShear s)⁻¹,
    divides_remaining_pivot C t (h 0 1) (h 1 1), ?_⟩
  exact undo_reduction _ _ _ _
    (reduce_dividing_pivot C s t hs (by simpa [mul_comm] using ht))

end Problem355.DividingPivot

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimePowerFactors ===
section

namespace OAI


namespace Problem355.PrimePowerFactors

theorem exists_pow_mul_unit {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x : ZMod (p ^ k)) :
    ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) := by
  obtain ⟨d, hd, v, hv, hx⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨u, rfl⟩ := hv
  exact ⟨e, he, u, by simpa [Nat.cast_pow, mul_comm] using hx⟩

theorem exists_least_power_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∃ e ≤ k, ∃ u : (ZMod (p ^ k))ˣ,
      x i = (p : ZMod (p ^ k)) ^ e * (u : ZMod (p ^ k)) ∧
      ∀ j, (p : ZMod (p ^ k)) ^ e ∣ x j := by
  classical
  choose e he u hu using fun i => exists_pow_mul_unit hp k (x i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  refine ⟨i, e i, he i, u i, hu i, ?_⟩
  intro j
  rw [hu j]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hmin j (Finset.mem_univ j))) _

theorem exists_dvd_all {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ι → ZMod (p ^ k)) :
    ∃ i : ι, ∀ j, x i ∣ x j := by
  obtain ⟨i, e, he, u, hu, hdiv⟩ := exists_least_power_factor hp k x
  refine ⟨i, fun j => ?_⟩
  rw [hu]
  obtain ⟨z, hz⟩ := hdiv j
  refine ⟨(↑(u⁻¹) : ZMod (p ^ k)) * z, ?_⟩
  simpa [mul_assoc] using hz

theorem pow_dvd_pow_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e) ↔ b ≤ e := by
  constructor
  · intro hd
    by_contra hbe
    have heb : e + 1 ≤ b := by omega
    have hek : e + 1 ≤ k := heb.trans hb
    let f : ZMod (p ^ k) →+* ZMod (p ^ (e + 1)) :=
      ZMod.castHom (pow_dvd_pow p hek) (ZMod (p ^ (e + 1)))
    have hzero : (p : ZMod (p ^ (e + 1))) ^ b = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p heb
    obtain ⟨z, hz⟩ := hd
    have hcast := congrArg f hz
    have hsmallzero : (p : ZMod (p ^ (e + 1))) ^ e = 0 := by
      simpa only [map_pow, map_natCast, map_mul, hzero, zero_mul] using hcast
    have hnat : p ^ (e + 1) ∣ p ^ e := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_pow] using hsmallzero
    have hbad := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnat
    omega
  · exact fun hbe => pow_dvd_pow _ hbe

theorem pow_dvd_pow_mul_unit_iff {p : ℕ} (hp : p.Prime) {k b e : ℕ}
    (hb : b ≤ k) (u : (ZMod (p ^ k))ˣ) :
    ((p : ZMod (p ^ k)) ^ b ∣ (p : ZMod (p ^ k)) ^ e * ↑u) ↔ b ≤ e := by
  rw [← pow_dvd_pow_iff hp hb]
  constructor
  · intro hd
    simpa [mul_assoc] using dvd_mul_of_dvd_left hd (↑(u⁻¹) : ZMod (p ^ k))
  · exact fun hd => dvd_mul_of_dvd_left hd _

theorem exists_ordered_factors {p : ℕ} (hp : p.Prime) (k : ℕ)
    (x y : ZMod (p ^ k)) (hxy : x ∣ y) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ u v : (ZMod (p ^ k))ˣ,
        x = (p : ZMod (p ^ k)) ^ b * ↑u ∧
        y = (p : ZMod (p ^ k)) ^ e * ↑v := by
  obtain ⟨b, hb, u, hx⟩ := exists_pow_mul_unit hp k x
  obtain ⟨e, he, v, hy⟩ := exists_pow_mul_unit hp k y
  refine ⟨b, e, ?_, he, u, v, hx, hy⟩
  apply (pow_dvd_pow_mul_unit_iff hp hb v).mp
  rw [← hy]
  apply dvd_trans ?_ hxy
  rw [hx]
  exact dvd_mul_right _ _

end Problem355.PrimePowerFactors

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.TwoByTwoPivot ===
section

namespace OAI

namespace Problem355.TwoByTwoPivot
variable {R : Type*} [CommRing R]
public def swapUnit : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
public def pivotUnit (i : Fin 2) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  if i = 0 then 1 else swapUnit
theorem pivotUnit_mul_apply (A : Matrix (Fin 2) (Fin 2) R) (i a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A) a b =
      A (Equiv.swap 0 i a) b := by
  fin_cases i <;> fin_cases a <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem mul_pivotUnit_apply (A : Matrix (Fin 2) (Fin 2) R) (j a b : Fin 2) :
    (A * (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A a (Equiv.swap 0 j b) := by
  fin_cases j <;> fin_cases b <;>
    simp [pivotUnit, swapUnit, Matrix.mul_apply, Fin.sum_univ_two]
theorem move_pivot_apply (A : Matrix (Fin 2) (Fin 2) R) (i j a b : Fin 2) :
    ((pivotUnit (R := R) i : Matrix (Fin 2) (Fin 2) R) * A *
      (pivotUnit (R := R) j : Matrix (Fin 2) (Fin 2) R)) a b =
      A (Equiv.swap 0 i a) (Equiv.swap 0 j b) := by
  rw [mul_pivotUnit_apply, pivotUnit_mul_apply]
theorem move_dividing_entry (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2)
    (h : ∀ a b, A i j ∣ A a b) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) R)ˣ,
      ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 = A i j ∧
      ∀ a b, ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) 0 0 ∣
        ((P : Matrix (Fin 2) (Fin 2) R) * A * Q) a b := by
  refine ⟨pivotUnit i, pivotUnit j, ?_, ?_⟩
  · simp only [move_pivot_apply, Equiv.swap_apply_left]
  · intro a b
    simpa only [move_pivot_apply, Equiv.swap_apply_left] using
      h (Equiv.swap 0 i a) (Equiv.swap 0 j b)
end Problem355.TwoByTwoPivot

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.TwoByTwoSmith ===
section

namespace OAI


namespace Problem355.TwoByTwoSmith
variable {R : Type*} [CommRing R]

public def diagonalUnit (u v : Rˣ) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.diagonal ![(u : R), (v : R)]
  inv := Matrix.diagonal ![(↑(u⁻¹) : R), (↑(v⁻¹) : R)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]

theorem diagonal_factor (x y : R) (u v : Rˣ) :
    Matrix.diagonal ![x * ↑u, y * ↑v] =
      Matrix.diagonal ![x, y] * (diagonalUnit u v : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalUnit, Matrix.mul_apply, Matrix.diagonal_apply]

theorem exists_ordered_diagonal (A : Matrix (Fin 2) (Fin 2) R)
    (h : ∃ i j, ∀ a b, A i j ∣ A a b) :
    ∃ (x y : R) (P Q : (Matrix (Fin 2) (Fin 2) R)ˣ),
      x ∣ y ∧ A = (P : Matrix (Fin 2) (Fin 2) R) *
        Matrix.diagonal ![x, y] * (Q : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨S, T, hpivot, hdiv⟩ := TwoByTwoPivot.move_dividing_entry A i j hij
  let C := (S : Matrix (Fin 2) (Fin 2) R) * A * (T : Matrix (Fin 2) (Fin 2) R)
  obtain ⟨d, P, Q, hd, hfac⟩ := DividingPivot.exists_dividing_pivot_factorization C hdiv
  refine ⟨C 0 0, d, S⁻¹ * P, Q * T⁻¹, hd, ?_⟩
  have hu := DividingPivot.undo_reduction S T A
    ((P : Matrix (Fin 2) (Fin 2) R) * Matrix.diagonal ![C 0 0, d] * Q) hfac
  simpa only [Units.val_mul, mul_assoc] using hu

theorem exists_prime_power_diagonal {p : ℕ} (hp : p.Prime) (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) :
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      ∃ P Q : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))ˣ,
        A = (P : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) *
          Matrix.diagonal ![(p : ZMod (p ^ k)) ^ b, (p : ZMod (p ^ k)) ^ e] *
          (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) := by
  obtain ⟨ij, hij⟩ := PrimePowerFactors.exists_dvd_all hp k
    (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)
  obtain ⟨x, y, P, Q, hxy, hfac⟩ := exists_ordered_diagonal A
    ⟨ij.1, ij.2, fun a b => hij (a, b)⟩
  obtain ⟨b, e, hbe, hek, u, v, hx, hy⟩ :=
    PrimePowerFactors.exists_ordered_factors hp k x y hxy
  refine ⟨b, e, hbe, hek, P, diagonalUnit u v * Q, ?_⟩
  rw [hx, hy, diagonal_factor] at hfac
  simpa only [Units.val_mul, mul_assoc] using hfac

end Problem355.TwoByTwoSmith

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimePowerData (part 1) ===
section

namespace OAI


namespace Problem355

public structure PrimePowerData (p k : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) where
  b : ℕ
  e : ℕ
  b_le_e : b ≤ e
  e_le_k : e ≤ k
  left : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  right : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))
  diagonalization : C = (left : Matrix _ _ _) *
    Matrix.diagonal ![1, ((p ^ b : ℕ) : ZMod (p ^ k)),
      ((p ^ e : ℕ) : ZMod (p ^ k))] * (right : Matrix _ _ _)

namespace PrimePowerData

variable {p k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))}

theorem nonempty_of_unit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    Nonempty (PrimePowerData p k C) := by
  let rel : ZMod (p ^ k) → ZMod (p ^ k) → Prop := fun x y =>
    ∃ b e : ℕ, b ≤ e ∧ e ≤ k ∧
      x = (p : ZMod (p ^ k)) ^ b ∧ y = (p : ZMod (p ^ k)) ^ e
  have hdiag : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)),
      ∃ P Q : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k)),
      ∃ x y : ZMod (p ^ k), rel x y ∧
        A = (P : Matrix _ _ _) * Matrix.diagonal ![x, y] * (Q : Matrix _ _ _) := by
    intro A
    obtain ⟨b, e, hbe, hek, P, Q, hA⟩ := TwoByTwoSmith.exists_prime_power_diagonal hp k A
    exact ⟨P, Q, _, _, ⟨b, e, hbe, hek, rfl, rfl⟩, hA⟩
  obtain ⟨P, Q, x, y, hrel, hC⟩ :=
    PivotAssembly.exists_factorization_of_two_by_two_units rel hdiag C hunit
  obtain ⟨b, e, hbe, hek, hx, hy⟩ := hrel
  refine ⟨⟨b, e, hbe, hek, P, Q, ?_⟩⟩
  rw [hx, hy] at hC
  simpa only [Nat.cast_pow] using hC

public noncomputable def ofUnit (hp : p.Prime) (hunit : IsUnit (C 0 0)) :
    PrimePowerData p k C :=
  Classical.choice (nonempty_of_unit hp hunit)

lemma b_le_k (d : PrimePowerData p k C) : d.b ≤ k :=
  d.b_le_e.trans d.e_le_k

theorem row_lattice_index (d : PrimePowerData p k C) (hp : p ≠ 0) :
    (RowLattice.integerRowLattice (p ^ k) C).index = p ^ d.b * p ^ d.e := by
  let : NeZero p := ⟨hp⟩
  apply RowLattice.integerRowLattice_index_prime_power p k d.b d.e
    d.b_le_k d.e_le_k C d.left d.right
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem multiple_mem_row_lattice (d : PrimePowerData p k C) (v : Fin 3 → ℤ) :
    (p ^ d.e) • v ∈ RowLattice.integerRowLattice (p ^ k) C := by
  apply RowLattice.nsmul_mem_integerRowLattice_prime_power p k d.b d.e
    d.b_le_e C d.left d.right _ v
  simpa only [DiagonalStabilizer.diagonal3, Nat.cast_pow] using d.diagonalization

theorem orbit_lower_bound (d : PrimePowerData p k C) (hp : p.Prime) (hk : 0 < k) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        (Nat.card (Section04Orbit.slOrbit C) : ℝ) :=
  Section04Orbit.slOrbit_lower_bound hp hk d.b_le_k d.e_le_k
    C d.left d.right d.diagonalization

theorem minors_vanish_iff (d : PrimePowerData p k C) (hp : p.Prime)
    {j : ℕ} (hj : j ≤ k) :
    UnitPivot.MinorsVanish
      (C.map (ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p ^ j)))) ↔ j ≤ d.b :=
  UnitPivot.minorsVanish_reduce_prime_power_iff hp d.b_le_e hj
    d.left d.right C d.diagonalization

theorem b_unique (d d' : PrimePowerData p k C) (hp : p.Prime) : d.b = d'.b := by
  apply Nat.le_antisymm
  · exact (d'.minors_vanish_iff hp d.b_le_k).mp
      ((d.minors_vanish_iff hp d.b_le_k).mpr le_rfl)
  · exact (d.minors_vanish_iff hp d'.b_le_k).mp
      ((d'.minors_vanish_iff hp d'.b_le_k).mpr le_rfl)


end PrimePowerData

end Problem355

end OAI
end


section BertrandBridge
open Filter Set OAI.Problem355 OAI.Problem355.Parameters
open OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

private theorem triArea_le_one_of_unitSquare {p q r : Fin 2 → ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (hr : r ∈ unitSquare) :
    triArea p q r ≤ 1 := by
  unfold triArea
  have h1 : |q 0 - p 0| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2, hq.1.1], by linarith [hp.1.1, hq.1.2]⟩
  have h2 : |r 1 - p 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2, hr.2.1], by linarith [hp.2.1, hr.2.2]⟩
  have h3 : |q 1 - p 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2, hq.2.1], by linarith [hp.2.1, hq.2.2]⟩
  have h4 : |r 0 - p 0| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2, hr.1.1], by linarith [hp.1.1, hr.1.2]⟩
  have htri : |(q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)| ≤
      |(q 0 - p 0) * (r 1 - p 1)| + |(q 1 - p 1) * (r 0 - p 0)| := abs_sub _ _
  have hm1 : |(q 0 - p 0) * (r 1 - p 1)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (q 0 - p 0), abs_nonneg (r 1 - p 1)]
  have hm2 : |(q 1 - p 1) * (r 0 - p 0)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (q 1 - p 1), abs_nonneg (r 0 - p 0)]
  linarith

private theorem delta_bddAbove (n : ℕ) (hn : 3 ≤ n) :
    BddAbove {a : ℝ | 0 ≤ a ∧ ∃ S : Finset (Fin 2 → ℝ), S.card = n ∧ (∀ p ∈ S, p ∈ unitSquare) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → a ≤ triArea p q r} := by
  refine ⟨1, ?_⟩
  rintro a ⟨_, S, hcard, hsq, hmin⟩
  have h1 : 1 ≤ S.card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 0 < (S.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp h2
  have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
  have h3 : 0 < ((S.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp]; omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h3
  have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
  have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  have hrS : r ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
  exact (hmin p hp q hqS r hrS hqp.symm hrq.symm hrp.symm).trans
    (triArea_le_one_of_unitSquare (hsq p hp) (hsq q hqS) (hsq r hrS))

private theorem sampleCard_poly_bounds {k r : ℕ} (D : PrimeParameterData k r) :
    let α : ℕ := 45435 * k + 16
    let L₀ : ℝ := Real.sqrt (((100 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((200 * (k : ℝ) ^ 2) ^ (k - 1))) / 2
    let U₀ : ℝ := Real.sqrt (3 * (2 : ℝ) ^ 30 * ((200 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((100 * (k : ℝ) ^ 2) ^ (k - 1)))
    L₀ * (r : ℝ) ^ α ≤ (D.sampleCard : ℝ) ∧ (D.sampleCard : ℝ) ≤ U₀ * (r : ℝ) ^ α := by
  intro α L₀ U₀
  have hk2 : 2 ≤ k := D.two_le_k
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast D.r_pos
  have hB_lo : (100 * (k : ℝ) ^ 2) * (r : ℝ) ^ 30 ≤ (D.B : ℝ) := by
    exact_mod_cast D.base_lower.le
  have hB_hi : (D.B : ℝ) ≤ (200 * (k : ℝ) ^ 2) * (r : ℝ) ^ 30 := by
    exact_mod_cast D.base_upper
  have hB0 : (0 : ℝ) < (D.B : ℝ) := by exact_mod_cast D.base_prime.pos
  have hh_lo : (100 * (k : ℝ) ^ 2) ^ k * (r : ℝ) ^ (30 * k) ≤ (D.h : ℝ) := by
    change _ ≤ ((D.B ^ k : ℕ) : ℝ)
    rw [Nat.cast_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hB_lo k
  have hh_hi : (D.h : ℝ) ≤ (200 * (k : ℝ) ^ 2) ^ k * (r : ℝ) ^ (30 * k) := by
    change ((D.B ^ k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ hB0.le hB_hi k
  have hh0 : (0 : ℝ) < (D.h : ℝ) := by
    change (0 : ℝ) < ((D.B ^ k : ℕ) : ℝ)
    rw [Nat.cast_pow]; positivity
  have hq_lo : (D.h : ℝ) ^ 100 ≤ (D.q : ℝ) := by
    have := D.auxiliary_lower.le
    change (D.h ^ 100) ≤ D.q at this
    exact_mod_cast this
  have hq_hi : (D.q : ℝ) ≤ 2 * (D.h : ℝ) ^ 100 := by
    have := D.auxiliary_upper
    change D.q ≤ 2 * D.h ^ 100 at this
    exact_mod_cast this
  have hM_lo : (D.h : ℝ) ^ 101 ≤ (D.M : ℝ) := by
    change _ ≤ ((D.h * D.q : ℕ) : ℝ)
    rw [Nat.cast_mul, show (D.h : ℝ) ^ 101 = (D.h : ℝ) * (D.h : ℝ) ^ 100 by ring]
    exact mul_le_mul_of_nonneg_left hq_lo hh0.le
  have hM_hi : (D.M : ℝ) ≤ 2 * (D.h : ℝ) ^ 101 := by
    change ((D.h * D.q : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, show 2 * (D.h : ℝ) ^ 101 = (D.h : ℝ) * (2 * (D.h : ℝ) ^ 100) by ring]
    exact mul_le_mul_of_nonneg_left hq_hi hh0.le
  have hM_lo2 : (100 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k) ≤ (D.M : ℝ) := by
    have heq1 : ((100 * (k : ℝ) ^ 2) ^ k * (r : ℝ) ^ (30 * k)) ^ 101 =
        (100 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show k * 101 = 101 * k by omega,
          show 30 * k * 101 = 3030 * k by omega]
    calc (100 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k)
        = ((100 * (k : ℝ) ^ 2) ^ k * (r : ℝ) ^ (30 * k)) ^ 101 := heq1.symm
      _ ≤ (D.h : ℝ) ^ 101 := pow_le_pow_left₀ (by positivity) hh_lo 101
      _ ≤ (D.M : ℝ) := hM_lo
  have hM_hi2 : (D.M : ℝ) ≤ 2 * (200 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k) := by
    have heq2 : ((200 * (k : ℝ) ^ 2) ^ k * (r : ℝ) ^ (30 * k)) ^ 101 =
        (200 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show k * 101 = 101 * k by omega,
          show 30 * k * 101 = 3030 * k by omega]
    calc (D.M : ℝ) ≤ 2 * (D.h : ℝ) ^ 101 := hM_hi
      _ ≤ 2 * ((200 * (k : ℝ) ^ 2) ^ k * (r : ℝ) ^ (30 * k)) ^ 101 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0.le hh_hi 101) (by norm_num)
      _ = 2 * (200 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k) := by rw [heq2]; ring
  have hN3_lo : (100 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k) ≤ (D.N : ℝ) ^ 3 := by
    have hN : (D.N : ℝ) = (D.M : ℝ) ^ 10 := by change ((D.M ^ 10 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hN, ← pow_mul]
    have heq3 : ((100 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k)) ^ 30 =
        (100 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 101 * k * 30 = 3030 * k by omega,
          show 3030 * k * 30 = 90900 * k by omega]
    calc (100 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k)
        = ((100 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k)) ^ 30 := heq3.symm
      _ ≤ (D.M : ℝ) ^ 30 := pow_le_pow_left₀ (by positivity) hM_lo2 30
  have hN3_hi : (D.N : ℝ) ^ 3 ≤ (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k) := by
    have hN : (D.N : ℝ) = (D.M : ℝ) ^ 10 := by change ((D.M ^ 10 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hN, ← pow_mul]
    have heq4 : (2 * (200 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k)) ^ 30 =
        (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 101 * k * 30 = 3030 * k by omega,
          show 3030 * k * 30 = 90900 * k by omega]
    calc (D.M : ℝ) ^ 30
        ≤ (2 * (200 * (k : ℝ) ^ 2) ^ (101 * k) * (r : ℝ) ^ (3030 * k)) ^ 30 :=
          pow_le_pow_left₀ (Nat.cast_nonneg D.M) hM_hi2 30
      _ = (2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k) := heq4
  have htau_pos : (0 : ℝ) < (D.tau : ℝ) := by exact_mod_cast D.tau_pos
  have htau_hi : (D.tau : ℝ) ≤ (200 * (k : ℝ) ^ 2) ^ (k - 1) * (r : ℝ) ^ (30 * (k - 1)) := by
    have h1 : D.tau ≤ D.B ^ (k - 1) := Nat.div_le_self _ _
    have h1R : (D.tau : ℝ) ≤ (D.B : ℝ) ^ (k - 1) := by exact_mod_cast h1
    calc (D.tau : ℝ) ≤ (D.B : ℝ) ^ (k - 1) := h1R
      _ ≤ ((200 * (k : ℝ) ^ 2) * (r : ℝ) ^ 30) ^ (k - 1) := pow_le_pow_left₀ hB0.le hB_hi (k - 1)
      _ = (200 * (k : ℝ) ^ 2) ^ (k - 1) * (r : ℝ) ^ (30 * (k - 1)) := by rw [mul_pow, ← pow_mul]
  have htau_lo : (100 * (k : ℝ) ^ 2) ^ (k - 1) * (r : ℝ) ^ (30 * (k - 1)) / 3 ≤ (D.tau : ℝ) := by
    have h1 : (D.B : ℝ) ^ (k - 1) ≤ 3 * (D.tau : ℝ) := by
      exact_mod_cast previous_power_le_three_threshold D.base_ge_three hk2
    have h2 : (100 * (k : ℝ) ^ 2) ^ (k - 1) * (r : ℝ) ^ (30 * (k - 1)) ≤ (D.B : ℝ) ^ (k - 1) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hB_lo (k - 1)
    linarith
  have hexp : 90900 * k = 2 * (45435 * k + 15) + 30 * (k - 1) := by omega
  have hpow_div : (r : ℝ) ^ (90900 * k) / (r : ℝ) ^ (30 * (k - 1)) = ((r : ℝ) ^ (45435 * k + 15)) ^ 2 := by
    rw [hexp, pow_add, mul_div_cancel_right₀ _ (by positivity), pow_mul']
  have hrat_lo : ((100 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((200 * (k : ℝ) ^ 2) ^ (k - 1)) *
      ((r : ℝ) ^ (45435 * k + 15)) ^ 2 ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) := by
    rw [← hpow_div, div_mul_div_comm]
    exact div_le_div₀ (by positivity) hN3_lo htau_pos htau_hi
  have hrat_hi : (D.N : ℝ) ^ 3 / (D.tau : ℝ) ≤
      (3 * (2 : ℝ) ^ 30 * ((200 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((100 * (k : ℝ) ^ 2) ^ (k - 1))) *
      ((r : ℝ) ^ (45435 * k + 15)) ^ 2 := by
    rw [← hpow_div]
    have hden_pos : (0 : ℝ) < (100 * (k : ℝ) ^ 2) ^ (k - 1) * (r : ℝ) ^ (30 * (k - 1)) / 3 := by positivity
    calc (D.N : ℝ) ^ 3 / (D.tau : ℝ)
        ≤ ((2 : ℝ) ^ 30 * (200 * (k : ℝ) ^ 2) ^ (3030 * k) * (r : ℝ) ^ (90900 * k)) /
          ((100 * (k : ℝ) ^ 2) ^ (k - 1) * (r : ℝ) ^ (30 * (k - 1)) / 3) :=
          div_le_div₀ (by positivity) hN3_hi hden_pos htau_lo
      _ = (3 * (2 : ℝ) ^ 30 * ((200 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((100 * (k : ℝ) ^ 2) ^ (k - 1))) *
          ((r : ℝ) ^ (90900 * k) / (r : ℝ) ^ (30 * (k - 1))) := by ring
  have hreal_lo : 2 * L₀ * (r : ℝ) ^ α ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
    have hs := Real.sqrt_le_sqrt hrat_lo
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hr0.le
    have hα : (r : ℝ) ^ α = (r : ℝ) * (r : ℝ) ^ (45435 * k + 15) := by
      change (r : ℝ) ^ (45435 * k + 16) = _; rw [pow_succ']
    calc 2 * L₀ * (r : ℝ) ^ α
        = Real.sqrt (((100 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((200 * (k : ℝ) ^ 2) ^ (k - 1))) *
          ((r : ℝ) * (r : ℝ) ^ (45435 * k + 15)) := by simp only [L₀, hα]; ring
      _ = (r : ℝ) * (Real.sqrt (((100 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((200 * (k : ℝ) ^ 2) ^ (k - 1))) *
          (r : ℝ) ^ (45435 * k + 15)) := by ring
      _ ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := hmul
  have hreal_hi : (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) ≤ U₀ * (r : ℝ) ^ α := by
    have hs := Real.sqrt_le_sqrt hrat_hi
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hr0.le
    have hα : (r : ℝ) ^ α = (r : ℝ) * (r : ℝ) ^ (45435 * k + 15) := by
      change (r : ℝ) ^ (45435 * k + 16) = _; rw [pow_succ']
    calc (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ))
        ≤ (r : ℝ) * (U₀ * (r : ℝ) ^ (45435 * k + 15)) := hmul
      _ = U₀ * (r : ℝ) ^ α := by rw [hα]; ring
  have hge2 : (2 : ℝ) ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
      have := D.large_r
      have : 2 ≤ r := by nlinarith
      exact_mod_cast this
    have hratio : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) :=
      (le_div_iff₀ htau_pos).2 (by simpa using D.real_bounds.2.2.1)
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
      simpa using Real.sqrt_le_sqrt hratio
    nlinarith
  have hfl_lo : ((r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ))) / 2 ≤ (D.sampleCard : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)))
    change _ ≤ ((⌊(r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ))⌋₊ : ℕ) : ℝ)
    linarith
  have hfl_hi : (D.sampleCard : ℝ) ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) :=
    Nat.floor_le (by positivity)
  exact ⟨by linarith, hfl_hi.trans hreal_hi⟩

private theorem bridge_heilbronn_aux (k : ℕ) (eta : ℝ) (hk2 : 2 ≤ k) (hkpos : 0 < k)
    (heta_pos : 0 < eta) (heta_le : eta ≤ 1 / 200000)
    (hscale : ∀ {P : Finset Point} {n : ℕ} {r : ℝ}, 3 ≤ n → 64 ≤ r →
      (n : ℝ) ≤ Real.rpow r (100000 * (k : ℝ)) →
      (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P, p ≠ q → p ≠ s → q ≠ s →
        r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * triangleArea p q s) →
      triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + eta)))
    (hprime : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData k r, ∃ P : Finset Point,
        P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
        triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))) :
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1.H1 := by
  obtain ⟨r0, hconst⟩ := hprime
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  let α : ℕ := 45435 * k + 16
  have hα_pos : 0 < α := by positivity
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  let L₀ : ℝ := Real.sqrt (((100 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((200 * (k : ℝ) ^ 2) ^ (k - 1))) / 2
  let U₀ : ℝ := Real.sqrt (3 * (2 : ℝ) ^ 30 * ((200 * (k : ℝ) ^ 2) ^ (3030 * k)) / ((100 * (k : ℝ) ^ 2) ^ (k - 1)))
  have hL0 : 0 < L₀ := by positivity
  have hU0 : 0 < U₀ := by positivity
  let K₁ : ℝ := U₀ * (4 : ℝ) ^ α / L₀
  have hK1 : 0 < K₁ := by positivity
  let c : ℝ := Real.rpow K₁ (-2 + eta)
  have hc : 0 < c := Real.rpow_pos_of_pos hK1 _
  refine ⟨c, eta, hc, heta_pos, ?_⟩
  let R₀ : ℕ := max r0 (max (400 * k ^ 2) 64)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (3 : ℝ) (L₀ * ((R₀ : ℝ) + 1) ^ α))
  rw [Filter.eventually_atTop]
  refine ⟨max 3 N₀, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
  have hn_gt : L₀ * ((R₀ : ℝ) + 1) ^ α < (n : ℝ) :=
    (le_max_right _ _).trans_lt (hN₀.trans_le (by exact_mod_cast (le_max_right 3 N₀).trans hn))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : ℝ := ((n : ℝ) / L₀) ^ (1 / (α : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hn0 hL0) _
  have ht_pow : t ^ α = (n : ℝ) / L₀ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hn0 hL0).le,
        one_div_mul_cancel hαR.ne', Real.rpow_one]
  have hR0_lt_t : (R₀ : ℝ) + 1 < t := by
    have hpow_lt : ((R₀ : ℝ) + 1) ^ α < t ^ α := by
      rw [ht_pow, lt_div_iff₀ hL0]; linarith
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (pow_le_pow_left₀ ht_pos.le hle α) hpow_lt
  let m : ℕ := ⌈t⌉₊
  have hm_ge_t : t ≤ (m : ℝ) := Nat.le_ceil t
  have hm_ge_R0 : R₀ ≤ m := by
    have : (R₀ : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_le_2t : (m : ℝ) ≤ 2 * t := by
    have hlt := Nat.ceil_lt_add_one ht_pos.le
    have ht1 : (1 : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
    linarith
  have hm_ne0 : m ≠ 0 := by
    have : 64 ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
    omega
  obtain ⟨r, hr_prime, hm_lt_r, hr_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne0
  have hr_ge_R0 : R₀ ≤ r := le_trans hm_ge_R0 hm_lt_r.le
  have hr_ge_r0 : r0 ≤ r := (le_max_left _ _).trans hr_ge_R0
  have hr_ge_400 : 400 * k ^ 2 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_ge_R0
  have hr_ge_64 : 64 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr_ge_R0
  have hr_odd : Odd r := hr_prime.odd_of_ne_two (by omega)
  obtain ⟨D⟩ := exists_primeParameterData hk2 hr_ge_400
  obtain ⟨P, hPcard, hPsq, hParea⟩ := hconst r hr_ge_r0 hr_prime hr_odd D
  obtain ⟨hD_lo, hD_hi⟩ := sampleCard_poly_bounds D
  have hn_le_card : n ≤ P.card := by
    rw [hPcard]
    have h1 : (n : ℝ) = L₀ * t ^ α := by rw [ht_pow]; field_simp
    have h2 : t ^ α ≤ (r : ℝ) ^ α :=
      pow_le_pow_left₀ ht_pos.le (hm_ge_t.trans (by exact_mod_cast hm_lt_r.le)) α
    have h3 : (n : ℝ) ≤ (D.sampleCard : ℝ) := by
      calc (n : ℝ) = L₀ * t ^ α := h1
        _ ≤ L₀ * (r : ℝ) ^ α := mul_le_mul_of_nonneg_left h2 hL0.le
        _ ≤ (D.sampleCard : ℝ) := hD_lo
    exact_mod_cast h3
  have hcard_le_Kn : (D.sampleCard : ℝ) ≤ K₁ * (n : ℝ) := by
    have hr_le_4t : (r : ℝ) ≤ 4 * t := by
      have : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr_le_2m
      linarith
    calc (D.sampleCard : ℝ) ≤ U₀ * (r : ℝ) ^ α := hD_hi
      _ ≤ U₀ * (4 * t) ^ α := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_4t α) hU0.le
      _ = U₀ * (4 : ℝ) ^ α * t ^ α := by rw [mul_pow]; ring
      _ = U₀ * (4 : ℝ) ^ α * ((n : ℝ) / L₀) := by rw [ht_pow]
      _ = K₁ * (n : ℝ) := by simp only [K₁]; ring
  have hD_ge3 : 3 ≤ D.sampleCard := hn3.trans (hPcard ▸ hn_le_card)
  have hD_scaled : triangleAreasAtLeast P (Real.rpow (D.sampleCard : ℝ) (-2 + eta)) := by
    refine hscale hD_ge3 (by exact_mod_cast hr_ge_64) D.sampleCard_le_power ?_
    intro p hp q hq s hs hpq hps hqs
    have hhalf : (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) / 2 ≤ (D.sampleCard : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
        have htau_pos : (0 : ℝ) < (D.tau : ℝ) := by exact_mod_cast D.tau_pos
        have hratio : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / (D.tau : ℝ) :=
          (le_div_iff₀ htau_pos).2 (by simpa using D.real_bounds.2.2.1)
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)) := by
          simpa using Real.sqrt_le_sqrt hratio
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
        nlinarith
      have hlt := Nat.lt_floor_add_one ((r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ)))
      change _ ≤ ((⌊(r : ℝ) * Real.sqrt ((D.N : ℝ) ^ 3 / (D.tau : ℝ))⌋₊ : ℕ) : ℝ)
      linarith
    exact sample_size_scaled_area (Nat.cast_nonneg r) (Nat.cast_pos.mpr D.N_pos)
      (Nat.cast_pos.mpr D.tau_pos) hhalf (hParea p hp q hq s hs hpq hps hqs)
  have hmono_rpow : c * (n : ℝ) ^ (-2 + eta) ≤ Real.rpow (D.sampleCard : ℝ) (-2 + eta) := by
    have hneg : -2 + eta ≤ 0 := by linarith
    have hD_pos : (0 : ℝ) < (D.sampleCard : ℝ) := by exact_mod_cast (show 0 < D.sampleCard by omega)
    calc c * (n : ℝ) ^ (-2 + eta)
        = Real.rpow K₁ (-2 + eta) * Real.rpow (n : ℝ) (-2 + eta) := rfl
      _ = Real.rpow (K₁ * (n : ℝ)) (-2 + eta) := (Real.mul_rpow hK1.le hn0.le).symm
      _ ≤ Real.rpow (D.sampleCard : ℝ) (-2 + eta) :=
          Real.rpow_le_rpow_of_nonpos hD_pos hcard_le_Kn hneg
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hn_le_card
  let emb : Point ↪ (Fin 2 → ℝ) := ⟨fun p => ![p.1, p.2], fun a b hab => by
    ext
    · simpa using congrFun hab 0
    · simpa using congrFun hab 1⟩
  let S : Finset (Fin 2 → ℝ) := Q.map emb
  have hmem : c * (n : ℝ) ^ (-2 + eta) ∈
      {a : ℝ | 0 ≤ a ∧ ∃ S : Finset (Fin 2 → ℝ), S.card = n ∧ (∀ p ∈ S, p ∈ unitSquare) ∧
        ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → a ≤ triArea p q r} := by
    refine ⟨by positivity, S, by simp [S, hQcard], ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨p, hpQ, rfl⟩
      have hpsq := hPsq p (hQP hpQ)
      exact ⟨⟨hpsq.1, hpsq.2.1⟩, ⟨hpsq.2.2.1, hpsq.2.2.2⟩⟩
    · intro x hx y hy z hz hxy hyz hxz
      rcases Finset.mem_map.mp hx with ⟨p, hpQ, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨q, hqQ, rfl⟩
      rcases Finset.mem_map.mp hz with ⟨s, hsQ, rfl⟩
      have hpq : p ≠ q := fun h => hxy (congrArg emb h)
      have hqs : q ≠ s := fun h => hyz (congrArg emb h)
      have hps : p ≠ s := fun h => hxz (congrArg emb h)
      have hareq : triArea (emb p) (emb q) (emb s) = triangleArea p q s := rfl
      rw [hareq]
      exact hmono_rpow.trans (hD_scaled p (hQP hpQ) q (hQP hqQ) s (hQP hsQ) hpq hps hqs)
  unfold delta
  rw [if_pos hn3]
  exact le_csSup (delta_bddAbove n hn3) hmem

private theorem bridge_heilbronn_R1_H1
    (hprime : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ P : Finset Point,
        P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
        triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))) :
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1.H1 :=
  bridge_heilbronn_aux heilbronnK heilbronnExponent heilbronnK_ge_two heilbronnK_pos
    heilbronnExponent_pos heilbronnExponent_le
    (fun hn hr hsize harea => triangleAreasAtLeast_of_scaled hn hr hsize harea) hprime

end BertrandBridge


namespace OAI.Problem355.PrimePowerData
public def _milestoneProp_1 : Prop :=
  ∀ {p k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))}
    (d d' : PrimePowerData p k C), p.Prime → d.e = d'.e
end OAI.Problem355.PrimePowerData

namespace OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2

def H1 : Prop := OAI.Problem355.PrimePowerData._milestoneProp_1

def H2 : Prop := OAI.Problem355.PrimePowerData._milestoneProp_1 → ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
    ∀ D : OAI.Problem355.Parameters.PrimeParameterData OAI.Problem355.heilbronnK r,
      ∃ P : Finset OAI.Problem355.Point,
        P.card = D.sampleCard ∧ OAI.Problem355.pointsInUnitSquare P ∧
        OAI.Problem355.triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))

theorem main : H1 → H2 → OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1.H1 := by
  intro h1 h2
  exact bridge_heilbronn_R1_H1 (h2 h1)

end OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2
