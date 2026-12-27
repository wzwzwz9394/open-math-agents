import OMAStatements.S_oeis_a152458
/- Adapted for Lean 4.33.1 from Peter Graham, The second-order asymptotic of the EKG sequence, Apache 2.0, https://github.com/6/clank-lab/tree/main/results/ekg-sequence .
# Source attributions

All file paths below are relative to this result's folder.

The EKG foundation sources derive from Tomer Haver, *Explicit rates for the
EKG sequence*, version 3, October 4, 2026,
[DOI 10.5281/zenodo.23129632](https://doi.org/10.5281/zenodo.23129632),
which retains the version 2 Lean archive. That deposit designates
Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ .

Relative to that archive, `EKG/PatternCount.lean` replaces a finite
native-evaluation proof with ordinary kernel proofs. The port makes two
tactic-only changes in `EKG/PrimeEstimates.lean` and
`EKG/PrimeStructureObstruction.lean`, and `EKG/PrimeStructureGlobal.lean`
has its module comment updated to match. The PartA, PartB, Counting and
Endpoint modules, together with the theorem adapters and public interface,
are additions. File-level attribution is listed below.
The mathematical argument also credits Lagarias, Rains and Sloane, and
Hofman and Pilipczuk in the manuscript.

Downloaded Lean, mathlib and other dependencies retain their respective
licenses and are not redistributed in this small source bundle.
The following files derive from Haver and are listed here with Haver's CC BY 4.0 attribution,
including the four modified files identified above:

```text
lean/EKG/Asymptotic.lean
lean/EKG/Basic.lean
lean/EKG/Bootstrap.lean
lean/EKG/Canonical.lean
lean/EKG/Clock.lean
lean/EKG/ClockRates.lean
lean/EKG/CompositePositions.lean
lean/EKG/CrossingBounds.lean
lean/EKG/Crossings.lean
lean/EKG/EarlyEvens.lean
lean/EKG/FiniteBase.lean
lean/EKG/Frontier.lean
lean/EKG/HoleCounting.lean
lean/EKG/MainRate.lean
lean/EKG/MissingComposites.lean
lean/EKG/OrdinaryPositions.lean
lean/EKG/PatternCount.lean
lean/EKG/PrimeEstimates.lean
lean/EKG/PrimePatternBase.lean
lean/EKG/PrimeStructure.lean
lean/EKG/PrimeStructureGlobal.lean
lean/EKG/PrimeStructureLarge.lean
lean/EKG/PrimeStructureLocal.lean
lean/EKG/PrimeStructureObstruction.lean
lean/EKG/PrimeStructurePermutation.lean
lean/EKG/RateAssembly.lean
lean/EKG/SelfPairing.lean
lean/EKG/SmoothedPositions.lean
lean/EKG/Span.lean
lean/EKG/Targets.lean
lean/EKG/VerifiedClock.lean
lean/EKG/VerifiedCounts.lean
lean/EKG/VerifiedSpans.lean
```

All other EKG files in `lean/` are new sources covered by the repository's root `LICENSE`. This port combines and trims the sources, shortens the finite checks by sieving modulo six, and uses a Chebyshev bound in place of the prime number theorem. The lemma isLittleO_sqrt_mul_log is from PrimeNumberTheoremAnd/Consequences.lean (Kontorovich, Tao et al., Apache 2.0, https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
-/

-- EKG.PrimeEstimates
section
namespace EKG

open Real Filter Asymptotics
open scoped Topology

noncomputable def realPrimeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
noncomputable def sqrtPrimeCount (x : ℝ) : ℝ := realPrimeCount (Real.sqrt x)
noncomputable def logRate (x : ℝ) : ℝ := x / Real.log x
noncomputable def sqrtLogRate (x : ℝ) : ℝ := Real.sqrt x / Real.log x
noncomputable def logSqRate (x : ℝ) : ℝ := x / Real.log x ^ 2

theorem logRate_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ logRate x :=
  div_nonneg (by linarith) (Real.log_pos hx).le

theorem sqrtLogRate_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ sqrtLogRate x :=
  div_nonneg (Real.sqrt_nonneg x) (Real.log_pos hx).le

theorem eventually_realPrimeCount_le :
    ∀ᶠ x : ℝ in atTop, realPrimeCount x ≤ 3 * logRate x := by
  have hlog : Real.log 4 ≤ (2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have he : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  dsimp [realPrimeCount, logRate]
  calc
    _ ≤ (Real.log 4 + 1) * x / Real.log x := hx
    _ ≤ 3 * (x / Real.log x) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (by linarith) (Real.log_pos hx1).le)

theorem eventually_sqrtPrimeCount_le :
    ∀ᶠ x : ℝ in atTop, sqrtPrimeCount x ≤ 6 * sqrtLogRate x := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually eventually_realPrimeCount_le,
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  dsimp [sqrtPrimeCount, logRate] at hx
  dsimp [sqrtLogRate]
  rw [Real.log_sqrt (by linarith)] at hx
  convert hx using 1 <;> first | rfl | ring

theorem sqrtPrimeCount_isBigO : sqrtPrimeCount =O[atTop] sqrtLogRate := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_gt_atTop (1 : ℝ)]
    with x hx hx1
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sqrtPrimeCount x by
    unfold sqrtPrimeCount realPrimeCount; positivity),
    abs_of_nonneg (sqrtLogRate_nonneg hx1)] using hx

theorem eventually_one_le_sqrtLogRate :
    ∀ᶠ x : ℝ in atTop, 1 ≤ sqrtLogRate x := by
  have h : Real.log =o[atTop] Real.sqrt := by
    change Real.log =o[atTop] (fun x : ℝ => Real.sqrt x)
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num))
  filter_upwards [h.bound (show (0 : ℝ) < 1 by norm_num),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.log_pos hx1), abs_of_nonneg (Real.sqrt_nonneg x), one_mul] at hx
  exact (le_div_iff₀ (Real.log_pos hx1)).mpr (by simpa [sqrtLogRate] using hx)

theorem const_isBigO_sqrtLogRate (A : ℝ) :
    (fun _ : ℝ => A) =O[atTop] sqrtLogRate := by
  apply IsBigO.of_bound ‖A‖
  filter_upwards [eventually_one_le_sqrtLogRate] with x hx
  have hn : 1 ≤ ‖sqrtLogRate x‖ := hx.trans (le_norm_self _)
  simpa using mul_le_mul_of_nonneg_left hn (norm_nonneg A)

theorem sqrtLogRate_sq {x : ℝ} (hx : 0 ≤ x) :
    sqrtLogRate x ^ 2 = logSqRate x := by
  unfold sqrtLogRate logSqRate
  rw [div_pow, Real.sq_sqrt hx]

theorem sqrtPrimeCount_affine_isBigO (c A : ℝ) :
    (fun x => c * sqrtPrimeCount x + A) =O[atTop] sqrtLogRate :=
  (sqrtPrimeCount_isBigO.const_mul_left c).add (const_isBigO_sqrtLogRate A)

theorem sqrtPrimeCount_product_isBigO (c A : ℝ) :
    (fun x => sqrtPrimeCount x * (c * sqrtPrimeCount x + A)) =O[atTop] logSqRate := by
  have h := sqrtPrimeCount_isBigO.mul (sqrtPrimeCount_affine_isBigO c A)
  apply h.congr' (Filter.EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (by simpa only [pow_two] using sqrtLogRate_sq hx)

theorem holes_majorant_isBigO :
    (fun x => sqrtPrimeCount x * (13 * sqrtPrimeCount x + 725))
      =O[atTop] logSqRate := sqrtPrimeCount_product_isBigO 13 725

theorem eventually_holes_majorant_le :
    ∀ᶠ x : ℝ in atTop,
      sqrtPrimeCount x * (13 * sqrtPrimeCount x + 725) ≤ 4818 * logSqRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate,
    eventually_ge_atTop (0 : ℝ)] with x hp hr hx
  have hp0 : 0 ≤ sqrtPrimeCount x := by
    unfold sqrtPrimeCount realPrimeCount; positivity
  have hr0 : 0 ≤ sqrtLogRate x := by linarith
  calc
    _ ≤ (6 * sqrtLogRate x) * (803 * sqrtLogRate x) := by
      apply mul_le_mul hp (by linarith) (by positivity) (by positivity)
    _ = 4818 * logSqRate x := by rw [← sqrtLogRate_sq hx]; ring

theorem primeCounting_sqrt_nat_eq (n : ℕ) :
    (Nat.primeCounting (Nat.sqrt n) : ℝ) = sqrtPrimeCount (n : ℝ) := by
  simp [sqrtPrimeCount, realPrimeCount]

end EKG

end

-- EKG.Asymptotic
section
namespace EKG

open Real Filter Asymptotics
open scoped Topology

theorem logSqRate_le_logRate {x : ℝ} (hx : 0 ≤ x) (hl : 1 ≤ Real.log x) :
    logSqRate x ≤ logRate x := by
  unfold logSqRate logRate
  apply div_le_div_of_nonneg_left hx (by linarith)
  nlinarith

theorem sqrtLogRate_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    sqrtLogRate x * Real.sqrt x = logRate x := by
  unfold sqrtLogRate logRate
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx]

theorem span_bound_of_count_bound {x k D : ℝ}
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hl : 1 ≤ Real.log x) (hcount : k ≤ D * sqrtLogRate x) :
    2 * k ^ 2 + 2 * k * Real.sqrt (k ^ 2 + x) ≤
      (4 * D ^ 2 + 2 * D) * logRate x := by
  have hs : Real.sqrt (k ^ 2 + x) ≤ k + Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x,
        mul_nonneg hk (Real.sqrt_nonneg x)]
  have hr : 0 ≤ sqrtLogRate x := by
    unfold sqrtLogRate
    exact div_nonneg (Real.sqrt_nonneg x) (by linarith)
  have hk2 : k ^ 2 ≤ D ^ 2 * sqrtLogRate x ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ hk (mul_nonneg hD hr)).mpr hcount
  have hmul : k * Real.sqrt x ≤ D * logRate x := by
    calc
      _ ≤ (D * sqrtLogRate x) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg x)
      _ = _ := by rw [mul_assoc, sqrtLogRate_mul_sqrt hx]
  have hsq : k ^ 2 ≤ D ^ 2 * logRate x := by
    calc
      _ ≤ D ^ 2 * logSqRate x := by simpa [sqrtLogRate_sq hx] using hk2
      _ ≤ _ := mul_le_mul_of_nonneg_left (logSqRate_le_logRate hx hl) (sq_nonneg D)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * k by positivity)
  nlinarith

theorem eventually_bootstrap_count_bound : ∀ᶠ x : ℝ in atTop,
    12 * sqrtPrimeCount x + 721 ≤ 793 * sqrtLogRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate]
    with x hp hr
  linarith

noncomputable def spanMajorant (x : ℝ) : ℝ :=
  let k := 12 * sqrtPrimeCount x + 721
  2 * k ^ 2 + 2 * k * Real.sqrt (k ^ 2 + x)

theorem logSqRate_isLittleO_logRate : logSqRate =o[atTop] logRate := by
  apply (isLittleO_iff_tendsto' (by simp [logSqRate, logRate])).mpr
  apply Tendsto.congr' (f₁ := fun x : ℝ => (Real.log x)⁻¹) ?_
    Real.tendsto_log_atTop.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  unfold logSqRate logRate
  field_simp [hn, hl]

theorem sqrtLogRate_isLittleO_logRate : sqrtLogRate =o[atTop] logRate := by
  have hzero : ∀ᶠ x : ℝ in atTop, logRate x = 0 → sqrtLogRate x = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hn : logRate x ≠ 0 :=
      div_ne_zero (by linarith) (ne_of_gt (Real.log_pos hx))
    exact fun h => False.elim (hn h)
  apply (isLittleO_iff_tendsto' hzero).mpr
  apply Tendsto.congr' (f₁ := fun x : ℝ => (Real.sqrt x)⁻¹) ?_
    Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hn : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hx0 : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  unfold sqrtLogRate logRate
  field_simp [hn, hl, hx0]
  nlinarith

theorem holes_majorant_isLittleO_logRate :
    (fun x => sqrtPrimeCount x * (13 * sqrtPrimeCount x + 725))
      =o[atTop] logRate :=
  holes_majorant_isBigO.trans_isLittleO logSqRate_isLittleO_logRate

theorem logRate_le_of_comparable {e t : ℝ} (ht : 0 < t)
    (he : t / 2 ≤ e) (he' : e ≤ 2 * t)
    (hl : 2 * Real.log 2 ≤ Real.log t) : logRate e ≤ 4 * logRate t := by
  have he0 : 0 < e := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : 0 < Real.log t := by linarith
  have hle : Real.log t / 2 ≤ Real.log e := by
    have h := Real.log_le_log (show 0 < t / 2 by positivity) he
    rw [Real.log_div (ne_of_gt ht) (by norm_num)] at h
    linarith
  unfold logRate
  calc
    _ ≤ (2 * t) / Real.log e :=
      div_le_div_of_nonneg_right he' (by linarith)
    _ ≤ (2 * t) / (Real.log t / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = 4 * (t / Real.log t) := by ring

theorem comparable_of_logRate_error {e t C : ℝ}
    (he : 0 < e) (hl : 0 < Real.log e)
    (hlarge : 2 * C ≤ Real.log e)
    (herr : |e - t| ≤ C * logRate e) : t / 2 ≤ e ∧ e ≤ 2 * t := by
  have hhalf : C * logRate e ≤ e / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hl).mpr
    nlinarith
  have ha := abs_le.mp (herr.trans hhalf)
  constructor <;> linarith

theorem logRate_comp_isBigO {ι : Type*} {l : Filter ι} {e t : ι → ℝ}
    (ht : Tendsto t l atTop)
    (he : ∀ᶠ i in l, t i / 2 ≤ e i ∧ e i ≤ 2 * t i) :
    (fun i => logRate (e i)) =O[l] (fun i => logRate (t i)) := by
  apply IsBigO.of_bound 4
  filter_upwards [he, ht.eventually (eventually_gt_atTop (0 : ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (2 * Real.log 2))] with i hi hit hil
  change 2 * Real.log 2 ≤ Real.log (t i) at hil
  have hib := logRate_le_of_comparable hit hi.1 hi.2 hil
  have het : 0 < e i := by linarith [hi.1]
  have hlogt : 0 < Real.log (t i) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hloge : 0 < Real.log (e i) := by
    have h := Real.log_le_log (show 0 < t i / 2 by positivity) hi.1
    rw [Real.log_div (ne_of_gt hit) (by norm_num)] at h
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hp : 0 ≤ logRate (e i) := by unfold logRate; positivity
  have hq : 0 ≤ logRate (t i) := by unfold logRate; positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq] using hib

theorem eventually_comparable_of_logRate_error {ι : Type*} {l : Filter ι}
    {e t : ι → ℝ} (he : Tendsto e l atTop)
    (herr : (fun i => e i - t i) =O[l] (fun i => logRate (e i))) :
    ∀ᶠ i in l, t i / 2 ≤ e i ∧ e i ≤ 2 * t i := by
  obtain ⟨C, _, hb⟩ := herr.exists_nonneg
  filter_upwards [hb.bound, he.eventually (eventually_gt_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp he).eventually
      (eventually_ge_atTop (2 * C))] with i hi hei hli
  have hi' : |e i - t i| ≤ C * logRate (e i) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (logRate_nonneg hei)] using hi
  exact comparable_of_logRate_error (by linarith) (Real.log_pos hei) hli hi'

theorem logRate_error_transfer {ι : Type*} {l : Filter ι} {e t : ι → ℝ}
    (he : Tendsto e l atTop)
    (herr : (fun i => e i - t i) =O[l] (fun i => logRate (e i))) :
    Tendsto t l atTop ∧
      (fun i => e i - t i) =O[l] (fun i => logRate (t i)) := by
  have hc := eventually_comparable_of_logRate_error he herr
  have ht : Tendsto t l atTop := by
    apply tendsto_atTop_mono' l ?_ (he.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [hc] with i hi
    linarith [hi.2]
  exact ⟨ht, herr.trans (logRate_comp_isBigO ht hc)⟩

theorem sqrt_isBigO_logRate : Real.sqrt =O[atTop] logRate := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_one_le_sqrtLogRate, eventually_gt_atTop (1 : ℝ)]
    with x hr hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hls : Real.log x ≤ Real.sqrt x := by
    have h := (le_div_iff₀ hl).mp hr
    simpa only [one_mul] using h
  have hs := mul_le_mul_of_nonneg_right hls (Real.sqrt_nonneg x)
  have h : Real.sqrt x ≤ logRate x := by
    unfold logRate
    apply (le_div_iff₀ hl).mpr
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
    abs_of_nonneg (logRate_nonneg hx), one_mul] using h

noncomputable def positionHoleMajorant (x : ℝ) : ℝ :=
  2 * Real.sqrt x * (13 * sqrtPrimeCount x + 724)

theorem eventually_positionHoleMajorant_le : ∀ᶠ x : ℝ in atTop,
    positionHoleMajorant x ≤ 1604 * logRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate,
    eventually_ge_atTop (0 : ℝ)] with x hp hr hx
  unfold positionHoleMajorant
  calc
    _ ≤ 2 * Real.sqrt x * (802 * sqrtLogRate x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1604 * logRate x := by
      rw [← sqrtLogRate_mul_sqrt hx]
      ring

theorem positionHoleMajorant_nat_le (n : ℕ) :
    ((2 * Nat.sqrt n * (13 * Nat.primeCounting (Nat.sqrt n) + 724) : ℕ) : ℝ)
      ≤ positionHoleMajorant (n : ℝ) := by
  push_cast
  rw [primeCounting_sqrt_nat_eq]
  unfold positionHoleMajorant
  apply mul_le_mul_of_nonneg_right ?_ (by
    unfold sqrtPrimeCount realPrimeCount; positivity)
  exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

end EKG

end

-- EKG.Basic
section
namespace EKG

def SharedPrime (x y : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q ∣ y

theorem sharedPrime_iff_gcd {x y : ℕ} (hx : 0 < x) :
    SharedPrime x y ↔ 1 < Nat.gcd x y := by
  unfold SharedPrime
  rw [← Nat.Prime.not_coprime_iff_dvd]
  change ¬ (Nat.gcd x y = 1) ↔ 1 < Nat.gcd x y
  have hpos := Nat.gcd_pos_of_pos_left y hx
  omega

def UsedBefore (a : ℕ → ℕ) (n m : ℕ) : Prop := ∃ i < n, a i = m

structure GreedySeq where
  a : ℕ → ℕ
  seed_zero : a 0 = 1
  seed_one : a 1 = 2
  positive : ∀ n, 0 < a n
  injective : Function.Injective a
  eligible : ∀ n, 2 ≤ n → SharedPrime (a (n-1)) (a n)
  minimal : ∀ n, 2 ≤ n → ∀ m, 0 < m →
    ¬ UsedBefore a n m → SharedPrime (a (n-1)) m → a n ≤ m

def NextCandidate {n : ℕ} (f : Fin n → ℕ) (b m : ℕ) : Prop :=
  0 < m ∧ (∀ i, f i ≠ m) ∧ SharedPrime b m

noncomputable def chooseNext {n : ℕ} (f : Fin n → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, NextCandidate f b m then Nat.find h else 2

theorem nextCandidate_exists {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : ∃ m, NextCandidate f b m := by
  classical
  obtain ⟨r, hr, hrb⟩ := hb
  let M := Finset.univ.sup f
  have hbound : ∀ i, f i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  have hrpos := hr.pos
  refine ⟨r*(M+1), Nat.mul_pos hrpos (by omega), ?_, ?_⟩
  · intro i he
    have := hbound i
    nlinarith
  · exact ⟨r, hr, hrb, Nat.dvd_mul_right r (M+1)⟩

theorem chooseNext_spec {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : NextCandidate f b (chooseNext f b) := by
  classical
  unfold chooseNext
  have hex := nextCandidate_exists f hb
  simp only [dif_pos hex]
  exact Nat.find_spec hex

theorem chooseNext_le {n b m : ℕ} (f : Fin n → ℕ)
    (hm : NextCandidate f b m) : chooseNext f b ≤ m := by
  classical
  unfold chooseNext
  have hex : ∃ k, NextCandidate f b k := ⟨m, hm⟩
  simp only [dif_pos hex]
  exact Nat.find_min' hex hm

end EKG

end

-- EKG.Canonical
section
namespace EKG

noncomputable def actualA (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else
  chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1))
termination_by n
decreasing_by all_goals omega

@[simp] theorem actualA_zero : actualA 0 = 1 := by rw [actualA]; simp
@[simp] theorem actualA_one : actualA 1 = 2 := by rw [actualA]; simp

theorem actualA_step (n : ℕ) (hn : 2 ≤ n) :
    actualA n = chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1)) := by
  rw [actualA]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

theorem actualA_properties (n : ℕ) :
    0 < actualA n ∧ (1 ≤ n → ∃ r, r.Prime ∧ r ∣ actualA n) ∧
    ∀ i < n, actualA i ≠ actualA n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hprev := ih (n-1) (by omega)
      have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
        (hprev.2.1 (by omega))
      rw [← actualA_step n hn] at hspec
      refine ⟨hspec.1, ?_, ?_⟩
      · intro _
        obtain ⟨r, hr, _, hrc⟩ := hspec.2.2
        exact ⟨r, hr, hrc⟩
      · intro i hi
        exact hspec.2.1 ⟨i, hi⟩
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc
      · subst n
        refine ⟨by simp, ?_, ?_⟩ <;> intros <;> omega
      · subst n
        refine ⟨by simp, ?_, ?_⟩
        · intro _
          exact ⟨2, Nat.prime_two, by simp⟩
        · intro i hi
          have : i = 0 := by omega
          subst i
          simp

theorem actualA_injective : Function.Injective actualA := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hc | hc
  · exact (actualA_properties j).2.2 i hc hij
  · exact (actualA_properties i).2.2 j hc hij.symm

theorem actualA_eligible (n : ℕ) (hn : 2 ≤ n) :
    SharedPrime (actualA (n-1)) (actualA n) := by
  have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
    ((actualA_properties (n-1)).2.1 (by omega))
  rw [← actualA_step n hn] at hspec
  exact hspec.2.2

theorem actualA_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : SharedPrime (actualA (n-1)) m) : actualA n ≤ m := by
  rw [actualA_step n hn]
  apply chooseNext_le
  refine ⟨hm, ?_, helig⟩
  intro i he
  exact hfree ⟨i.val, i.isLt, he⟩

noncomputable def canonical : GreedySeq where
  a := actualA
  seed_zero := actualA_zero
  seed_one := actualA_one
  positive := fun n => (actualA_properties n).1
  injective := actualA_injective
  eligible := actualA_eligible
  minimal := actualA_minimal

end EKG

end

-- EKG.Crossings
section
namespace EKG

def above (a : ℕ → ℕ) (X n : ℕ) : ℕ := if X ≤ a n then 1 else 0

def upCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => upCount a X n + if a n < X ∧ X ≤ a (n + 1) then 1 else 0

def downCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => downCount a X n + if X ≤ a n ∧ a (n + 1) < X then 1 else 0

theorem crossing_balance (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n + above a X 0 = downCount a X n + above a X n := by
  induction n with
  | zero => simp [upCount, downCount]
  | succ n ih =>
    simp only [upCount, downCount]
    by_cases h : X ≤ a n <;> by_cases h' : X ≤ a (n + 1)
    all_goals simp [above, h, h', Nat.not_lt_of_ge, Nat.lt_of_not_ge] at *
    all_goals omega

theorem downCount_le_upCount (a : ℕ → ℕ) (X n : ℕ) (hstart : a 0 < X) :
    downCount a X n ≤ upCount a X n := by
  have h := crossing_balance a X n
  have hzero : above a X 0 = 0 := by simp [above, Nat.not_le_of_lt hstart]
  rw [hzero] at h
  omega

theorem smaller_multiple_used (s : GreedySeq) {n q m : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqb : q ∣ s.a (n-1))
    (hm : 0 < m) (hqm : q ∣ m) (hlt : m < s.a n) : UsedBefore s.a n m := by
  by_contra hfree
  have := s.minimal n hn m hm hfree ⟨q, hq, hqb, hqm⟩
  omega

end EKG

end

-- EKG.Frontier
section
namespace EKG

theorem unused_even_exists (s : GreedySeq) (t : ℕ) :
    ∃ m, 0 < m ∧ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨2*(M+1), by omega, Nat.dvd_mul_right 2 (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  omega

noncomputable def frontier (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_even_exists s t)

theorem frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < frontier s t ∧ 2 ∣ frontier s t ∧
      ¬ UsedBefore s.a (t+1) (frontier s t) := by
  classical
  exact Nat.find_spec (unused_even_exists s t)

theorem frontier_le (s : GreedySeq) (t m : ℕ) (hm : 0 < m)
    (heven : 2 ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    frontier s t ≤ m := by
  classical
  exact Nat.find_min' (unused_even_exists s t) ⟨hm, heven, hfree⟩

theorem frontier_monotone (s : GreedySeq) : Monotone (frontier s) := by
  classical
  intro t u htu
  change Nat.find (unused_even_exists s t) ≤ frontier s u
  apply Nat.find_min'
  have hu := frontier_spec s u
  refine ⟨hu.1, hu.2.1, ?_⟩
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

theorem frontier_prime_count_monotone (s : GreedySeq) :
    Monotone (fun t => Nat.primeCounting (Nat.sqrt (frontier s t))) := by
  intro t u htu
  exact Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (frontier_monotone s htu))

noncomputable def earlyEvenCount (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.range (t+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s t < w)).card

theorem smaller_even_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (hlt : m < frontier s t) :
    UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := frontier_le s t m hm heven hfree
  omega

theorem frontier_ne_used (s : GreedySeq) {i t : ℕ} (hi : i ≤ t) :
    s.a i ≠ frontier s t := by
  intro he
  exact (frontier_spec s t).2.2 ⟨i, by omega, he⟩

theorem frontier_ge_four (s : GreedySeq) {t : ℕ} (ht : 1 ≤ t) :
    4 ≤ frontier s t := by
  have hp := frontier_spec s t
  have hne : frontier s t ≠ 2 := by
    intro he
    exact hp.2.2 ⟨1, by omega, s.seed_one.trans he.symm⟩
  obtain ⟨k, hk⟩ := hp.2.1
  omega

theorem next_after_even_le_frontier (s : GreedySeq) {i : ℕ}
    (heven : 2 ∣ s.a i) : s.a (i+1) ≤ frontier s i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at heven
    norm_num at heven
  have hp := frontier_spec s i
  apply s.minimal (i+1) (by omega) (frontier s i) hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (frontier s i) from
    ⟨2, Nat.prime_two, heven, hp.2.1⟩)

theorem next_after_even_lt_final_frontier (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) : s.a (i+1) < frontier s t := by
  have hle := (next_after_even_le_frontier s heven).trans
    (frontier_monotone s (by omega : i ≤ t))
  exact lt_of_le_of_ne hle (frontier_ne_used s (by omega))

theorem early_even_forces_down (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) (hearly : frontier s t < s.a i) :
    frontier s t ≤ s.a i ∧ s.a (i+1) < frontier s t :=
  ⟨hearly.le, next_after_even_lt_final_frontier s hit heven⟩

theorem unused_multiple_exists (s : GreedySeq) (q : ℕ) (hq : 0 < q) (t : ℕ) :
    ∃ m, 0 < m ∧ q ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  have hqone : 1 ≤ q := hq
  refine ⟨q*(M+1), Nat.mul_pos hq (by omega), Nat.dvd_mul_right q (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  have hmul : M+1 ≤ q*(M+1) := by nlinarith
  omega

noncomputable def multipleFrontier (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_multiple_exists s q hqpos t)

theorem multipleFrontier_spec (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) (t : ℕ) :
    0 < multipleFrontier s q hqpos t ∧ q ∣ multipleFrontier s q hqpos t ∧
      ¬ UsedBefore s.a (t+1) (multipleFrontier s q hqpos t) := by
  classical
  exact Nat.find_spec (unused_multiple_exists s q hqpos t)

theorem multipleFrontier_le (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t m : ℕ) (hm : 0 < m) (hqm : q ∣ m)
    (hfree : ¬ UsedBefore s.a (t+1) m) : multipleFrontier s q hqpos t ≤ m := by
  classical
  exact Nat.find_min' (unused_multiple_exists s q hqpos t) ⟨hm, hqm, hfree⟩

theorem smaller_multiple_used_before_frontier (s : GreedySeq) (q : ℕ)
    (hqpos : 0 < q) {t m : ℕ} (hm : 0 < m) (hqm : q ∣ m)
    (hlt : m < multipleFrontier s q hqpos t) : UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := multipleFrontier_le s q hqpos t m hm hqm hfree
  omega

noncomputable def multiple3Frontier (s : GreedySeq) (t : ℕ) : ℕ :=
  multipleFrontier s 3 (by omega) t

theorem multiple3Frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < multiple3Frontier s t ∧ 3 ∣ multiple3Frontier s t ∧
      ¬ UsedBefore s.a (t+1) (multiple3Frontier s t) := by
  exact multipleFrontier_spec s 3 (by omega) t

theorem smaller_multiple3_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (hthree : 3 ∣ m) (hlt : m < multiple3Frontier s t) :
    UsedBefore s.a (t+1) m := by
  exact smaller_multiple_used_before_frontier s 3 (by omega) hm hthree hlt

theorem multiple6_interval_card_le_earlyEvenCount (s : GreedySeq) (t : ℕ) :
    (Finset.Ico (frontier s t / 6 + 1) ((multiple3Frontier s t + 5) / 6)).card ≤
      earlyEvenCount s t := by
  classical
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun k : ℕ => 6*k)
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have he : frontier s t < 6*k := by omega
    have hb : 6*k < multiple3Frontier s t := by omega
    have hu := smaller_multiple3_used s (by omega : 0 < 6*k)
      (⟨2*k, by omega⟩ : 3 ∣ 6*k) hb
    obtain ⟨i, hi, hval⟩ := hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hval⟩, ?_⟩
    exact ⟨⟨3*k, by dsimp; omega⟩, he⟩
  · intro i _ j _ hij
    dsimp at hij
    omega

theorem multiple3Frontier_le_frontier_add (s : GreedySeq) (t : ℕ) :
    multiple3Frontier s t ≤ frontier s t + 6 * earlyEvenCount s t + 6 := by
  have hc := multiple6_interval_card_le_earlyEvenCount s t
  rw [Nat.card_Ico] at hc
  omega

theorem frontier_advance_of_only_new_even (s : GreedySeq) {u t : ℕ}
    (hut : u ≤ t)
    (hnew : ∀ i, u < i → i ≤ t → 2 ∣ s.a i → s.a i = frontier s u) :
    frontier s t ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  classical
  have hc : (Finset.Ico (frontier s u / 2 + 1) (frontier s t / 2)).card ≤
      earlyEvenCount s u := by
    unfold earlyEvenCount
    apply Finset.card_le_card_of_injOn (fun k : ℕ => 2*k)
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have he : frontier s u < 2*k := by omega
      have hb : 2*k < frontier s t := by omega
      have hd : 2 ∣ 2*k := ⟨k, rfl⟩
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega : 0 < 2*k) hd hb
      have hiu : i ≤ u := by
        by_contra h
        have heq := hnew i (by omega) (by omega) (by rw [hval]; exact hd)
        omega
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩,
        hd, he⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [Nat.card_Ico] at hc
  have hmono := frontier_monotone s hut
  obtain ⟨ku, hu⟩ := (frontier_spec s u).2.1
  obtain ⟨kt, ht⟩ := (frontier_spec s t).2.1
  omega

theorem frontier_advance_three (s : GreedySeq) (u : ℕ)
    (hfirst : s.a (u+1) = frontier s u)
    (hsecond : ¬ 2 ∣ s.a (u+2)) (hthird : ¬ 2 ∣ s.a (u+3)) :
    frontier s (u+3) ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  apply frontier_advance_of_only_new_even s (by omega : u ≤ u+3)
  intro i hi hit heven
  have hc : i = u+1 ∨ i = u+2 ∨ i = u+3 := by omega
  rcases hc with rfl | rfl | rfl
  · exact hfirst
  · exact False.elim (hsecond heven)
  · exact False.elim (hthird heven)

theorem frontier_advance_tick_block (s : GreedySeq) {k p : ℕ} (hk : 3 ≤ k)
    (hfirst : s.a (k-2) = 2*p) (hsecond : ¬ 2 ∣ s.a (k-1))
    (hthird : ¬ 2 ∣ s.a k) (he : frontier s (k-3) = 2*p) :
    frontier s k ≤ 2*p + 2 * earlyEvenCount s (k-3) + 2 := by
  have h1 : k-3+1 = k-2 := by omega
  have h2 : k-3+2 = k-1 := by omega
  have h3 : k-3+3 = k := by omega
  have hb := frontier_advance_three s (k-3)
    (by rw [h1]; exact hfirst.trans he.symm)
    (by rwa [h2]) (by rwa [h3])
  simpa only [h3, he] using hb

end EKG

end

-- EKG.PrimeStructure
section
namespace EKG

def NewPrimeAt (s : GreedySeq) (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ s.a n ∧ ∀ i < n, ¬ p ∣ s.a i

theorem newPrime_two_seed (s : GreedySeq) : NewPrimeAt s 1 2 := by
  refine ⟨Nat.prime_two, by rw [s.seed_one], ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [s.seed_zero]
  omega

theorem newPrime_index (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ≤ n := by
  have hp := h.1.two_le
  by_contra hn
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with hc | hc <;> subst n
  · have hd := h.2.1
    rw [s.seed_zero] at hd
    have := Nat.le_of_dvd (by omega : 0 < 1) hd
    omega
  · have hd := h.2.1
    rw [s.seed_one] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega

theorem newPrime_unused_multiple (s : GreedySeq) {n p k : ℕ}
    (h : NewPrimeAt s n p) : ¬ UsedBefore s.a n (k*p) := by
  rintro ⟨i, hi, he⟩
  apply h.2.2 i hi
  rw [he]
  exact Nat.dvd_mul_left p k

theorem term_unused (s : GreedySeq) (n : ℕ) : ¬ UsedBefore s.a n (s.a n) := by
  rintro ⟨i, hi, he⟩
  have := s.injective he
  omega

theorem firstMultiple_eq_mul (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s.a (n-1) ∧ s.a n = q*p ∧ q ≠ p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, hqm⟩ := s.eligible n hn
  have hqp : q ≠ p := by
    intro he
    subst q
    exact h.2.2 (n-1) (by omega) hqb
  have hprod : q*p ∣ s.a n := by
    obtain ⟨k, hk⟩ := h.2.1
    have hqk : q ∣ k := by
      rcases hq.dvd_mul.mp (hk ▸ hqm) with hqdiv | hqdiv
      · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
        · exact (hq.ne_one he).elim
        · exact (hqp he).elim
      · exact hqdiv
    obtain ⟨l, hl⟩ := hqk
    refine ⟨l, ?_⟩
    rw [hk, hl]
    ring
  have hlo : q*p ≤ s.a n := Nat.le_of_dvd (s.positive n) hprod
  have hhi : s.a n ≤ q*p := s.minimal n hn (q*p)
    (Nat.mul_pos hq.pos h.1.pos) (newPrime_unused_multiple s h)
    ⟨q, hq, hqb, Nat.dvd_mul_right q p⟩
  exact ⟨q, hq, hqb, le_antisymm hhi hlo, hqp⟩

theorem firstMultiple_next_prime (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a (n+1) = p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, hqp⟩ := firstMultiple_eq_mul s h hp2
  have hunused : ¬ UsedBefore s.a (n+1) p := by
    rintro ⟨i, hi, he⟩
    by_cases hin : i < n
    · apply h.2.2 i hin
      rw [he]
    · have hi' : i = n := by omega
      subst i
      rw [he] at heq
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  have hprev : n+1-1 = n := by omega
  have hle : s.a (n+1) ≤ p := by
    apply s.minimal (n+1) (by omega) p h.1.pos hunused
    rw [hprev]
    exact ⟨p, h.1, h.2.1, dvd_refl p⟩
  obtain ⟨r, hr, hrc, hrnext⟩ := s.eligible (n+1) (by omega)
  rw [hprev, heq] at hrc
  rcases hr.dvd_mul.mp hrc with hrq | hrp
  · rcases (Nat.dvd_prime hq).mp hrq with he | he
    · exact (hr.ne_one he).elim
    · subst r
      have hfree : ¬ UsedBefore s.a n (s.a (n+1)) := by
        rintro ⟨i, hi, hei⟩
        have := s.injective hei
        omega
      have hbad := s.minimal n hn (s.a (n+1)) (s.positive (n+1)) hfree
        ⟨q, hq, hqb, hrnext⟩
      rw [heq] at hbad
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  · rcases (Nat.dvd_prime h.1).mp hrp with he | he
    · exact (hr.ne_one he).elim
    · subst r
      exact le_antisymm hle (Nat.le_of_dvd (s.positive (n+1)) hrnext)

theorem smaller_divisor_seen (s : GreedySeq) {n p r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hr : 0 < r) (hrp : r < p) :
    ∃ i < n, r ∣ s.a i := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  by_contra hnone
  have hfree : ¬ UsedBefore s.a n (q*r) := by
    rintro ⟨i, hi, hei⟩
    apply hnone
    refine ⟨i, hi, ?_⟩
    rw [hei]
    exact Nat.dvd_mul_left r q
  have hbad := s.minimal n hn (q*r) (Nat.mul_pos hq.pos hr) hfree
    ⟨q, hq, hqb, Nat.dvd_mul_right q r⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

theorem prior_prime_lt (s : GreedySeq) {n p i r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hi : i < n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp := h.1.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact h.2.2 i hi hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  let j := Nat.find hex
  have hji : j ≤ i := Nat.find_min' hex hrdiv
  have hnewr : NewPrimeAt s j r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, hkj, hkdiv⟩ := smaller_divisor_seen s hnewr hr2 h.1.pos hpr
  exact h.2.2 k (by omega) hkdiv

theorem lower_multiple_used (s : GreedySeq) {n p q k : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq : q.Prime)
    (hqb : q ∣ s.a (n-1)) (heq : s.a n = q*p)
    (hk : 0 < k) (hkp : k < p) : UsedBefore s.a n (q*k) := by
  by_contra hfree
  have hbad := s.minimal n (newPrime_index s h hp2) (q*k)
    (Nat.mul_pos hq.pos hk) hfree ⟨q, hq, hqb, Nat.dvd_mul_right q k⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

theorem primeFactor_lt_absent (s : GreedySeq) {p i r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp' := hp.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact habs i hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  have hnew : NewPrimeAt s (Nat.find hex) r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, _, hkdiv⟩ := smaller_divisor_seen s hnew hr2 hp.pos hpr
  exact habs k hkdiv

theorem bounded_if_prime_absent (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n) :
    ∀ n, s.a n < p*p+1 := by
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨r, hr, hrprev, _⟩ := s.eligible n hn
    have hrp := primeFactor_lt_absent s hp hp2 habs hr hrprev
    have hfree : ¬ UsedBefore s.a n (r*p) := by
      rintro ⟨i, _, hei⟩
      apply habs i
      rw [hei]
      exact Nat.dvd_mul_left p r
    have hle := s.minimal n hn (r*p) (Nat.mul_pos hr.pos hp.pos) hfree
      ⟨r, hr, hrprev, Nat.dvd_mul_right r p⟩
    nlinarith
  · have hc : n = 0 ∨ n = 1 := by omega
    have hp' := hp.two_le
    rcases hc with hc | hc <;> subst n
    · rw [s.seed_zero]; nlinarith
    · rw [s.seed_one]; nlinarith

theorem every_prime_introduced (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, NewPrimeAt s n p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, newPrime_two_seed s⟩
  have hex : ∃ n, p ∣ s.a n := by
    by_contra hnone
    have habs : ∀ n, ¬ p ∣ s.a n := by
      intro n hn
      exact hnone ⟨n, hn⟩
    have hbound := bounded_if_prime_absent s hp hp2 habs
    let f : ℕ → Fin (p*p+1) := fun n => ⟨s.a n, hbound n⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply s.injective
      exact congrArg Fin.val hij
    haveI : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  refine ⟨Nat.find hex, hp, Nat.find_spec hex, ?_⟩
  intro i hi
  exact Nat.find_min hex hi

theorem primeOccurrenceIntro (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hnext := firstMultiple_next_prime s hn hp2
  have hindex : n+1 = i := s.injective (hnext.trans heq.symm)
  have hn2 := newPrime_index s hn hp2
  refine ⟨by omega, ?_⟩
  have he : i-1 = n := by omega
  simpa [he] using hn

end EKG

end

-- EKG.PrimeStructurePermutation
section
namespace EKG

theorem every_positive_divisor_has_multiple (s : GreedySeq) {d : ℕ}
    (hd : 0 < d) : ∃ n, d ∣ s.a n := by
  obtain ⟨p, hpd, hp⟩ := Nat.exists_infinite_primes (d+3)
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  obtain ⟨i, _, hi⟩ := smaller_divisor_seen s hn (by omega) hd (by omega)
  exact ⟨i, hi⟩

theorem multiples_unbounded (s : GreedySeq) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ n, d ∣ s.a n ∧ M < s.a n := by
  obtain ⟨n, hn⟩ := every_positive_divisor_has_multiple s
    (Nat.mul_pos hd (by omega : 0 < M+1))
  have hlo := Nat.le_of_dvd (s.positive n) hn
  refine ⟨n, dvd_trans (Nat.dvd_mul_right d (M+1)) hn, ?_⟩
  nlinarith

theorem every_positive_occurs (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃ n, s.a n = m := by
  classical
  by_cases hm1 : m = 1
  · exact ⟨0, s.seed_zero.trans hm1.symm⟩
  by_contra hnone
  have hfree : ∀ n, ¬ UsedBefore s.a n m := by
    rintro n ⟨i, _, hi⟩
    exact hnone ⟨i, hi⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let D := {n : ℕ // m ∣ s.a n}
  have hnext : ∀ n : D, s.a (n.val+1) ≤ m := by
    intro n
    have hn : 1 ≤ n.val := by
      by_contra hn
      have hn0 : n.val = 0 := by omega
      have hd := n.property
      rw [hn0, s.seed_zero] at hd
      have := Nat.le_of_dvd (by omega : 0 < 1) hd
      omega
    apply s.minimal (n.val+1) (by omega) m hm (hfree _)
    have he : n.val+1-1 = n.val := by omega
    rw [he]
    exact ⟨p, hp, dvd_trans hpm n.property, hpm⟩
  let f : D → Fin (m+1) := fun n => ⟨s.a (n.val+1), by have := hnext n; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : s.a (i.val+1) = s.a (j.val+1) := congrArg Fin.val hij
    have he' := s.injective he
    apply Subtype.ext
    omega
  haveI : Finite D := Finite.of_injective f hf
  letI : Fintype D := Fintype.ofFinite D
  let M := Finset.univ.sup (fun n : D => s.a n.val)
  obtain ⟨n, hdiv, hlarge⟩ := multiples_unbounded s hm M
  have hbound : s.a n ≤ M :=
    Finset.le_sup (f := fun n : D => s.a n.val) (Finset.mem_univ (⟨n, hdiv⟩ : D))
  omega

end EKG

end

-- EKG.Clock
section
namespace EKG

theorem finite_positive_interval_eventually_used (s : GreedySeq) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → ∀ m, 0 < m → m ≤ B → UsedBefore s.a (t+1) m := by
  classical
  let hit := fun j : ℕ => Nat.find (every_positive_occurs s (Nat.succ_pos j))
  let T := (Finset.range B).sup hit
  refine ⟨T, ?_⟩
  intro t ht m hm hB
  have hindex : m-1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hbound : hit (m-1) ≤ T := Finset.le_sup hindex
  have hval : s.a (hit (m-1)) = m := by
    have h := Nat.find_spec (every_positive_occurs s (Nat.succ_pos (m-1)))
    have he : m-1+1 = m := by omega
    simpa only [hit, Nat.succ_eq_add_one, he] using h
  exact ⟨hit (m-1), by omega, hval⟩

theorem frontier_eventually_gt (s : GreedySeq) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → B < frontier s t := by
  obtain ⟨T, hT⟩ := finite_positive_interval_eventually_used s B
  refine ⟨T, ?_⟩
  intro t ht
  by_contra h
  have hp := frontier_spec s t
  exact hp.2.2 (hT t ht _ hp.1 (by omega))

theorem frontier_tendsto_atTop (s : GreedySeq) :
    Filter.Tendsto (frontier s) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨T, hT⟩ := frontier_eventually_gt s B
  exact ⟨T, fun t ht => (hT t ht).le⟩

namespace Clock

noncomputable def usedValues (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (t+1)).image s.a

theorem mem_usedValues (s : GreedySeq) (t m : ℕ) :
    m ∈ usedValues s t ↔ UsedBefore s.a (t+1) m := by
  classical
  simp only [usedValues, Finset.mem_image, Finset.mem_range, UsedBefore]

theorem usedValues_card (s : GreedySeq) (t : ℕ) :
    (usedValues s t).card = t+1 := by
  classical
  rw [usedValues, Finset.card_image_of_injective _ s.injective, Finset.card_range]

theorem usedValues_positive (s : GreedySeq) {t m : ℕ} (hm : m ∈ usedValues s t) :
    0 < m := by
  obtain ⟨i, _, hi⟩ := (mem_usedValues s t m).mp hm
  exact hi ▸ s.positive i

theorem frontier_not_mem_usedValues (s : GreedySeq) (t : ℕ) :
    frontier s t ∉ usedValues s t := by
  intro hm
  exact (frontier_spec s t).2.2 ((mem_usedValues s t _).mp hm)

noncomputable def usedBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => m < frontier s t)

noncomputable def usedAbove (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => frontier s t < m)

noncomputable def missingBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact Finset.Ico 1 (frontier s t) \ usedValues s t

noncomputable def oddAbove (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => ¬ 2 ∣ m ∧ frontier s t < m)

noncomputable def missingPrimes (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (missingBelow s t).filter Nat.Prime

noncomputable def holes (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (missingBelow s t).filter (fun m => ¬ m.Prime)

noncomputable def tickAbove (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) : Finset ℕ := by
  classical
  exact (oddAbove s t).filter tick

noncomputable def nonTickOddAbove (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) : Finset ℕ := by
  classical
  exact (oddAbove s t).filter (fun m => ¬ tick m)

theorem missingBelow_spec (s : GreedySeq) {t m : ℕ} (hm : m ∈ missingBelow s t) :
    1 < m ∧ m < frontier s t ∧ ¬ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  classical
  obtain ⟨hinterval, hfree⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp hinterval
  have hnot : ¬ UsedBefore s.a (t+1) m :=
    fun hu => hfree ((mem_usedValues s t m).mpr hu)
  have hne : m ≠ 1 := by
    intro he
    apply hnot
    exact ⟨0, by omega, s.seed_zero.trans he.symm⟩
  refine ⟨by omega, hlt, ?_, hnot⟩
  intro heven
  exact hnot (smaller_even_used s (by omega) heven hlt)

theorem used_below_above_card (s : GreedySeq) (t : ℕ) :
    (usedBelow s t).card + (usedAbove s t).card = t+1 := by
  classical
  have hfilter : (usedValues s t).filter (fun m => ¬ m < frontier s t) =
      usedAbove s t := by
    ext m
    simp only [usedAbove, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hge⟩
      have hne : m ≠ frontier s t := by
        intro he
        exact frontier_not_mem_usedValues s t (he ▸ hm)
      exact ⟨hm, by omega⟩
    · rintro ⟨hm, hgt⟩
      exact ⟨hm, by omega⟩
  have hc := Finset.card_filter_add_card_filter_not (s := usedValues s t)
    (fun m => m < frontier s t)
  rw [hfilter, usedValues_card] at hc
  exact hc

theorem used_below_missing_card (s : GreedySeq) (t : ℕ) :
    (usedBelow s t).card + (missingBelow s t).card = frontier s t - 1 := by
  classical
  have heq : usedBelow s t = Finset.Ico 1 (frontier s t) ∩ usedValues s t := by
    ext m
    simp only [usedBelow, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hlt⟩
      exact ⟨⟨usedValues_positive s hm, hlt⟩, hm⟩
    · rintro ⟨⟨_, hlt⟩, hm⟩
      exact ⟨hm, hlt⟩
  have hc := Finset.card_sdiff_add_card_inter (Finset.Ico 1 (frontier s t))
    (usedValues s t)
  rw [← heq, Nat.card_Ico] at hc
  change (missingBelow s t).card + (usedBelow s t).card = frontier s t - 1 at hc
  omega

theorem even_odd_above_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t + (oddAbove s t).card = (usedAbove s t).card := by
  classical
  have heq : (usedAbove s t).filter (fun m => 2 ∣ m) =
      (usedValues s t).filter (fun m => 2 ∣ m ∧ frontier s t < m) := by
    ext m
    simp only [usedAbove, Finset.mem_filter]
    tauto
  have hoq : (usedAbove s t).filter (fun m => ¬ 2 ∣ m) = oddAbove s t := by
    ext m
    simp only [usedAbove, oddAbove, Finset.mem_filter]
    tauto
  have hc := Finset.card_filter_add_card_filter_not (s := usedAbove s t) (fun m => 2 ∣ m)
  rw [heq, hoq] at hc
  exact hc

theorem missing_prime_holes_card (s : GreedySeq) (t : ℕ) :
    (missingPrimes s t).card + (holes s t).card = (missingBelow s t).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := missingBelow s t) Nat.Prime

theorem tick_nontick_odd_above_card (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    (tickAbove s t tick).card + (nonTickOddAbove s t tick).card = (oddAbove s t).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := oddAbove s t) tick

theorem clock_balance (s : GreedySeq) (t : ℕ) :
    t+1 + (missingBelow s t).card + 1 =
      frontier s t + earlyEvenCount s t + (oddAbove s t).card := by
  have hused := used_below_above_card s t
  have hmissing := used_below_missing_card s t
  have habove := even_odd_above_card s t
  have hp := (frontier_spec s t).1
  omega

theorem clock_identity (s : GreedySeq) (t : ℕ) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingBelow s t).card : ℤ) - (earlyEvenCount s t : ℤ) -
        ((oddAbove s t).card : ℤ) := by
  have h := clock_balance s t
  omega

theorem clock_identity_prime_holes (s : GreedySeq) (t : ℕ) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingPrimes s t).card : ℤ) + ((holes s t).card : ℤ) -
        (earlyEvenCount s t : ℤ) - ((oddAbove s t).card : ℤ) := by
  have h := clock_identity s t
  have hp := missing_prime_holes_card s t
  omega

theorem clock_identity_with_ticks (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingPrimes s t).card : ℤ) - ((tickAbove s t tick).card : ℤ) +
        ((holes s t).card : ℤ) - (earlyEvenCount s t : ℤ) -
        ((nonTickOddAbove s t tick).card : ℤ) := by
  have h := clock_identity_prime_holes s t
  have ht := tick_nontick_odd_above_card s t tick
  omega

theorem clock_identity_from_interval_counts (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (primeInterval tickInterval primeError tickError : ℕ)
    (hprime : (missingPrimes s t).card = primeInterval + primeError)
    (htick : (tickAbove s t tick).card + tickError = tickInterval) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + (primeInterval : ℤ) - (tickInterval : ℤ) + ((holes s t).card : ℤ) -
        (earlyEvenCount s t : ℤ) - ((nonTickOddAbove s t tick).card : ℤ) +
        ((primeError + tickError : ℕ) : ℤ) := by
  have h := clock_identity_with_ticks s t tick
  omega

theorem missingPrimes_card_le_primeCounting (s : GreedySeq) (t : ℕ) :
    (missingPrimes s t).card ≤ Nat.primeCounting (frontier s t) := by
  classical
  calc
    (missingPrimes s t).card ≤ ((frontier s t + 1).primesBelow).card := by
      apply Finset.card_le_card
      intro m hm
      obtain ⟨hmissing, hp⟩ := Finset.mem_filter.mp hm
      have hs := missingBelow_spec s hmissing
      exact Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
    _ = Nat.primeCounting (frontier s t) := by
      rw [Nat.primesBelow_card_eq_primeCounting']
      rfl

theorem nonTickOddAbove_card_le_span (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (Top : ℕ)
    (hTop : ∀ m ∈ nonTickOddAbove s t tick, m ≤ Top) :
    (nonTickOddAbove s t tick).card ≤ Top - frontier s t := by
  classical
  calc
    (nonTickOddAbove s t tick).card ≤ (Finset.Ioc (frontier s t) Top).card := by
      apply Finset.card_le_card
      intro m hm
      have hodd := (Finset.mem_filter.mp hm).1
      have hhigh := (Finset.mem_filter.mp hodd).2.2
      exact Finset.mem_Ioc.mpr ⟨hhigh, hTop m hm⟩
    _ = Top - frontier s t := Nat.card_Ioc (frontier s t) Top

theorem clock_abs_le_counts (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + ((missingPrimes s t).card : ℤ) + ((holes s t).card : ℤ) +
        (earlyEvenCount s t : ℤ) + ((tickAbove s t tick).card : ℤ) +
        ((nonTickOddAbove s t tick).card : ℤ) := by
  have h := clock_identity_with_ticks s t tick
  apply abs_le.mpr
  constructor <;> omega

theorem clock_abs_le_prime_and_span (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (Top : ℕ)
    (hTick : (tickAbove s t tick).card ≤ Nat.primeCounting (frontier s t))
    (hTop : ∀ m ∈ nonTickOddAbove s t tick, m ≤ Top) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + 2 * (Nat.primeCounting (frontier s t) : ℤ) + ((holes s t).card : ℤ) +
        (earlyEvenCount s t : ℤ) + ((Top - frontier s t : ℕ) : ℤ) := by
  have h := clock_abs_le_counts s t tick
  have hp := missingPrimes_card_le_primeCounting s t
  have hspan := nonTickOddAbove_card_le_span s t tick Top hTop
  omega

end Clock
end EKG

end

-- EKG.PrimeStructureLocal
section
namespace EKG

theorem unused_prime_multiple_exists (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    ∃ m, 0 < m ∧ p ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨p*(M+1), Nat.mul_pos hp (by omega), Nat.dvd_mul_right p (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  nlinarith

noncomputable def leastUnusedMultiple (s : GreedySeq) (t p : ℕ) (hp : 0 < p) : ℕ := by
  classical
  exact Nat.find (unused_prime_multiple_exists s t p hp)

theorem after_prime_eq_multiple (s : GreedySeq) {t p k : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) (hk : 0 < k)
    (hfree : ¬ UsedBefore s.a (t+1) (k*p))
    (hsmall : ∀ j, 0 < j → j < k → UsedBefore s.a (t+1) (j*p)) :
    s.a (t+1) = k*p := by
  have hprev : t+1-1 = t := by omega
  have hle : s.a (t+1) ≤ k*p := by
    apply s.minimal (t+1) (by omega) _ (Nat.mul_pos hk hp.pos) hfree
    rw [hprev, heq]
    exact ⟨p, hp, dvd_refl p, Nat.dvd_mul_left p k⟩
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  rw [hprev, heq] at hrprev
  have hrp : r = p := by
    rcases (Nat.dvd_prime hp).mp hrprev with he | he
    · exact (hr.ne_one he).elim
    · exact he
  subst r
  obtain ⟨j, hj⟩ := hrnext
  have hpos := s.positive (t+1)
  have hp0 := hp.pos
  have hj0 : 0 < j := by
    by_contra h
    have hjz : j = 0 := by omega
    rw [hjz, Nat.mul_zero] at hj
    omega
  have hjk : k ≤ j := by
    by_contra h
    have hu := hsmall j hj0 (by omega)
    apply term_unused s (t+1)
    simpa [hj, Nat.mul_comm] using hu
  apply le_antisymm hle
  nlinarith

theorem prime_multiples_after_prime (s : GreedySeq) {n p q x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = q*p)
    (hx : p ∣ x) :
    UsedBefore s.a (n+2) x ↔ x = q*p ∨ x = p := by
  have hnext := firstMultiple_next_prime s h hp2
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n
    · exact (h.2.2 i hin (hei ▸ hx)).elim
    · have hc : i = n ∨ i = n+1 := by omega
      rcases hc with hc | hc <;> subst i
      · exact Or.inl (hei.symm.trans heq)
      · exact Or.inr (hei.symm.trans hnext)
  · rintro (hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, hnext.trans hx.symm⟩

theorem firstMultiple_next_three_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    s.a (n+2) = 3*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (3*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 3)]
    omega
  have hsmall : ∀ j, 0 < j → j < 3 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj3
    have hc : j = 1 ∨ j = 2 := by omega
    rcases hc with hc | hc <;> subst j
    · exact ⟨n+1, by omega, by simpa using hnext⟩
    · exact ⟨n, by omega, heq⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 3) hfree hsmall
  simpa [Nat.add_assoc] using hr

theorem firstMultiple_eq_twice_iff_even_predecessor (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ↔ 2 ∣ s.a (n-1) := by
  have hn := newPrime_index s h hp2
  constructor
  · intro heq
    obtain ⟨q, hq, hqb, hqnext⟩ := s.eligible n hn
    rw [heq] at hqnext
    rcases hq.dvd_mul.mp hqnext with hqdiv | hqdiv
    · rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · simpa [he] using hqb
    · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · subst q
        exact (h.2.2 (n-1) (by omega) hqb).elim
  · intro heven
    have hle := s.minimal n hn (2*p) (by have := h.1.pos; omega)
      (newPrime_unused_multiple s h) ⟨2, Nat.prime_two, heven, Nat.dvd_mul_right 2 p⟩
    obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
    have hq2 := hq.two_le
    have hp0 := h.1.pos
    nlinarith

theorem firstMultiple_frontier_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    frontier s (n-1) = 2*p := by
  classical
  have hn := newPrime_index s h hp2
  have ht : n-1+1 = n := by omega
  have heven := (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp heq
  have hf := frontier_spec s (n-1)
  have hle : frontier s (n-1) ≤ 2*p := by
    apply Nat.find_min' (unused_even_exists s (n-1))
    refine ⟨by have := h.1.pos; omega, Nat.dvd_mul_right 2 p, ?_⟩
    rw [ht]
    exact newPrime_unused_multiple s h
  have hge : s.a n ≤ frontier s (n-1) := by
    apply s.minimal n hn _ hf.1
    · simpa [ht] using hf.2.2
    · exact ⟨2, Nat.prime_two, heven, hf.2.1⟩
  rw [heq] at hge
  exact le_antisymm hle hge

end EKG

end

-- EKG.Span
section
namespace EKG

def progressionIndices (e v d : ℕ) : Finset ℕ :=
  Finset.Ico (e / d + 1) ((v - 1) / d + 1)

theorem progressionIndices_bounds {e v d j : ℕ} (hd : 0 < d)
    (hj : j ∈ progressionIndices e v d) : e < d*j ∧ d*j < v := by
  have hj' := Finset.mem_Ico.mp hj
  have hl := Nat.lt_mul_div_succ e hd
  have hlo : d * (e/d+1) ≤ d*j := Nat.mul_le_mul_left d hj'.1
  have hji : j ≤ (v-1)/d := by omega
  have hhi := (Nat.le_div_iff_mul_le hd).mp hji
  have hjpos : 0 < j := lt_of_lt_of_le (Nat.zero_lt_succ _) hj'.1
  have hprod : 0 < d*j := Nat.mul_pos hd hjpos
  have hhi' : d*j ≤ v-1 := by simpa only [Nat.mul_comm] using hhi
  have hvpos : 0 < v := lt_of_lt_of_le hprod (hhi'.trans (Nat.sub_le v 1))
  exact ⟨hl.trans_le hlo, hhi'.trans_lt (Nat.sub_lt hvpos (by omega))⟩

theorem progression_span_le {e v d K : ℕ} (hd : 0 < d)
    (hc : (progressionIndices e v d).card ≤ K) : v ≤ e + d*(K+1) := by
  by_cases hve : v ≤ e
  · omega
  have hev : e ≤ v-1 := by omega
  have hdiv : e/d ≤ (v-1)/d := Nat.div_le_div_right hev
  rw [progressionIndices, Nat.card_Ico] at hc
  have hfloor : (v-1)/d ≤ e/d+K := by omega
  have hmul := Nat.mul_le_mul_left d (Nat.add_le_add_right hfloor 1)
  have hupper := Nat.lt_mul_div_succ (v-1) hd
  have hlower := Nat.div_mul_le_self e d
  rw [Nat.mul_comm (e/d) d] at hlower
  have hvle : v ≤ d*((v-1)/d+1) := by omega
  calc
    v ≤ d*((v-1)/d+1) := hvle
    _ ≤ d*(e/d+K+1) := hmul
    _ = d*(e/d) + d*(K+1) := by ring
    _ ≤ e + d*(K+1) := Nat.add_le_add_right hlower _

theorem GreedySeq.even_multiple_interval_card_le (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    (progressionIndices (frontier s t) (s.a n) (2*q)).card ≤
      earlyEvenCount s t := by
  classical
  have hd : 0 < 2*q := Nat.mul_pos (by omega) hq.pos
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*q)*j)
  · intro j hj
    obtain ⟨he, hv⟩ := progressionIndices_bounds hd hj
    have hqdiv : q ∣ (2*q)*j := by
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_left q 2) j
    obtain ⟨i, hi, hval⟩ := smaller_multiple_used s hn hq hqb
      (by omega : 0 < (2*q)*j) hqdiv hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩, ?_⟩
    exact ⟨dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 q) j, he⟩
  · intro i _ j _ hij
    dsimp at hij
    nlinarith

theorem GreedySeq.term_le_frontier_add (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    s.a n ≤ frontier s t + 2*q*(earlyEvenCount s t+1) :=
  progression_span_le (Nat.mul_pos (by omega) hq.pos)
    (s.even_multiple_interval_card_le hn hnt hq hqb)

theorem GreedySeq.term_span_le (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    s.a n - frontier s t ≤ 2*q*(earlyEvenCount s t+1) := by
  have := s.term_le_frontier_add hn hnt hq hqb
  omega

theorem GreedySeq.term_span_le_six (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1) (hthree : 3 ∣ s.a (n-1)) :
    s.a n - frontier s t ≤ 6*(earlyEvenCount s t+1) := by
  simpa using s.term_span_le hn hnt Nat.prime_three hthree

theorem quadratic_span_bound {e k v : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hspan : v-e ≤ 2*k*Real.sqrt v) :
    v-e ≤ 2*k^2 + 2*k*Real.sqrt (k^2+e) := by
  have hsnon := Real.sqrt_nonneg v
  have hqnon := Real.sqrt_nonneg (k^2+e)
  have hsq := Real.sq_sqrt hv
  have hq := Real.sq_sqrt (show 0 ≤ k^2+e by nlinarith [sq_nonneg k])
  have hroot : Real.sqrt v ≤ k+Real.sqrt (k^2+e) := by
    by_contra h
    have hbig : k+Real.sqrt (k^2+e) < Real.sqrt v := lt_of_not_ge h
    have hdiff : 0 < Real.sqrt v-k-Real.sqrt (k^2+e) := by linarith
    have hsum : 0 < Real.sqrt v-k+Real.sqrt (k^2+e) := by linarith
    have hprod := mul_pos hdiff hsum
    nlinarith
  nlinarith

theorem GreedySeq.quadratic_span_of_prime_square_bound (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) (hqsq : q^2 ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  have hspan := s.term_le_frontier_add hn hnt hq hqb
  have hrreal : (q : ℝ)^2 ≤ (s.a n : ℝ) := by exact_mod_cast hqsq
  have hv : (0 : ℝ) ≤ (s.a n : ℝ) := Nat.cast_nonneg _
  have hrbound : (q : ℝ) ≤ Real.sqrt (s.a n) := by
    have := Real.sqrt_nonneg (s.a n : ℝ)
    have := Real.sq_sqrt hv
    have := Nat.cast_nonneg (α := ℝ) q
    nlinarith
  have hspanreal : (s.a n : ℝ) ≤ (frontier s t : ℝ) +
      2 * (q : ℝ) * (earlyEvenCount s t + 1 : ℕ) := by
    exact_mod_cast hspan
  apply quadratic_span_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv
  have := mul_nonneg (sub_nonneg.mpr hrbound)
    (Nat.cast_nonneg (α := ℝ) (earlyEvenCount s t + 1))
  nlinarith

def spanTickValue (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ m = 3*p

noncomputable def nonTickTop (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range (t+1)).filter (fun i => ¬ spanTickValue (s.a i))).sup s.a

theorem nonTick_le_top (s : GreedySeq) {i t : ℕ} (hi : i ≤ t)
    (hnot : ¬ spanTickValue (s.a i)) : s.a i ≤ nonTickTop s t := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩)

theorem nonTickTop_attained (s : GreedySeq) (t : ℕ) :
    ∃ i, i ≤ t ∧ ¬ spanTickValue (s.a i) ∧ nonTickTop s t = s.a i := by
  classical
  let I := (Finset.range (t+1)).filter (fun i => ¬ spanTickValue (s.a i))
  have hzero : 0 ∈ I := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [s.seed_zero]
    rintro ⟨p, hp, _, heq⟩
    have := hp.two_le
    omega
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup I ⟨0, hzero⟩ s.a
  obtain ⟨hir, hnot⟩ := Finset.mem_filter.mp hi
  exact ⟨i, by have := Finset.mem_range.mp hir; omega, hnot, heq⟩

theorem GreedySeq.odd_prime_successor_tick_of_pattern (s : GreedySeq)
    (hpattern : ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p)
    {i : ℕ} (hp : (s.a i).Prime) (hp2 : s.a i ≠ 2) :
    spanTickValue (s.a (i+1)) := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective (firstMultiple_next_prime s hn hp2)
  have hfirst := hpattern n (s.a i) hn hp2
  have htick := firstMultiple_next_three_of_twice s hn hp2 hfirst
  have hnext : n+2 = i+1 := by omega
  exact ⟨s.a i, hp, hp2, by rwa [hnext] at htick⟩

theorem GreedySeq.nonTickTop_quadratic_of_prime_successors (s : GreedySeq)
    (t : ℕ) (he : 9 ≤ frontier s t)
    (hnext : ∀ i, i < t → (s.a i).Prime → s.a i ≠ 2 →
      spanTickValue (s.a (i+1))) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  by_cases htop : nonTickTop s t ≤ frontier s t
  · have htopreal : (nonTickTop s t : ℝ) ≤ (frontier s t : ℝ) := by
      exact_mod_cast htop
    have hnon := Real.sqrt_nonneg
      ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ))
    have hk := Nat.cast_nonneg (α := ℝ) (earlyEvenCount s t+1)
    nlinarith [sq_nonneg ((earlyEvenCount s t+1 : ℕ) : ℝ)]
  obtain ⟨n, hnt, hnot, hval⟩ := nonTickTop_attained s t
  have hlarge : frontier s t < s.a n := by omega
  have hn : 2 ≤ n := by
    by_contra h
    have hc : n = 0 ∨ n = 1 := by omega
    rcases hc with hc | hc
    · rw [hc, s.seed_zero] at hlarge
      omega
    · rw [hc, s.seed_one] at hlarge
      omega
  have hnprev : n-1+1 = n := by omega
  have hprevobs : n-1 ≤ t := by omega
  have hodd : ¬ 2 ∣ s.a (n-1) := by
    intro heven
    have hsmall := next_after_even_le_frontier s heven
    rw [hnprev] at hsmall
    have hmono := frontier_monotone s hprevobs
    omega
  have hneone : s.a (n-1) ≠ 1 := by
    intro hone
    have hindex : n-1 = 0 := s.injective (hone.trans s.seed_zero.symm)
    omega
  have hqsq : (s.a (n-1)).minFac^2 ≤ s.a n := by
    by_cases htick : spanTickValue (s.a (n-1))
    · obtain ⟨p, _, _, hmul⟩ := htick
      have hd : 3 ∣ s.a (n-1) := hmul ▸ Nat.dvd_mul_right 3 p
      have hqthree := Nat.minFac_le_of_dvd (by omega : 2 ≤ 3) hd
      nlinarith
    ·
      have hcomp : ¬ (s.a (n-1)).Prime := by
        intro hp
        have hp2 : s.a (n-1) ≠ 2 := by
          intro htwo
          apply hodd
          rw [htwo]
        have hcur := hnext (n-1) (by omega) hp hp2
        rw [hnprev] at hcur
        exact hnot hcur
      have hbound := nonTick_le_top s hprevobs htick
      rw [hval] at hbound
      exact (Nat.minFac_sq_le_self (s.positive (n-1)) hcomp).trans hbound
  rw [hval]
  exact s.quadratic_span_of_prime_square_bound hn (by omega)
    (Nat.minFac_prime hneone) (Nat.minFac_dvd _) hqsq

theorem GreedySeq.nonTickTop_quadratic_of_prime_pattern (s : GreedySeq)
    (t : ℕ) (he : 9 ≤ frontier s t)
    (hpattern : ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  apply s.nonTickTop_quadratic_of_prime_successors t he
  intro i _ hp hp2
  exact s.odd_prime_successor_tick_of_pattern hpattern hp hp2

end EKG

end

-- EKG.CrossingBounds
section
namespace EKG

theorem upCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n =
      ((Finset.range n).filter (fun i => a i < X ∧ X ≤ a (i+1))).card := by
  induction n with
  | zero => simp [upCount]
  | succ n ih =>
    by_cases h : a n < X ∧ X ≤ a (n+1)
    all_goals simp [upCount, Finset.range_add_one, Finset.filter_insert, h, ih]

theorem downCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    downCount a X n =
      ((Finset.range n).filter (fun i => X ≤ a i ∧ a (i+1) < X)).card := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    by_cases h : X ≤ a n ∧ a (n+1) < X
    all_goals simp [downCount, Finset.range_add_one, Finset.filter_insert, h, ih]

theorem window_down_le_up_add_one (a : ℕ → ℕ) (X start len : ℕ) :
    downCount (fun n => a (start+n)) X len ≤
      upCount (fun n => a (start+n)) X len + 1 := by
  have h := crossing_balance (fun n => a (start+n)) X len
  have hstart : above (fun n => a (start+n)) X 0 ≤ 1 := by
    unfold above
    split <;> omega
  omega

theorem GreedySeq.upcrossing_card_bound (s : GreedySeq) (X : ℕ)
    (U P : Finset ℕ) (control : ℕ → ℕ)
    (hindex : ∀ i ∈ U, 1 ≤ i)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1))
    (hprime : ∀ i ∈ U, (control i).Prime)
    (hcontrol : ∀ i ∈ U, control i ∣ s.a i)
    (hlabels : ∀ i ∈ U, control i ∈ P) :
    U.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn control hlabels
  intro i hi j hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : s.a j < s.a (i+1) := lt_of_lt_of_le (hcross j hj).1 (hcross i hi).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := i+1)
      (by have := hindex i hi; omega) (hprime i hi)
      (by simpa using hcontrol i hi) (s.positive j)
      (by rw [heq]; exact hcontrol j hj) hlt
    have := s.injective he
    omega
  · have hlt : s.a i < s.a (j+1) := lt_of_lt_of_le (hcross i hi).1 (hcross j hj).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := j+1)
      (by have := hindex j hj; omega) (hprime j hj)
      (by simpa using hcontrol j hj) (s.positive i)
      (by rw [← heq]; exact hcontrol i hi) hlt
    have := s.injective he
    omega

theorem GreedySeq.composite_upcrossings_bound (s : GreedySeq) (X : ℕ)
    (U : Finset ℕ)
    (hcomposite : ∀ i ∈ U, 1 < s.a i ∧ ¬ (s.a i).Prime)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1)) :
    U.card ≤ Nat.primeCounting (Nat.sqrt X) := by
  classical
  let P := (Nat.sqrt X + 1).primesBelow
  have hcard : P.card = Nat.primeCounting (Nat.sqrt X) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply s.upcrossing_card_bound X U P (fun i => (s.a i).minFac)
  · intro i hi
    by_contra hn
    have hii : i = 0 := by omega
    have hbig := (hcomposite i hi).1
    simp [hii, s.seed_zero] at hbig
  · exact hcross
  · intro i hi
    exact Nat.minFac_prime (by have := (hcomposite i hi).1; omega)
  · intro i hi
    exact Nat.minFac_dvd _
  · intro i hi
    apply Nat.mem_primesBelow.mpr
    have hsq := Nat.minFac_sq_le_self (s.positive i) (hcomposite i hi).2
    have hle : (s.a i).minFac ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by
      exact le_trans hsq (Nat.le_of_lt (hcross i hi).1))
    exact ⟨by omega, Nat.minFac_prime (by have := (hcomposite i hi).1; omega)⟩

end EKG

end

-- EKG.Bootstrap
section
namespace EKG

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem totient_210 : Nat.totient 210 = 48 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve_210_coprime_bound (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)).card
      ≤ 48 * (len / 210 + 1) := by
  simpa only [totient_210] using
    (Nat.Ico_filter_coprime_le (a := 210) start len (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem small_prime_divisors_210 : ∀ p : Fin 211,
    p.val.Prime → p.val ∣ 210 → p.val ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem prime_interval_sieve (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter Nat.Prime).card
      ≤ 48 * (len / 210 + 1) + 4 := by
  classical
  let C := (Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)
  let D : Finset ℕ := {2, 3, 5, 7}
  have hsub : (Finset.Ico start (start + len)).filter Nat.Prime ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hcop : Nat.Coprime 210 p
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hi, hcop⟩)
    · have hdiv : p ∣ 210 := hprime.dvd_iff_not_coprime.mpr (by
        intro h; exact hcop h.symm)
      have hle : p ≤ 210 := Nat.le_of_dvd (by decide) hdiv
      exact Finset.mem_union_right C (small_prime_divisors_210 ⟨p, by omega⟩ hprime hdiv)
  have hC : C.card ≤ 48 * (len / 210 + 1) := sieve_210_coprime_bound start len
  have hD : D.card = 4 := by decide +kernel
  calc
    _ ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le C D
    _ ≤ 48 * (len / 210 + 1) + 4 := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def priorPeak (f : ℕ → ℕ) (t : ℕ) : ℕ := (Finset.range t).sup f

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bootstrap_step (early primes peak : ℕ)
    (hpeak : peak ≤ 12 * primes + 720)
    (hcount : early ≤ primes + 6 + 48 * ((4 * peak + 3) / 210 + 1)) :
    early ≤ 12 * primes + 720 := by
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bootstrap_from_counting_recurrence (early primes : ℕ → ℕ)
    (hmono : Monotone primes)
    (hbase : ∀ t, t ≤ 9 → early t ≤ 1)
    (hrec : ∀ t, 10 ≤ t →
      early t ≤ primes t + 6 + 48 * ((4 * priorPeak early t + 3) / 210 + 1)) :
    ∀ t, early t ≤ 12 * primes t + 720 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t ≤ 9
    · have := hbase t ht
      omega
    · have hpeak : priorPeak early t ≤ 12 * primes t + 720 := by
        apply Finset.sup_le
        intro j hj
        have hjt := Finset.mem_range.mp hj
        have hprev := ih j hjt
        have hprimes := hmono (Nat.le_of_lt hjt)
        omega
      exact bootstrap_step (early t) (primes t) (priorPeak early t) hpeak
        (hrec t (by omega))

end EKG

end

-- EKG.PrimeStructureLarge
section
namespace EKG

theorem primeStructure_prime_Ioc_card (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting a := by
  classical
  let A := (Finset.range (a+1)).filter Nat.Prime
  let B := (Finset.Ioc a b).filter Nat.Prime
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxB).1).1
    omega
  have hun : A ∪ B = (Finset.range (b+1)).filter Nat.Prime := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro (⟨hx, hprime⟩ | ⟨⟨ha, hb⟩, hprime⟩)
      · exact ⟨by omega, hprime⟩
      · exact ⟨by omega, hprime⟩
    · rintro ⟨hx, hprime⟩
      by_cases ha : x ≤ a
      · exact Or.inl ⟨by omega, hprime⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hprime⟩
  have hc := Finset.card_union_of_disjoint hdis
  rw [hun] at hc
  have hA : A.card = Nat.primeCounting a := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (a+1)).symm
  have hB : ((Finset.range (b+1)).filter Nat.Prime).card = Nat.primeCounting b := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (b+1)).symm
  rw [hA, hB] at hc
  change B.card = _
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem totient_6 : Nat.totient 6 = 2 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve_6_coprime_bound (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 6 x)).card
      ≤ 2 * (len / 6 + 1) := by
  simpa only [totient_6] using
    (Nat.Ico_filter_coprime_le (a := 6) start len (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem small_prime_divisors_6 : ∀ p : Fin 7,
    p.val.Prime → p.val ∣ 6 → p.val ∈ ({2, 3} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem prime_interval_sieve_six (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter Nat.Prime).card
      ≤ 2 * (len / 6 + 1) + 2 := by
  classical
  let C := (Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 6 x)
  let D : Finset ℕ := {2, 3}
  have hsub : (Finset.Ico start (start + len)).filter Nat.Prime ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hcop : Nat.Coprime 6 p
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hi, hcop⟩)
    · have hdiv : p ∣ 6 := hprime.dvd_iff_not_coprime.mpr (by
        intro h; exact hcop h.symm)
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdiv
      exact Finset.mem_union_right C (small_prime_divisors_6 ⟨p, by omega⟩ hprime hdiv)
  have hC : C.card ≤ 2 * (len / 6 + 1) := sieve_6_coprime_bound start len
  have hD : D.card = 2 := by decide +kernel
  calc
    _ ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le C D
    _ ≤ 2 * (len / 6 + 1) + 2 := by omega

theorem primeStructure_prime_Ioc_sieve (a b : ℕ) (hab : a ≤ b) :
    Nat.primeCounting b - Nat.primeCounting a ≤ 2*((b-a)/6+1)+2 := by
  rw [← primeStructure_prime_Ioc_card a b hab]
  have he : Finset.Ioc a b = Finset.Ico (a+1) (a+1+(b-a)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [he]
  exact prime_interval_sieve_six (a+1) (b-a)

theorem primeStructure_sqrt_bound {p : ℕ} (hp : 512 ≤ p) :
    16 * Nat.sqrt (2*p) ≤ p := by
  have hs := Nat.sqrt_le (2*p)
  by_contra hnot
  have hlt : p < 16 * Nat.sqrt (2*p) := by omega
  have hsq := Nat.mul_self_lt_mul_self hlt
  have hlarge : 512*p ≤ p*p := Nat.mul_le_mul_right p hp
  nlinarith

theorem primeStructure_large_count {p : ℕ} (hp : 512 ≤ p) :
    Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
      (p-1)/2 - p/3 + 1 := by
  have hs := primeStructure_sqrt_bound hp
  have hcount := primeStructure_prime_Ioc_sieve 0 (Nat.sqrt (2*p)) (Nat.zero_le _)
  rw [Nat.primeCounting_zero] at hcount
  have hint := primeStructure_prime_Ioc_sieve (2*p/3) (p-1) (by omega)
  omega

end EKG

end

-- EKG.PrimeStructureObstruction
section
namespace EKG

def PrimeIntroductionPattern (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

theorem primeStructure_term_two (s : GreedySeq) : s.a 2 = 4 := by
  have hfree : ¬ UsedBefore s.a 2 (2*2) := by
    rintro ⟨i, hi, he⟩
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc <;> subst i
    · rw [s.seed_zero] at he; omega
    · rw [s.seed_one] at he; omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a 2 (j*2) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨1, by omega, by simpa using s.seed_one⟩
  exact after_prime_eq_multiple s (t := 1) (by omega) Nat.prime_two
    s.seed_one (by omega : 0 < 2) hfree hsmall

theorem prime_upcrossing_before_introduction (s : GreedySeq) {n p i : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r)
    (hi : i < n) (hprime : (s.a i).Prime)
    (hcross : s.a i < 2*p ∧ 2*p ≤ s.a (i+1)) :
    2*p/3 < s.a i ∧ s.a i < p := by
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hrp : s.a i < p := prior_prime_lt s h hp2 hi hprime (dvd_refl _)
  have hr2 : s.a i ≠ 2 := by
    intro he
    have hii : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hnext := primeStructure_term_two s
    rw [hii, hnext] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := primeOccurrenceIntro s hprime hr2 rfl
  have heq := ih (i-1) (s.a i) hrp hnew hr2
  have htick := firstMultiple_next_three_of_twice s hnew hr2 heq
  have he : i-1+2 = i+1 := by omega
  rw [he] at htick
  have hlt : 2*p < 3*s.a i := by
    by_cases hii : i+1 < n
    · have hne : s.a (i+1) ≠ 2*p := by
        intro he'
        apply h.2.2 (i+1) hii
        rw [he']
        exact Nat.dvd_mul_left p 2
      rw [htick] at hcross hne
      omega
    · have hii : i+1 = n := by omega
      have hnewdiv := h.2.1
      rw [← hii, htick] at hnewdiv
      rcases h.1.dvd_mul.mp hnewdiv with hpdiv | hpdiv
      · have := Nat.le_of_dvd (by omega : 0 < 3) hpdiv
        have : p = 3 := by omega
        have := hprime.two_le
        omega
      · have := Nat.le_of_dvd (s.positive i) hpdiv
        omega
  exact ⟨by omega, hrp⟩

theorem bad_introduction_count_obstruction (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hbad : s.a n ≠ 2*p)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r) :
    (p-1)/2 - p/3 + 1 ≤ Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) := by
  classical
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  have hp0 := h.1.pos
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    by_contra hnot
    have : q = 2 := by omega
    exact hbad (by simpa [this] using heq)
  have hbig : 2*p < s.a n := by rw [heq]; nlinarith
  let J := Finset.Ioc (p/3) ((p-1)/2)
  let D := (Finset.range n).filter (fun i => 2*p ≤ s.a i ∧ s.a (i+1) < 2*p)
  have hused : ∀ j ∈ J, ∃ i < n, s.a i = 2*q*j := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have h2j : 2*j < p := by omega
    have hu := lower_multiple_used s h hp2 hq hqb heq (by omega : 0 < 2*j) h2j
    simpa [UsedBefore, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu
  let pos : ℕ → ℕ := fun j => if hj : j ∈ J then Classical.choose (hused j hj) else 0
  have hpos : ∀ j (hj : j ∈ J), pos j < n ∧ s.a (pos j) = 2*q*j := by
    intro j hj
    simp only [pos, dif_pos hj]
    exact Classical.choose_spec (hused j hj)
  have hJle : J.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro j hj
      have hv := hpos j hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
      have h3j : p < 3*j := by omega
      have hqj : 3*j ≤ q*j := Nat.mul_le_mul_right j hq3
      have habove : 2*p < s.a (pos j) := by rw [hv.2]; nlinarith
      have hi1 : 1 ≤ pos j := by
        by_contra hnot
        have hz : pos j = 0 := by omega
        rw [hz, s.seed_zero] at habove
        omega
      have hfree : ¬ UsedBefore s.a (pos j+1) (2*p) := by
        rintro ⟨i, hi, hei⟩
        apply h.2.2 i (by omega)
        rw [hei]
        exact Nat.dvd_mul_left p 2
      have hnext : s.a (pos j+1) ≤ 2*p := by
        apply s.minimal (pos j+1) (by omega) (2*p) (by omega) hfree
        have he : pos j+1-1 = pos j := by omega
        rw [he, hv.2]
        exact ⟨2, Nat.prime_two, ⟨q*j, by ring⟩, Nat.dvd_mul_right 2 p⟩
      have hne : s.a (pos j+1) ≠ 2*p := by
        intro he
        by_cases hil : pos j+1 < n
        · apply h.2.2 (pos j+1) hil
          rw [he]
          exact Nat.dvd_mul_left p 2
        · have hie : pos j+1 = n := by omega
          rw [hie] at he
          exact hbad he
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, by omega⟩
    · intro j hj k hk he
      have hjv := (hpos j hj).2
      have hkv := (hpos k hk).2
      rw [he] at hjv
      nlinarith
  let U := (Finset.range n).filter (fun i => s.a i < 2*p ∧ 2*p ≤ s.a (i+1))
  let P := U.filter (fun i => (s.a i).Prime)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let R := (Finset.Ioc (2*p/3) (p-1)).filter Nat.Prime
  have hCle : C.card ≤ Nat.primeCounting (Nat.sqrt (2*p)) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hcross := (Finset.mem_filter.mp hui).2
      have hi0 : i ≠ 0 := by
        intro he
        rw [he, s.seed_one] at hcross
        omega
      have hne1 : s.a i ≠ 1 := by
        intro he
        exact hi0 (s.injective (he.trans s.seed_zero.symm))
      have hpos := s.positive i
      exact ⟨by omega, (Finset.mem_filter.mp hi).2⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hPle : P.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hil := Finset.mem_range.mp (Finset.mem_filter.mp hui).1
      have hprime := (Finset.mem_filter.mp hi).2
      have hcross := (Finset.mem_filter.mp hui).2
      have hrange := prime_upcrossing_before_introduction s h hp2 ih hil hprime hcross
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrange.1, by omega⟩, hprime⟩
    · intro i _ j _ he
      exact s.injective he
  have hpartition : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hU : U.card = upCount s.a (2*p) n := (upCount_eq_card s.a (2*p) n).symm
  have hD : D.card = downCount s.a (2*p) n := (downCount_eq_card s.a (2*p) n).symm
  have hbal := crossing_balance s.a (2*p) n
  have hz : above s.a (2*p) 0 = 0 := by simp [above, s.seed_zero]; omega
  have hnabove : above s.a (2*p) n = 1 := by simp [above, Nat.le_of_lt hbig]
  rw [hz, hnabove] at hbal
  have hJ : J.card = (p-1)/2 - p/3 := by simp [J]
  have hR : R.card = Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3) :=
    primeStructure_prime_Ioc_card _ _ (by omega)
  omega

end EKG

end

-- EKG.FiniteBase
section
namespace EKG

namespace FiniteBase

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def GreedyRow (f : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < f n ∧ (∀ i : Fin n, f i.val ≠ f n) ∧
  1 < Nat.gcd (f (n-1)) (f n) ∧
  ∀ m : Fin (f n), 0 < m.val → 1 < Nat.gcd (f (n-1)) m.val →
    ∃ i : Fin n, f i.val = m.val

instance (f : ℕ → ℕ) (n : ℕ) : Decidable (GreedyRow f n) := by
  unfold GreedyRow
  infer_instance

structure CertifiedPrefix (f : ℕ → ℕ) (N : ℕ) : Prop where
  seed_zero : f 0 = 1
  seed_one : f 1 = 2
  rows : ∀ n, 2 ≤ n → n < N → GreedyRow f n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem CertifiedPrefix.agrees {f : ℕ → ℕ} {N : ℕ}
    (cert : CertifiedPrefix f N) (s : GreedySeq) :
    ∀ n, n < N → s.a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hN
    by_cases hn : 2 ≤ n
    · have hr := cert.rows n hn hN
      have hprev := ih (n-1) (by omega) (by omega)
      have hfree : ¬ UsedBefore s.a n (f n) := by
        rintro ⟨i, hi, he⟩
        rw [ih i hi (by omega)] at he
        exact hr.2.1 ⟨i, hi⟩ he
      have helig : SharedPrime (s.a (n-1)) (f n) := by
        apply (sharedPrime_iff_gcd (s.positive (n-1))).mpr
        rw [hprev]
        exact hr.2.2.1
      have hle := s.minimal n hn (f n) hr.1 hfree helig
      apply le_antisymm hle
      by_contra h
      have hlt : s.a n < f n := by omega
      have hgcd : 1 < Nat.gcd (f (n-1)) (s.a n) := by
        rw [← hprev]
        exact (sharedPrime_iff_gcd (s.positive (n-1))).mp (s.eligible n hn)
      obtain ⟨i, hi⟩ := hr.2.2.2 ⟨s.a n, hlt⟩ (s.positive n) hgcd
      have he : s.a i.val = s.a n := (ih i.val i.isLt (by omega)).trans hi
      have := s.injective he
      have := i.isLt
      omega
    · have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with hs | hs <;> subst n
      · exact s.seed_zero.trans cert.seed_zero.symm
      · exact s.seed_one.trans cert.seed_one.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14] : List ℕ)[n]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_rows : ∀ n : Fin 13, 2 ≤ n.val → GreedyRow value n.val := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem certified : CertifiedPrefix value 13 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_thirteen (s : GreedySeq) {n : ℕ} (hn : n < 13) : s.a n = value n :=
  certified.agrees s n hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def usedSet (t : ℕ) : Finset ℕ := (Finset.range (t+1)).image value

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def frontierValue (t : ℕ) : ℕ :=
  ([2, 4, 6, 8, 8, 8, 8, 10, 14, 14, 14, 14, 16] : List ℕ)[t]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def FrontierRow (t : ℕ) : Prop :=
  0 < frontierValue t ∧ 2 ∣ frontierValue t ∧ frontierValue t ∉ usedSet t ∧
    ∀ m : Fin (frontierValue t), 0 < m.val → 2 ∣ m.val → m.val ∈ usedSet t

instance (t : ℕ) : Decidable (FrontierRow t) := by
  unfold FrontierRow
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_frontiers : ∀ t : Fin 13, FrontierRow t.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem usedSet_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    (Finset.range (t+1)).image s.a = usedSet t := by
  unfold usedSet
  apply Finset.image_congr
  intro i hi
  exact first_thirteen s (by have := Finset.mem_range.mp hi; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem usedBefore_iff_mem (s : GreedySeq) {t m : ℕ} (ht : t < 13) :
    UsedBefore s.a (t+1) m ↔ m ∈ usedSet t := by
  rw [← usedSet_eq s ht]
  simp only [UsedBefore, Finset.mem_image, Finset.mem_range]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem frontier_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    frontier s t = frontierValue t := by
  have hr := checked_frontiers ⟨t, ht⟩
  have hle := frontier_le s t (frontierValue t) hr.1 hr.2.1
    (fun hu => hr.2.2.1 ((usedBefore_iff_mem s ht).mp hu))
  apply le_antisymm hle
  by_contra h
  have hlt : frontier s t < frontierValue t := by omega
  have hp := frontier_spec s t
  have hmem := hr.2.2.2 ⟨frontier s t, hlt⟩ hp.1 hp.2.1
  exact hp.2.2 ((usedBefore_iff_mem s ht).mpr hmem)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def earlyCountValue (t : ℕ) : ℕ :=
  ((usedSet t).filter (fun w => 2 ∣ w ∧ frontierValue t < w)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem earlyEvenCount_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    earlyEvenCount s t = earlyCountValue t := by
  unfold earlyEvenCount earlyCountValue
  rw [usedSet_eq s ht, frontier_eq s ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem checked_early_base : ∀ t : Fin 10, earlyCountValue t.val ≤ 1 := by decide +kernel

end FiniteBase

end EKG

end

-- EKG.PrimePatternBase
section
namespace EKG
namespace PrimePatternBase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def value (n : ℕ) : ℕ :=
  (0x812b56584d54517b2952504c4e4b6f254a4440485d1f3e42571d3a4641373c3f31383634323045172e2c282d3913262a3311222024270d1a1c23191e1b210b1614101815070e120f050a080c090306040201 >>> (8*n)) % 256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_rows : ∀ n : Fin 82,
    2 ≤ n.val → FiniteBase.GreedyRow value n.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified : FiniteBase.CertifiedPrefix value 82 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_eighty_two (s : GreedySeq) {n : ℕ} (hn : n < 82) :
    s.a n = value n := certified.agrees s n hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_triples : ∀ p : Fin 44, p.val.Prime → p.val ≠ 2 →
    ∃ i : Fin 80, value i.val = 2*p.val ∧
      value (i.val+1) = p.val ∧ value (i.val+2) = 3*p.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_prime_triple (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hfirst, hsecond, hthird⟩ :=
    checked_triples ⟨p, by omega⟩ hp hp2
  refine ⟨i.val, i.isLt, ?_, ?_, ?_⟩
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hfirst
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hsecond
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hthird

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p := by
  obtain ⟨i, _, hfirst, hsecond, _⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using hfirst

end PrimePatternBase
end EKG

end

-- EKG.PatternCount
section
namespace EKG
namespace PatternCount

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def D (p : ℕ) : ℕ := (p-1)/2 - p/3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def U (p : ℕ) : ℕ :=
  Nat.primeCounting (Nat.sqrt (2*p)) +
    (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_iff_sqrt_fin (n : ℕ) :
    n.Prime ↔ 2 ≤ n ∧
      ∀ d : Fin (Nat.sqrt n + 1), 2 ≤ d.val → ¬ d.val ∣ n := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hd
    exact hdiv d.val hd (Nat.lt_succ_iff.mp d.isLt)
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hd hds
    exact hdiv ⟨d, Nat.lt_succ_iff.mpr hds⟩ hd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def sqrtDecidablePrime (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff' _ (prime_iff_sqrt_fin n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fastPrimeFlag (n : ℕ) : ℕ :=
  @ite ℕ n.Prime (sqrtDecidablePrime n) 1 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fastPrimeFlag_eq (n : ℕ) :
    fastPrimeFlag n = if n.Prime then 1 else 0 := by
  have heq : sqrtDecidablePrime n = Nat.decidablePrime n :=
    Subsingleton.elim _ _
  unfold fastPrimeFlag
  rw [heq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def pc (n : ℕ) : ℕ :=
  (0x461184611846018060180601805f17c5f17c5e1785e1785e1785e1785d1745d1745c1705c1705c1705c1705b16c5b16c5b16c5b16c5b16c5b16c5a1685a1685916458160581605715c5715c5715c5715c56158561585615855154551545415054150541505314c52148521485214852148521485114450140501405014050140501404f13c4f13c4f13c4f13c4e1384e1384d1344d1344d1344d1344c1304c1304c1304b12c4b12c4a1284a1284a128491244912449124481204812048120481204711c4711c4711c46118461184511444110441104411044110441104310c4310c4310c421084210842108421084210842108421084110441104401003f0fc3f0fc3e0f83e0f83e0f83e0f83e0f83e0f83e0f83d0f43d0f43d0f43d0f43d0f43c0f03b0ec3b0ec3a0e83a0e83a0e8390e4380e0380e0380e0370dc370dc370dc360d8360d8360d8350d4350d4350d4350d4350d4340d0330cc330cc330cc320c8320c8310c4300c0300c02f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2e0b82e0b82e0b82e0b82e0b82e0b82d0b42c0b02c0b02b0ac2a0a82a0a82a0a82a0a82a0a8290a4280a0280a0280a02709c2709c2709c26098260982509425094250942409024090240902308c2208822088220882208822088210842008020080200801f07c1f07c1e0781e0781e0781e0781e0781e0781e0781d0741d0741c0701b06c1b06c1a0681906419064180601806018060180601705c1705c1705c1605816058150541505415054140501304c1304c120481204812048110441004010040100400f03c0f03c0f03c0e0380e0380d0340c0300c0300b02c0b02c0b02c0a02809024090240902408020080200701c06018060180501404010040100300c020080100000 >>> (10*n)) % 1024

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pc_zero : pc 0 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def RecurrenceBlock (b : ℕ) : Prop :=
  ∀ i : Fin 64,
    pc (64*b + i.val + 1) =
      pc (64*b + i.val) + fastPrimeFlag (64*b + i.val + 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem recurrence_blocks (b : ℕ) (hb : b < 8) : RecurrenceBlock b := by
  have h : ∀ j : Fin 8, RecurrenceBlock j.val := by
    unfold RecurrenceBlock
    decide +kernel
  exact h ⟨b,hb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pc_recurrence (n : ℕ) (hn : n < 512) :
    pc (n+1) = pc n + fastPrimeFlag (n+1) := by
  have hb : n / 64 < 8 := by omega
  have hi : n % 64 < 64 := Nat.mod_lt n (by decide)
  have h := recurrence_blocks (n / 64) hb ⟨n % 64, hi⟩
  change pc (64 * (n / 64) + n % 64 + 1) =
    pc (64 * (n / 64) + n % 64) +
      fastPrimeFlag (64 * (n / 64) + n % 64 + 1) at h
  have heq : 64 * (n / 64) + n % 64 = n := by omega
  simpa only [heq] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pc_correct : ∀ n : ℕ, n ≤ 512 → pc n = Nat.primeCounting n := by
  intro n
  induction n with
  | zero =>
      intro _
      simpa only [Nat.primeCounting_zero] using pc_zero
  | succ n ih =>
      intro hn
      rw [pc_recurrence n (by omega), ih (by omega), fastPrimeFlag_eq]
      have hcount : Nat.primeCounting (n+1) = Nat.primeCounting n +
          (if (n+1).Prime then 1 else 0) := by
        simpa only [Nat.primeCounting, Nat.primeCounting'] using
          (Nat.count_succ Nat.Prime (n+1))
      exact hcount.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def TableInequalityBlock (b : ℕ) : Prop :=
  ∀ i : Fin 64, fastPrimeFlag (64*b + i.val) = 1 → 43 < 64*b + i.val →
    pc (Nat.sqrt (2*(64*b + i.val))) +
      (pc (64*b + i.val - 1) - pc (2*(64*b + i.val)/3)) <
        D (64*b + i.val) + 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inequality_blocks (b : ℕ) (hb : b < 8) : TableInequalityBlock b := by
  have h : ∀ j : Fin 8, TableInequalityBlock j.val := by
    unfold TableInequalityBlock
    decide +kernel
  exact h ⟨b,hb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_finite : ∀ p : Fin 512,
    p.val.Prime → 43 < p.val → U p.val < D p.val + 1 := by
  intro p hp hlo
  have hb : p.val / 64 < 8 := by have := p.isLt; omega
  have hi : p.val % 64 < 64 := Nat.mod_lt p.val (by decide)
  have h := inequality_blocks (p.val / 64) hb ⟨p.val % 64, hi⟩
  change fastPrimeFlag (64 * (p.val / 64) + p.val % 64) = 1 →
    43 < 64 * (p.val / 64) + p.val % 64 →
    pc (Nat.sqrt (2 * (64 * (p.val / 64) + p.val % 64))) +
      (pc (64 * (p.val / 64) + p.val % 64 - 1) -
        pc (2 * (64 * (p.val / 64) + p.val % 64) / 3)) <
      D (64 * (p.val / 64) + p.val % 64) + 1 at h
  have heq : 64 * (p.val / 64) + p.val % 64 = p.val := by omega
  rw [heq] at h
  have hsqrt : Nat.sqrt (2*p.val) ≤ 512 := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    have := p.isLt
    omega
  have hsub : p.val - 1 ≤ 512 := by have := p.isLt; omega
  have hdiv : 2*p.val/3 ≤ 512 := by have := p.isLt; omega
  unfold U
  rw [← pc_correct (Nat.sqrt (2*p.val)) hsqrt,
    ← pc_correct (p.val-1) hsub, ← pc_correct (2*p.val/3) hdiv]
  have hflag : fastPrimeFlag p.val = 1 := by
    rw [fastPrimeFlag_eq, if_pos hp]
  exact h hflag hlo

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_inequality {p : ℕ} (hp : p.Prime) (hlo : 43 < p)
    (hhi : p < 512) : U p < D p + 1 :=
  checked_finite ⟨p, hhi⟩ hp hlo

end PatternCount
end EKG

end

-- EKG.PrimeStructureGlobal
section
namespace EKG

theorem primeIntroductionPattern (s : GreedySeq) : PrimeIntroductionPattern s := by
  have hall : ∀ p n, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro n hnew hp2
      by_cases hp43 : p ≤ 43
      · exact PrimePatternBase.firstMultiple_eq_twice s hnew hp43 hp2
      by_contra hbad
      have hobs := bad_introduction_count_obstruction s hnew hp2 hbad
        (fun m r hr hnewr hr2 => ih r hr m hnewr hr2)
      have hcount : Nat.primeCounting (Nat.sqrt (2*p)) +
          (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
          (p-1)/2 - p/3 + 1 := by
        by_cases hp512 : 512 ≤ p
        · exact primeStructure_large_count hp512
        · exact PatternCount.finite_inequality hnew.1 (by omega) (by omega)
      omega
  exact fun n p hnew hp2 => hall p n hnew hp2

theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a n = 2*p :=
  primeIntroductionPattern s n p h hp2

theorem firstMultiple_predecessor_even (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ∣ s.a (n-1) :=
  (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp
    (firstMultiple_eq_twice s h hp2)

theorem firstMultiple_triple (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  have he := firstMultiple_eq_twice s h hp2
  exact ⟨he, firstMultiple_next_prime s h hp2,
    firstMultiple_next_three_of_twice s h hp2 he⟩

theorem firstMultiple_frontier (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : frontier s (n-1) = 2*p :=
  firstMultiple_frontier_of_twice s h hp2 (firstMultiple_eq_twice s h hp2)

theorem prime_occurrence_block (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ s.a (i-1) = 2*p ∧ s.a (i+1) = 3*p ∧
      frontier s (i-2) = 2*p := by
  obtain ⟨hi, hnew⟩ := primeOccurrenceIntro s hp hp2 heq
  have htriple := firstMultiple_triple s hnew hp2
  have he : i-1+2 = i+1 := by omega
  have hf : i-1-1 = i-2 := by omega
  exact ⟨hi, htriple.1, by simpa [he] using htriple.2.2,
    by simpa [hf] using firstMultiple_frontier s hnew hp2⟩

theorem odd_prime_tick_unique (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) :
    ∃ n, NewPrimeAt s n p ∧ i = n+2 ∧ s.a (i-1) = p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have htriple := firstMultiple_triple s hn hp2
  have hi : i = n+2 := s.injective (heq.trans htriple.2.2.symm)
  exact ⟨n, hn, hi, by simpa [hi] using htriple.2.1⟩

theorem primeStructure_odd_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · exact hp2 he.symm

theorem primeStructure_tick_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ 3*p := by
  intro hd
  rcases Nat.prime_two.dvd_mul.mp hd with h3 | hpdiv
  · exact (by decide : ¬ 2 ∣ 3) h3
  · exact primeStructure_odd_not_two_dvd hp hp2 hpdiv

theorem prime_introductions_separated (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (hr : NewPrimeAt s m r) (hr2 : r ≠ 2) (hnm : n < m) : n+4 ≤ m := by
  have htriple := firstMultiple_triple s hp hp2
  have hmeven : 2 ∣ s.a m := by
    rw [firstMultiple_eq_twice s hr hr2]
    exact Nat.dvd_mul_right 2 r
  have hmprev := firstMultiple_predecessor_even s hr hr2
  by_contra hnot
  have hc : m = n+1 ∨ m = n+2 ∨ m = n+3 := by omega
  rcases hc with hc | hc | hc
  · rw [hc, htriple.2.1] at hmeven
    exact primeStructure_odd_not_two_dvd hp.1 hp2 hmeven
  · rw [hc, htriple.2.2] at hmeven
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmeven
  · have he : m-1 = n+2 := by omega
    rw [he, htriple.2.2] at hmprev
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmprev

theorem prime_introduction_before_frontier (s : GreedySeq) {n p t : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hnt : n ≤ t) : 2*p < frontier s t := by
  have hle := frontier_monotone s (show n-1 ≤ t by omega)
  rw [firstMultiple_frontier s h hp2] at hle
  have hne := frontier_ne_used s hnt
  rw [firstMultiple_eq_twice s h hp2] at hne
  omega

theorem used_tick_prime_below_frontier (s : GreedySeq) {i p t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) (hit : i ≤ t) :
    2*p < frontier s t := by
  obtain ⟨n, hn, hi, _⟩ := odd_prime_tick_unique s hp hp2 heq
  exact prime_introduction_before_frontier s hn hp2 (by omega)

end EKG

end

-- EKG.SelfPairing
section
namespace EKG

noncomputable def primeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter (fun i => (s.a i).Prime ∧
    s.a i < frontier s t ∧ frontier s t ≤ s.a (i+1))

noncomputable def pairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (primeUps s t).filter (fun i =>
    i+1 < t ∧ ¬ 2 ∣ s.a (i+1) ∧ s.a (i+2) < frontier s t)

noncomputable def unpairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact primeUps s t \ pairedPrimeUps s t

theorem earlyEvenCount_eq_index_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t = ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ frontier s t < s.a i)).card := by
  classical
  unfold earlyEvenCount
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ s.injective

theorem earlyEvenCount_le_unpaired (s : GreedySeq) (t : ℕ) (ht : 1 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      (unpairedPrimeUps s t).card + 1 := by
  classical
  let e := frontier s t
  let U := (Finset.range t).filter (fun i => s.a i < e ∧ e ≤ s.a (i+1))
  let D := (Finset.range t).filter (fun i => e ≤ s.a i ∧ s.a (i+1) < e)
  let F := (Finset.range t).filter (fun i => 2 ∣ s.a i ∧ e < s.a i)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := pairedPrimeUps s t
  let Q := unpairedPrimeUps s t
  let J := P.image (fun i => i+1)
  have he : 4 ≤ e := frontier_ge_four s ht
  have hFD : F ⊆ D := by
    intro i hi
    obtain ⟨hit, heven, hhigh⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hit,
      early_even_forces_down s (Finset.mem_range.mp hit) heven hhigh⟩
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hu, hit, _, hlow⟩ := Finset.mem_filter.mp hi
    have hhigh := (Finset.mem_filter.mp hu).2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hit, hhigh, by simpa using hlow⟩
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hodd := (Finset.mem_filter.mp hi).2.2.1
    exact hodd (Finset.mem_filter.mp hj).2.1
  have hJcard : J.card = P.card :=
    Finset.card_image_of_injective _ (fun i j h => by omega)
  have hdown : F.card + P.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card (Finset.union_subset hFD hJD)
  have hbalance : D.card ≤ U.card := by
    rw [← downCount_eq_card, ← upCount_eq_card]
    apply downCount_le_upCount
    rw [s.seed_zero]
    omega
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt e) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp⟩ := Finset.mem_filter.mp hi
      have hbig : 1 < s.a i := by
        have hp := s.positive i
        by_contra h
        have hi1 : s.a i = 1 := by omega
        have hi0 : i = 0 := s.injective (hi1.trans s.seed_zero.symm)
        have hc := (Finset.mem_filter.mp hui).2.2
        rw [hi0, s.seed_one] at hc
        omega
      exact ⟨hbig, hnp⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUcard : U.card = C.card + (primeUps s t).card := by
    have hp : U.filter (fun i => (s.a i).Prime) = primeUps s t := by
      ext i
      simp only [U, primeUps, Finset.mem_filter]
      tauto
    rw [← hp]
    have hc := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => (s.a i).Prime)
    dsimp [C]
    omega
  have hPsub : P ⊆ primeUps s t := Finset.filter_subset _ _
  have hPcard : (primeUps s t).card = P.card + Q.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hPsub
    dsimp [P, Q, unpairedPrimeUps] at *
    omega
  have hFcard : earlyEvenCount s t ≤ F.card + 1 := by
    rw [earlyEvenCount_eq_index_card]
    change ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ e < s.a i)).card ≤ F.card + 1
    have hsubset : ((Finset.range (t+1)).filter
        (fun i => 2 ∣ s.a i ∧ e < s.a i)) ⊆ insert t F := by
      intro i hi
      obtain ⟨hir, hp⟩ := Finset.mem_filter.mp hi
      by_cases hit : i = t
      · exact Finset.mem_insert.mpr (Or.inl hit)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hir; omega), hp⟩))
    have hc := Finset.card_le_card hsubset
    have hd := Finset.card_insert_le t F
    omega
  dsimp [e, Q] at *
  omega

theorem tick_self_paired (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ primeUps s t) (hit : i+1 < t)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hB : multiple3Frontier s (i+1) ≤ frontier s t) :
    i ∈ pairedPrimeUps s t := by
  classical
  have hb := multiple3Frontier_spec s (i+1)
  have hle : s.a (i+2) ≤ multiple3Frontier s (i+1) := by
    apply s.minimal (i+2) (by omega) _ hb.1 hb.2.2
    have hi : i+2-1 = i+1 := by omega
    rw [hi, htick]
    exact ⟨3, Nat.prime_three, Nat.dvd_mul_right 3 p, hb.2.1⟩
  have hne : s.a (i+2) ≠ frontier s t := frontier_ne_used s (by omega)
  apply Finset.mem_filter.mpr
  exact ⟨hu, hit, by rwa [htick], lt_of_le_of_ne (hle.trans hB) hne⟩

theorem unpaired_tick_near_frontier (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ unpairedPrimeUps s t) (hit : i+1 < t) (hi : 3 ≤ i)
    (hp : s.a i = p) (htwo : s.a (i-1) = 2*p)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hbefore : frontier s (i-2) = 2*p) :
    2*p < frontier s t ∧ frontier s t <
      2*p + 8*priorPeak (earlyEvenCount s) t + 8 := by
  classical
  obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hu
  have hpodd : ¬ 2 ∣ s.a i := by
    rw [hp]
    intro hd
    exact hodd (dvd_mul_of_dvd_right hd 3)
  have hadvance : frontier s (i+1) ≤
      2*p + 2*earlyEvenCount s (i-2) + 2 := by
    have h1 : i+1-2 = i-1 := by omega
    have h2 : i+1-1 = i := by omega
    have h3 : i+1-3 = i-2 := by omega
    exact frontier_advance_tick_block s (k := i+1) (by omega)
      (by rwa [h1]) (by rwa [h2]) (by rwa [htick]) (by rwa [h3])
  have hB : frontier s t < multiple3Frontier s (i+1) := by
    by_contra h
    exact hnot (tick_self_paired s hup hit htick hodd (by omega))
  have hthree := multiple3Frontier_le_frontier_add s (i+1)
  have hk : earlyEvenCount s (i+1) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr hit)
  have hk' : earlyEvenCount s (i-2) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hle : 2*p ≤ frontier s t := by
    rw [← hbefore]
    exact frontier_monotone s (by omega)
  have hne : 2*p ≠ frontier s t := by
    intro he
    exact frontier_ne_used s (i := i-1) (by omega) (htwo.trans he)
  exact ⟨lt_of_le_of_ne hle hne, by omega⟩

theorem nearby_prime_family_bound (s : GreedySeq) (e K : ℕ)
    (Q : Finset ℕ) (he : 2 ∣ e)
    (hprime : ∀ i ∈ Q, (s.a i).Prime)
    (hnear : ∀ i ∈ Q, 2*s.a i < e ∧ e < 2*s.a i + 8*K + 8) :
    Q.card ≤ 48 * ((4*K+3)/210+1) + 4 := by
  classical
  let start := e/2 - (4*K+3)
  let R := (Finset.Ico start (start+(4*K+3))).filter Nat.Prime
  have hcard : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hp := hprime i hi
      have hn := hnear i hi
      obtain ⟨r, hr⟩ := he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ?_, hp⟩
      dsimp [start]
      omega
    · exact fun i _ j _ hij => s.injective hij
  have hs := prime_interval_sieve start (4*K+3)
  exact hcard.trans hs

end EKG

end

-- EKG.EarlyEvens
section
namespace EKG

theorem frontier_ge_fourteen (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    14 ≤ frontier s t := by
  have h := frontier_monotone s ht
  rw [FiniteBase.frontier_eq s (t := 8) (by omega)] at h
  exact h

theorem prime_up_at_least_five (s : GreedySeq) {t i : ℕ} (ht : 8 ≤ t)
    (hi : i ∈ primeUps s t) : 5 ≤ s.a i := by
  classical
  obtain ⟨_, hp, _, hu⟩ := Finset.mem_filter.mp hi
  have he := frontier_ge_fourteen s ht
  have hp2 := hp.two_le
  by_contra h
  have hc : s.a i = 2 ∨ s.a i = 3 ∨ s.a i = 4 := by omega
  rcases hc with hc | hc | hc
  · have hi1 : i = 1 := s.injective (hc.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1] at hu
    change frontier s t ≤ s.a 2 at hu
    omega
  · have hv : s.a 4 = 3 := FiniteBase.first_thirteen s (by omega)
    have hi4 : i = 4 := s.injective (hc.trans hv.symm)
    have hv' : s.a 5 = 9 := FiniteBase.first_thirteen s (by omega)
    rw [hi4] at hu
    change frontier s t ≤ s.a 5 at hu
    omega
  · rw [hc] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

theorem prime_occurrence_backlink (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective ((firstMultiple_next_prime s hn hp2).trans heq.symm)
  have hni := newPrime_index s hn hp2
  have hback : i-1 = n := by omega
  exact ⟨by omega, by rwa [hback]⟩

def PrimePatternForCounts (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

theorem early_even_recurrence_of_prime_pattern (s : GreedySeq)
    (hpattern : PrimePatternForCounts s) {t : ℕ} (ht : 10 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      6 + 48 * ((4 * priorPeak (earlyEvenCount s) t + 3) / 210 + 1) := by
  classical
  let Q := unpairedPrimeUps s t
  let R := Q.filter (fun i => i+1 < t)
  let K := priorPeak (earlyEvenCount s) t
  have hprime : ∀ i ∈ R, (s.a i).Prime := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2.1
  have hnear : ∀ i ∈ R, 2*s.a i < frontier s t ∧
      frontier s t < 2*s.a i + 8*K + 8 := by
    intro i hi
    obtain ⟨hQ, hit⟩ := Finset.mem_filter.mp hi
    have hup := (Finset.mem_sdiff.mp hQ).1
    have hp := (Finset.mem_filter.mp hup).2.1
    have hp5 := prime_up_at_least_five s (by omega) hup
    have hp2 : s.a i ≠ 2 := by omega
    obtain ⟨hii, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
    have hfirst := hpattern (i-1) (s.a i) hnew hp2
    have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
    have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
    have h1 : i-1+2 = i+1 := by omega
    have h2 : i-1-1 = i-2 := by omega
    have hodd : ¬ 2 ∣ 3*s.a i := by
      apply Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3)
      intro hd
      exact hp2 ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
    apply unpaired_tick_near_frontier s hQ hit hii rfl hfirst
      (by rwa [h1] at htick) hodd (by rwa [h2] at hbefore)
  have hRcard := nearby_prime_family_bound s (frontier s t) K R
    (frontier_spec s t).2.1 hprime hnear
  have hQcard : Q.card ≤ R.card+1 := by
    have hsub : Q ⊆ insert (t-1) R := by
      intro i hi
      by_cases hit : i+1 < t
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, hit⟩))
      · have hir := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
        have hi' : i = t-1 := by have := Finset.mem_range.mp hir; omega
        exact Finset.mem_insert.mpr (Or.inl hi')
    have hc := Finset.card_le_card hsub
    have hd := Finset.card_insert_le (t-1) R
    omega
  have hcancel := earlyEvenCount_le_unpaired s t (by omega)
  dsimp [Q, K] at *
  omega

end EKG

end

-- EKG.Targets
section
namespace EKG

def smoothValue (m : ℕ) : ℕ :=
  if m.Prime then 2*m else
  if (m/3).Prime ∧ m = 3*(m/3) then 2*(m/3) else m

def MainRateTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(smoothValue (actualA n) : ℝ) - (n+1 : ℕ)| ≤
      C * ((n+1 : ℕ) : ℝ) / Real.log ((n+1 : ℕ) : ℝ)

def EarlyEvenTarget : Prop := ∀ t,
  earlyEvenCount canonical t ≤ 12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720

def EarlyEvenBase : Prop := ∀ t, t ≤ 9 → earlyEvenCount canonical t ≤ 1

def EarlyEvenRecurrence : Prop := ∀ t, 10 ≤ t →
  earlyEvenCount canonical t ≤ Nat.primeCounting (Nat.sqrt (frontier canonical t)) +
    6 + 48 * ((4 * priorPeak (earlyEvenCount canonical) t + 3) / 210 + 1)

end EKG

end

-- EKG.VerifiedCounts
section
namespace EKG

theorem earlyEvenBase_any (s : GreedySeq) :
    ∀ t, t ≤ 9 → earlyEvenCount s t ≤ 1 := by
  intro t ht
  rw [FiniteBase.earlyEvenCount_eq s (by omega : t < 13)]
  exact FiniteBase.checked_early_base ⟨t, by omega⟩

theorem early_even_bound (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 720 := by
  apply bootstrap_from_counting_recurrence (earlyEvenCount s)
    (fun u => Nat.primeCounting (Nat.sqrt (frontier s u)))
    (frontier_prime_count_monotone s) (earlyEvenBase_any s)
  intro u hu
  exact early_even_recurrence_of_prime_pattern s (primeIntroductionPattern s) hu

end EKG

end

-- EKG.VerifiedSpans
section
namespace EKG

theorem even_not_tick {m : ℕ} (hm : 2 ∣ m) : ¬ spanTickValue m := by
  rintro ⟨p, hp, hp2, he⟩
  rw [he] at hm
  rcases Nat.prime_two.dvd_mul.mp hm with hthree | hpdiv
  · norm_num at hthree
  · exact hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hpdiv)

theorem nonTickTop_quadratic (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) :=
  s.nonTickTop_quadratic_of_prime_pattern t
    (by have := frontier_ge_fourteen s ht; omega) (primeIntroductionPattern s)

theorem eventually_early_count_bound (s : GreedySeq) :
    ∀ᶠ t : ℕ in Filter.atTop,
      ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤ 793 * sqrtLogRate (frontier s t) := by
  have hf : Filter.Tendsto (fun t => (frontier s t : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  filter_upwards [hf.eventually eventually_bootstrap_count_bound] with t ht
  have hc := early_even_bound s t
  have hc' : ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤
      12 * sqrtPrimeCount (frontier s t) + 721 := by
    have hn : ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤
        12 * (Nat.primeCounting (Nat.sqrt (frontier s t)) : ℝ) + 721 := by
      exact_mod_cast (show earlyEvenCount s t+1 ≤
        12*Nat.primeCounting (Nat.sqrt (frontier s t))+721 by omega)
    simpa only [primeCounting_sqrt_nat_eq] using hn
  exact hc'.trans ht

theorem eventually_nonTickTop_log_span (s : GreedySeq) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
        (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t) := by
  have hf : Filter.Tendsto (fun t => (frontier s t : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  filter_upwards [eventually_early_count_bound s,
    Filter.eventually_ge_atTop (8 : ℕ),
    (Real.tendsto_log_atTop.comp hf).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))] with t hc ht hl
  have hquad := nonTickTop_quadratic s ht
  exact hquad.trans (span_bound_of_count_bound (by positivity)
    (by positivity) (by norm_num) hl hc)

end EKG

end

-- EKG.VerifiedClock
section
namespace EKG

theorem observed_tick_prime_lt_frontier (s : GreedySeq) {t p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hused : UsedBefore s.a (t+1) (3*p)) : p < frontier s t := by
  obtain ⟨i, hi, hv⟩ := hused
  obtain ⟨n, hn, hin, _⟩ := odd_prime_tick_unique s hp hp2 hv
  have hnidx := newPrime_index s hn hp2
  have hle : 2*p ≤ frontier s t := by
    rw [← firstMultiple_frontier s hn hp2]
    exact frontier_monotone s (by omega)
  have hp0 := hp.pos
  omega

theorem tickAbove_card_le_primeCounting (s : GreedySeq) (t : ℕ) :
    (Clock.tickAbove s t spanTickValue).card ≤ Nat.primeCounting (frontier s t) := by
  classical
  let R := (frontier s t+1).primesBelow
  have hcard : R.card = Nat.primeCounting (frontier s t) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun m : ℕ => m/3)
  · intro m hm
    obtain ⟨hodd, p, hp, hp2, hv⟩ := Finset.mem_filter.mp hm
    have hvalues := (Finset.mem_filter.mp hodd).1
    have hused := (Clock.mem_usedValues s t m).mp hvalues
    have hsmall := observed_tick_prime_lt_frontier s hp hp2 (by rwa [hv] at hused)
    apply Nat.mem_primesBelow.mpr
    simpa only [hv, Nat.mul_div_right p (by decide : 0 < 3)] using
      (show p < frontier s t+1 ∧ p.Prime from
      ⟨by omega, hp⟩)
  · intro m hm n hn heq
    obtain ⟨_, p, _, _, hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, q, _, _, hq⟩ := Finset.mem_filter.mp hn
    simp [hp, hq] at heq
    omega

theorem clock_abs_le_proved_counts (s : GreedySeq) (t : ℕ) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + 2 * (Nat.primeCounting (frontier s t) : ℤ) +
      ((Clock.holes s t).card : ℤ) + (earlyEvenCount s t : ℤ) +
      ((nonTickTop s t - frontier s t : ℕ) : ℤ) := by
  classical
  apply Clock.clock_abs_le_prime_and_span s t spanTickValue (nonTickTop s t)
    (tickAbove_card_le_primeCounting s t)
  intro m hm
  obtain ⟨hodd, hnt⟩ := Finset.mem_filter.mp hm
  have hvalues := (Finset.mem_filter.mp hodd).1
  obtain ⟨i, hi, hv⟩ := (Clock.mem_usedValues s t m).mp hvalues
  rw [← hv]
  exact nonTick_le_top s (by omega) (by rwa [hv])

end EKG

end

-- EKG.MissingComposites
section
namespace EKG
namespace MissingComposites

noncomputable def windowUps (s : GreedySeq) (h start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter (fun i => s.a i < h ∧ h ≤ s.a (i+1))

noncomputable def windowDowns (s : GreedySeq) (h start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter (fun i => h ≤ s.a i ∧ s.a (i+1) < h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem window_balance (s : GreedySeq) (h start stop : ℕ) (hst : start ≤ stop) :
    (windowDowns s h start stop).card ≤ (windowUps s h start stop).card + 1 := by
  classical
  have hU : (windowUps s h start stop).card =
      upCount (fun n => s.a (start+n)) h (stop-start) := by
    rw [upCount_eq_card]
    symm
    apply Finset.card_bij (fun i _ => start+i)
    · intro i hi
      obtain ⟨hir, hlo, hhi⟩ := Finset.mem_filter.mp hi
      have hil := Finset.mem_range.mp hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlo, by simpa [Nat.add_assoc] using hhi⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hjr, hlo, hhi⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hjr
      refine ⟨j-start, ?_, by omega⟩
      have he : start+(j-start) = j := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [he] using hlo, by simpa [← Nat.add_assoc, he] using hhi⟩
  have hD : (windowDowns s h start stop).card =
      downCount (fun n => s.a (start+n)) h (stop-start) := by
    rw [downCount_eq_card]
    symm
    apply Finset.card_bij (fun i _ => start+i)
    · intro i hi
      obtain ⟨hir, hlo, hhi⟩ := Finset.mem_filter.mp hi
      have hil := Finset.mem_range.mp hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlo, by simpa [Nat.add_assoc] using hhi⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hjr, hlo, hhi⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hjr
      refine ⟨j-start, ?_, by omega⟩
      have he : start+(j-start) = j := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [he] using hlo, by simpa [← Nat.add_assoc, he] using hhi⟩
  rw [hU, hD]
  exact window_down_le_up_add_one s.a h start (stop-start)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem successor_lt_missing (s : GreedySeq) {i t h q : ℕ}
    (hit : i < t) (hh : 0 < h) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hq : q.Prime) (hqa : q ∣ s.a i) (hqh : q ∣ h) : s.a (i+1) < h := by
  have hi : 1 ≤ i := by
    by_contra hn
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at hqa
    exact hq.ne_one (Nat.dvd_one.mp hqa)
  have hlocal : ¬ UsedBefore s.a (i+1) h := by
    rintro ⟨j, hj, he⟩
    exact hfree ⟨j, by omega, he⟩
  have hle := s.minimal (i+1) (by omega) h hh hlocal
    (by simpa using (show SharedPrime (s.a i) h from ⟨q, hq, hqa, hqh⟩))
  have hne : s.a (i+1) ≠ h := fun he => hfree ⟨i+1, by omega, he⟩
  omega

noncomputable def forcedDowns (s : GreedySeq) (h q b t : ℕ) : Finset ℕ := by
  classical
  exact (windowDowns s h (b+1) t).filter (fun i => 2*q ∣ s.a i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem progression_card_le_forced (s : GreedySeq) {h q b t : ℕ}
    (hh : 0 < h) (hq : q.Prime) (hqh : q ∣ h)
    (hfree : ¬ UsedBefore s.a (t+1) h) (hearlier : frontier s b ≤ h) :
    (progressionIndices h (frontier s t) (2*q)).card ≤
      earlyEvenCount s b + (forcedDowns s h q b t).card + 1 := by
  classical
  let A := (((Finset.range (b+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s b < w))
  let D := (forcedDowns s h q b t).image s.a
  have hc : (progressionIndices h (frontier s t) (2*q)).card ≤
      ((A ∪ D) ∪ {s.a t}).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*q)*j)
    · intro j hj
      obtain ⟨hl, hu⟩ := progressionIndices_bounds (by have := hq.pos; omega) hj
      have hdiv : 2*q ∣ (2*q)*j := Nat.dvd_mul_right _ _
      have heven : 2 ∣ (2*q)*j := dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 q) j
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega) heven hu
      change s.a i = (2*q)*j at hval
      by_cases hib : i ≤ b
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (by omega), hval⟩, heven, by dsimp; omega⟩))))
      · by_cases hit : i < t
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_image.mpr
          refine ⟨i, Finset.mem_filter.mpr ⟨?_, by rwa [hval]⟩, hval⟩
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ico.mpr ⟨by omega, hit⟩, by omega, ?_⟩
          apply successor_lt_missing s hit hh hfree hq _ hqh
          rw [hval]
          exact dvd_mul_of_dvd_left (Nat.dvd_mul_left q 2) j
        · have hieq : i = t := by omega
          subst i
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hval.symm))
    · intro i _ j _ heq
      dsimp at heq
      have := hq.pos
      nlinarith
  have hfirst := Finset.card_union_le (A ∪ D) {s.a t}
  have hsecond := Finset.card_union_le A D
  have himage : D.card ≤ (forcedDowns s h q b t).card := Finset.card_image_le
  have hA : A.card = earlyEvenCount s b := rfl
  have hone : ({s.a t} : Finset ℕ).card = 1 := Finset.card_singleton _
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem minFac_ge_three_of_missing (s : GreedySeq) {h t : ℕ}
    (hh : 1 < h) (hbelow : h < frontier s t)
    (hfree : ¬ UsedBefore s.a (t+1) h) : 3 ≤ h.minFac := by
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hodd : ¬ 2 ∣ h := fun hd => hfree (smaller_even_used s (by omega) hd hbelow)
  have hne : h.minFac ≠ 2 := by
    intro he
    exact hodd (he ▸ Nat.minFac_dvd h)
  have := hp.two_le
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem prime_up_block (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h i : ℕ} (hh : 15 ≤ h) (hp : (s.a i).Prime)
    (hcross : s.a i < h ∧ h ≤ s.a (i+1)) :
    3 ≤ i ∧ s.a (i-1) = 2*s.a i ∧ s.a (i+1) = 3*s.a i ∧
      frontier s (i-2) = 2*s.a i := by
  have hp2 : s.a i ≠ 2 := by
    intro he
    have hi1 : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1, hv] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
  have hfirst := hpattern (i-1) (s.a i) hnew hp2
  have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
  have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
  have he1 : i-1+2 = i+1 := by omega
  have he2 : i-1-1 = i-2 := by omega
  exact ⟨hi3, hfirst, by rwa [he1] at htick, by rwa [he2] at hbefore⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem forced_downs_card_le (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h b t : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hbt : b+1 ≤ t) (hstart : h < frontier s (b+1)) :
    (forcedDowns s h h.minFac b t).card ≤ Nat.primeCounting (Nat.sqrt h) + 2 := by
  classical
  let U := windowUps s h (b+1) t
  let D := windowDowns s h (b+1) t
  let F := forcedDowns s h h.minFac b t
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := U.filter (fun i => (s.a i).Prime)
  let T := P.filter (fun i => b+3 ≤ i)
  let Q := P.filter (fun i => ¬ b+3 ≤ i)
  let J := T.image (fun i => i-1)
  have hq := Nat.minFac_prime (by omega : h ≠ 1)
  have hq3 := minFac_ge_three_of_missing s (by omega) hbelow hfree
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hnp
  have hblock : ∀ i ∈ P, 3 ≤ i ∧ s.a (i-1) = 2*s.a i ∧
      s.a (i+1) = 3*s.a i ∧ frontier s (i-2) = 2*s.a i := by
    intro i hi
    obtain ⟨hui, hp⟩ := Finset.mem_filter.mp hi
    exact prime_up_block s hpattern hh hp (Finset.mem_filter.mp hui).2
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hip, hib⟩ := Finset.mem_filter.mp hi
    have hb := hblock i hip
    have hir := Finset.mem_Ico.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hip).1).1
    have hhigh := hstart.trans_le (frontier_monotone s (show b+1 ≤ i-2 by omega))
    rw [hb.2.2.2] at hhigh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [hb.2.1]
      omega
    · have he : i-1+1 = i := by omega
      rw [he]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).2.1
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hip := (Finset.mem_filter.mp hi).1
    have hb := hblock i hip
    have hdiv := (Finset.mem_filter.mp hj).2
    rw [hb.2.1] at hdiv
    have hqp : h.minFac ∣ s.a i := Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv
    have hprime := (Finset.mem_filter.mp hip).2
    have heq : h.minFac = s.a i := ((hprime.dvd_iff_eq hq.ne_one).mp hqp).symm
    have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).2.2
    rw [hb.2.2.1, ← heq] at hu
    have hne : h ≠ 3*h.minFac := by
      intro he
      apply hfree
      have hit := (Finset.mem_Ico.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hip).1).1).2
      exact ⟨i+1, by omega, hb.2.2.1.trans (by rw [← heq]; exact he.symm)⟩
    have hlt : h < 3*h.minFac := by omega
    nlinarith
  have hJcard : J.card = T.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    dsimp at he
    have hi3 := (hblock i (Finset.mem_filter.mp hi).1).1
    have hj3 := (hblock j (Finset.mem_filter.mp hj).1).1
    omega
  have hdown : F.card + T.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    apply Finset.card_le_card
    exact Finset.union_subset (Finset.filter_subset _ _) hJD
  have hQ : Q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hip, hib⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjp, hjb⟩ := Finset.mem_filter.mp hj
    have hir := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).1
    have hjr := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjp).1).1
    have hnotnext : ∀ k ∈ P, ¬ (s.a (k+1)).Prime := by
      intro k hk hpk
      have hb := hblock k hk
      rw [hb.2.2.1] at hpk
      have hd : 3 ∣ 3*s.a k := Nat.dvd_mul_right _ _
      have he := (hpk.dvd_iff_eq (by omega : 3 ≠ 1)).mp hd
      have hp0 := (Finset.mem_filter.mp hk).2.two_le
      omega
    by_contra hne
    have hcases : j = i+1 ∨ i = j+1 := by omega
    rcases hcases with he | he
    · exact hnotnext i hip (he ▸ (Finset.mem_filter.mp hjp).2)
    · exact hnotnext j hjp (he ▸ (Finset.mem_filter.mp hip).2)
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt h) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp'⟩ := Finset.mem_filter.mp hi
      have hi1 : 1 < s.a i := by
        have hp := s.positive i
        have hir := (Finset.mem_Ico.mp (Finset.mem_filter.mp hui).1).1
        have hne : s.a i ≠ 1 := by
          intro he
          have := s.injective (he.trans s.seed_zero.symm)
          omega
        omega
      exact ⟨hi1, hnp'⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUC : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hPT : T.card + Q.card = P.card := Finset.card_filter_add_card_filter_not _
  have hbalance := window_balance s h (b+1) t hbt
  change D.card ≤ U.card + 1 at hbalance
  change F.card ≤ Nat.primeCounting (Nat.sqrt h) + 2
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem hole_span (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h b t K : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hbt : b+1 ≤ t) (hearlier : frontier s b ≤ h)
    (hstart : h < frontier s (b+1)) (hK : earlyEvenCount s b ≤ K) :
    frontier s t - h ≤ 2*h.minFac*(Nat.primeCounting (Nat.sqrt h)+K+4) := by
  have hf := forced_downs_card_le s hpattern hh hnp hbelow hfree hbt hstart
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hc := progression_card_le_forced s (by omega : 0 < h) hp
    (Nat.minFac_dvd h) hfree hearlier
  have hc' : (progressionIndices h (frontier s t) (2*h.minFac)).card ≤
      Nat.primeCounting (Nat.sqrt h)+K+3 := by omega
  have hs : frontier s t ≤ h + 2*h.minFac*(Nat.primeCounting (Nat.sqrt h)+K+4) := by
    simpa only [Nat.add_assoc] using
      (progression_span_le (by have := hp.pos; omega) hc')
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_passage (s : GreedySeq) {h t : ℕ} (hh : 15 ≤ h)
    (hbelow : h < frontier s t) :
    ∃ b, b+1 ≤ t ∧ frontier s b ≤ h ∧ h < frontier s (b+1) := by
  classical
  let hex : ∃ r, h < frontier s r := ⟨t, hbelow⟩
  let r := Nat.find hex
  have hr : h < frontier s r := Nat.find_spec hex
  have hrt : r ≤ t := Nat.find_min' hex hbelow
  have hr0 : 0 < r := by
    by_contra hn
    have he : r = 0 := by omega
    have hz : frontier s 0 = 2 := FiniteBase.frontier_eq s (by omega)
    rw [he, hz] at hr
    omega
  have hprev : frontier s (r-1) ≤ h := by
    have hn := Nat.find_min hex (show r-1 < r by omega)
    omega
  exact ⟨r-1, by omega, hprev, by simpa [show r-1+1 = r by omega] using hr⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem geometric_bound_of_pattern_and_bootstrap (s : GreedySeq)
    (hpattern : PrimePatternForCounts s)
    (hEE : ∀ u, earlyEvenCount s u ≤
      12*Nat.primeCounting (Nat.sqrt (frontier s u))+720)
    {h t : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h) :
    frontier s t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) := by
  obtain ⟨b, hbt, hearlier, hstart⟩ := first_passage s hh hbelow
  have hmono := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hearlier)
  have hK : earlyEvenCount s b ≤ 12*Nat.primeCounting (Nat.sqrt h)+720 := by
    have hb := hEE b
    omega
  have hs := hole_span s hpattern hh hnp hbelow hfree hbt hearlier hstart hK
  have he : Nat.primeCounting (Nat.sqrt h) +
      (12*Nat.primeCounting (Nat.sqrt h)+720) + 4 =
      13*Nat.primeCounting (Nat.sqrt h)+724 := by omega
  rw [he] at hs
  exact hs

end MissingComposites

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem GreedySeq.missing_composite_bound (s : GreedySeq) {h t : ℕ}
    (hh : 15 ≤ h) (hnp : ¬ h.Prime) (hbelow : h < frontier s t)
    (hfree : ¬ UsedBefore s.a (t+1) h) :
    frontier s t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) :=
  MissingComposites.geometric_bound_of_pattern_and_bootstrap s
    (primeIntroductionPattern s) (early_even_bound s) hh hnp hbelow hfree

end EKG

end

-- EKG.HoleCounting
section
namespace EKG
namespace HoleCounting

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem odd_multiple_rank_injective {s x y : ℕ} (hs : 0 < s)
    (hx : s ∣ x) (hy : s ∣ y) (hxo : ¬ 2 ∣ x) (hyo : ¬ 2 ∣ y)
    (heq : x/(2*s) = y/(2*s)) : x = y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hko : ¬ 2 ∣ k := by
    intro hd
    apply hxo
    rw [hk]
    exact dvd_mul_of_dvd_right hd s
  have hlo : ¬ 2 ∣ l := by
    intro hd
    apply hyo
    rw [hl]
    exact dvd_mul_of_dvd_right hd s
  have hkm : k%2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hko
    omega
  have hlm : l%2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hlo
    omega
  have hkd : (s*k)/(2*s) = k/2 := by
    rw [Nat.mul_comm 2 s, Nat.mul_div_mul_left _ _ hs]
  have hld : (s*l)/(2*s) = l/2 := by
    rw [Nat.mul_comm 2 s, Nat.mul_div_mul_left _ _ hs]
  rw [hk, hl, hkd, hld] at heq
  have hkl : k = l := by omega
  rw [hk, hl, hkl]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem odd_multiple_window_card_le (S : Finset ℕ) {e s M : ℕ} (hs : 0 < s)
    (hS : ∀ x ∈ S, s ∣ x ∧ ¬ 2 ∣ x ∧ x < e ∧ e-x ≤ 2*s*M) :
    S.card ≤ M+1 := by
  classical
  let d := 2*s
  have hd : 0 < d := by dsimp [d]; omega
  let R := Finset.Icc (e/d-M) (e/d)
  have hc : S.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      obtain ⟨_, _, hxe, hspan⟩ := hS x hx
      have hupper : x/d ≤ e/d := Nat.div_le_div_right hxe.le
      have hspan' : e ≤ x+d*M := by dsimp [d]; omega
      have hlo : e/d ≤ x/d+M := by
        have hdiv : e/d ≤ (x+d*M)/d := Nat.div_le_div_right hspan'
        simpa [Nat.add_mul_div_left _ _ hd] using hdiv
      exact Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr hlo, hupper⟩
    · intro x hx y hy heq
      have hx' := hS x hx
      have hy' := hS y hy
      exact odd_multiple_rank_injective hs hx'.1 hy'.1 hx'.2.1 hy'.2.1 heq
  have hR : R.card ≤ M+1 := by
    simp only [R, Nat.card_Icc]
    omega
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem card_le_primeCounting_mul (S : Finset ℕ) {e M : ℕ}
    (hS : ∀ h ∈ S, 1 < h ∧ ¬ h.Prime ∧ ¬ 2 ∣ h ∧ h < e ∧
      e-h ≤ 2*h.minFac*M) :
    S.card ≤ Nat.primeCounting (Nat.sqrt e)*(M+1) := by
  classical
  let P := (Nat.sqrt e+1).primesBelow
  have hlabels : ∀ h ∈ S, h.minFac ∈ P := by
    intro h hh
    have hspec := hS h hh
    have hp := Nat.minFac_prime (by omega : h ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hspec.2.1
    have hroot : h.minFac ≤ Nat.sqrt e := Nat.le_sqrt'.mpr (by omega)
    exact Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
  have hfiber : ∀ s ∈ P, (S.filter (fun h => h.minFac = s)).card ≤ M+1 := by
    intro s hs
    have hp := (Nat.mem_primesBelow.mp hs).2
    apply odd_multiple_window_card_le _ hp.pos
    intro h hh
    obtain ⟨hmem, hfac⟩ := Finset.mem_filter.mp hh
    have hspec := hS h hmem
    refine ⟨by rw [← hfac]; exact Nat.minFac_dvd h,
      hspec.2.2.1, hspec.2.2.2.1, ?_⟩
    simpa [hfac] using hspec.2.2.2.2
  have hcard : S.card = ∑ s ∈ P, (S.filter (fun h => h.minFac = s)).card :=
    Finset.card_eq_sum_card_fiberwise hlabels
  have hsum : (∑ s ∈ P, (S.filter (fun h => h.minFac = s)).card) ≤
      P.card*(M+1) := by
    calc
      _ ≤ ∑ _s ∈ P, (M+1) := Finset.sum_le_sum hfiber
      _ = _ := by simp
  have hP : P.card = Nat.primeCounting (Nat.sqrt e) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [hcard, ← hP]
  exact hsum

noncomputable def holesBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 (frontier s t)).filter
    (fun h => ¬ h.Prime ∧ ¬ UsedBefore s.a (t+1) h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem holesBelow_spec (s : GreedySeq) {h t : ℕ} (hh : h ∈ holesBelow s t) :
    1 < h ∧ ¬ h.Prime ∧ ¬ 2 ∣ h ∧ h < frontier s t ∧
      ¬ UsedBefore s.a (t+1) h := by
  classical
  obtain ⟨hinterval, hnp, hfree⟩ := Finset.mem_filter.mp hh
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hinterval
  have hne1 : h ≠ 1 := by
    intro he
    exact hfree ⟨0, by omega, s.seed_zero.trans he.symm⟩
  exact ⟨by omega, hnp, fun hd => hfree (smaller_even_used s (by omega) hd hu), hu, hfree⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem missing_composite_ge_fifteen (s : GreedySeq) {h t : ℕ}
    (ht : 8 ≤ t) (hh : 1 < h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h) : 15 ≤ h := by
  have hodd : ¬ 2 ∣ h := fun hd => hfree (smaller_even_used s (by omega) hd hbelow)
  by_contra hn
  have hsmall : h ≤ 14 := by omega
  have hchecked : ∀ k : Fin 15, 1 < k.val → ¬ k.val.Prime → ¬ 2 ∣ k.val → k.val = 9 := by
    decide
  have h9 : h = 9 := hchecked ⟨h, by omega⟩ hh hnp hodd
  subst h
  exact hfree ⟨5, by omega, FiniteBase.first_thirteen s (n := 5) (by omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem holesBelow_card_of_geometric_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t)
    (hgeom : ∀ h, 15 ≤ h → ¬ h.Prime → h < frontier s t →
      ¬ UsedBefore s.a (t+1) h → frontier s t-h ≤
        2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724)) :
    (holesBelow s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) := by
  apply card_le_primeCounting_mul (M := 13*Nat.primeCounting (Nat.sqrt (frontier s t))+724)
  intro h hh
  have hspec := holesBelow_spec s hh
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  have h15 := missing_composite_ge_fifteen s ht hspec.1 hspec.2.1
    hspec.2.2.2.1 hspec.2.2.2.2
  have hs := hgeom h h15 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  have hm := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hspec.2.2.2.1.le)
  exact hs.trans (Nat.mul_le_mul_left (2*h.minFac) (by omega))

end HoleCounting

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem GreedySeq.missing_composites_card_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (HoleCounting.holesBelow s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) :=
  HoleCounting.holesBelow_card_of_geometric_bound s ht
    (fun _ hh hnp hbelow hfree => s.missing_composite_bound hh hnp hbelow hfree)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem HoleCounting.holesBelow_eq_clock_holes (s : GreedySeq) (t : ℕ) :
    HoleCounting.holesBelow s t = Clock.holes s t := by
  classical
  ext h
  simp only [HoleCounting.holesBelow, Clock.holes, Clock.missingBelow,
    Finset.mem_filter, Finset.mem_sdiff, Clock.mem_usedValues]
  tauto

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem Clock.holes_card_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) := by
  rw [← HoleCounting.holesBelow_eq_clock_holes]
  exact s.missing_composites_card_bound ht

end EKG

end

-- EKG.ClockRates
section
namespace EKG

open Real Filter Asymptotics
open scoped Topology

theorem sqrtLogRate_le_logRate {x : ℝ} (hx : 1 < x) :
    sqrtLogRate x ≤ logRate x := by
  unfold sqrtLogRate logRate
  apply div_le_div_of_nonneg_right ?_ (Real.log_pos hx).le
  apply Real.sqrt_le_left (by linarith) |>.mpr
  nlinarith

theorem nat_sub_cast_le_of_difference_bound {a b : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : (a : ℝ) - (b : ℝ) ≤ D) :
    ((a-b : ℕ) : ℝ) ≤ D := by
  by_cases hab : b ≤ a
  · rwa [Nat.cast_sub hab]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact hD

theorem frontier_error_isBigO_of_count_bounds (s : GreedySeq)
    (hClock : ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        1 + 2 * (Nat.primeCounting (frontier s t) : ℝ) +
        ((Clock.holes s t).card : ℝ) + (earlyEvenCount s t : ℝ) +
        ((nonTickTop s t-frontier s t : ℕ) : ℝ))
    (hHole : ∀ᶠ t : ℕ in atTop,
      (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) *
        (13 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 725))
    (hEarly : ∀ᶠ t : ℕ in atTop,
      ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤ 793 * sqrtLogRate (frontier s t))
    (hTop : ∀ᶠ t : ℕ in atTop,
      (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
        (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t)) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  apply IsBigO.of_bound (2522600 : ℝ)
  filter_upwards [hClock, hHole, hEarly, hTop,
    hf.eventually eventually_realPrimeCount_le,
    hf.eventually eventually_holes_majorant_le,
    hf.eventually eventually_one_le_sqrtLogRate,
    hf.eventually (eventually_gt_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp hf).eventually (eventually_ge_atTop (1 : ℝ))]
    with t hclock hhole hearly htop hprime hholes hunit hx hlog
  change 1 ≤ Real.log (frontier s t : ℝ) at hlog
  have hr := logRate_nonneg hx
  have hs := sqrtLogRate_le_logRate hx
  have h1 : 1 ≤ logRate (frontier s t) := hunit.trans hs
  have hpi : (Nat.primeCounting (frontier s t) : ℝ) ≤
      3 * logRate (frontier s t) := by
    simpa only [realPrimeCount, Nat.floor_natCast] using hprime
  have hhole' : ((Clock.holes s t).card : ℝ) ≤
      4818 * logRate (frontier s t) := by
    have hc : ((Clock.holes s t).card : ℝ) ≤
        sqrtPrimeCount (frontier s t) * (13 * sqrtPrimeCount (frontier s t) + 725) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hhole
      push_cast at hcast
      simpa only [primeCounting_sqrt_nat_eq] using hcast
    have hsmall := logSqRate_le_logRate (show 0 ≤ (frontier s t : ℝ) by positivity) hlog
    exact hc.trans (hholes.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num)))
  have hearly' : (earlyEvenCount s t : ℝ) ≤ 793 * logRate (frontier s t) := by
    have hle : (earlyEvenCount s t : ℝ) ≤ ((earlyEvenCount s t+1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_right (earlyEvenCount s t) 1)
    exact (hle.trans hearly).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hspan : ((nonTickTop s t-frontier s t : ℕ) : ℝ) ≤
      (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t) :=
    nat_sub_cast_le_of_difference_bound (mul_nonneg (by norm_num) hr) htop
  have hb : |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
      2522600 * logRate (frontier s t) := by
    calc
      _ ≤ _ := hclock
      _ ≤ _ := by nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hb

theorem frontier_clock_rate_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * ((t+1 : ℕ) : ℝ) / Real.log ((t+1 : ℕ) : ℝ) := by
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  have h := (logRate_error_transfer hf herr).2
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb.bound, eventually_ge_atTop (1 : ℕ)] with t ht ht1
  have htime : (1 : ℝ) < ((t+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < t+1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (logRate_nonneg htime)] at ht
  simpa only [logRate, mul_div_assoc] using ht

theorem frontier_clock_finite_bound_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤ C * logRate ((t+1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hb⟩ := frontier_clock_rate_of_frontier_error s herr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨C, hC, N, fun t ht => ?_⟩
  simpa only [logRate, mul_div_assoc] using hN t ht

theorem eventually_frontier_comparable_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∀ᶠ t : ℕ in atTop, ((t+1 : ℕ) : ℝ) / 2 ≤ (frontier s t : ℝ) ∧
      (frontier s t : ℝ) ≤ 2 * ((t+1 : ℕ) : ℝ) :=
  eventually_comparable_of_logRate_error
    (tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)) herr

theorem frontier_error_isBigO_of_hole_bound (s : GreedySeq)
    (hHole : ∀ᶠ t : ℕ in atTop,
      (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) *
        (13 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 725)) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  apply frontier_error_isBigO_of_count_bounds s ?_ hHole
    (eventually_early_count_bound s) (eventually_nonTickTop_log_span s)
  exact Filter.Eventually.of_forall (fun t => by
    exact_mod_cast clock_abs_le_proved_counts s t)

theorem frontier_error_isBigO (s : GreedySeq) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  apply frontier_error_isBigO_of_hole_bound s
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
  exact Clock.holes_card_bound s ht

theorem frontier_clock_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤ C * logRate ((t+1 : ℕ) : ℝ) :=
  frontier_clock_finite_bound_of_frontier_error s (frontier_error_isBigO s)

theorem eventually_frontier_comparable (s : GreedySeq) :
    ∀ᶠ t : ℕ in atTop, ((t+1 : ℕ) : ℝ) / 2 ≤ (frontier s t : ℝ) ∧
      (frontier s t : ℝ) ≤ 2 * ((t+1 : ℕ) : ℝ) :=
  eventually_frontier_comparable_of_frontier_error s (frontier_error_isBigO s)

end EKG

end

-- EKG.SmoothedPositions
section
namespace EKG

theorem smoothValue_of_prime {p : ℕ} (hp : p.Prime) : smoothValue p = 2*p := by
  simp only [smoothValue, if_pos hp]

theorem smoothValue_of_three_mul_prime {p : ℕ} (hp : p.Prime) :
    smoothValue (3*p) = 2*p := by
  have hp2 := hp.two_le
  have hnot : ¬ (3*p).Prime := Nat.not_prime_of_dvd_of_lt
    (Nat.dvd_mul_right 3 p) (by omega : 2 ≤ 3) (by omega : 3 < 3*p)
  have hdiv : 3*p/3 = p := Nat.mul_div_cancel_left p (by omega)
  simp only [smoothValue, if_neg hnot, hdiv, hp, and_self, if_true]

theorem smoothValue_of_ordinary {m : ℕ} (hprime : ¬ m.Prime)
    (htick : ¬ spanTickValue m) (hsix : m ≠ 6) : smoothValue m = m := by
  have htriple : ¬ ((m/3).Prime ∧ m = 3*(m/3)) := by
    rintro ⟨hp, he⟩
    have hp2 : m/3 ≠ 2 := by
      intro htwo
      rw [htwo] at he
      exact hsix he
    exact htick ⟨m/3, hp, hp2, he⟩
  simp only [smoothValue, if_neg hprime, if_neg htriple]

theorem GreedySeq.smoothed_odd_prime_frontier (s : GreedySeq) {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hvalue : s.a n = p) :
    3 ≤ n ∧ smoothValue (s.a n) = 2*p ∧ frontier s (n-2) = 2*p := by
  have hb := prime_occurrence_block s hp hp2 hvalue
  exact ⟨hb.1, by rw [hvalue]; exact smoothValue_of_prime hp, hb.2.2.2⟩

theorem GreedySeq.smoothed_tick_frontier (s : GreedySeq) {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hvalue : s.a n = 3*p) :
    4 ≤ n ∧ smoothValue (s.a n) = 2*p ∧ frontier s (n-3) = 2*p := by
  obtain ⟨i, hnew, hn, _⟩ := odd_prime_tick_unique s hp hp2 hvalue
  have hi := newPrime_index s hnew hp2
  have hindex : n-3 = i-1 := by omega
  have hf := firstMultiple_frontier s hnew hp2
  rw [← hindex] at hf
  exact ⟨by omega, by rw [hvalue]; exact smoothValue_of_three_mul_prime hp, hf⟩

theorem GreedySeq.smoothed_small_prefix (s : GreedySeq) {n : ℕ}
    (hn : 1 ≤ n) (hn3 : n ≤ 3) : smoothValue (s.a n) = frontier s 1 := by
  have hf : frontier s 1 = 4 := by
    simpa [FiniteBase.frontierValue] using
      (FiniteBase.frontier_eq s (t := 1) (by omega))
  rw [hf]
  have hvalue := FiniteBase.first_thirteen s (n := n) (by omega)
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with hc | hc | hc <;> subst n
  all_goals rw [hvalue]
  all_goals change smoothValue _ = 4
  all_goals decide

theorem GreedySeq.smoothed_six_exception (s : GreedySeq) {n : ℕ}
    (hvalue : s.a n = 6) :
    n = 3 ∧ smoothValue (s.a n) = 4 ∧
      smoothValue (s.a n) = frontier s (n-2) := by
  have hsix : s.a 3 = 6 := by
    simpa [FiniteBase.value] using (FiniteBase.first_thirteen s (n := 3) (by omega))
  have hn : n = 3 := s.injective (hvalue.trans hsix.symm)
  refine ⟨hn, ?_, ?_⟩
  · rw [hvalue]
    exact smoothValue_of_three_mul_prime Nat.prime_two
  · rw [hn]
    exact s.smoothed_small_prefix (by omega) (by omega)

theorem GreedySeq.smoothed_position_cases (s : GreedySeq) {n : ℕ} (hn : 4 ≤ n) :
    (1 < s.a n ∧ ¬ (s.a n).Prime ∧ ¬ spanTickValue (s.a n) ∧
      smoothValue (s.a n) = s.a n) ∨
    (smoothValue (s.a n) = frontier s (n-2) ∨
      smoothValue (s.a n) = frontier s (n-3)) := by
  by_cases hp : (s.a n).Prime
  · have hp2 : s.a n ≠ 2 := by
      intro htwo
      have hindex := s.injective (htwo.trans s.seed_one.symm)
      omega
    have hb := s.smoothed_odd_prime_frontier hp hp2 rfl
    exact Or.inr (Or.inl (hb.2.1.trans hb.2.2.symm))
  · by_cases htick : spanTickValue (s.a n)
    · obtain ⟨p, hp, hp2, heq⟩ := htick
      have hb := s.smoothed_tick_frontier hp hp2 heq
      exact Or.inr (Or.inr (hb.2.1.trans hb.2.2.symm))
    · have hsix : s.a n ≠ 6 := by
        intro heq
        have hi := (s.smoothed_six_exception heq).1
        omega
      have hone : s.a n ≠ 1 := by
        intro heq
        have hi := s.injective (heq.trans s.seed_zero.symm)
        omega
      exact Or.inl ⟨by have := s.positive n; omega, hp, htick,
        smoothValue_of_ordinary hp htick hsix⟩

end EKG

end

-- EKG.RateAssembly
section
namespace EKG

theorem smoothed_error_of_local_bounds (s : GreedySeq) {n : ℕ} (hn : 4 ≤ n)
    {R A B C : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hclock : ∀ k, k ≤ n → n-k ≤ 3 →
      |(frontier s k : ℝ) - ((k+1 : ℕ) : ℝ)| ≤ C*R)
    (hupper : (nonTickTop s n : ℝ) - (frontier s n : ℝ) ≤ A*R)
    (hlower : 1 < s.a n → ¬ (s.a n).Prime →
      (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ B*R) :
    |(smoothValue (s.a n) : ℝ) - ((n+1 : ℕ) : ℝ)| ≤ (A+B+C+3)*R := by
  have hAR := mul_nonneg hA (show 0 ≤ R by linarith)
  have hBR := mul_nonneg hB (show 0 ≤ R by linarith)
  have hCR := mul_nonneg hC (show 0 ≤ R by linarith)
  rcases s.smoothed_position_cases hn with hordinary | hfrontier
  · obtain ⟨hbig, hcomp, hnt, hsmooth⟩ := hordinary
    rw [hsmooth]
    have hup := abs_le.mp (hclock n le_rfl (by omega))
    have hlo := abs_le.mp (hclock (n-1) (by omega) (by omega))
    have hr : n-1+1 = n := by omega
    rw [hr] at hlo
    have hlow := hlower hbig hcomp
    have htop : (s.a n : ℝ) ≤ (nonTickTop s n : ℝ) := by
      exact_mod_cast nonTick_le_top s (i := n) le_rfl hnt
    have hsucc : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by simp
    apply abs_le.mpr
    constructor <;> nlinarith
  · have hfront : ∃ k, k ≤ n ∧ n-k ≤ 3 ∧ smoothValue (s.a n) = frontier s k := by
      rcases hfrontier with htwo | hthree
      · exact ⟨n-2, by omega, by omega, htwo⟩
      · exact ⟨n-3, by omega, by omega, hthree⟩
    obtain ⟨k, hkn, hdist, heq⟩ := hfront
    have hc := abs_le.mp (hclock k hkn hdist)
    have hdistNat : n ≤ k+3 := by omega
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hdist' : (n : ℝ) ≤ (k : ℝ)+3 := by exact_mod_cast hdistNat
    rw [heq]
    have hn' : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by simp
    have hk' : ((k+1 : ℕ) : ℝ) = (k : ℝ)+1 := by simp
    rw [hk'] at hc
    apply abs_le.mpr
    constructor <;> nlinarith

theorem logRate_le_of_quarter_comparable {e t : ℝ} (ht : 0 < t)
    (he : t/4 ≤ e) (he' : e ≤ 2*t)
    (hl : 2*Real.log 4 ≤ Real.log t) : logRate e ≤ 4*logRate t := by
  have he0 : 0 < e := by linarith
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlt : 0 < Real.log t := by linarith
  have hle : Real.log t/2 ≤ Real.log e := by
    have h := Real.log_le_log (show 0 < t/4 by positivity) he
    rw [Real.log_div (ne_of_gt ht) (by norm_num)] at h
    linarith
  unfold logRate
  calc
    _ ≤ (2*t)/Real.log e := div_le_div_of_nonneg_right he' (by linarith)
    _ ≤ (2*t)/(Real.log t/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = 4*(t/Real.log t) := by ring

end EKG

end

-- EKG.EndpointAnalytics
section
namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

theorem endpoint_logRate_tendsto : Tendsto EKG.logRate atTop atTop := by
  obtain ⟨C, hC, hb⟩ := EKG.sqrt_isBigO_logRate.exists_pos
  apply tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.atTop_div_const hC)
  filter_upwards [hb.bound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hb' : Real.sqrt x ≤ C * EKG.logRate x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (EKG.logRate_nonneg hx1)] using hx
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hb')

end EKG.CanonicalEndpoint

end

-- EKG.CountingDefinitions
section
namespace EKG.CanonicalCounting

noncomputable def e (u : ℕ) : ℕ := frontier canonical u

noncomputable def H (u : ℕ) : ℕ := (Clock.holes canonical u).card

noncomputable def K (u : ℕ) : ℕ := earlyEvenCount canonical u

noncomputable def O (u : ℕ) : ℕ :=
  (Clock.nonTickOddAbove canonical u spanTickValue).card

noncomputable def P1 (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p => e u ≤ 2 * p)

noncomputable def P2 (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p => e u < 3 * p ∧ 2 * p < e u)

noncomputable def theta1 (u : ℕ) : ℕ := by
  classical
  exact if ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < e u ∧
    NewPrimeAt canonical u p then 1 else 0

noncomputable def lateTickPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact (P2 u).filter (fun p =>
    NewPrimeAt canonical (u - 1) p ∨ NewPrimeAt canonical u p)

noncomputable def theta2 (u : ℕ) : ℕ := (lateTickPrimes u).card

noncomputable def theta (u : ℕ) : ℕ := theta1 u + theta2 u

noncomputable def halfPrimeIndicator (u : ℕ) : ℕ :=
  if (e u / 2).Prime then 1 else 0

noncomputable def correction (u : ℕ) : ℕ :=
  1 + theta u + 2 * halfPrimeIndicator u

end EKG.CanonicalCounting

end

-- EKG.CountingOccurrences
section
namespace EKG.CanonicalCounting

theorem introduction_unique {n m p : ℕ}
    (hn : NewPrimeAt canonical n p) (hm : NewPrimeAt canonical m p) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · exact hm.2.2 n hnm hn.2.1
  · exact hn.2.2 m hmn hm.2.1

theorem introduction_prime_unique {n p q : ℕ}
    (hp : NewPrimeAt canonical n p) (hp2 : p ≠ 2)
    (hq : NewPrimeAt canonical n q) (hq2 : q ≠ 2) : p = q := by
  have hpp := firstMultiple_eq_twice canonical hp hp2
  have hqq := firstMultiple_eq_twice canonical hq hq2
  omega

theorem introduction_block {n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    canonical.a n = 2 * p ∧ canonical.a (n + 1) = p ∧
      canonical.a (n + 2) = 3 * p :=
  firstMultiple_triple canonical hnew hp2

theorem used_iff_occurrence_le {u k m : ℕ} (hocc : canonical.a k = m) :
    UsedBefore canonical.a (u + 1) m ↔ k ≤ u := by
  constructor
  · rintro ⟨i, hi, hval⟩
    have hik : i = k := canonical.injective (hval.trans hocc.symm)
    omega
  · intro hk
    exact ⟨k, by omega, hocc⟩

theorem twice_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) (2 * p) ↔ n ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).1

theorem prime_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) p ↔ n + 1 ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).2.1

theorem tick_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) (3 * p) ↔ n + 2 ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).2.2

theorem introduction_before_frontier {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) (hnu : n ≤ u) :
    2 * p < frontier canonical u :=
  prime_introduction_before_frontier canonical hnew hp2 hnu

theorem introduction_le_iff_twice_lt_frontier {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    n ≤ u ↔ 2 * p < frontier canonical u := by
  constructor
  · exact introduction_before_frontier hnew hp2
  · intro hsmall
    apply (twice_used_iff hnew hp2).mp
    exact smaller_even_used canonical
      (Nat.mul_pos (by decide : 0 < 2) hnew.1.pos)
      (Nat.dvd_mul_right 2 p) hsmall

end EKG.CanonicalCounting

end

-- EKG.CountingPrimeIntervals
section
namespace EKG.CanonicalCounting

open Finset

theorem counting_frontier_even (u : ℕ) : 2 ∣ e u :=
  (frontier_spec canonical u).2.1

theorem counting_frontier_half_twice (u : ℕ) : 2 * (e u / 2) = e u :=
  Nat.mul_div_cancel' (counting_frontier_even u)

theorem counting_frontier_ge_fourteen {u : ℕ} (hu : 8 ≤ u) : 14 ≤ e u :=
  frontier_ge_fourteen canonical hu

theorem counting_frontier_not_prime {u : ℕ} (hu : 8 ≤ u) : ¬ (e u).Prime := by
  intro hp
  have heq : 2 = e u :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (counting_frontier_even u)
  have hge := counting_frontier_ge_fourteen hu
  omega

theorem primesBelow_card_add_indicator (n : ℕ) :
    n.primesBelow.card + (if n.Prime then 1 else 0) = Nat.primeCounting n := by
  classical
  rw [Nat.primesBelow_card_eq_primeCounting']
  exact (Nat.count_succ Nat.Prime n).symm

theorem primesBelow_succ_card (n : ℕ) :
    (n + 1).primesBelow.card = Nat.primeCounting n :=
  Nat.primesBelow_card_eq_primeCounting' (n + 1)

theorem P1_card_primeCounting {u : ℕ} (hu : 8 ≤ u) :
    (P1 u).card + Nat.primeCounting (e u / 2) =
      Nat.primeCounting (e u) + halfPrimeIndicator u := by
  classical
  have he := counting_frontier_ge_fourteen hu
  have htwice := counting_frontier_half_twice u
  have hcomplement :
      ((e u).primesBelow.filter (fun p => ¬ e u ≤ 2 * p)) =
        (e u / 2).primesBelow := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hpe, hp⟩, hcut⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hph, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (e u).primesBelow) (fun p => e u ≤ 2 * p)
  rw [hcomplement] at hpartition
  change (P1 u).card + (e u / 2).primesBelow.card = (e u).primesBelow.card
    at hpartition
  have htotal : (e u).primesBelow.card = Nat.primeCounting (e u) := by
    have h := primesBelow_card_add_indicator (e u)
    simpa only [if_neg (counting_frontier_not_prime hu), Nat.add_zero] using h
  have hhalf := primesBelow_card_add_indicator (e u / 2)
  change (e u / 2).primesBelow.card + halfPrimeIndicator u =
    Nat.primeCounting (e u / 2) at hhalf
  omega

theorem P2_card_primeCounting {u : ℕ} (hu : 8 ≤ u) :
    (P2 u).card + Nat.primeCounting (e u / 3) + halfPrimeIndicator u =
      Nat.primeCounting (e u / 2) := by
  classical
  have he := counting_frontier_ge_fourteen hu
  have htwice := counting_frontier_half_twice u
  have hinterval :
      ((e u / 2).primesBelow.filter (fun p => e u < 3 * p)) = P2 u := by
    ext p
    simp only [P2, mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hph, hp⟩, hthird⟩
      exact ⟨⟨by omega, hp⟩, hthird, by omega⟩
    · rintro ⟨⟨hpe, hp⟩, hthird, hhalf⟩
      exact ⟨⟨by omega, hp⟩, hthird⟩
  have hcomplement :
      ((e u / 2).primesBelow.filter (fun p => ¬ e u < 3 * p)) =
        (e u / 3 + 1).primesBelow := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hph, hp⟩, hthird⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpthird, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (e u / 2).primesBelow) (fun p => e u < 3 * p)
  rw [hinterval, hcomplement, primesBelow_succ_card] at hpartition
  have hhalf := primesBelow_card_add_indicator (e u / 2)
  change (e u / 2).primesBelow.card + halfPrimeIndicator u =
    Nat.primeCounting (e u / 2) at hhalf
  omega

end EKG.CanonicalCounting

end

-- EKG.CountingMissing
section
namespace EKG.CanonicalCounting

noncomputable def finalIntroductionPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p =>
    p ≠ 2 ∧ 2*p < e u ∧ NewPrimeAt canonical u p)

theorem missingPrimes_mem_iff {u p : ℕ} :
    p ∈ Clock.missingPrimes canonical u ↔
      p.Prime ∧ p < e u ∧ ¬ UsedBefore canonical.a (u+1) p := by
  classical
  simp only [Clock.missingPrimes, Clock.missingBelow, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_Ico, Clock.mem_usedValues]
  constructor
  · rintro ⟨⟨⟨_, hlt⟩, hfree⟩, hp⟩
    exact ⟨hp, hlt, hfree⟩
  · rintro ⟨hp, hlt, hfree⟩
    exact ⟨⟨⟨by have := hp.two_le; omega, hlt⟩, hfree⟩, hp⟩

theorem missingPrimes_eq_union (u : ℕ) (hu : 8 ≤ u) :
    Clock.missingPrimes canonical u = P1 u ∪ finalIntroductionPrimes u := by
  classical
  ext p
  rw [missingPrimes_mem_iff, Finset.mem_union]
  constructor
  · rintro ⟨hp, hbelow, hfree⟩
    have hp2 : p ≠ 2 := by
      intro h
      apply hfree
      exact ⟨1, by omega, canonical.seed_one.trans h.symm⟩
    by_cases hhalf : e u ≤ 2*p
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hbelow, hp⟩, hhalf⟩)
    · obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
      have hnu : n ≤ u :=
        (introduction_le_iff_twice_lt_frontier hn hp2).mpr
          (show 2*p < e u by omega)
      have hnfinal : n = u := by
        have hnot : ¬ n+1 ≤ u := by
          intro h
          exact hfree ((prime_used_iff hn hp2).mpr h)
        omega
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hbelow, hp⟩,
          hp2, by omega, hnfinal ▸ hn⟩)
  · intro h
    rcases h with hp1 | hfinal
    · obtain ⟨hmem, hhalf⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hbelow, hp⟩ := Nat.mem_primesBelow.mp hmem
      have he := counting_frontier_ge_fourteen hu
      have hp2 : p ≠ 2 := by intro h; subst p; omega
      refine ⟨hp, hbelow, ?_⟩
      intro hused
      obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
      have hnused := (prime_used_iff hn hp2).mp hused
      have hsmall : 2*p < e u :=
        introduction_before_frontier hn hp2 (show n ≤ u by omega)
      omega
    · obtain ⟨hmem, hp2, hhalf, hnew⟩ := Finset.mem_filter.mp hfinal
      obtain ⟨hbelow, hp⟩ := Nat.mem_primesBelow.mp hmem
      refine ⟨hp, hbelow, ?_⟩
      rw [prime_used_iff hnew hp2]
      omega

theorem finalIntroductionPrimes_card (u : ℕ) :
    (finalIntroductionPrimes u).card = theta1 u := by
  classical
  unfold theta1
  split_ifs with hex
  · obtain ⟨p, hp, hp2, hhalf, hnew⟩ := hex
    have hmem : p ∈ finalIntroductionPrimes u := Finset.mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨by have := hp.pos; omega, hp⟩, hp2, hhalf, hnew⟩
    apply Finset.card_eq_one.mpr
    refine ⟨p, Finset.ext fun q => ?_⟩
    constructor
    · intro hq
      obtain ⟨_, hq2, _, hqnew⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_singleton.mpr (introduction_prime_unique hqnew hq2 hnew hp2)
    · intro hq
      simpa only [Finset.mem_singleton.mp hq] using hmem
  · have hempty : finalIntroductionPrimes u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hmem
      obtain ⟨hp, hp2, hhalf, hnew⟩ := Finset.mem_filter.mp hmem
      exact hex ⟨p, (Nat.mem_primesBelow.mp hp).2, hp2, hhalf, hnew⟩
    rw [hempty, Finset.card_empty]

theorem missingPrimes_card (u : ℕ) (hu : 8 ≤ u) :
    (Clock.missingPrimes canonical u).card = (P1 u).card + theta1 u := by
  classical
  rw [missingPrimes_eq_union u hu, Finset.card_union_of_disjoint,
    finalIntroductionPrimes_card]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hge := (Finset.mem_filter.mp hp).2
  have hlt := (Finset.mem_filter.mp hq).2.2.1
  omega

end EKG.CanonicalCounting

end

-- EKG.CountingTicks
section
namespace EKG.CanonicalCounting

open Classical

noncomputable def completedTickPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact (P2 u).filter (fun p => UsedBefore canonical.a (u+1) (3*p))

theorem mem_P2_odd {u p : ℕ} (hu : 8 ≤ u) (hp : p ∈ P2 u) :
    p.Prime ∧ p ≠ 2 := by
  classical
  obtain ⟨hbelow, hlo, hhi⟩ := Finset.mem_filter.mp hp
  have hprime := (Nat.mem_primesBelow.mp hbelow).2
  have he : 14 ≤ e u := frontier_ge_fourteen canonical hu
  exact ⟨hprime, by intro h; subst p; omega⟩

theorem tickAbove_eq_image_completed (u : ℕ) (hu : 8 ≤ u) :
    Clock.tickAbove canonical u spanTickValue =
      (completedTickPrimes u).image (fun p => 3*p) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hoddAbove, htick⟩ := Finset.mem_filter.mp hw
    obtain ⟨hused, hodd, habove⟩ := Finset.mem_filter.mp hoddAbove
    obtain ⟨p, hp, hp2, rfl⟩ := htick
    have hused' := (Clock.mem_usedValues canonical u (3*p)).mp hused
    obtain ⟨i, hi, hval⟩ := hused'
    have hhalf : 2*p < e u :=
      used_tick_prime_below_frontier canonical hp hp2 hval (by omega)
    have hpP2 : p ∈ P2 u := by
      apply Finset.mem_filter.mpr
      exact ⟨Nat.mem_primesBelow.mpr ⟨by omega, hp⟩, habove, hhalf⟩
    apply Finset.mem_image.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨hpP2, ⟨i, hi, hval⟩⟩, rfl⟩
  · intro hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpP2, hused⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hp2⟩ := mem_P2_odd hu hpP2
    have habove := (Finset.mem_filter.mp hpP2).2.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, habove⟩, ?_⟩
    · exact (Clock.mem_usedValues canonical u (3*p)).mpr hused
    · exact primeStructure_tick_not_two_dvd hprime hp2
    · exact ⟨p, hprime, hp2, rfl⟩

theorem tickAbove_card_eq_completed (u : ℕ) (hu : 8 ≤ u) :
    (Clock.tickAbove canonical u spanTickValue).card =
      (completedTickPrimes u).card := by
  classical
  rw [tickAbove_eq_image_completed u hu]
  apply Finset.card_image_of_injective
  intro p q hpq
  dsimp at hpq
  omega

theorem P2_tick_missing_iff_late {u p : ℕ} (hu : 8 ≤ u)
    (hpP2 : p ∈ P2 u) :
    (¬ UsedBefore canonical.a (u+1) (3*p)) ↔
      NewPrimeAt canonical (u-1) p ∨ NewPrimeAt canonical u p := by
  classical
  obtain ⟨hp, hp2⟩ := mem_P2_odd hu hpP2
  obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
  have hhalf : 2*p < frontier canonical u :=
    (Finset.mem_filter.mp hpP2).2.2
  have hnu : n ≤ u := (introduction_le_iff_twice_lt_frontier hn hp2).mpr hhalf
  rw [tick_used_iff hn hp2]
  constructor
  · intro hlate
    have hcases : n = u-1 ∨ n = u := by omega
    rcases hcases with h | h
    · exact Or.inl (h ▸ hn)
    · exact Or.inr (h ▸ hn)
  · intro hlate
    rcases hlate with h | h
    · have hindex : n = u-1 := introduction_unique hn h
      omega
    · have hindex : n = u := introduction_unique hn h
      omega

theorem lateTickPrimes_eq_missing (u : ℕ) (hu : 8 ≤ u) :
    lateTickPrimes u =
      (P2 u).filter (fun p => ¬ UsedBefore canonical.a (u+1) (3*p)) := by
  classical
  ext p
  simp only [lateTickPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hlate⟩
    exact ⟨hp, (P2_tick_missing_iff_late hu hp).mpr hlate⟩
  · rintro ⟨hp, hmissing⟩
    exact ⟨hp, (P2_tick_missing_iff_late hu hp).mp hmissing⟩

theorem tickAbove_card_add_theta2 (u : ℕ) (hu : 8 ≤ u) :
    (Clock.tickAbove canonical u spanTickValue).card + theta2 u =
      (P2 u).card := by
  classical
  rw [tickAbove_card_eq_completed u hu, theta2,
    lateTickPrimes_eq_missing u hu, completedTickPrimes]
  exact Finset.card_filter_add_card_filter_not (fun p => UsedBefore canonical.a (u+1) (3*p))

theorem theta2_le_one (u : ℕ) (hu : 8 ≤ u) : theta2 u ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP2, hplate⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP2, hqlate⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpprime, hp2⟩ := mem_P2_odd hu hpP2
  obtain ⟨hqprime, hq2⟩ := mem_P2_odd hu hqP2
  have hsame : ∀ n m : ℕ, (n = u-1 ∨ n = u) →
      (m = u-1 ∨ m = u) → NewPrimeAt canonical n p →
      NewPrimeAt canonical m q → p = q := by
    intro n m hn hm hnp hmq
    have hnm : n = m := by
      rcases lt_trichotomy n m with hlt | heq | hgt
      · have hsep := prime_introductions_separated canonical hnp hp2 hmq hq2 hlt
        rcases hn with hn | hn <;> rcases hm with hm | hm <;> omega
      · exact heq
      · have hsep := prime_introductions_separated canonical hmq hq2 hnp hp2 hgt
        rcases hn with hn | hn <;> rcases hm with hm | hm <;> omega
    have hpval := firstMultiple_eq_twice canonical hnp hp2
    have hqval := firstMultiple_eq_twice canonical hmq hq2
    rw [hnm] at hpval
    omega
  rcases hplate with hpnew | hpnew <;> rcases hqlate with hqnew | hqnew
  · exact hsame (u-1) (u-1) (Or.inl rfl) (Or.inl rfl) hpnew hqnew
  · exact hsame (u-1) u (Or.inl rfl) (Or.inr rfl) hpnew hqnew
  · exact hsame u (u-1) (Or.inr rfl) (Or.inl rfl) hpnew hqnew
  · exact hsame u u (Or.inr rfl) (Or.inr rfl) hpnew hqnew

end EKG.CanonicalCounting

end

-- EKG.CountingExact
section
namespace EKG.CanonicalCounting

theorem theta1_le_one (u : ℕ) : theta1 u ≤ 1 := by
  classical
  unfold theta1
  split_ifs <;> omega

theorem halfPrimeIndicator_le_one (u : ℕ) : halfPrimeIndicator u ≤ 1 := by
  classical
  unfold halfPrimeIndicator
  split_ifs <;> omega

theorem theta_le_two (u : ℕ) (hu : 8 ≤ u) : theta u ≤ 2 := by
  have h1 := theta1_le_one u
  have h2 := theta2_le_one u hu
  unfold theta
  omega

theorem correction_bounds (u : ℕ) (hu : 8 ≤ u) :
    1 ≤ correction u ∧ correction u ≤ 5 := by
  have ht := theta_le_two u hu
  have hi := halfPrimeIndicator_le_one u
  unfold correction
  omega

theorem exact_integer_clock (u : ℕ) (hu : 8 ≤ u) :
    (e u : ℤ) - ((u + 1 : ℕ) : ℤ) =
      (Nat.primeCounting (e u) : ℤ) -
        2 * (Nat.primeCounting (e u / 2) : ℤ) +
        (Nat.primeCounting (e u / 3) : ℤ) +
        (H u : ℤ) - (K u : ℤ) - (O u : ℤ) + (correction u : ℤ) := by
  have hclock := Clock.clock_identity_from_interval_counts canonical u spanTickValue
    (P1 u).card (P2 u).card (theta1 u) (theta2 u)
    (missingPrimes_card u hu) (tickAbove_card_add_theta2 u hu)
  have h1 := P1_card_primeCounting hu
  have h2 := P2_card_primeCounting hu
  have h1z : ((P1 u).card : ℤ) + (Nat.primeCounting (e u / 2) : ℤ) =
      (Nat.primeCounting (e u) : ℤ) + (halfPrimeIndicator u : ℤ) := by
    exact_mod_cast h1
  have h2z : ((P2 u).card : ℤ) + (Nat.primeCounting (e u / 3) : ℤ) +
      (halfPrimeIndicator u : ℤ) = (Nat.primeCounting (e u / 2) : ℤ) := by
    exact_mod_cast h2
  change (e u : ℤ) - ((u+1 : ℕ) : ℤ) =
    1 + ((P1 u).card : ℤ) - ((P2 u).card : ℤ) +
      (H u : ℤ) - (K u : ℤ) - (O u : ℤ) +
      ((theta1 u + theta2 u : ℕ) : ℤ) at hclock
  simp only [correction, theta, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  omega

end EKG.CanonicalCounting

end

-- EKG.PartAArithmetic
section
namespace EKG

theorem partA_factor_forcing {d r M j : ℕ} {B : ℝ}
    (hr : r.Prime) (hshared : SharedPrime d (2 * r * M * j))
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → B < (p : ℝ))
    (hB : 3 < B) (hM : 2 ≤ M) (hj : 0 < j)
    (hMB : (M : ℝ) < B) (hjB : (j : ℝ) < B) : r ∣ d := by
  obtain ⟨p, hp, hpd, hpy⟩ := hshared
  have hpB : B < (p : ℝ) := hlarge p hp hpd
  rcases hp.dvd_mul.mp hpy with hp2rM | hpj
  · rcases hp.dvd_mul.mp hp2rM with hp2r | hpM
    · rcases hp.dvd_mul.mp hp2r with hp2 | hpr
      · have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hp2
        have hp_le_two_real : (p : ℝ) ≤ 2 := by exact_mod_cast hp_le_two
        linarith
      · have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
        exact hpr_eq ▸ hpd
    · have hMpos : 0 < M := by omega
      have hp_le_M : p ≤ M := Nat.le_of_dvd hMpos hpM
      have hp_le_M_real : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_le_M
      linarith
  · have hp_le_j : p ≤ j := Nat.le_of_dvd hj hpj
    have hp_le_j_real : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hp_le_j
    linarith

theorem partA_prime_cofactor {d r : ℕ} {B : ℝ}
    (hdpos : 0 < d) (hdnotprime : ¬ d.Prime)
    (hr : r.Prime) (hrd : r ∣ d)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → B < (p : ℝ))
    (hB : 0 < B) (hdcube : (d : ℝ) < B ^ 3) : (d / r).Prime := by
  obtain ⟨q, hdq⟩ := hrd
  have hquot : d / r = q := by
    rw [hdq]
    exact Nat.mul_div_cancel_left q hr.pos
  rw [hquot]
  have hqpos : 0 < q := by
    by_contra h
    have hqzero : q = 0 := by omega
    rw [hqzero, Nat.mul_zero] at hdq
    omega
  have hqone : q ≠ 1 := by
    intro h
    apply hdnotprime
    rw [hdq, h, Nat.mul_one]
    exact hr
  by_contra hqnotprime
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime hqone
  have hqd : q ∣ d := by
    rw [hdq]
    exact Nat.dvd_mul_left q r
  have hpd : p ∣ d := (Nat.minFac_dvd q).trans hqd
  have hrB : B < (r : ℝ) := hlarge r hr ⟨q, hdq⟩
  have hpB : B < (p : ℝ) := hlarge p hp hpd
  have hsq : (p : ℝ) ^ 2 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.minFac_sq_le_self hqpos hqnotprime)
  have hpsq : B ^ 2 < (p : ℝ) ^ 2 :=
    (sq_lt_sq₀ hB.le (hB.le.trans hpB.le)).mpr hpB
  have hqBsq : B ^ 2 < (q : ℝ) := hpsq.trans_le hsq
  have hdreal : (d : ℝ) = (r : ℝ) * (q : ℝ) := by
    exact_mod_cast hdq
  have hcube : B ^ 3 < (d : ℝ) := by
    calc
      B ^ 3 = B * B ^ 2 := by ring
      _ < (r : ℝ) * B ^ 2 := mul_lt_mul_of_pos_right hrB (sq_pos_of_pos hB)
      _ < (r : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_left hqBsq (hB.trans hrB)
      _ = (d : ℝ) := hdreal.symm
  exact lt_asymm hdcube hcube

end EKG

end

-- EKG.PartAFinite
section
namespace EKG
namespace PartA

theorem controlling_prime {t : ℕ}
    (he : 9 ≤ frontier canonical t)
    (hgap : 6 * (earlyEvenCount canonical t + 1) <
      nonTickTop canonical t - frontier canonical t) :
    ∃ i r : ℕ, i ≤ t ∧ 2 ≤ i ∧
      nonTickTop canonical t = canonical.a i ∧ r.Prime ∧
      r ∣ canonical.a (i-1) ∧ r^2 ≤ nonTickTop canonical t ∧
      nonTickTop canonical t ≤ frontier canonical t +
        2*r*(earlyEvenCount canonical t+1) := by
  obtain ⟨i, hit, hnot, hval⟩ := nonTickTop_attained canonical t
  have hlarge : frontier canonical t < canonical.a i := by omega
  have hi : 2 ≤ i := by
    by_contra h
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc
    · rw [hc, canonical.seed_zero] at hlarge
      omega
    · rw [hc, canonical.seed_one] at hlarge
      omega
  have hprev : i-1+1 = i := by omega
  have hprevobs : i-1 ≤ t := by omega
  have hodd : ¬ 2 ∣ canonical.a (i-1) := by
    intro htwo
    have hsmall := next_after_even_le_frontier canonical htwo
    rw [hprev] at hsmall
    have hmono := frontier_monotone canonical hprevobs
    omega
  have hneone : canonical.a (i-1) ≠ 1 := by
    intro hone
    have hindex : i-1 = 0 := canonical.injective
      (hone.trans canonical.seed_zero.symm)
    omega
  have hcomp : ¬ (canonical.a (i-1)).Prime := by
    intro hp
    have hp2 : canonical.a (i-1) ≠ 2 := by
      intro htwo
      apply hodd
      rw [htwo]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have htick : spanTickValue (canonical.a i) := by
      refine ⟨canonical.a (i-1), hp, hp2, ?_⟩
      simpa only [hprev] using hb.2.2.1
    exact hnot htick
  have hprevnot : ¬ spanTickValue (canonical.a (i-1)) := by
    rintro ⟨p, _, _, heq⟩
    have hthree : 3 ∣ canonical.a (i-1) := by
      rw [heq]
      exact Nat.dvd_mul_right 3 p
    have hb := canonical.term_span_le_six hi (by omega : i ≤ t+1) hthree
    omega
  have hbound := nonTick_le_top canonical hprevobs hprevnot
  have hrsq := (Nat.minFac_sq_le_self (canonical.positive (i-1)) hcomp).trans hbound
  have hspan := canonical.term_le_frontier_add hi (by omega : i ≤ t+1)
    (Nat.minFac_prime hneone) (Nat.minFac_dvd _)
  refine ⟨i, (canonical.a (i-1)).minFac, hit, hi, hval,
    Nat.minFac_prime hneone, Nat.minFac_dvd _, hrsq, ?_⟩
  omega

theorem predecessor_rough {n t : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hgap : 2 * B * (earlyEvenCount canonical t+1 : ℕ) <
      (canonical.a n : ℝ) - (frontier canonical t : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ canonical.a (n-1) → B < (p : ℝ) := by
  intro p hp hpd
  have hbound := canonical.term_le_frontier_add hn hnt hp hpd
  have hreal : (canonical.a n : ℝ) ≤ (frontier canonical t : ℝ) +
      2 * (p : ℝ) * (earlyEvenCount canonical t+1 : ℕ) := by
    exact_mod_cast hbound
  have hk : (0 : ℝ) ≤ (earlyEvenCount canonical t+1 : ℕ) := by positivity
  by_contra h
  have hpB : (p : ℝ) ≤ B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right hpB hk
  linarith

theorem even_witness_predecessor {n t : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hnt : n ≤ t) (hy : 2 ∣ canonical.a n)
    (hB : 3 < B)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ canonical.a (n-1) → B < (p : ℝ)) :
    ¬ (canonical.a (n-1)).Prime ∧
      ¬ spanTickValue (canonical.a (n-1)) ∧
      canonical.a (n-1) ≤ nonTickTop canonical t ∧
      smoothValue (canonical.a (n-1)) = canonical.a (n-1) := by
  have htwo : ¬ 2 ∣ canonical.a (n-1) := by
    intro hd
    have := hrough 2 Nat.prime_two hd
    norm_num at this
    linarith
  have hthree : ¬ 3 ∣ canonical.a (n-1) := by
    intro hd
    have := hrough 3 Nat.prime_three hd
    norm_num at this
    linarith
  have hnot : ¬ spanTickValue (canonical.a (n-1)) := by
    rintro ⟨p, _, _, heq⟩
    apply hthree
    rw [heq]
    exact Nat.dvd_mul_right 3 p
  have hcomp : ¬ (canonical.a (n-1)).Prime := by
    intro hp
    have hp2 : canonical.a (n-1) ≠ 2 := by
      intro heq
      apply htwo
      rw [heq]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have hprev : n-1+1 = n := by omega
    apply even_not_tick hy
    refine ⟨canonical.a (n-1), hp, hp2, ?_⟩
    simpa only [hprev] using hb.2.2.1
  have hsix : canonical.a (n-1) ≠ 6 := by
    intro heq
    apply htwo
    rw [heq]
    norm_num
  exact ⟨hcomp, hnot, nonTick_le_top canonical (by omega) hnot,
    smoothValue_of_ordinary hcomp hnot hsix⟩

noncomputable def rungs (t r M : ℕ) : Finset ℕ :=
  progressionIndices ((frontier canonical t + nonTickTop canonical t)/2)
    (nonTickTop canonical t) (2*r*M)

theorem rungs_count {t r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    :
    ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) ≤
      4 * (r : ℝ) * M * ((rungs t r M).card + 1 : ℕ) := by
  have hd : 0 < 2*r*M := by positivity
  have hc := progression_span_le (e := (frontier canonical t + nonTickTop canonical t)/2)
    (v := nonTickTop canonical t) hd (le_refl (rungs t r M).card)
  have hmid : 2 * ((frontier canonical t + nonTickTop canonical t)/2) ≤
      frontier canonical t + nonTickTop canonical t := by omega
  have hreal : (nonTickTop canonical t : ℝ) ≤
      (((frontier canonical t + nonTickTop canonical t)/2 : ℕ) : ℝ) +
        (2 : ℝ)*r*M*((rungs t r M).card+1 : ℕ) := by exact_mod_cast hc
  have hmidreal : 2 * (((frontier canonical t + nonTickTop canonical t)/2 : ℕ) : ℝ) ≤
      (frontier canonical t : ℝ) + nonTickTop canonical t := by exact_mod_cast hmid
  linarith

structure RungWitness (t i r M : ℕ) (B : ℝ) (j n q : ℕ) : Prop where
  index_ge : 2 ≤ n
  index_lt : n < i
  value_eq : canonical.a n = 2*r*M*j
  predecessor_eq : canonical.a (n-1) = r*q
  cofactor_prime : q.Prime
  cofactor_large : B < (q : ℝ)
  predecessor_notprime : ¬ (canonical.a (n-1)).Prime
  predecessor_nottick : ¬ spanTickValue (canonical.a (n-1))
  predecessor_le : canonical.a (n-1) ≤ nonTickTop canonical t
  smooth_value : smoothValue (canonical.a n) = canonical.a n
  smooth_predecessor : smoothValue (canonical.a (n-1)) = canonical.a (n-1)

theorem many_predecessor_injection {t i r M : ℕ} {B : ℝ}
    (he : 9 ≤ frontier canonical t)
    (hlarge : frontier canonical t < nonTickTop canonical t)
    (hi : 2 ≤ i) (hit : i ≤ t)
    (hval : nonTickTop canonical t = canonical.a i)
    (hr : r.Prime) (hri : r ∣ canonical.a (i-1))
    (hM : 2 ≤ M) (hB : 3 < B) (hMB : (M : ℝ) < B)
    (hscale : 4*B*(earlyEvenCount canonical t+1 : ℕ) ≤
      (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ))
    (hstride : (nonTickTop canonical t : ℝ) ≤ (2*r*M : ℕ)*B)
    (hcube : (nonTickTop canonical t : ℝ) < B^3) :
    ∃ index cofactor : ℕ → ℕ,
      (∀ j ∈ rungs t r M, RungWitness t i r M B j (index j) (cofactor j)) ∧
      Set.InjOn cofactor (rungs t r M : Set ℕ) := by
  classical
  have hd : 0 < 2*r*M := by have := hr.pos; positivity
  have hocc : ∀ j : ℕ, ∃ n : ℕ, j ∈ rungs t r M →
      2 ≤ n ∧ n < i ∧ canonical.a n = 2*r*M*j := by
    intro j
    by_cases hj : j ∈ rungs t r M
    · obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
      have hymid : frontier canonical t + nonTickTop canonical t < 2*(2*r*M*j) := by
        omega
      have hyp : 0 < 2*r*M*j := by omega
      have hrdiv : r ∣ 2*r*M*j :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left r 2) M) j
      have hyi : 2*r*M*j < canonical.a i := by omega
      obtain ⟨n, hni, hnval⟩ := smaller_multiple_used canonical hi hr hri hyp hrdiv hyi
      have hn : 2 ≤ n := by
        by_contra h
        have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with hz | ho
        · rw [hz, canonical.seed_zero] at hnval
          omega
        · rw [ho, canonical.seed_one] at hnval
          omega
      exact ⟨n, fun _ => ⟨hn, hni, hnval⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  let index : ℕ → ℕ := fun j => Classical.choose (hocc j)
  have hindex : ∀ j, j ∈ rungs t r M →
      2 ≤ index j ∧ index j < i ∧ canonical.a (index j) = 2*r*M*j :=
    fun j => Classical.choose_spec (hocc j)
  let cofactor : ℕ → ℕ := fun j => canonical.a (index j-1)/r
  have hw : ∀ j ∈ rungs t r M,
      RungWitness t i r M B j (index j) (cofactor j) := by
    intro j hj
    obtain ⟨hn, hni, hyn⟩ := hindex j hj
    obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
    have hjpos : 0 < j := by
      by_contra h
      have hz : j = 0 := by omega
      rw [hz, Nat.mul_zero] at hylo
      omega
    have hymid : frontier canonical t + nonTickTop canonical t < 2*(2*r*M*j) := by
      omega
    have hymidreal : (frontier canonical t : ℝ) + nonTickTop canonical t <
        2 * ((2*r*M*j : ℕ) : ℝ) := by exact_mod_cast hymid
    have hrough : ∀ p : ℕ, p.Prime → p ∣ canonical.a (index j-1) → B < (p : ℝ) := by
      apply predecessor_rough hn (by omega : index j ≤ t+1)
      rw [hyn]
      linarith
    have heven : 2 ∣ canonical.a (index j) := by
      rw [hyn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 r) M) j
    obtain ⟨hcomp, hnot, hbound, hsmooth⟩ :=
      even_witness_predecessor hn (by omega : index j ≤ t) heven hB hrough
    have hjreal : (2*r*M : ℕ)*(j : ℝ) < (nonTickTop canonical t : ℝ) := by
      exact_mod_cast hyhi
    have hdreal : (0 : ℝ) < (2*r*M : ℕ) := by exact_mod_cast hd
    have hjB : (j : ℝ) < B := by nlinarith
    have hshared := canonical.eligible (index j) hn
    rw [hyn] at hshared
    have hrd : r ∣ canonical.a (index j-1) :=
      partA_factor_forcing hr hshared hrough hB hM hjpos hMB hjB
    have hprime : (cofactor j).Prime := by
      apply partA_prime_cofactor (canonical.positive (index j-1)) hcomp hr hrd hrough
        (by linarith : 0 < B)
      have hb : (canonical.a (index j-1) : ℝ) ≤ nonTickTop canonical t := by
        exact_mod_cast hbound
      exact hb.trans_lt hcube
    have hpred : canonical.a (index j-1) = r*cofactor j :=
      (Nat.mul_div_cancel' hrd).symm
    have hqd : cofactor j ∣ canonical.a (index j-1) := by
      rw [hpred]
      exact Nat.dvd_mul_left (cofactor j) r
    have hybig : 6 < canonical.a (index j) := by omega
    have hynotprime : ¬ (canonical.a (index j)).Prime :=
      Nat.not_prime_of_dvd_of_lt heven (by omega : 2 ≤ 2) (by omega : 2 < canonical.a (index j))
    exact ⟨hn, hni, hyn, hpred, hprime, hrough _ hprime hqd,
      hcomp, hnot, hbound,
      smoothValue_of_ordinary hynotprime (even_not_tick heven) (by omega), hsmooth⟩
  refine ⟨index, cofactor, hw, ?_⟩
  intro j hj k hk heq
  have wj := hw j hj
  have wk := hw k hk
  have hpred : canonical.a (index j-1) = canonical.a (index k-1) := by
    rw [wj.predecessor_eq, wk.predecessor_eq, heq]
  have hidx : index j = index k := by
    have := canonical.injective hpred
    have := wj.index_ge
    have := wk.index_ge
    omega
  have hvalues : 2*r*M*j = 2*r*M*k := by
    rw [← wj.value_eq, ← wk.value_eq, hidx]
  exact Nat.eq_of_mul_eq_mul_left hd hvalues

end PartA
end EKG

end

-- EKG.PartAParameters
section
namespace EKG.PartA

open Real Filter

structure ExcursionParameters (t M : ℕ) (B : ℝ) : Prop where
  frontier_large : 9 ≤ frontier canonical t
  gap_large : 6 * (earlyEvenCount canonical t + 1) <
    nonTickTop canonical t - frontier canonical t
  scale_large : 3 < B
  multiplier_lt : (M : ℝ) < B
  gap_scale : 4 * B * (earlyEvenCount canonical t + 1 : ℕ) ≤
    (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)
  cube : (nonTickTop canonical t : ℝ) < B ^ 3
  comparable : (nonTickTop canonical t : ℝ) < 2 * (frontier canonical t : ℝ)
  stride : ∀ r : ℕ, r ^ 2 ≤ nonTickTop canonical t →
    nonTickTop canonical t ≤ frontier canonical t +
      2 * r * (earlyEvenCount canonical t + 1) →
    (nonTickTop canonical t : ℝ) ≤ (2 * r * M : ℕ) * B

theorem eventually_excursion_parameters (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ t : ℕ in atTop,
      delta * logRate (frontier canonical t) ≤
        (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) →
      ExcursionParameters t M
        (delta / (4 * 793) * Real.sqrt (frontier canonical t)) := by
  let beta : ℝ := delta / (4 * 793)
  have hb : 0 < beta := by dsimp [beta]; positivity
  have hb2 : 0 < beta ^ 2 := sq_pos_of_pos hb
  have hb3 : 0 < beta ^ 3 := pow_pos hb 3
  have hbeta : 4 * beta * 793 = delta := by dsimp [beta]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / beta ^ 2)
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hMN : (N : ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have hN' : 1 < (N : ℝ) * beta ^ 2 := (div_lt_iff₀ hb2).mp hN
  have hbM : 1 ≤ beta ^ 2 * M := by
    have h := mul_le_mul_of_nonneg_left hMN hb2.le
    nlinarith only [h, hN']
  let D : ℝ := 4 * 793 ^ 2 + 2 * 793
  have hD : 0 < D := by dsimp [D]; norm_num
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hs : Tendsto (fun t => Real.sqrt (frontier canonical t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  have hl : Tendsto (fun t => Real.log (frontier canonical t)) atTop atTop :=
    Real.tendsto_log_atTop.comp hf
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_early_count_bound canonical,
    eventually_nonTickTop_log_span canonical,
    hf.eventually (eventually_gt_atTop (9 : ℝ)),
    hl.eventually (eventually_gt_atTop D),
    hs.eventually (eventually_gt_atTop ((M : ℝ) / beta)),
    hs.eventually (eventually_gt_atTop (3 / beta)),
    hs.eventually (eventually_gt_atTop (6 * 793 / delta)),
    hs.eventually (eventually_gt_atTop (2 / beta ^ 3))]
    with t hcount hspan he9 hlog hrootM hroot3 hrootgap hrootcube
  intro hgap
  let e : ℝ := frontier canonical t
  let v : ℝ := nonTickTop canonical t
  let k : ℝ := (earlyEvenCount canonical t + 1 : ℕ)
  let s : ℝ := Real.sqrt e
  let B : ℝ := beta * s
  have he : 0 < e := by dsimp [e]; linarith
  have hspos : 0 < s := Real.sqrt_pos.2 he
  have hsq : s ^ 2 = e := Real.sq_sqrt he.le
  have hlpos : 0 < Real.log e := by dsimp [e]; linarith
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hMreal : 0 ≤ (M : ℝ) := by positivity
  have hkc : k * Real.log e ≤ 793 * s := by
    change k ≤ 793 * (s / Real.log e) at hcount
    rw [← mul_div_assoc] at hcount
    exact (le_div_iff₀ hlpos).mp hcount
  have hgc : delta * e ≤ (v - e) * Real.log e := by
    change delta * (e / Real.log e) ≤ v - e at hgap
    rw [← mul_div_assoc] at hgap
    exact (div_le_iff₀ hlpos).mp hgap
  have hspan' : v - e ≤ D * (e / Real.log e) := hspan
  have hDscale : D * (e / Real.log e) < e := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hlpos).mpr
    have h := mul_lt_mul_of_pos_right hlog he
    dsimp [e] at *
    nlinarith only [h]
  have hv : v < 2 * e := by linarith
  have hMlt : (M : ℝ) < B := by
    have h := (div_lt_iff₀ hb).mp hrootM
    dsimp [B, s, e]
    nlinarith only [h]
  have hthree : 3 < B := by
    have h := (div_lt_iff₀ hb).mp hroot3
    dsimp [B, s, e]
    nlinarith only [h]
  have hrootgap' : 6 * 793 < delta * s := by
    have h := (div_lt_iff₀ hdelta).mp hrootgap
    dsimp [s, e]
    nlinarith only [h]
  have hbig : 6 * 793 * s < delta * e := by
    calc
      6 * 793 * s < (delta * s) * s :=
        mul_lt_mul_of_pos_right hrootgap' hspos
      _ = delta * e := by rw [← hsq]; ring
  have hgapreal : 6 * k < v - e := by
    apply (mul_lt_mul_iff_left₀ hlpos).mp
    nlinarith only [hkc, hgc, hbig]
  have hev : frontier canonical t ≤ nonTickTop canonical t := by
    have hreal : e ≤ v := by linarith
    dsimp [e, v] at hreal
    exact_mod_cast hreal
  have hgapnat : 6 * (earlyEvenCount canonical t + 1) <
      nonTickTop canonical t - frontier canonical t := by
    have hcast : ((6 * (earlyEvenCount canonical t + 1) : ℕ) : ℝ) <
        ((nonTickTop canonical t - frontier canonical t : ℕ) : ℝ) := by
      rw [Nat.cast_sub hev]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgapreal
    exact_mod_cast hcast
  have hscalemul : (4 * B * k) * Real.log e ≤ delta * e := by
    calc
      (4 * B * k) * Real.log e = (4 * beta * s) * (k * Real.log e) := by
        dsimp [B]; ring
      _ ≤ (4 * beta * s) * (793 * s) :=
        mul_le_mul_of_nonneg_left hkc (by positivity)
      _ = (4 * beta * 793) * s ^ 2 := by ring
      _ = delta * e := by rw [hbeta, hsq]
  have hscale : 4 * B * k ≤ v - e :=
    (mul_le_mul_iff_left₀ hlpos).mp (hscalemul.trans hgc)
  have hrootcube' : 2 < beta ^ 3 * s := by
    have h := (div_lt_iff₀ hb3).mp hrootcube
    dsimp [s, e]
    nlinarith only [h]
  have hcube : v < B ^ 3 := by
    have hce : 2 * e < (beta ^ 3 * s) * e :=
      mul_lt_mul_of_pos_right hrootcube' he
    have hident : (beta ^ 3 * s) * e = B ^ 3 := by
      dsimp [B]
      rw [← hsq]
      ring
    rw [hident] at hce
    exact hv.trans hce
  refine ⟨by exact_mod_cast he9.le, hgapnat, hthree, hMlt, hscale,
    hcube, hv, ?_⟩
  intro r hrsq hrspan
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hrspan' : v ≤ e + 2 * (r : ℝ) * k := by
    dsimp [v, e, k]
    exact_mod_cast hrspan
  have hgapr : (v - e) * Real.log e ≤ (2 * (r : ℝ) * k) * Real.log e :=
    mul_le_mul_of_nonneg_right (by linarith) hlpos.le
  have hkr := mul_le_mul_of_nonneg_left hkc (show (0 : ℝ) ≤ 2 * r by positivity)
  have hrscale : delta * e ≤ (r : ℝ) * (2 * 793 * s) := by
    nlinarith only [hgc, hgapr, hkr]
  have hcancel : (2 * beta * s) * (2 * 793 * s) ≤
      (r : ℝ) * (2 * 793 * s) := by
    calc
      (2 * beta * s) * (2 * 793 * s) = delta * e := by
        rw [← hbeta, ← hsq]; ring
      _ ≤ _ := hrscale
  have hrlower : 2 * beta * s ≤ (r : ℝ) :=
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < 2 * 793 * s by positivity)).mp hcancel
  have hfour : 4 * e ≤ (4 * (beta ^ 2 * M)) * e := by
    have h := mul_le_mul_of_nonneg_right hbM he.le
    nlinarith only [h]
  have hstride := mul_le_mul_of_nonneg_right hrlower
    (show (0 : ℝ) ≤ 2 * (M : ℝ) * B by positivity)
  have hident : (4 * (beta ^ 2 * M)) * e =
      (2 * beta * s) * (2 * (M : ℝ) * B) := by
    dsimp [B]
    rw [← hsq]
    ring
  have hfinal : v ≤ (2 * (r : ℝ) * M) * B := by
    calc
      v ≤ 4 * e := by linarith
      _ ≤ (4 * (beta ^ 2 * M)) * e := hfour
      _ = (2 * beta * s) * (2 * (M : ℝ) * B) := hident
      _ ≤ (r : ℝ) * (2 * (M : ℝ) * B) := hstride
      _ = (2 * (r : ℝ) * M) * B := by ring
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hfinal

end EKG.PartA

end

-- EKG.OrdinaryPositions
section
namespace EKG

theorem composite_lower_of_geometric_hole_bound {h e : ℕ}
    (hh : 1 < h) (hnp : ¬ h.Prime) (hbelow : h < e)
    (hgap : e-h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724)) :
    e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hnp
  have hfac : h.minFac ≤ Nat.sqrt e := Nat.le_sqrt'.mpr (hsq.trans hbelow.le)
  have hpi := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hbelow.le)
  have hcoefficient : 13*Nat.primeCounting (Nat.sqrt h)+724 ≤
      13*Nat.primeCounting (Nat.sqrt e)+724 := by omega
  have hproduct := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hfac) hcoefficient
  have hgap' := hgap.trans hproduct
  omega

theorem real_lower_of_nat_position_bound {h e : ℕ}
    (hbound : e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724)) :
    (e : ℝ) - (h : ℝ) ≤ positionHoleMajorant (e : ℝ) := by
  have hcast : (e : ℝ) ≤ (h : ℝ) +
      ((2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hmajorant := positionHoleMajorant_nat_le e
  linarith

theorem GreedySeq.composite_position_lower (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    frontier s (n-1) ≤ s.a n +
      2*Nat.sqrt (frontier s (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier s (n-1)))+724) := by
  by_cases hlarge : frontier s (n-1) ≤ s.a n
  · omega
  have hbelow : s.a n < frontier s (n-1) := lt_of_not_ge hlarge
  have hfree : ¬ UsedBefore s.a (n-1+1) (s.a n) := by
    rw [show n-1+1 = n by omega]
    exact term_unused s n
  have h15 := HoleCounting.missing_composite_ge_fifteen s
    (t := n-1) (by omega) hcomp.1 hcomp.2 hbelow hfree
  have hgap := s.missing_composite_bound h15 hcomp.2 hbelow hfree
  exact composite_lower_of_geometric_hole_bound hcomp.1 hcomp.2 hbelow hgap

end EKG

end

-- EKG.CompositePositions
section
namespace EKG

theorem GreedySeq.selected_term_missing_from_previous_prefix (s : GreedySeq)
    {n : ℕ} (hn : 1 ≤ n) : ¬ UsedBefore s.a (n-1+1) (s.a n) := by
  rw [show n-1+1 = n by omega]
  exact term_unused s n

theorem GreedySeq.composite_positions_lower_nat (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hh : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    frontier s (n-1) ≤ s.a n +
      2*Nat.sqrt (frontier s (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier s (n-1)))+724) := by
  by_cases hlarge : frontier s (n-1) ≤ s.a n
  · omega
  have hbelow : s.a n < frontier s (n-1) := lt_of_not_ge hlarge
  have hfree := s.selected_term_missing_from_previous_prefix (by omega : 1 ≤ n)
  have h15 := HoleCounting.missing_composite_ge_fifteen s
    (t := n-1) (by omega) hh hnp hbelow hfree
  have hhole := s.missing_composite_bound h15 hnp hbelow hfree
  exact composite_lower_of_geometric_hole_bound hh hnp hbelow hhole

theorem GreedySeq.composite_positions_lower_real (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hh : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  real_lower_of_nat_position_bound (s.composite_positions_lower_nat hn hh hnp)

theorem composite_position_lower (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hbig : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  s.composite_positions_lower_real hn hbig hnp

end EKG

end

-- EKG.MainRate
section
namespace EKG

open Real Filter

theorem smoothed_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(smoothValue (s.a n) : ℝ) - ((n+1 : ℕ) : ℝ)| ≤
        C * logRate ((n+1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, Nc, hc⟩ := frontier_clock_rate s
  obtain ⟨Nm, hm⟩ := eventually_atTop.mp (eventually_frontier_comparable s)
  obtain ⟨Nu, hu⟩ := eventually_atTop.mp (eventually_nonTickTop_log_span s)
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  obtain ⟨Nh, hh⟩ := eventually_atTop.mp
    (hf.eventually eventually_positionHoleMajorant_le)
  have htime : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nl, hl⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (2*Real.log 4)))
  let D : ℝ := 4*793^2+2*793
  refine ⟨4*D+6416+4*C+3, by dsimp [D]; nlinarith,
    Nc+Nm+Nu+Nh+Nl+20, ?_⟩
  intro n hn
  let T : ℝ := ((n+1 : ℕ) : ℝ)
  let R : ℝ := logRate T
  have hn20 : 20 ≤ n := by omega
  have hT1 : 1 < T := by
    dsimp [T]
    exact_mod_cast (show 1 < n+1 by omega)
  have hT : 0 < T := by linarith
  have hlog : 2*Real.log 4 ≤ Real.log T := hl n (by omega)
  have hlog2 : 2*Real.log 2 ≤ Real.log T := by
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hR : 1 ≤ R := by
    dsimp [R, logRate]
    apply (le_div_iff₀ (Real.log_pos hT1)).mpr
    have h := Real.log_le_sub_one_of_pos hT
    linarith
  have hD : 0 ≤ D := by dsimp [D]; norm_num
  have hnearTime : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      T/2 ≤ ((k+1 : ℕ) : ℝ) ∧ ((k+1 : ℕ) : ℝ) ≤ T := by
    intro k hkn hdist
    have hlo : n+1 ≤ 2*(k+1) := by omega
    have hhi : k+1 ≤ n+1 := by omega
    have hlo' : T ≤ 2*((k+1 : ℕ) : ℝ) := by
      dsimp [T]
      exact_mod_cast hlo
    have hhi' : ((k+1 : ℕ) : ℝ) ≤ T := by
      dsimp [T]
      exact_mod_cast hhi
    constructor <;> linarith
  have hnearFrontier : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      logRate (frontier s k) ≤ 4*R := by
    intro k hkn hdist
    have hkt := hnearTime k hkn hdist
    have hcomp := hm k (by omega)
    exact logRate_le_of_quarter_comparable hT (by linarith [hcomp.1])
      (by linarith [hcomp.2]) hlog
  have hclock : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      |(frontier s k : ℝ) - ((k+1 : ℕ) : ℝ)| ≤ (4*C)*R := by
    intro k hkn hdist
    have hkt := hnearTime k hkn hdist
    have hrate : logRate ((k+1 : ℕ) : ℝ) ≤ 4*R :=
      logRate_le_of_comparable hT hkt.1 (by linarith [hkt.2]) hlog2
    calc
      _ ≤ C*logRate ((k+1 : ℕ) : ℝ) := hc k (by omega)
      _ ≤ C*(4*R) := mul_le_mul_of_nonneg_left hrate hC.le
      _ = (4*C)*R := by ring
  have hupper : (nonTickTop s n : ℝ) - (frontier s n : ℝ) ≤ (4*D)*R := by
    have hup := hu n (by omega)
    have hfront := hnearFrontier n le_rfl (by omega)
    calc
      _ ≤ D*logRate (frontier s n) := hup
      _ ≤ D*(4*R) := mul_le_mul_of_nonneg_left hfront hD
      _ = (4*D)*R := by ring
  have hlower : 1 < s.a n → ¬ (s.a n).Prime →
      (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ (6416 : ℝ)*R := by
    intro hbig hnp
    have hfront := hnearFrontier (n-1) (by omega) (by omega)
    calc
      _ ≤ positionHoleMajorant (frontier s (n-1)) :=
        composite_position_lower s (by omega) hbig hnp
      _ ≤ 1604*logRate (frontier s (n-1)) := hh (n-1) (by omega)
      _ ≤ 1604*(4*R) := mul_le_mul_of_nonneg_left hfront (by norm_num)
      _ = 6416*R := by ring
  exact smoothed_error_of_local_bounds s (by omega) hR
    (mul_nonneg (by norm_num) hD) (by norm_num) (mul_nonneg (by norm_num) hC.le)
    hclock hupper hlower

end EKG

end

-- EKG.PartALocalization
section
namespace EKG

open Real Filter

theorem partA_adjacent_localization :
    ∃ A : ℝ, 0 < A ∧ ∃ X : ℝ, ∀ e : ℝ, X ≤ e → ∀ n : ℕ,
      e < (canonical.a n : ℝ) → (canonical.a n : ℝ) ≤ 2 * e →
      smoothValue (canonical.a n) = canonical.a n →
      smoothValue (canonical.a (n - 1)) = canonical.a (n - 1) →
      |(canonical.a (n - 1) : ℝ) - (canonical.a n : ℝ)| ≤
        A * logRate e := by
  classical
  obtain ⟨C, hC, N₀, hN₀⟩ := smoothed_rate canonical
  have htime : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (2 * C)))
  let N : ℕ := N₀ + Nlog + 2
  let F : ℕ := (Finset.range N).sup canonical.a
  refine ⟨32 * C + 1, by positivity,
    max 6 (max (F : ℝ) (Real.exp (2 * Real.log 4))), ?_⟩
  intro e he n hey hyupper hysmooth hdsmooth
  have he6 : 6 ≤ e := (le_max_left _ _).trans he
  have heinner : max (F : ℝ) (Real.exp (2 * Real.log 4)) ≤ e :=
    (le_max_right _ _).trans he
  have heF : (F : ℝ) ≤ e := (le_max_left _ _).trans heinner
  have heexp : Real.exp (2 * Real.log 4) ≤ e :=
    (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have heone : 1 < e := by linarith
  have hnN : N ≤ n := by
    by_contra h
    have hnsmall : n < N := by omega
    have hbound : canonical.a n ≤ F :=
      Finset.le_sup (Finset.mem_range.mpr hnsmall)
    have hboundreal : (canonical.a n : ℝ) ≤ (F : ℝ) := by
      exact_mod_cast hbound
    linarith
  have hnbase : N₀ ≤ n := by dsimp [N] at hnN; omega
  have hnprevbase : N₀ ≤ n - 1 := by dsimp [N] at hnN; omega
  have hnlog : Nlog ≤ n := by dsimp [N] at hnN; omega
  have hntwo : 2 ≤ n := by dsimp [N] at hnN; omega
  let T : ℝ := ((n + 1 : ℕ) : ℝ)
  have hTreal : T = (n : ℝ) + 1 := by simp [T]
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hlogTlarge : 2 * C ≤ Real.log T := hNlog n hnlog
  have hlogTpos : 0 < Real.log T := by linarith
  have hcurrent := hN₀ n hnbase
  rw [hysmooth] at hcurrent
  change |(canonical.a n : ℝ) - T| ≤ C * logRate T at hcurrent
  have hhalf : C * logRate T ≤ T / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogTpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogTlarge hTpos.le
    nlinarith only [hmul]
  have hcurrenthalf := abs_le.mp (hcurrent.trans hhalf)
  have hTlower : e / 2 ≤ T := by linarith [hcurrenthalf.2]
  have hTupper : T ≤ 4 * e := by linarith [hcurrenthalf.1]
  have hnlower : e / 2 ≤ (n : ℝ) := by
    linarith [hcurrenthalf.2]
  have hnupper : (n : ℝ) ≤ 4 * e := by linarith
  have hlogE : 2 * Real.log 4 ≤ Real.log e := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.log 4)) heexp
    rwa [Real.log_exp] at h
  have hlog24 : Real.log 2 ≤ Real.log 4 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlogE2 : 2 * Real.log 2 ≤ Real.log e := by linarith
  have hlogDouble : 2 * Real.log 4 ≤ Real.log (2 * e) :=
    hlogE.trans (Real.log_le_log hepos (by linarith))
  have hdouble : logRate (2 * e) ≤ 4 * logRate e :=
    logRate_le_of_comparable hepos (by linarith) (by linarith) hlogE2
  have hrate : ∀ x : ℝ, e / 2 ≤ x → x ≤ 4 * e →
      logRate x ≤ 16 * logRate e := by
    intro x hxlower hxupper
    have hx := logRate_le_of_quarter_comparable
      (show 0 < 2 * e by linarith) (by linarith : (2 * e) / 4 ≤ x)
      (by linarith : x ≤ 2 * (2 * e)) hlogDouble
    calc
      logRate x ≤ 4 * logRate (2 * e) := hx
      _ ≤ 4 * (4 * logRate e) :=
        mul_le_mul_of_nonneg_left hdouble (by norm_num)
      _ = 16 * logRate e := by ring
  have hrateone : 1 ≤ logRate e := by
    unfold logRate
    apply (le_div_iff₀ (Real.log_pos heone)).mpr
    have h := Real.log_le_sub_one_of_pos hepos
    linarith
  have hprevious := hN₀ (n - 1) hnprevbase
  rw [hdsmooth, show n - 1 + 1 = n by omega] at hprevious
  have hcurrentbound : |(canonical.a n : ℝ) - T| ≤
      C * (16 * logRate e) :=
    hcurrent.trans (mul_le_mul_of_nonneg_left (hrate T hTlower hTupper) hC.le)
  have hpreviousbound : |(canonical.a (n - 1) : ℝ) - (n : ℝ)| ≤
      C * (16 * logRate e) :=
    hprevious.trans
      (mul_le_mul_of_nonneg_left (hrate (n : ℝ) hnlower hnupper) hC.le)
  have hunit : |(n : ℝ) - T| = 1 := by
    have h : (n : ℝ) - T = -1 := by linarith
    rw [h]
    norm_num
  have htriangle := abs_sub_le (canonical.a (n - 1) : ℝ) (n : ℝ)
    (canonical.a n : ℝ)
  have htriangle' := abs_sub_le (n : ℝ) T (canonical.a n : ℝ)
  rw [hunit, abs_sub_comm T (canonical.a n : ℝ)] at htriangle'
  nlinarith only [htriangle, htriangle', hcurrentbound, hpreviousbound, hrateone]

end EKG

end

-- EKG.PartACapacity
section
namespace EKG.PartA

open Finset

private lemma prod_one_sub_mul_one_add_sum_le_one
    {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    (∏ i ∈ S, (1 - x i)) * (1 + ∑ i ∈ S, x i) ≤ 1 := by
  classical
  revert hx
  induction S using Finset.induction_on with
  | empty => intro hx; simp
  | @insert i S hi ih =>
    intro hx
    have hxi := hx i (mem_insert_self i S)
    have hxS : ∀ j ∈ S, 0 ≤ x j ∧ x j ≤ 1 :=
      fun j hj => hx j (mem_insert_of_mem hj)
    have hP : 0 ≤ ∏ j ∈ S, (1 - x j) :=
      prod_nonneg fun j hj => sub_nonneg.mpr (hxS j hj).2
    have hQ : 0 ≤ ∑ j ∈ S, x j :=
      sum_nonneg fun j hj => (hxS j hj).1
    have hPQ := ih hxS
    rw [prod_insert hi, sum_insert hi]
    have herror := mul_nonneg (mul_nonneg hP hxi.1) (add_nonneg hQ hxi.1)
    nlinarith

private lemma exists_prime_finset_large_reciprocal_sum (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  by_contra h
  push_neg at h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := B)
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro F
    simpa only [Finset.sum_filter, Set.indicator_apply, Set.mem_ofPred_eq] using
      h (F.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)

theorem exists_modulus_totient_density (eta : ℝ) (heta : 0 < eta) :
    ∃ W : ℕ, W ≠ 0 ∧ (W.totient : ℝ) / W < eta := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_prime_finset_large_reciprocal_sum (1 / eta)
  let W : ℕ := ∏ p ∈ S, p
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW
  have hfac : W.primeFactors = S := Nat.primeFactors_prod hS
  have hphi : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← hfac]
    have h := congrArg (fun q : ℚ => (q : ℝ))
      (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    exact h
  have hrho : (W.totient : ℝ) / W = ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    apply (div_eq_iff hWr).mpr
    simpa only [mul_comm] using hphi
  have hx : ∀ p ∈ S, 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hp1⟩
  have hprod := prod_one_sub_mul_one_add_sum_le_one S (fun p => (1 : ℝ) / p) hx
  simp only [one_div] at hprod
  rw [← hrho] at hprod
  have hlarge : 1 < (∑ p ∈ S, (1 : ℝ) / p) * eta :=
    (div_lt_iff₀ heta).mp hsum
  have hs0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := sum_nonneg fun p hp => (hx p hp).1
  have hr0 : 0 ≤ (W.totient : ℝ) / W := by positivity
  refine ⟨W, hW, ?_⟩
  by_contra hbad
  have hbad' : eta ≤ (W.totient : ℝ) / W := le_of_not_gt hbad
  have hmul := mul_nonneg (sub_nonneg.mpr hbad') hs0
  simp only [one_div] at hlarge hs0 hmul
  nlinarith

theorem prime_finset_card_le_modulus_interval
    (W : ℕ) (hW : W ≠ 0) (F : Finset ℕ) (m L : ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ m ≤ p ∧ p < m + L) :
    F.card ≤ W.totient * (L / W + 1) + W.primeFactors.card := by
  classical
  let A := (Finset.Ico m (m + L)).filter (Nat.Coprime W)
  have hsub : F ⊆ A ∪ W.primeFactors := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hF p hp
    by_cases hc : W.Coprime p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hc⟩)
    · apply mem_union_right
      apply hpp.mem_primeFactors _ hW
      apply hpp.dvd_iff_not_coprime.mpr
      simpa only [Nat.coprime_comm] using hc
  calc
    F.card ≤ (A ∪ W.primeFactors).card := card_le_card hsub
    _ ≤ A.card + W.primeFactors.card := card_union_le _ _
    _ ≤ W.totient * (L / W + 1) + W.primeFactors.card :=
      Nat.add_le_add_right (Nat.Ico_filter_coprime_le m L hW) _

theorem prime_capacity_real_windows (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ℕ) (a z : ℝ), 0 ≤ z →
      (∀ p ∈ F, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ a + z) →
      (F.card : ℝ) ≤ eta * z + C := by
  classical
  obtain ⟨W, hW, hdensity⟩ := exists_modulus_totient_density eta heta
  let C : ℝ := eta + (W.totient : ℝ) + (W.primeFactors.card : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro F a z hz hF
  by_cases hne : F.Nonempty
  · let m := F.min' hne
    let n := F.max' hne
    have hm : m ∈ F := min'_mem F hne
    have hn : n ∈ F := max'_mem F hne
    have hmn : m ≤ n := min'_le_max' F hne
    let L := n - m + 1
    have hinterval : ∀ p ∈ F, p.Prime ∧ m ≤ p ∧ p < m + L := by
      intro p hp
      refine ⟨(hF p hp).1, min'_le F p hp, ?_⟩
      have hpmax : p ≤ n := le_max' F p hp
      dsimp [L]
      omega
    have hcount := prime_finset_card_le_modulus_interval W hW F m L hinterval
    have hcast : (F.card : ℝ) ≤
        (W.totient : ℝ) * (((L / W : ℕ) : ℝ) + 1) + W.primeFactors.card := by
      exact_mod_cast hcount
    have hdiv : ((L / W : ℕ) : ℝ) ≤ (L : ℝ) / W := Nat.cast_div_le
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (show (0 : ℝ) ≤ W.totient by positivity)
    have hlen : (L : ℝ) ≤ z + 1 := by
      have hreal := (hF n hn).2.2
      have hreal' := (hF m hm).2.1
      dsimp [L]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmn]
      linarith
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have hdL := mul_le_mul_of_nonneg_right (le_of_lt hdensity) hL0
    have hlen' := mul_le_mul_of_nonneg_left hlen (le_of_lt heta)
    have hidentity : (W.totient : ℝ) * ((L : ℝ) / W) =
        ((W.totient : ℝ) / W) * L := by ring
    dsimp [C]
    nlinarith
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    simp only [card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (le_of_lt heta) hz) (by dsimp [C]; positivity)

end EKG.PartA

end

-- EKG.PartAWindow
section
namespace EKG.PartA

theorem window_gap_bound :
    ∃ H : ℝ, 0 < H ∧ ∃ X : ℝ,
      ∀ eta : ℝ, 0 < eta → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t i r M : ℕ) (B : ℝ),
        X ≤ (frontier canonical t : ℝ) →
        9 ≤ frontier canonical t →
        frontier canonical t < nonTickTop canonical t →
        2 ≤ i → i ≤ t →
        nonTickTop canonical t = canonical.a i →
        r.Prime → r ∣ canonical.a (i - 1) →
        2 ≤ M → 3 < B → (M : ℝ) < B →
        4 * B * (earlyEvenCount canonical t + 1 : ℕ) ≤
          (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) →
        (nonTickTop canonical t : ℝ) ≤ (2 * r * M : ℕ) * B →
        (nonTickTop canonical t : ℝ) < B ^ 3 →
        (nonTickTop canonical t : ℝ) ≤ (frontier canonical t : ℝ) +
          (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate (frontier canonical t) →
        (nonTickTop canonical t : ℝ) < 2 * (frontier canonical t : ℝ) →
        (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) ≤
          8 * H * eta * (M : ℝ) * logRate (frontier canonical t) +
            4 * (r : ℝ) * (M : ℝ) * (C + 1) := by
  classical
  obtain ⟨A, hA, Xloc, hlocal⟩ := partA_adjacent_localization
  let H : ℝ := A + (4 * 793 ^ 2 + 2 * 793 : ℝ)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hH, max 3 Xloc, ?_⟩
  intro eta heta
  obtain ⟨C, hC, hcapacity⟩ := prime_capacity_real_windows eta heta
  refine ⟨C, hC, ?_⟩
  intro t i r M B heX he hlarge hi hit hval hr hri hM hB hMB
    hscale hstride hcube hspan hv2
  let e : ℝ := frontier canonical t
  let v : ℝ := nonTickTop canonical t
  have he3 : 3 ≤ e := (le_max_left _ _).trans heX
  have heloc : Xloc ≤ e := (le_max_right _ _).trans heX
  have hL : 0 ≤ logRate e := logRate_nonneg (by linarith)
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hMpos : 0 < M := by omega
  have hd : 0 < 2 * r * M := by have := hr.pos; positivity
  obtain ⟨index, cofactor, hw, hinj⟩ :=
    many_predecessor_injection he hlarge hi hit hval hr hri hM hB hMB
      hscale hstride hcube
  let F : Finset ℕ := (rungs t r M).image cofactor
  have hcard : F.card = (rungs t r M).card :=
    Finset.card_image_of_injOn hinj
  have hmembers : ∀ q ∈ F,
      q.Prime ∧ (e - H * logRate e) / (r : ℝ) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ (e - H * logRate e) / (r : ℝ) +
          2 * H * logRate e / (r : ℝ) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have w := hw j hj
    obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
    have hyE_nat : frontier canonical t < canonical.a (index j) := by
      rw [w.value_eq]
      have hymid : frontier canonical t + nonTickTop canonical t <
          2 * (2 * r * M * j) := by omega
      omega
    have hyv_nat : canonical.a (index j) < nonTickTop canonical t := by
      rw [w.value_eq]
      exact hyhi
    have hyE : e < (canonical.a (index j) : ℝ) := by
      dsimp [e]
      exact_mod_cast hyE_nat
    have hyv : (canonical.a (index j) : ℝ) < v := by
      dsimp [v]
      exact_mod_cast hyv_nat
    have hloc := hlocal e heloc (index j) hyE
      (by linarith : (canonical.a (index j) : ℝ) ≤ 2 * e)
      w.smooth_value w.smooth_predecessor
    have hlocbounds := abs_le.mp hloc
    have hC1L : 0 ≤ (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate e :=
      mul_nonneg (by norm_num) hL
    have hdlo : e - H * logRate e ≤ (canonical.a (index j - 1) : ℝ) := by
      dsimp [H]
      nlinarith only [hlocbounds.1, hyE.le, hC1L]
    have hyspan : (canonical.a (index j) : ℝ) ≤
        e + (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate e :=
      hyv.le.trans hspan
    have hdhi : (canonical.a (index j - 1) : ℝ) ≤ e + H * logRate e := by
      dsimp [H]
      nlinarith only [hlocbounds.2, hyspan]
    have hpred : (canonical.a (index j - 1) : ℝ) =
        (r : ℝ) * (cofactor j : ℝ) := by
      exact_mod_cast w.predecessor_eq
    refine ⟨w.cofactor_prime, ?_, ?_⟩
    · apply (div_le_iff₀ hrreal).mpr
      nlinarith only [hdlo, hpred]
    · have hright : (e - H * logRate e) / (r : ℝ) +
          2 * H * logRate e / (r : ℝ) =
            (e + H * logRate e) / (r : ℝ) := by ring
      rw [hright]
      apply (le_div_iff₀ hrreal).mpr
      nlinarith only [hdhi, hpred]
  have hz : 0 ≤ 2 * H * logRate e / (r : ℝ) := by positivity
  have hcap := hcapacity F ((e - H * logRate e) / (r : ℝ))
    (2 * H * logRate e / (r : ℝ)) hz hmembers
  rw [hcard] at hcap
  have hcount : v - e ≤ 4 * (r : ℝ) * (M : ℝ) *
      (((rungs t r M).card : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (rungs_count (t := t) hr.pos hMpos)
  have hmulpos : 0 ≤ 4 * (r : ℝ) * (M : ℝ) := by positivity
  change v - e ≤ 8 * H * eta * (M : ℝ) * logRate e +
    4 * (r : ℝ) * (M : ℝ) * (C + 1)
  calc
    v - e ≤ 4 * (r : ℝ) * (M : ℝ) * (((rungs t r M).card : ℝ) + 1) := hcount
    _ ≤ 4 * (r : ℝ) * (M : ℝ) *
        (eta * (2 * H * logRate e / (r : ℝ)) + C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith :
        ((rungs t r M).card : ℝ) + 1 ≤
          eta * (2 * H * logRate e / (r : ℝ)) + C + 1) hmulpos
    _ = 8 * H * eta * (M : ℝ) * logRate e +
        4 * (r : ℝ) * (M : ℝ) * (C + 1) := by
      field_simp [ne_of_gt hrreal]
      <;> ring

end EKG.PartA

end

-- EKG.PartA
section
namespace EKG.PartA

open Real Filter Asymptotics

theorem canonical_upper_excursion :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      max ((nonTickTop canonical u : ℝ) - (frontier canonical u : ℝ)) 0 ≤
        delta * (frontier canonical u : ℝ) / Real.log (frontier canonical u) := by
  obtain ⟨H, hH, X, hwindow⟩ := window_gap_bound
  intro delta hdelta
  obtain ⟨M, hM, hparameters⟩ := eventually_excursion_parameters delta hdelta
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let eta : ℝ := delta / (32 * H * M)
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨C, hC, hcapacity⟩ := hwindow eta heta
  let R : ℝ := 8 * M * (C + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hsmall : ∀ᶠ e : ℝ in atTop,
      |Real.log e| ≤ (delta / (4 * R)) * Real.sqrt e := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (by positivity : 0 < delta / (4 * R))
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with e he he0
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg e)] using he
  have heventual : ∀ᶠ t : ℕ in atTop,
      max ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) 0 ≤
        delta * logRate (frontier canonical t) := by
    filter_upwards [hparameters, eventually_nonTickTop_log_span canonical,
      hf.eventually (eventually_ge_atTop X),
      hf.eventually (eventually_gt_atTop (3 : ℝ)), hf.eventually hsmall]
      with t hparams hspan hX he3 hlogsmall
    let e : ℝ := frontier canonical t
    let v : ℝ := nonTickTop canonical t
    let B : ℝ := delta / (4 * 793) * Real.sqrt e
    have he : 0 < e := by dsimp [e]; linarith
    have helog : 0 < Real.log e := Real.log_pos (by dsimp [e]; linarith)
    have hL : 0 < logRate e := div_pos he helog
    have hno : ¬ delta * logRate e ≤ v - e := by
      intro hgap
      have p := hparams hgap
      have hlarge : frontier canonical t < nonTickTop canonical t := by
        have := p.gap_large
        omega
      obtain ⟨i, r, hit, hi, hval, hr, hri, hrsq, hrspan⟩ :=
        controlling_prime p.frontier_large p.gap_large
      have hbound := hcapacity t i r M B hX p.frontier_large hlarge
        hi hit hval hr hri hM p.scale_large p.multiplier_lt p.gap_scale
        (p.stride r hrsq hrspan) p.cube (by linarith [hspan]) p.comparable
      have hrsqreal : (r : ℝ)^2 ≤ v := by dsimp [v]; exact_mod_cast hrsq
      have hs : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
      have hs2 : (Real.sqrt e)^2 = e := Real.sq_sqrt he.le
      have hr0 : (0 : ℝ) ≤ r := by positivity
      have hrbound : (r : ℝ) ≤ 2 * Real.sqrt e := by
        have hv := p.comparable
        change v < 2*e at hv
        nlinarith
      have herr : 4 * (r : ℝ) * M * (C+1) ≤ R * Real.sqrt e := by
        have hm := mul_le_mul_of_nonneg_right hrbound
          (show (0 : ℝ) ≤ 4 * M * (C+1) by positivity)
        dsimp [R]
        nlinarith only [hm]
      have hfirst : 8 * H * eta * (M : ℝ) * logRate e =
          delta / 4 * logRate e := by
        dsimp [eta]
        field_simp [ne_of_gt hH, ne_of_gt hMpos]
        <;> ring
      have hlog : Real.log e ≤ delta / (4*R) * Real.sqrt e :=
        (le_abs_self _).trans hlogsmall
      have hlog' : Real.log e * (4*R) ≤ delta * Real.sqrt e := by
        apply (le_div_iff₀ (show 0 < 4*R by positivity)).mp
        simpa only [div_mul_eq_mul_div] using hlog
      have hlogmul := mul_le_mul_of_nonneg_right hlog' hs
      have herror : R * Real.sqrt e ≤ delta / 4 * logRate e := by
        change R * Real.sqrt e ≤ delta / 4 * (e / Real.log e)
        rw [← mul_div_assoc]
        apply (le_div_iff₀ helog).mpr
        have hdsq : delta * (Real.sqrt e)^2 = delta * e := by rw [hs2]
        nlinarith only [hlogmul, hdsq]
      change v-e ≤ 8*H*eta*(M:ℝ)*logRate e + 4*(r:ℝ)*M*(C+1) at hbound
      rw [hfirst] at hbound
      have hpositive : 0 < delta * logRate e := mul_pos hdelta hL
      linarith
    exact max_le (le_of_lt (lt_of_not_ge hno)) (by positivity)
  obtain ⟨u0, hu0⟩ := eventually_atTop.mp heventual
  refine ⟨u0, ?_⟩
  intro u hu
  simpa only [logRate, ← mul_div_assoc] using hu0 u hu

end EKG.PartA

end

-- EKG.EndpointRemainders
section
namespace EKG.CanonicalEndpoint

open Filter Asymptotics
open EKG.CanonicalCounting

private theorem canonical_frontier_real_tendsto :
    Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)

theorem canonical_H_littleO :
    (fun t : ℕ => (H t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (H t : ℝ)) =O[atTop]
      (fun t => sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
    have hc := (Nat.cast_le (α := ℝ)).mpr (Clock.holes_card_bound canonical ht)
    push_cast at hc
    have hc' : (H t : ℝ) ≤ sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725) := by
      simpa only [H, primeCounting_sqrt_nat_eq] using hc
    have hnonneg : 0 ≤ sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725) := by
      unfold sqrtPrimeCount realPrimeCount
      positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (H t : ℝ) by positivity),
      abs_of_nonneg hnonneg, one_mul] using hc'
  exact hbound.trans_isLittleO
    (holes_majorant_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

theorem canonical_K_littleO :
    (fun t : ℕ => (K t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (K t : ℝ)) =O[atTop]
      (fun t => sqrtLogRate (frontier canonical t : ℝ)) := by
    apply IsBigO.of_bound 793
    filter_upwards [eventually_early_count_bound canonical,
      canonical_frontier_real_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
      with t ht he
    have hle : (K t : ℝ) ≤ ((earlyEvenCount canonical t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show earlyEvenCount canonical t ≤ earlyEvenCount canonical t + 1
        from Nat.le_add_right _ _)
    have hc := hle.trans ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (K t : ℝ) by positivity),
      abs_of_nonneg (sqrtLogRate_nonneg he)] using hc
  exact hbound.trans_isLittleO
    (sqrtLogRate_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

theorem canonical_O_le_upper_excursion (t : ℕ) :
    (O t : ℝ) ≤
      max ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) 0 := by
  classical
  have hcard : O t ≤ nonTickTop canonical t - frontier canonical t := by
    apply Clock.nonTickOddAbove_card_le_span canonical t spanTickValue
      (nonTickTop canonical t)
    intro m hm
    obtain ⟨hodd, hnot⟩ := Finset.mem_filter.mp hm
    have hused := (Finset.mem_filter.mp hodd).1
    obtain ⟨i, hi, hv⟩ := (Clock.mem_usedValues canonical t m).mp hused
    have hnt : ¬ spanTickValue (canonical.a i) := by rwa [hv]
    have htop := nonTick_le_top canonical (by omega : i ≤ t) hnt
    rwa [hv] at htop
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcard
  exact hcast.trans (nat_sub_cast_le_of_difference_bound
    (le_max_right _ _) (le_max_left _ _))

theorem canonical_O_littleO :
    (fun t : ℕ => (O t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  apply IsLittleO.of_bound
  intro δ hδ
  obtain ⟨u0, hu0⟩ := PartA.canonical_upper_excursion δ hδ
  filter_upwards [eventually_ge_atTop u0,
    canonical_frontier_real_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
    with t ht he
  have hc : (O t : ℝ) ≤ δ * logRate (frontier canonical t : ℝ) := by
    apply (canonical_O_le_upper_excursion t).trans
    simpa only [logRate, mul_div_assoc] using hu0 t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (O t : ℝ) by positivity),
    abs_of_nonneg (logRate_nonneg he)] using hc

theorem canonical_correction_littleO :
    (fun t : ℕ => (correction t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (correction t : ℝ)) =O[atTop]
      (fun t => sqrtLogRate (frontier canonical t : ℝ)) := by
    apply IsBigO.of_bound 5
    filter_upwards [eventually_ge_atTop (8 : ℕ),
      canonical_frontier_real_tendsto.eventually eventually_one_le_sqrtLogRate]
      with t ht hr
    have hc : (correction t : ℝ) ≤ 5 := by
      exact_mod_cast (correction_bounds t ht).2
    have hc' : (correction t : ℝ) ≤ 5 * sqrtLogRate (frontier canonical t : ℝ) := by
      linarith
    have hnonneg : 0 ≤ sqrtLogRate (frontier canonical t : ℝ) := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (correction t : ℝ) by positivity),
      abs_of_nonneg hnonneg] using hc'
  exact hbound.trans_isLittleO
    (sqrtLogRate_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

theorem canonical_counting_remainder_littleO :
    (fun t : ℕ => (H t : ℝ) - (K t : ℝ) - (O t : ℝ) + (correction t : ℝ))
      =o[atTop] (fun t => logRate (frontier canonical t : ℝ)) :=
  ((canonical_H_littleO.sub canonical_K_littleO).sub canonical_O_littleO).add
    canonical_correction_littleO

end EKG.CanonicalEndpoint

end

-- EKG.EndpointDefinitions
section
namespace EKG.CanonicalEndpoint

noncomputable def a (n : ℕ) : ℕ := EKG.canonical.a (n - 1)

def smoothValue (m : ℕ) : ℕ :=
  if m.Prime ∧ m ≠ 2 then 2 * m
  else if (m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3) then
    2 * (m / 3)
  else m

noncomputable def b (n : ℕ) : ℕ := smoothValue (a n)

end EKG.CanonicalEndpoint

end

-- EKG.PartBRoughness
section
namespace EKG.PartB

open Real Filter

theorem canonical_missing_composite_upper_bound {i u e : ℕ}
    (hi : 8 ≤ i) (hu : 1 < u) (hnp : ¬ u.Prime)
    (hbelow : u < frontier canonical i)
    (hfree : ¬ UsedBefore canonical.a (i + 1) u) (hue : u ≤ e) :
    (frontier canonical i : ℝ) - (u : ℝ) ≤
      2 * (u.minFac : ℝ) * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) := by
  have h15 := HoleCounting.missing_composite_ge_fifteen canonical
    hi hu hnp hbelow hfree
  have hbase := canonical.missing_composite_bound h15 hnp hbelow hfree
  have hpi : Nat.primeCounting (Nat.sqrt u) ≤ Nat.primeCounting (Nat.sqrt e) :=
    Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hue)
  have hcount : 13 * Nat.primeCounting (Nat.sqrt u) + 724 ≤
      13 * Nat.primeCounting (Nat.sqrt e) + 724 := by omega
  have hnat : frontier canonical i - u ≤
      2 * u.minFac * (13 * Nat.primeCounting (Nat.sqrt e) + 724) :=
    hbase.trans (Nat.mul_le_mul_left (2 * u.minFac) hcount)
  have hreal : ((frontier canonical i - u : ℕ) : ℝ) ≤
      ((2 * u.minFac * (13 * Nat.primeCounting (Nat.sqrt e) + 724) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hbelow.le] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

theorem canonical_missing_composite_rough {i u e : ℕ} {B : ℝ}
    (hi : 8 ≤ i) (hu : 1 < u) (hnp : ¬ u.Prime)
    (hbelow : u < frontier canonical i)
    (hfree : ¬ UsedBefore canonical.a (i + 1) u) (hue : u ≤ e)
    (hgap : 2 * B * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) <
      (frontier canonical i : ℝ) - (u : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ u → B < (p : ℝ) := by
  have hbound := canonical_missing_composite_upper_bound hi hu hnp hbelow hfree hue
  intro p hp hpd
  have hmin : u.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd
  have hminreal : (u.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin
  by_contra h
  have hpB : (p : ℝ) ≤ B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right (hminreal.trans hpB)
    (show (0 : ℝ) ≤ (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) by positivity)
  nlinarith only [hbound, hgap, hmul]

theorem canonical_missing_composite_geometry {t h e : ℕ}
    (ht : 8 ≤ t) (hh : 1 < h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore canonical.a (t + 1) h) (hhe : h ≤ e) :
    h.minFac.Prime ∧ h.minFac ∣ h ∧ h.minFac ^ 2 ≤ h ∧
      (frontier canonical t : ℝ) - (h : ℝ) ≤
        2 * (h.minFac : ℝ) * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) := by
  refine ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd h,
    Nat.minFac_sq_le_self (by omega) hnp, ?_⟩
  exact canonical_missing_composite_upper_bound ht hh hnp hbelow hfree hhe

theorem eventually_hole_factor_count_real :
    ∀ᶠ x : ℝ in atTop,
      13 * sqrtPrimeCount x + 724 ≤ 802 * sqrtLogRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate]
    with x hp hr
  linarith

theorem eventually_hole_factor_count :
    ∀ᶠ e : ℕ in atTop,
      ((13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) : ℝ) ≤
        802 * sqrtLogRate (e : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun e : ℕ => (e : ℝ)) atTop atTop).eventually
      eventually_hole_factor_count_real
  filter_upwards [h] with e he
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, primeCounting_sqrt_nat_eq]
    using he

theorem eventually_canonical_hole_factor_count :
    ∀ᶠ t : ℕ in atTop,
      ((13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ) : ℝ) ≤
        802 * sqrtLogRate (frontier canonical t : ℝ) :=
  (frontier_tendsto_atTop canonical).eventually eventually_hole_factor_count

end EKG.PartB

end

-- EKG.PartBParameters
section
namespace EKG.PartB

open Real Filter

structure HoleParameters (delta : ℝ) (t h M : ℕ) (B : ℝ) : Prop where
  factor_prime : h.minFac.Prime
  factor_dvd : h.minFac ∣ h
  factor_sq : h.minFac ^ 2 ≤ h
  gap_upper : (frontier canonical t : ℝ) - (h : ℝ) ≤
    1604 * logRate (frontier canonical t)
  scale_large : 3 < B
  multiplier_lt : (M : ℝ) < B
  cube : (frontier canonical t : ℝ) < B ^ 3
  stride : (frontier canonical t : ℝ) ≤ (2 * h.minFac * M : ℕ) * B
  rough_scale : 2 * B *
    (13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ) ≤
      delta / 3 * logRate (frontier canonical t)

theorem eventually_hole_parameters (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      2 ≤ h → ¬ h.Prime → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t + 1) h →
      delta * logRate (frontier canonical t) ≤
        (frontier canonical t : ℝ) - (h : ℝ) →
      HoleParameters delta t h M
        (delta / (6 * 802) * Real.sqrt (frontier canonical t)) := by
  let alpha : ℝ := delta / 1604
  let beta : ℝ := delta / (6 * 802)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hb : 0 < beta := by dsimp [beta]; positivity
  have hab : 0 < alpha * beta := mul_pos ha hb
  have hb3 : 0 < beta ^ 3 := pow_pos hb 3
  have halpha : 1604 * alpha = delta := by dsimp [alpha]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (alpha * beta))
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hMN : (N : ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have hN' : 1 < (N : ℝ) * (alpha * beta) := (div_lt_iff₀ hab).mp hN
  have habM : 1 ≤ (alpha * beta) * M := by
    have h := mul_le_mul_of_nonneg_left hMN hab.le
    nlinarith only [h, hN']
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hroot : Tendsto (fun t => Real.sqrt (frontier canonical t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_canonical_hole_factor_count,
    eventually_ge_atTop (8 : ℕ), hf.eventually (eventually_gt_atTop (2 : ℝ)),
    hroot.eventually (eventually_gt_atTop ((M : ℝ) / beta)),
    hroot.eventually (eventually_gt_atTop (3 / beta)),
    hroot.eventually (eventually_gt_atTop (1 / beta ^ 3))]
    with t hcount ht he2 hrootM hroot3 hrootcube
  intro h hh hnp hbelow hfree hgap
  let e : ℝ := frontier canonical t
  let q : ℝ := Real.sqrt e
  let s : ℝ := h.minFac
  let F : ℝ := (13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ)
  let B : ℝ := beta * q
  have he : 0 < e := by dsimp [e]; linarith
  have helog : 0 < Real.log e := Real.log_pos (by dsimp [e]; linarith)
  have hq : 0 < q := Real.sqrt_pos.2 he
  have hq0 : 0 ≤ q := hq.le
  have hsq : q ^ 2 = e := Real.sq_sqrt he.le
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨hsprime, hsdvd, hssq, hbound⟩ :=
    canonical_missing_composite_geometry ht (by omega : 1 < h) hnp hbelow hfree hbelow.le
  have hssqreal : s ^ 2 ≤ (h : ℝ) := by dsimp [s]; exact_mod_cast hssq
  have hhe : (h : ℝ) ≤ e := by dsimp [e]; exact_mod_cast hbelow.le
  have hsroot : s ≤ q := Real.le_sqrt_of_sq_le (hssqreal.trans hhe)
  change e - (h : ℝ) ≤ 2 * s * F at hbound
  change F ≤ 802 * sqrtLogRate e at hcount
  have hmajor : e - (h : ℝ) ≤ 1604 * logRate e := by
    have hsf := mul_le_mul_of_nonneg_right hsroot hF0
    calc
      e - (h : ℝ) ≤ 2 * s * F := hbound
      _ ≤ 2 * q * F := by nlinarith only [hsf]
      _ ≤ 2 * q * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = 1604 * logRate e := by
        rw [← sqrtLogRate_mul_sqrt he.le]
        dsimp [q]
        ring
  have hupper : e - (h : ℝ) ≤ (1604 * s * q) / Real.log e := by
    calc
      e - (h : ℝ) ≤ 2 * s * F := hbound
      _ ≤ 2 * s * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (1604 * s * q) / Real.log e := by dsimp [sqrtLogRate, q]; ring
  have hscaled : delta * e ≤ 1604 * s * q := by
    change delta * (e / Real.log e) ≤ e - (h : ℝ) at hgap
    rw [← mul_div_assoc] at hgap
    have hlo := (div_le_iff₀ helog).mp hgap
    have hhi := (le_div_iff₀ helog).mp hupper
    exact hlo.trans hhi
  have hcancel : (alpha * q) * (1604 * q) ≤ s * (1604 * q) := by
    calc
      (alpha * q) * (1604 * q) = delta * e := by rw [← halpha, ← hsq]; ring
      _ ≤ s * (1604 * q) := by nlinarith only [hscaled]
  have hslower : alpha * q ≤ s :=
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < 1604 * q by positivity)).mp hcancel
  have hthree : 3 < B := by
    have h := (div_lt_iff₀ hb).mp hroot3
    dsimp [B, q, e]
    nlinarith only [h]
  have hMlt : (M : ℝ) < B := by
    have h := (div_lt_iff₀ hb).mp hrootM
    dsimp [B, q, e]
    nlinarith only [h]
  have hcube : e < B ^ 3 := by
    have hrootcube' : 1 < beta ^ 3 * q := by
      have h := (div_lt_iff₀ hb3).mp hrootcube
      dsimp [q, e]
      nlinarith only [h]
    have hmul := mul_lt_mul_of_pos_right hrootcube' he
    have hid : (beta ^ 3 * q) * e = B ^ 3 := by
      dsimp [B]
      rw [← hsq]
      ring
    simpa only [one_mul, hid] using hmul
  have hstride : e ≤ (2 * s * M) * B := by
    have hm := mul_le_mul_of_nonneg_right habM he.le
    have hsmul := mul_le_mul_of_nonneg_right hslower
      (show (0 : ℝ) ≤ 2 * (M : ℝ) * B by positivity)
    calc
      e ≤ (2 * ((alpha * beta) * M)) * e := by nlinarith only [hm, he]
      _ = (alpha * q) * (2 * (M : ℝ) * B) := by
        dsimp [B]
        rw [← hsq]
        ring
      _ ≤ s * (2 * (M : ℝ) * B) := hsmul
      _ = (2 * s * M) * B := by ring
  have hrough : 2 * B * F ≤ delta / 3 * logRate e := by
    calc
      2 * B * F ≤ 2 * B * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = delta / 3 * logRate e := by
        rw [← sqrtLogRate_mul_sqrt he.le]
        dsimp [B, beta, q]
        ring
  refine ⟨hsprime, hsdvd, hssq, hmajor, hthree, hMlt, hcube, ?_, hrough⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hstride

end EKG.PartB

end

-- EKG.PartBFinite
section
namespace EKG.PartB

noncomputable def rungs (t h s M : ℕ) : Finset ℕ :=
  progressionIndices ((h + frontier canonical t)/2) (frontier canonical t) (2*s*M)

noncomputable def successorRungs (t h s M : ℕ) : Finset ℕ := by
  classical
  exact (rungs t h s M).filter (fun j => 2*s*M*j ≠ canonical.a t)

noncomputable def discardedRungs (t h s M : ℕ) : Finset ℕ := by
  classical
  exact (rungs t h s M).filter (fun j => 2*s*M*j = canonical.a t)

theorem rungs_card_split (t h s M : ℕ) :
    (successorRungs t h s M).card + (discardedRungs t h s M).card =
      (rungs t h s M).card := by
  classical
  simpa only [successorRungs, discardedRungs, not_not] using
    (Finset.card_filter_add_card_filter_not (s := rungs t h s M)
      (fun j => 2*s*M*j ≠ canonical.a t))

theorem discarded_card_le_one {t h s M : ℕ} (hs : 0 < s) (hM : 0 < M) :
    (discardedRungs t h s M).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have hjval := (Finset.mem_filter.mp hj).2
  have hkval := (Finset.mem_filter.mp hk).2
  have hd : 0 < 2*s*M := by positivity
  exact Nat.eq_of_mul_eq_mul_left hd (hjval.trans hkval.symm)

theorem successor_rungs_count {t h s M : ℕ} (hs : 0 < s) (hM : 0 < M) :
    (frontier canonical t : ℝ) - (h : ℝ) ≤
      4 * (s : ℝ) * M * ((successorRungs t h s M).card + 2 : ℕ) := by
  have hd : 0 < 2*s*M := by positivity
  have hc := progression_span_le (e := (h+frontier canonical t)/2)
    (v := frontier canonical t) hd (le_refl (rungs t h s M).card)
  have hmid : 2*((h+frontier canonical t)/2) ≤ h+frontier canonical t := by omega
  have hreal : (frontier canonical t : ℝ) ≤
      (((h+frontier canonical t)/2 : ℕ) : ℝ) +
        (2 : ℝ)*s*M*((rungs t h s M).card+1 : ℕ) := by exact_mod_cast hc
  have hmidreal : 2*(((h+frontier canonical t)/2 : ℕ) : ℝ) ≤
      (h : ℝ)+frontier canonical t := by exact_mod_cast hmid
  have hcard : (rungs t h s M).card ≤ (successorRungs t h s M).card+1 := by
    have := rungs_card_split t h s M
    have := discarded_card_le_one (t:=t) (h:=h) hs hM
    omega
  have hcardreal : ((rungs t h s M).card+1 : ℕ) ≤
      ((successorRungs t h s M).card+2 : ℕ) := by omega
  have hcast : (((rungs t h s M).card+1 : ℕ) : ℝ) ≤
      (((successorRungs t h s M).card+2 : ℕ) : ℝ) := by exact_mod_cast hcardreal
  have hm := mul_le_mul_of_nonneg_left hcast (show (0:ℝ) ≤ 4*s*M by positivity)
  linarith

structure SuccessorWitness (t h s M j i : ℕ) : Prop where
  index_ge : 2 ≤ i
  index_lt : i < t
  value_eq : canonical.a i = 2*s*M*j
  successor_lt : canonical.a (i+1) < h

theorem many_successors {t h s M : ℕ}
    (hh : 2 ≤ h) (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore canonical.a (t+1) h)
    (hs : s.Prime) (hsh : s ∣ h) (hM : 2 ≤ M) :
    ∃ index : ℕ → ℕ,
      (∀ j ∈ successorRungs t h s M, SuccessorWitness t h s M j (index j)) ∧
      Set.InjOn (fun j => canonical.a (index j+1))
        (successorRungs t h s M : Set ℕ) := by
  classical
  have hd : 0 < 2*s*M := by have := hs.pos; positivity
  have hex : ∀ j : ℕ, ∃ i : ℕ, j ∈ successorRungs t h s M →
      SuccessorWitness t h s M j i := by
    intro j
    by_cases hj : j ∈ successorRungs t h s M
    · obtain ⟨hjr,hjlast⟩ := Finset.mem_filter.mp hj
      obtain ⟨hylo,hyhi⟩ := progressionIndices_bounds hd hjr
      have hyh : h < 2*s*M*j := by omega
      have hypos : 0 < 2*s*M*j := by omega
      have heven : 2 ∣ 2*s*M*j :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
      obtain ⟨i,hi,hval⟩ := smaller_even_used canonical hypos heven hyhi
      have hit : i < t := by
        have hil : i ≤ t := by omega
        have hne : i ≠ t := by intro heq; subst i; exact hjlast hval.symm
        omega
      have hi2 : 2 ≤ i := by
        by_contra hn
        have hc : i=0 ∨ i=1 := by omega
        rcases hc with hc | hc
        · rw [hc,canonical.seed_zero] at hval
          omega
        · rw [hc,canonical.seed_one] at hval
          omega
      have hsi : s ∣ canonical.a i := by
        rw [hval]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left s 2) M) j
      exact ⟨i,fun _ => ⟨hi2,hit,hval,
        MissingComposites.successor_lt_missing canonical hit (by omega) hfree hs hsi hsh⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  let index : ℕ → ℕ := fun j => Classical.choose (hex j)
  have hw : ∀ j ∈ successorRungs t h s M, SuccessorWitness t h s M j (index j) :=
    fun j => Classical.choose_spec (hex j)
  refine ⟨index,hw,?_⟩
  intro j hj k hk heq
  have hij : index j = index k := by
    have := canonical.injective heq
    omega
  have hval : (2*s*M)*j = (2*s*M)*k := by
    rw [← (hw j hj).value_eq, ← (hw k hk).value_eq,hij]
  exact Nat.eq_of_mul_eq_mul_left hd hval

theorem successor_ordinary {s M j i : ℕ}
    (hi : 2 ≤ i) (hs : s.Prime) (hM : 2 ≤ M) (hj : 0 < j)
    (hy : canonical.a i = 2*s*M*j)
    (hbelow : canonical.a (i+1) < frontier canonical i) :
    ¬ (canonical.a (i+1)).Prime ∧
      ¬ spanTickValue (canonical.a (i+1)) ∧
      smoothValue (canonical.a (i+1)) = canonical.a (i+1) := by
  have hfree : ¬ UsedBefore canonical.a (i+1) (canonical.a (i+1)) := term_unused canonical (i+1)
  have hodd : ¬ 2 ∣ canonical.a (i+1) := by
    intro heven
    exact hfree (smaller_even_used canonical (canonical.positive _) heven hbelow)
  have heven : 2 ∣ canonical.a i := by
    rw [hy]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
  have hcomp : ¬ (canonical.a (i+1)).Prime := by
    intro hp
    have hp2 : canonical.a (i+1) ≠ 2 := by intro heq; apply hodd; rw [heq]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have htwice : canonical.a i = 2*canonical.a (i+1) := by simpa using hb.2.1
    have heq : canonical.a (i+1) = s*(M*j) := by nlinarith [hy]
    have hMj : 2 ≤ M*j := by nlinarith
    have hsdiv : s ∣ canonical.a (i+1) := by rw [heq]; exact Nat.dvd_mul_right s _
    have hslt : s < canonical.a (i+1) := by rw [heq]; nlinarith [hs.pos]
    exact (Nat.not_prime_of_dvd_of_lt hsdiv hs.two_le hslt) hp
  have hnottick : ¬ spanTickValue (canonical.a (i+1)) := by
    rintro ⟨p,hp,hp2,hval⟩
    obtain ⟨n,hn,hindex,hprev⟩ := odd_prime_tick_unique canonical hp hp2 hval
    have heq : canonical.a i = p := by simpa using hprev
    exact primeStructure_odd_not_two_dvd hp hp2 (by rwa [←heq])
  exact ⟨hcomp,hnottick,smoothValue_of_ordinary hcomp hnottick
    (by intro heq; apply hodd; rw [heq]; norm_num)⟩

end EKG.PartB

end

-- EKG.PartBLocalization
section
namespace EKG.PartB

open Real Filter

theorem occurrence_late (N : ℕ) :
    ∃ X : ℝ, ∀ e : ℝ, X ≤ e → ∀ i : ℕ,
      e / 2 < (canonical.a i : ℝ) → N ≤ i := by
  classical
  let F : ℕ := (Finset.range N).sup canonical.a
  refine ⟨2 * (F : ℝ), ?_⟩
  intro e he i hy
  by_contra h
  have hi : i < N := by omega
  have hbound : canonical.a i ≤ F :=
    Finset.le_sup (Finset.mem_range.mpr hi)
  have hboundreal : (canonical.a i : ℝ) ≤ (F : ℝ) := by
    exact_mod_cast hbound
  linarith

theorem logRate_mono_of_one_le_log {f e : ℝ}
    (hf : 0 < f) (hlogf : 1 ≤ Real.log f) (hfe : f ≤ e) :
    logRate f ≤ logRate e := by
  have he : 0 < e := hf.trans_le hfe
  have hlogfpos : 0 < Real.log f := by linarith
  have hloge : 0 < Real.log e :=
    hlogfpos.trans_le (Real.log_le_log hf hfe)
  have hexpf : Real.exp 1 ≤ f := (Real.le_log_iff_exp_le hf).mp hlogf
  have hratio := Real.log_div_self_antitoneOn hexpf (hexpf.trans hfe) hfe
  have hcross := (div_le_div_iff₀ he hf).mp hratio
  unfold logRate
  apply (div_le_div_iff₀ hlogfpos hloge).mpr
  nlinarith only [hcross]

theorem successor_localization :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℕ, ∃ X : ℝ,
      ∀ e : ℝ, X ≤ e → ∀ i : ℕ,
        e / 2 < (canonical.a i : ℝ) → (canonical.a i : ℝ) ≤ e →
        smoothValue (canonical.a i) = canonical.a i →
        smoothValue (canonical.a (i + 1)) = canonical.a (i + 1) →
        N ≤ i ∧
          |(canonical.a (i + 1) : ℝ) - (canonical.a i : ℝ)| ≤
            H * logRate e := by
  classical
  obtain ⟨C, hC, N₀, hN₀⟩ := smoothed_rate canonical
  have htime : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (max (2 * C) (2 * Real.log 2))))
  refine ⟨32 * C + 1, by positivity, ?_⟩
  intro N
  obtain ⟨Xocc, hocc⟩ := occurrence_late (N + N₀ + Nlog + 2)
  refine ⟨max 6 (max Xocc (Real.exp (2 * Real.log 4))), ?_⟩
  intro e he i hy hyupper hysmooth husmooth
  have he6 : 6 ≤ e := (le_max_left _ _).trans he
  have heinner : max Xocc (Real.exp (2 * Real.log 4)) ≤ e :=
    (le_max_right _ _).trans he
  have heocc : Xocc ≤ e := (le_max_left _ _).trans heinner
  have heexp : Real.exp (2 * Real.log 4) ≤ e :=
    (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have heone : 1 < e := by linarith
  have hi : N + N₀ + Nlog + 2 ≤ i := hocc e heocc i hy
  have hiN : N ≤ i := by omega
  have hibase : N₀ ≤ i := by omega
  have hinextbase : N₀ ≤ i + 1 := by omega
  have hilog : Nlog ≤ i := by omega
  let T : ℝ := ((i + 1 : ℕ) : ℝ)
  let U : ℝ := ((i + 1 + 1 : ℕ) : ℝ)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast (show 1 ≤ i + 1 by omega)
  have hUT : U = T + 1 := by simp [T, U]
  have hlogTbound : max (2 * C) (2 * Real.log 2) ≤ Real.log T := hNlog i hilog
  have hlogTlarge : 2 * C ≤ Real.log T :=
    (le_max_left _ _).trans hlogTbound
  have hlogTtwo : 2 * Real.log 2 ≤ Real.log T :=
    (le_max_right _ _).trans hlogTbound
  have hlogTpos : 0 < Real.log T := by linarith
  have hcurrent := hN₀ i hibase
  rw [hysmooth] at hcurrent
  change |(canonical.a i : ℝ) - T| ≤ C * logRate T at hcurrent
  have hhalf : C * logRate T ≤ T / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogTpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogTlarge hTpos.le
    nlinarith only [hmul]
  have hcurrenthalf := abs_le.mp (hcurrent.trans hhalf)
  have hTlower : e / 4 ≤ T := by linarith [hcurrenthalf.2]
  have hTupper : T ≤ 2 * e := by linarith [hcurrenthalf.1]
  have hlogE : 2 * Real.log 4 ≤ Real.log e := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.log 4)) heexp
    rwa [Real.log_exp] at h
  have hL : 0 ≤ logRate e := logRate_nonneg heone
  have hrateTfour : logRate T ≤ 4 * logRate e :=
    logRate_le_of_quarter_comparable hepos hTlower hTupper hlogE
  have hrateT : logRate T ≤ 16 * logRate e := by linarith
  have hrateUT : logRate U ≤ 4 * logRate T :=
    logRate_le_of_comparable hTpos (by linarith) (by linarith) hlogTtwo
  have hrateU : logRate U ≤ 16 * logRate e := by linarith
  have hrateone : 1 ≤ logRate e := by
    unfold logRate
    apply (le_div_iff₀ (Real.log_pos heone)).mpr
    have h := Real.log_le_sub_one_of_pos hepos
    linarith
  have hnext := hN₀ (i + 1) hinextbase
  rw [husmooth] at hnext
  change |(canonical.a (i + 1) : ℝ) - U| ≤ C * logRate U at hnext
  have hcurrentbound : |(canonical.a i : ℝ) - T| ≤ C * (16 * logRate e) :=
    hcurrent.trans (mul_le_mul_of_nonneg_left hrateT hC.le)
  have hnextbound : |(canonical.a (i + 1) : ℝ) - U| ≤ C * (16 * logRate e) :=
    hnext.trans (mul_le_mul_of_nonneg_left hrateU hC.le)
  have hunit : |U - T| = 1 := by
    have h : U - T = 1 := by linarith
    rw [h]
    norm_num
  have htriangle := abs_sub_le (canonical.a (i + 1) : ℝ) U (canonical.a i : ℝ)
  have htriangle' := abs_sub_le U T (canonical.a i : ℝ)
  rw [hunit, abs_sub_comm T (canonical.a i : ℝ)] at htriangle'
  refine ⟨hiN, ?_⟩
  nlinarith only [htriangle, htriangle', hcurrentbound, hnextbound, hrateone]

end EKG.PartB

end

-- EKG.PartBInjection
section
namespace EKG.PartB

open Real Filter

structure PrimeSuccessorWitness (t h s M : ℕ) (H : ℝ) (j i q : ℕ) : Prop
    extends SuccessorWitness t h s M j i where
  cofactor_prime : q.Prime
  successor_eq : canonical.a (i+1) = s*q
  window_lower : (frontier canonical t : ℝ) - H*logRate (frontier canonical t) <
    (canonical.a (i+1) : ℝ)

theorem many_prime_successors :
    ∃ H : ℝ, 0 < H ∧ ∀ delta : ℝ, 0 < delta → ∃ X : ℝ,
      ∀ t h s M : ℕ, ∀ B : ℝ,
      X ≤ (frontier canonical t : ℝ) →
      2 ≤ h → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      s.Prime → s ∣ h → 2 ≤ M → 3 < B → (M : ℝ) < B →
      delta*logRate (frontier canonical t) ≤ (frontier canonical t : ℝ)-(h : ℝ) →
      (frontier canonical t : ℝ)-(h : ℝ) ≤ 1604*logRate (frontier canonical t) →
      2*B*(13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+724 : ℕ) ≤
        delta/3*logRate (frontier canonical t) →
      (frontier canonical t : ℝ) ≤ (2*s*M : ℕ)*B →
      (frontier canonical t : ℝ) < B^3 →
      ∃ index cofactor : ℕ → ℕ,
        (∀ j ∈ successorRungs t h s M,
          PrimeSuccessorWitness t h s M H j (index j) (cofactor j)) ∧
        Set.InjOn cofactor (successorRungs t h s M : Set ℕ) := by
  obtain ⟨H₀,hH₀,hlocal⟩ := successor_localization
  refine ⟨H₀+802,by linarith,?_⟩
  intro delta hdelta
  obtain ⟨NA,hA⟩ := PartA.canonical_upper_excursion (delta/6) (by positivity)
  have hf : Tendsto (fun i => (frontier canonical i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  obtain ⟨Nlog,hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp hf).eventually (eventually_ge_atTop (1:ℝ)))
  let N := NA+Nlog+8
  obtain ⟨Xlate,hlate⟩ := occurrence_late N
  obtain ⟨Xloc,hloc⟩ := hlocal N
  refine ⟨max 32 (max Xlate Xloc),?_⟩
  intro t h s M B hX hh hbelow hfree hs hsh hM hB hMB hgap hupper hscale hstride hcube
  classical
  let e : ℝ := frontier canonical t
  have he32 : 32 ≤ e := (le_max_left _ _).trans hX
  have heinner : max Xlate Xloc ≤ e := (le_max_right _ _).trans hX
  have heXlate : Xlate ≤ e := (le_max_left _ _).trans heinner
  have heXloc : Xloc ≤ e := (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have hLpos : 0 < logRate e := div_pos hepos (Real.log_pos (by linarith))
  have hd : 0 < 2*s*M := by have := hs.pos; positivity
  obtain ⟨index,hindex,hsuccinj⟩ := many_successors hh hbelow hfree hs hsh hM
  let cofactor : ℕ → ℕ := fun j => canonical.a (index j+1)/s
  have hw : ∀ j ∈ successorRungs t h s M,
      PrimeSuccessorWitness t h s M (H₀+802) j (index j) (cofactor j) := by
    intro j hj
    let n := index j
    let u := canonical.a (n+1)
    have w : SuccessorWitness t h s M j n := hindex j hj
    have hjr := (Finset.mem_filter.mp hj).1
    obtain ⟨hylo,hyhi⟩ := progressionIndices_bounds hd hjr
    have hymid : h+frontier canonical t < 2*(2*s*M*j) := by omega
    have hymidreal : (h : ℝ)+e < 2*(canonical.a n : ℝ) := by
      rw [w.value_eq]
      dsimp [e]
      exact_mod_cast hymid
    have hyhalf : e/2 < (canonical.a n : ℝ) := by
      have hhreal : (0:ℝ) ≤ h := by positivity
      linarith
    have hyupper : (canonical.a n : ℝ) ≤ e := by
      rw [w.value_eq]
      dsimp [e]
      exact_mod_cast hyhi.le
    have hnN : N ≤ n := hlate e heXlate n hyhalf
    have hn8 : 8 ≤ n := by dsimp [N] at hnN; omega
    have hjpos : 0 < j := by
      by_contra hn
      have hz : j=0 := by omega
      rw [hz,Nat.mul_zero] at hylo
      omega
    have heven : 2 ∣ canonical.a n := by
      rw [w.value_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
    have hybig : 6 < canonical.a n := by
      have hyreal : (6:ℝ) < canonical.a n := by linarith
      exact_mod_cast hyreal
    have hycomp : ¬ (canonical.a n).Prime :=
      Nat.not_prime_of_dvd_of_lt heven (by decide) (by omega)
    have hysmooth : smoothValue (canonical.a n)=canonical.a n :=
      smoothValue_of_ordinary hycomp (even_not_tick heven) (by omega)

    have hnA : NA ≤ n := by dsimp [N] at hnN; omega
    have hnlog : Nlog ≤ n := by dsimp [N] at hnN; omega
    have hlogf : 1 ≤ Real.log (frontier canonical n : ℝ) := hNlog n hnlog
    have hfpos : (0:ℝ) < frontier canonical n := by
      exact_mod_cast (frontier_spec canonical n).1
    have hfmono : (frontier canonical n : ℝ) ≤ e := by
      dsimp [e]
      exact_mod_cast (frontier_monotone canonical w.index_lt.le)
    have hrate := logRate_mono_of_one_le_log hfpos hlogf hfmono
    have ha : max ((nonTickTop canonical n : ℝ)-(frontier canonical n : ℝ)) 0 ≤
        (delta/6)*logRate (frontier canonical n) := by
      simpa only [logRate,←mul_div_assoc] using hA n hnA
    have hyTop : (canonical.a n : ℝ) ≤ nonTickTop canonical n := by
      exact_mod_cast (nonTick_le_top canonical (le_refl n) (even_not_tick heven))
    have hfdown : (canonical.a n : ℝ)-(frontier canonical n : ℝ) ≤
        (delta/6)*logRate e := by
      have hmul := mul_le_mul_of_nonneg_left hrate (show (0:ℝ) ≤ delta/6 by positivity)
      have hmax := le_max_left ((nonTickTop canonical n : ℝ)-(frontier canonical n : ℝ)) 0
      linarith
    have hult : (u : ℝ) < (h : ℝ) := by exact_mod_cast w.successor_lt
    have hpost : delta/3*logRate e < (frontier canonical n : ℝ)-(u : ℝ) := by
      nlinarith only [hfdown,hymidreal,hult,hgap]
    have hubelow : u < frontier canonical n := by
      have : (u : ℝ) < (frontier canonical n : ℝ) := by
        have : 0 < delta/3*logRate e := by positivity
        linarith
      exact_mod_cast this
    obtain ⟨hucomp,hunottick,husmooth⟩ :=
      successor_ordinary w.index_ge hs hM hjpos w.value_eq hubelow
    have hufree : ¬ UsedBefore canonical.a (n+1) u := term_unused canonical (n+1)
    have huone : 1 < u := by
      have hup := canonical.positive (n+1)
      have hune : u ≠ 1 := by
        intro heq
        have := canonical.injective (heq.trans canonical.seed_zero.symm)
        omega
      omega

    have hu15 := HoleCounting.missing_composite_ge_fifteen canonical
      hn8 huone hucomp hubelow hufree
    have hue : u ≤ frontier canonical t := (lt_trans w.successor_lt hbelow).le
    have hrough : ∀ p : ℕ, p.Prime → p ∣ u → B < (p : ℝ) := by
      apply canonical_missing_composite_rough hn8 huone hucomp hubelow hufree hue
      exact hscale.trans_lt hpost
    have hshared : SharedPrime u (2*s*M*j) := by
      obtain ⟨p,hp,hpy,hpu⟩ := canonical.eligible (n+1) (by omega)
      refine ⟨p,hp,hpu,?_⟩
      simpa only [Nat.add_sub_cancel,w.value_eq] using hpy
    have hjreal : (2*s*M : ℕ)*(j : ℝ) < e := by
      dsimp [e]
      exact_mod_cast hyhi
    have hdreal : (0:ℝ) < (2*s*M : ℕ) := by exact_mod_cast hd
    have hjB : (j : ℝ) < B := by nlinarith
    have hsd : s ∣ u := partA_factor_forcing hs hshared hrough hB hM hjpos hMB hjB
    have hprime : (cofactor j).Prime := by
      apply partA_prime_cofactor (canonical.positive (n+1)) hucomp hs hsd hrough
        (by linarith : 0<B)
      have huereal : (u : ℝ) < e := by
        dsimp [e,u]
        exact_mod_cast (lt_of_lt_of_le w.successor_lt hbelow.le)
      exact huereal.trans hcube
    have heq : u=s*cofactor j := (Nat.mul_div_cancel' hsd).symm
    have hlocbound := (hloc e heXloc n hyhalf hyupper hysmooth husmooth).2
    have hlocal_lower := (abs_le.mp hlocbound).1
    have hwindow : e-(H₀+802)*logRate e < (u : ℝ) := by
      nlinarith only [hlocal_lower,hymidreal,hupper]
    exact ⟨w,hprime,heq,hwindow⟩
  refine ⟨index,cofactor,hw,?_⟩
  intro j hj k hk heq
  have wj := hw j hj
  have wk := hw k hk
  apply hsuccinj hj hk
  change canonical.a (index j+1)=canonical.a (index k+1)
  rw [wj.successor_eq,wk.successor_eq,heq]

end EKG.PartB

end

-- EKG.PartBWindow
section
namespace EKG.PartB

theorem window_gap_bound :
    ∃ H : ℝ, 0 < H ∧ ∀ delta : ℝ, 0 < delta → ∃ X : ℝ,
      ∀ eta : ℝ, 0 < eta → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t h s M : ℕ, ∀ B : ℝ,
      X ≤ (frontier canonical t : ℝ) →
      2 ≤ h → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      s.Prime → s ∣ h → 2 ≤ M → 3 < B → (M : ℝ) < B →
      delta*logRate (frontier canonical t) ≤ (frontier canonical t : ℝ)-(h : ℝ) →
      (frontier canonical t : ℝ)-(h : ℝ) ≤ 1604*logRate (frontier canonical t) →
      2*B*(13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+724 : ℕ) ≤
        delta/3*logRate (frontier canonical t) →
      (frontier canonical t : ℝ) ≤ (2*s*M : ℕ)*B →
      (frontier canonical t : ℝ) < B^3 →
      (frontier canonical t : ℝ)-(h : ℝ) ≤
        4*H*eta*(M : ℝ)*logRate (frontier canonical t) +
          4*(s : ℝ)*M*(C+2) := by
  classical
  obtain ⟨H,hH,hinjection⟩ := many_prime_successors
  refine ⟨H,hH,?_⟩
  intro delta hdelta
  obtain ⟨X,hinj⟩ := hinjection delta hdelta
  refine ⟨max 3 X,?_⟩
  intro eta heta
  obtain ⟨C,hC,hcapacity⟩ := PartA.prime_capacity_real_windows eta heta
  refine ⟨C,hC,?_⟩
  intro t h s M B hX hh hbelow hfree hs hsh hM hB hMB hgap hupper hscale hstride hcube
  let e : ℝ := frontier canonical t
  have he3 : 3 ≤ e := (le_max_left _ _).trans hX
  have heX : X ≤ e := (le_max_right _ _).trans hX
  have hL : 0 ≤ logRate e := logRate_nonneg (by linarith)
  have hsreal : (0:ℝ) < s := by exact_mod_cast hs.pos
  obtain ⟨index,cofactor,hw,hcofactor⟩ :=
    hinj t h s M B heX hh hbelow hfree hs hsh hM hB hMB
      hgap hupper hscale hstride hcube
  let F := (successorRungs t h s M).image cofactor
  have hcard : F.card=(successorRungs t h s M).card :=
    Finset.card_image_of_injOn hcofactor
  have hmembers : ∀ q ∈ F, q.Prime ∧
      (e-H*logRate e)/(s : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (e-H*logRate e)/(s : ℝ)+H*logRate e/(s : ℝ) := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have w := hw j hj
    have heq : (canonical.a (index j+1) : ℝ)=(s : ℝ)*(cofactor j : ℝ) := by
      exact_mod_cast w.successor_eq
    refine ⟨w.cofactor_prime,?_,?_⟩
    · apply (div_le_iff₀ hsreal).mpr
      nlinarith only [w.window_lower,heq]
    · have hu : (canonical.a (index j+1) : ℝ) ≤ e := by
        dsimp [e]
        exact_mod_cast (le_trans w.successor_lt.le hbelow.le)
      have hupperq : (cofactor j : ℝ) ≤ e/(s : ℝ) := by
        apply (le_div_iff₀ hsreal).mpr
        nlinarith only [hu,heq]
      have hid : (e-H*logRate e)/(s : ℝ)+H*logRate e/(s : ℝ)=e/(s : ℝ) := by ring
      rwa [hid]
  have hcap := hcapacity F ((e-H*logRate e)/(s : ℝ))
    (H*logRate e/(s : ℝ)) (by positivity) hmembers
  rw [hcard] at hcap
  have hcount : e-(h : ℝ) ≤ 4*(s : ℝ)*(M : ℝ)*
      (((successorRungs t h s M).card : ℝ)+2) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (successor_rungs_count (t:=t) (h:=h) hs.pos (by omega : 0<M))
  have hmulpos : (0:ℝ) ≤ 4*(s : ℝ)*M := by positivity
  calc
    e-(h : ℝ) ≤ 4*(s : ℝ)*(M : ℝ)*
        (((successorRungs t h s M).card : ℝ)+2) := hcount
    _ ≤ 4*(s : ℝ)*(M : ℝ)*(eta*(H*logRate e/(s : ℝ))+C+2) :=
      mul_le_mul_of_nonneg_left (by linarith) hmulpos
    _ = 4*H*eta*(M : ℝ)*logRate e+4*(s : ℝ)*M*(C+2) := by
      field_simp [ne_of_gt hsreal]
      <;> ring

end EKG.PartB

end

-- EKG.PartB
section
namespace EKG.PartB

open Real Filter Asymptotics

theorem canonical_missing_composite :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      ∀ h : ℕ, 2 ≤ h → ¬ h.Prime → h < frontier canonical u →
        ¬ UsedBefore canonical.a (u+1) h →
        (frontier canonical u : ℝ)-(h : ℝ) <
          delta*(frontier canonical u : ℝ)/Real.log (frontier canonical u) := by
  obtain ⟨H,hH,hwindow⟩ := window_gap_bound
  intro delta hdelta
  obtain ⟨M,hM,hparameters⟩ := eventually_hole_parameters delta hdelta
  obtain ⟨X,hwin⟩ := hwindow delta hdelta
  have hMpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  let eta : ℝ := delta/(16*H*M)
  have heta : 0<eta := by dsimp [eta]; positivity
  obtain ⟨C,hC,hcapacity⟩ := hwin eta heta
  let R : ℝ := 4*M*(C+2)
  have hR : 0<R := by dsimp [R]; positivity
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hsmall : ∀ᶠ e : ℝ in atTop,
      |Real.log e| ≤ (delta/(4*R))*Real.sqrt e := by
    have h := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).bound
      (by positivity : 0<delta/(4*R))
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with e he he0
    simpa only [Real.norm_eq_abs,←Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg e)] using he
  have heventual : ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      2 ≤ h → ¬ h.Prime → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      (frontier canonical t : ℝ)-(h : ℝ) < delta*logRate (frontier canonical t) := by
    filter_upwards [hparameters,hf.eventually (eventually_ge_atTop X),
      hf.eventually (eventually_gt_atTop (3:ℝ)),hf.eventually hsmall]
      with t hparams hX he3 hlogsmall
    intro h hh hnp hbelow hfree
    let e : ℝ := frontier canonical t
    let B : ℝ := delta/(6*802)*Real.sqrt e
    have he : 0<e := by dsimp [e]; linarith
    have helog : 0<Real.log e := Real.log_pos (by dsimp [e]; linarith)
    have hL : 0<logRate e := div_pos he helog
    by_contra hno
    have hgap : delta*logRate e ≤ e-(h : ℝ) := le_of_not_gt hno
    have p := hparams h hh hnp hbelow hfree hgap
    have hbound := hcapacity t h h.minFac M B hX hh hbelow hfree
      p.factor_prime p.factor_dvd hM p.scale_large p.multiplier_lt hgap
      p.gap_upper p.rough_scale p.stride p.cube
    have hssq : (h.minFac : ℝ)^2 ≤ (h : ℝ) := by exact_mod_cast p.factor_sq
    have hhe : (h : ℝ) ≤ e := by dsimp [e]; exact_mod_cast hbelow.le
    have hs0 : (0:ℝ) ≤ h.minFac := by positivity
    have hroot0 : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
    have hroot2 : (Real.sqrt e)^2=e := Real.sq_sqrt he.le
    have hsbound : (h.minFac : ℝ) ≤ Real.sqrt e := by nlinarith
    have herr : 4*(h.minFac : ℝ)*M*(C+2) ≤ R*Real.sqrt e := by
      have hm := mul_le_mul_of_nonneg_right hsbound
        (show (0:ℝ) ≤ 4*M*(C+2) by positivity)
      dsimp [R]
      nlinarith only [hm]
    have hfirst : 4*H*eta*(M : ℝ)*logRate e=delta/4*logRate e := by
      dsimp [eta]
      field_simp [ne_of_gt hH,ne_of_gt hMpos]
      <;> ring
    have hlog : Real.log e ≤ delta/(4*R)*Real.sqrt e :=
      (le_abs_self _).trans hlogsmall
    have hlog' : Real.log e*(4*R) ≤ delta*Real.sqrt e := by
      apply (le_div_iff₀ (show 0<4*R by positivity)).mp
      simpa only [div_mul_eq_mul_div] using hlog
    have hlogmul := mul_le_mul_of_nonneg_right hlog' hroot0
    have herror : R*Real.sqrt e ≤ delta/4*logRate e := by
      change R*Real.sqrt e ≤ delta/4*(e/Real.log e)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ helog).mpr
      have hdsq : delta*(Real.sqrt e)^2=delta*e := by rw [hroot2]
      nlinarith only [hlogmul,hdsq]
    change e-(h : ℝ) ≤ 4*H*eta*(M : ℝ)*logRate e+
      4*(h.minFac : ℝ)*M*(C+2) at hbound
    rw [hfirst] at hbound
    have hpositive : 0<delta*logRate e := mul_pos hdelta hL
    linarith
  obtain ⟨u0,hu0⟩ := eventually_atTop.mp heventual
  refine ⟨u0,?_⟩
  intro u hu h hh hnp hbelow hfree
  simpa only [logRate,←mul_div_assoc] using hu0 u hu h hh hnp hbelow hfree

end EKG.PartB

end

namespace OMA.S_oeis_a152458

open EKG

-- Relate the reversed list in the statement to the zero-based greedy sequence.
private theorem history (n : ℕ) :
    ekg (n + 1) = canonical.a n ∧
    ∀ m, m ∈ terms (n + 1) ↔ UsedBefore canonical.a (n + 1) m := by
  induction n with
  | zero =>
    constructor
    · simpa [ekg, terms] using canonical.seed_zero.symm
    · intro m
      simp [terms, UsedBefore, Nat.lt_one_iff, canonical.seed_zero, eq_comm]
  | succ n ih =>
    have extend (he : ekg (n+2) = canonical.a (n+1)) :
        ∀ m, m ∈ terms (n+2) ↔ UsedBefore canonical.a (n+2) m := by
      have hc : terms (n+2) = ekg (n+2) :: terms (n+1) := by
        cases n <;> simp [ekg, terms]
      intro m
      rw [hc, he, List.mem_cons, ih.2]
      constructor
      · rintro (rfl | ⟨i, hi, h⟩)
        · exact ⟨n+1, by omega, rfl⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact Or.inr ⟨i, h, rfl⟩
        · exact Or.inl (congrArg canonical.a h)
    suffices he : ekg (n+2) = canonical.a (n+1) from ⟨he, extend he⟩
    cases n with
    | zero => simpa [ekg, terms] using canonical.seed_one.symm
    | succ j =>
      let S := {m : ℕ | 0 < m ∧ m ∉ terms (j+2) ∧ 1 < Nat.gcd m (ekg (j+2))}
      have spec (m : ℕ) : m ∈ S ↔ 0 < m ∧ ¬ UsedBefore canonical.a (j+2) m ∧
          SharedPrime (canonical.a (j+1)) m := by
        simp only [S, Set.mem_ofPred_eq, ih.1, ih.2, Nat.gcd_comm m,
          sharedPrime_iff_gcd (canonical.positive (j+1))]
      have hm : canonical.a (j+2) ∈ S := by
        refine (spec _).2 ⟨canonical.positive _, ?_, canonical.eligible (j+2) (by omega)⟩
        rintro ⟨i, hi, h⟩
        exact hi.ne (canonical.injective h)
      have he : ekg (j+3) = sInf S := by rw [ekg, terms]; rfl
      rw [he]
      refine le_antisymm (Nat.sInf_le hm) ?_
      obtain ⟨hp,hu,hs⟩ := (spec _).1 (Nat.sInf_mem (Set.nonempty_of_mem hm))
      exact canonical.minimal (j+2) (by omega) _ hp hu hs

theorem ekg_eq_canonical {k : ℕ} (hk : 1 ≤ k) : ekg k = CanonicalEndpoint.a k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (history n).1

end OMA.S_oeis_a152458

-- Chebyshev's factorial ratio, with the period 30 chosen so its
-- coefficients are 0 or 1 and its first five coefficients are 1.
namespace EKG.PrimeGap
open Real Finset Filter Asymptotics Chebyshev
open ArithmeticFunction hiding log id
noncomputable section

def F (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n

def C (x : ℝ) := F x - F (x/2) - F (x/3) - F (x/5) + F (x/30)

theorem expandF (x : ℝ) (k : ℕ) :
    F (x/k) = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ((⌊x⌋₊ / d / k : ℕ) : ℝ) := by
  unfold F
  rw [Nat.floor_div_natCast]
  let N := ⌊x⌋₊
  have h (n : ℕ) (hn : n ∈ Ioc 0 (N/k)) :
      Real.log n = ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d else 0 := by
    obtain ⟨hn0, hn'⟩ := mem_Ioc.mp hn
    rw [← sum_filter, ← vonMangoldt_sum]
    congr 1
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hn0,
        (Nat.le_of_dvd hn0 hd.1).trans (hn'.trans (Nat.div_le_self _ _))⟩, hd.1⟩
    · exact fun hd => ⟨hd.2, hn0.ne'⟩
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d, mul_comm]

def w (n : ℕ) : ℝ :=
  n - ((n/2 : ℕ) : ℝ) - ((n/3 : ℕ) : ℝ) - ((n/5 : ℕ) : ℝ) + ((n/30 : ℕ) : ℝ)

theorem weights (n : ℕ) : w n ≤ 1 ∧ 0 ≤ w n ∧ (0 < n → n < 6 → w n = 1) := by
  have base : ∀ i : Fin 30, i.val + i.val/30 ≤ 1+i.val/2+i.val/3+i.val/5 ∧
      i.val/2+i.val/3+i.val/5 ≤ i.val+i.val/30 := by decide
  have hn := base ⟨n%30, by omega⟩
  change n%30 + n%30/30 ≤ 1+n%30/2+n%30/3+n%30/5 ∧
      n%30/2+n%30/3+n%30/5 ≤ n%30+n%30/30 at hn
  have h1 : n+n/30 ≤ 1+n/2+n/3+n/5 := by omega
  have h2 : n/2+n/3+n/5 ≤ n+n/30 := by omega
  have ha := (Nat.cast_le (α := ℝ)).mpr h1
  have hb := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at ha hb
  unfold w
  refine ⟨by linarith, by linarith, ?_⟩
  intro hpos hlt
  interval_cases n <;> norm_num

theorem sandwich (x : ℝ) : C x ≤ ψ x ∧ ψ x ≤ C x + ψ (x/6) := by
  have hc : C x = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * w (⌊x⌋₊ / d) := by
    have h := expandF x 1
    simp only [Nat.cast_one, div_one, Nat.div_one] at h
    have h2 := expandF x 2
    have h3 := expandF x 3
    have h5 := expandF x 5
    have h30 := expandF x 30
    simp only [Nat.cast_ofNat] at h2 h3 h5 h30
    rw [C, h, h2, h3, h5, h30]
    simp only [w, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hc, psi, psi, Nat.floor_div_ofNat]
  have he : Ioc 0 (⌊x⌋₊/6) = (Ioc 0 ⌊x⌋₊).filter (· ≤ ⌊x⌋₊/6) := by
    ext i
    simp only [mem_filter, mem_Ioc]
    omega
  rw [he, sum_filter, ← sum_add_distrib]
  constructor
  · exact sum_le_sum fun d _ => mul_le_of_le_one_right vonMangoldt_nonneg (weights _).1
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd0, hdn⟩ := mem_Ioc.mp hd
    split
    · exact le_add_of_nonneg_left (mul_nonneg vonMangoldt_nonneg (weights _).2.1)
    · rename_i h
      have hlt : ⌊x⌋₊ / d < 6 := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
      rw [(weights _).2.2 (Nat.div_pos hdn hd0) hlt, mul_one, add_zero]

-- Bound the rounding error in log(floor(x)!) by logarithms.
def L (x : ℝ) := x * log x - x

theorem tangent (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    L a - L b ≤ (a-b)*log a := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rw [log_div ha.ne' hb.ne', mul_sub b (a / b), mul_div_cancel₀ _ hb.ne'] at h
  unfold L
  linarith

theorem f_nat (n : ℕ) (hn : 1 ≤ n) :
    L n + 1 ≤ F n ∧ F n ≤ L n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [L, F]
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he : F ↑(n+1 : ℕ) = F n + log ↑(n+1 : ℕ) := by
      simp only [F, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le n)]
    rw [he, Nat.cast_add, Nat.cast_one]
    have h := tangent (n+1) n (by positivity) hn'
    have g := tangent n (n+1) hn' (by positivity)
    constructor <;> linarith [ih.1, ih.2]

theorem f_real (x : ℝ) (hx : 1 ≤ x) :
    L x - log x ≤ F x ∧ F x ≤ L x + 1 + log x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have he : F x = F n := by simp only [F, Nat.floor_natCast, n]
  rw [he]
  have a := tangent x n (by linarith) hn0
  have b := tangent n x hn0 (by linarith)
  have a' := mul_le_mul_of_nonneg_right (show x - n ≤ 1 by linarith) (log_nonneg hx)
  have b' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnle) (log_nonneg hn')
  obtain ⟨hl, hu⟩ := f_nat n hn
  constructor <;> linarith [log_le_log hn0 hnle]

theorem ratio_est : ∀ᶠ x : ℝ in atTop, 0.918*x ≤ C x ∧ C x ≤ 0.926*x := by
  filter_upwards [eventually_ge_atTop (10000 : ℝ),
    Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/2000 by norm_num)] with x hx h
  have hx0 : 0 < x := by linarith
  have hl : log x ≤ 1/2000 * x := by
    simpa only [id, Real.norm_eq_abs, abs_of_pos hx0, abs_of_pos (log_pos (show 1 < x by linarith))] using h
  have ha (k : ℝ) (ha : 1 ≤ k) (hb : k ≤ 30) :
      L (x/k) - x/2000 ≤ F (x/k) ∧ F (x/k) ≤ L (x/k) + 1 + x/2000 := by
    have hk : 0 < k := by linarith
    have h1 : 1 ≤ x/k := (le_div_iff₀ hk).mpr (by linarith)
    have h2 := log_le_log (div_pos hx0 hk) (div_le_self hx0.le ha)
    obtain ⟨a,b⟩ := f_real _ h1
    constructor <;> linarith
  have h1 := ha 1 le_rfl (by norm_num)
  rw [div_one] at h1
  have h2 := ha 2 (by norm_num) (by norm_num)
  have h3 := ha 3 (by norm_num) (by norm_num)
  have h5 := ha 5 (by norm_num) (by norm_num)
  have h30 := ha 30 (by norm_num) le_rfl
  let c := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30
  have hc : 0.921 < c ∧ c < 0.922 := by
    unfold c
    rw [show (30:ℝ) = 2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    constructor <;> linarith only [log_two_lt_d9, log_two_gt_d9, log_three_lt_d9,
      log_three_gt_d9, log_five_lt_d9, log_five_gt_d9]
  have he : L x - L (x/2) - L (x/3) - L (x/5) + L (x/30) = c*x := by
    unfold L c
    rw [log_div hx0.ne' (by norm_num : (2:ℝ) ≠ 0), log_div hx0.ne' (by norm_num : (3:ℝ) ≠ 0),
      log_div hx0.ne' (by norm_num : (5:ℝ) ≠ 0), log_div hx0.ne' (by norm_num : (30:ℝ) ≠ 0)]
    ring
  unfold C
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,h30.1,h30.2,
    hx, he, mul_lt_mul_of_pos_right hc.1 hx0, mul_lt_mul_of_pos_right hc.2 hx0]

lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem coarse_psi : ∀ᶠ x : ℝ in atTop, ψ x ≤ 1.4*x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    isLittleO_sqrt_mul_log.bound (show (0:ℝ) < 0.005 by norm_num)] with x hx h
  have h0 : 0 < x := by linarith
  have hl : log 4 ≤ 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  have h1 : √x * log x ≤ 0.005 * x :=
    (le_norm_self _).trans (by simpa only [id, Real.norm_eq_abs, abs_of_pos h0] using h)
  linarith [psi_le hx.le, mul_le_mul_of_nonneg_right hl h0.le]

theorem prime_bounds : ∀ᶠ x : ℝ in atTop,
    0.918 * (x / log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 1.17 * (x / log x) := by
  have ht : Tendsto (fun x : ℝ => x / 6) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ), ratio_est, ht.eventually coarse_psi,
    integral_theta_div_log_sq_isLittleO.bound (show (0:ℝ) < 0.01 by norm_num)] with x hx hr hs hi
  have hl := Real.log_pos (show 1 < x by linarith)
  obtain ⟨ha,hb⟩ := sandwich x
  constructor
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hl).mpr ((hr.1.trans ha).trans (psi_le_primeCounting_mul_log' x))
  · have hp : θ x ≤ 1.16 * x := by
      change ψ (x/6) ≤ 1.4*(x/6) at hs
      linarith only [theta_le_psi x, hb, hr.2, hs, hx]
    have he : θ x / log x ≤ 1.16 * (x / log x) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hp hl.le
    rw [primeCounting_eq_theta_div_log_add_integral hx]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ x / log x from div_nonneg (by linarith) hl.le)] at hi
    linarith [le_abs_self (∫ t in 2..x, θ t / (t * log t ^ 2))]

theorem prime_gap : ∀ᶠ n : ℕ in atTop, 0.03 * (n / log n : ℝ) ≤
    (Nat.primeCounting n : ℝ) - 2 * Nat.primeCounting (n/2) + Nat.primeCounting (n/3) := by
  have h2 : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h3 : Tendsto (fun x : ℝ => x / 3) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h : ∀ᶠ x : ℝ in atTop, 0.03 * (x / log x) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) - 2 * Nat.primeCounting ⌊x/2⌋₊ + Nat.primeCounting ⌊x/3⌋₊ := by
    filter_upwards [prime_bounds, h2.eventually prime_bounds, h3.eventually prime_bounds,
      eventually_gt_atTop (3:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 100)]
      with x h1 h2' h3' hx hlog
    have hx0 : 0 < x := by linarith
    have hx1 := log_pos (show 1 < x by linarith)
    have hhalf : x/2 / log (x/2) ≤ 0.51 * (x / log x) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (log_pos (by linarith : 1 < x/2)) hx1,
        log_div hx0.ne' (by norm_num : (2:ℝ) ≠ 0)]
      have ht : log x / 2 ≤ 0.51 * (log x - log 2) := by linarith [log_two_lt_d9]
      linarith only [mul_le_mul_of_nonneg_left ht hx0.le]
    have hthird : x / log x / 3 ≤ x/3 / log (x/3) := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_left (by positivity) (log_pos (by linarith))
        (log_le_log (by positivity) (by linarith))
    linarith only [h1.1,h2'.2,h3'.1,hhalf,hthird,div_pos hx0 hx1]
  simpa only [Nat.floor_natCast, Nat.floor_div_ofNat] using
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually h

end
end EKG.PrimeGap

namespace EKG
open Filter CanonicalCounting CanonicalEndpoint

-- The least unused even number is eventually ahead of time by
-- enough to rule out even the exceptional missing composites.
theorem frontier_gap : ∀ᶠ t : ℕ in atTop,
    1 + 0.01 * logRate (frontier canonical t) ≤
      (frontier canonical t : ℝ) - ((t+1 : ℕ) : ℝ) := by
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  filter_upwards [eventually_ge_atTop (8 : ℕ),
    (frontier_tendsto_atTop canonical).eventually PrimeGap.prime_gap,
    (endpoint_logRate_tendsto.comp hf).eventually (eventually_ge_atTop 100),
    canonical_counting_remainder_littleO.bound (show (0:ℝ) < 0.01 by norm_num)]
    with t ht hp hL hr
  change 100 ≤ logRate (frontier canonical t) at hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ logRate (frontier canonical t))] at hr
  have hc : (e t : ℝ) - ((t+1 : ℕ) : ℝ) =
      (Nat.primeCounting (e t) : ℝ) - 2 * (Nat.primeCounting (e t / 2) : ℝ) +
      (Nat.primeCounting (e t / 3) : ℝ) + (H t : ℝ) - (K t : ℝ) -
      (O t : ℝ) + (correction t : ℝ) := by
    exact_mod_cast exact_integer_clock t ht
  unfold e at hc
  change 0.03 * logRate (frontier canonical t) ≤ _ at hp
  linarith only [hc, hp, hL, (abs_le.mp hr).1]

-- A prime fixed point would double under smoothing, contradicting
-- the first-order estimate. A composite would be a still-unused hole.
theorem eventually_moved : ∀ᶠ t : ℕ in atTop, canonical.a (t+1) ≠ t+2 := by
  obtain ⟨C, hC, N, hN⟩ := smoothed_rate canonical
  obtain ⟨M, hM⟩ := PartB.canonical_missing_composite 0.01 (by norm_num)
  have ht : Tendsto (fun t : ℕ => ((t+2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  filter_upwards [eventually_ge_atTop (M+N), frontier_gap,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop C),
    hf.eventually (eventually_gt_atTop (1:ℝ))] with t ht' hg hl he
  intro eq
  by_cases hp : (t+2).Prime
  · have h := hN (t+1) (by omega)
    rw [eq, smoothValue_of_prime hp, Nat.cast_mul, Nat.cast_ofNat] at h
    change C < Real.log ((t+2 : ℕ) : ℝ) at hl
    have hsmall : C * logRate ((t+2 : ℕ) : ℝ) < ((t+2 : ℕ) : ℝ) := by
      rw [logRate, ← mul_div_assoc, div_lt_iff₀ (hC.trans hl), mul_comm C]
      exact mul_lt_mul_of_pos_left hl (by positivity)
    linarith only [hsmall, (abs_le.mp h).2]
  · have hpos : 0 < logRate (frontier canonical t) :=
      div_pos (by linarith) (Real.log_pos he)
    have hlt : t+2 < frontier canonical t := by
      have h : ((t+2 : ℕ) : ℝ) < frontier canonical t := by
        push_cast at hg ⊢
        linarith
      exact_mod_cast h
    have hu : ¬ UsedBefore canonical.a (t+1) (t+2) := by
      rw [← eq]
      exact term_unused canonical _
    have hh := hM t (by omega) (t+2) (by omega) hp hlt hu
    rw [mul_div_assoc] at hh
    unfold logRate at hg
    push_cast at hg hh
    linarith only [hg, hh]

end EKG

theorem OMA.solution : type_of% @OMA.S_oeis_a152458.main := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp EKG.eventually_moved
  apply (Set.finite_lt_nat (N+2)).subset
  intro k hk
  change k < N+2
  by_contra h
  obtain ⟨t, rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
  apply hN t (by omega)
  exact (OMA.S_oeis_a152458.ekg_eq_canonical hk.1).symm.trans hk.2
