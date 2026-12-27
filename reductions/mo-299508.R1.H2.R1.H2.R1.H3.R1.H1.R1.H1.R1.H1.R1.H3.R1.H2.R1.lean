import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

open Filter
open scoped Topology

private noncomputable def scale (k m : ℕ) : ℝ :=
  (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))

private noncomputable def height (k m : ℕ) : ℕ := ⌊scale k m⌋₊

private noncomputable def modulus (m : ℕ) : ℕ := max 1 ⌊Real.log (m : ℝ)⌋₊

private noncomputable def frequency (k m : ℕ) : ℕ :=
  max 1 ⌊scale k m / Real.log (m : ℝ) ^ 3⌋₊

private noncomputable def cofactor (k m p : ℕ) : ℕ := (m + height k m) / p ^ 2

private def core (k m : ℕ) : Set ℕ :=
  let M := scale k m
  let h := height k m
  let L := Real.log (m : ℝ)
  let P := ⌊2 * M * Real.sqrt L⌋₊
  let Q := ⌊M / L⌋₊
  let B := ⌊M * L / Real.sqrt (Real.sqrt L)⌋₊
  let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
  let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
  {p : ℕ | (p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧
    (m - 1) / p ^ 2 < cofactor k m p ∧ P < p ∧ Q < cofactor k m p ∧
    ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
      (2 * uv.1 * p + uv.2 * cofactor k m p - Nat.sqrt h) ^ 3 ≤
        27 * (uv.1 ^ 2 * uv.2 * m))) ∧ B < p}

private noncomputable def gapProduct (k m p p' : ℕ) : ℕ :=
  (p' - p) * (cofactor k m p - cofactor k m p')

private def shift (k m p p' j : ℕ) : Prop :=
  0 < j ∧ modulus m * j ≤ height k m ∧
    cofactor k m p' * p' ^ 2 = cofactor k m p * p ^ 2 + modulus m * j

private def pairData (k m p p' : ℕ) : Prop :=
  let h := height k m
  let q := cofactor k m
  let w := modulus m
  let N := h / w ^ 2
  let D := Nat.sqrt (N / w ^ 2)
  (p ∈ core k m ∧ p' ∈ core k m ∧
      ((p < p' ∧ (p' - p) * frequency k m < p') ∧
        q p' < q p ∧ ¬ p ∣ q p' ∧ ¬ p' ∣ q p) ∧
      (∃ j : ℕ, shift k m p p' j)) ∧
    N < gapProduct k m p p' ∧ D < p' - p

private noncomputable def primeCutoff (k m : ℕ) : ℝ :=
  let L := Real.log (m : ℝ)
  scale k m * L / Real.log L

private def pair (k m p p' : ℕ) : Prop :=
  ⌊primeCutoff k m⌋₊ < p ∧ pairData k m p p'

private def strongPair (k m p p' : ℕ) : Prop :=
  let q := cofactor k m
  let d := p' - p
  let e := q p - q p'
  pair k m p p' ∧ 2 * q p' * d ≤ e * p ∧
    p ^ 2 ≤ q p' * d ^ 3 ∧ m ^ 2 ≤ (d * e) ^ 9

private def shiftFiber (k m j : ℕ) : Set ℕ :=
  {p | ∃ p', pair k m p p' ∧ shift k m p p' j}

private def commonShift (k m p p' : ℕ) : Prop :=
  ∃ j, shift k m p p' j ∧ Nat.sqrt (modulus m) < (shiftFiber k m j).ncard


private noncomputable def cutoff (k m : ℕ) : ℝ :=
  scale k m * Real.log (m : ℝ) / Real.sqrt (Real.log (Real.log (m : ℝ)))

private def midpoint (h p d a e x t : ℕ) : Prop :=
  0 < t ∧ (2 * p - d) * e + t = 4 * d * a ∧
    t * p ^ 2 = a * d ^ 3 + (2 * p - d) * x ∧ x ≤ h

private def witness (k m p p' j t : ℕ) : Prop :=
  strongPair k m p p' ∧ commonShift k m p p' ∧ shift k m p p' j ∧
    (p' - p) ^ 2 ≤ height k m ∧
    p ^ 8 ≤ (m + height k m) ^ 2 * height k m ^ 3 ∧
    midpoint (height k m) p (p' - p) (cofactor k m p')
      (cofactor k m p - cofactor k m p') (modulus m * j) t

private def lowerSet (k m : ℕ) : Set ℕ :=
  {p | ⌊cutoff k m⌋₊ < p ∧ p ^ 4 ≤ (m + height k m) * height k m ∧
    ∃ p' j t, witness k m p p' j t}

-- Count small midpoint coefficients uniformly in the prime and cofactor.
private def coefficientLimit (h w s d : ℕ) : ℕ :=
  d ^ 2 / ((Nat.sqrt h + 2) * s) + w

private def slots (h w s : ℕ) : ℕ := 5 * Nat.sqrt h / s + 4 * w ^ 5 + w

private def coefficientSet (N h w D s : ℕ) : Set ℕ :=
  {p | h < p ∧ ∃ d t e x : ℕ,
    0 < d ∧ d ≤ D ∧ d ^ 2 ≤ h ∧ h < d ^ 2 * w ^ 4 ∧
    0 < t ∧ t ≤ coefficientLimit h w s d ∧ 0 < e ∧ x ≤ h ∧
    (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2) ∧
    t * (2 * p + d) = d ^ 2 * e + 4 * x}

private def smallSet (N h w : ℕ) : Set ℕ :=
  coefficientSet N h w (Nat.sqrt h) w ∪
    coefficientSet N h w (Nat.sqrt h / (2 * w)) 1

private def largeCoefficientSet (k m : ℕ) : Set ℕ :=
  {p | ⌊cutoff k m⌋₊ < p ∧ p ^ 4 ≤ (m + height k m) * height k m ∧
    ∃ p' j t, witness k m p p' j t ∧
      coefficientLimit (height k m) (modulus m) (modulus m) (p' - p) < t ∧
      (t - 1) * p ^ 4 < (m + height k m) * (p' - p) ^ 3}

-- Separate the large coefficients by the size of the curvature term N divided by p to the fourth power.
private def highCurvature (k m : ℕ) : Set ℕ :=
  {p ∈ largeCoefficientSet k m |
    p ^ 4 * modulus m ≤ (m + height k m) * height k m}

private def nearUpperBound (k m : ℕ) : Set ℕ :=
  {p | ⌊cutoff k m⌋₊ < p ∧
    (m + height k m) * height k m < p ^ 4 * modulus m ∧
    p ^ 4 ≤ (m + height k m) * height k m ∧
    ∃ p' j t, witness k m p p' j t ∧
      coefficientLimit (height k m) (modulus m) (modulus m) (p' - p) < t ∧
      Nat.sqrt (height k m) < (p' - p) * (2 * modulus m) ∧
      (t - 1) * height k m < (p' - p) ^ 3 * modulus m ∧
      ((p' - p) / 2) ∣ (cofactor k m p - cofactor k m p') * (modulus m * j) + (t / 2) ^ 2}

def H1 : Prop :=
  ∀ N h w D s : ℕ, 0 < s → (coefficientSet N h w D s).ncard ≤ D * slots h w s

def H2 : Prop := ∀ k : ℕ, 6 ≤ k →
  Tendsto (fun m : ℕ => ((highCurvature k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

def H3 : Prop := ∀ k : ℕ, 6 ≤ k →
  Tendsto (fun m : ℕ => ((nearUpperBound k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

section ReductionLemmas

private lemma midpoint_linear {h p d a e x t : ℕ} (hp : 0 < p)
    (hd : d ≤ p) (hc : midpoint h p d a e x t) :
    t * (2 * p + d) = d ^ 2 * e + 4 * x := by
  obtain ⟨_, ht, he, _⟩ := hc
  let b := 2 * p - d
  have hb : b + d = 2 * p := Nat.sub_add_cancel (by omega)
  have hpoly : b * (2 * p + d) + d ^ 2 = 4 * p ^ 2 := by
    have h := congrArg (fun n : ℕ => n * (2 * p + d)) hb
    nlinarith only [h]
  have hg : b * e + t = 4 * d * a := ht
  have ht' : (b * e + t) * d ^ 2 = (4 * d * a) * d ^ 2 :=
    congrArg (fun n : ℕ => n * d ^ 2) hg
  change t * p ^ 2 = a * d ^ 3 + b * x at he
  have he' : 4 * (t * p ^ 2) = 4 * (a * d ^ 3 + b * x) :=
    congrArg (fun n : ℕ => 4 * n) he
  have hpoly' := congrArg (fun n : ℕ => t * n) hpoly
  have hcancel : 0 < b := by omega
  apply Nat.mul_left_cancel hcancel
  nlinarith only [ht', he', hpoly']

private lemma midpoint_congruence {h p d a e x t : ℕ}
    (hp : 0 < p) (hdp : d ≤ p) (hd : d % 2 = 0) (hm : midpoint h p d a e x t) :
    d / 2 ∣ e * x + (t / 2) ^ 2 := by
  let r := d / 2
  let b := t / 2
  have hr : 2 * r = d := by omega
  have hdiff : 2 * (p - r) = 2 * p - d := by omega
  have hadd : 2 * (p + r) = 2 * p + d := by omega
  have hfirst := hm.2.1
  have hsecond := midpoint_linear hp hdp hm
  rw [← hdiff] at hfirst
  rw [← hadd, ← hr] at hsecond
  have hfirst' : 2 * ((p - r) * e) + t = 2 * (2 * d * a) := by
    convert hfirst using 1 <;> ring
  have hb : 2 * b = t := by omega
  rw [← hb, ← hr, show 2 * (2 * r) = 4 * r by ring] at hfirst'
  rw [← hb] at hsecond
  have hlin : (p - r) * e + b = 4 * r * a := by omega
  have hquad : b * (p + r) = r ^ 2 * e + x := by
    have heq : 4 * (b * (p + r)) = 4 * (r ^ 2 * e + x) := by
      convert hsecond using 1 <;> ring
    omega
  have hsum : p + r = (p - r) + 2 * r := by omega
  have heq : e * x + b ^ 2 + r * (r * e ^ 2) = r * (b * (4 * a + 2 * e)) := by
    have h1 := congrArg (fun z : ℕ => b * z) hlin
    have h2 := congrArg (fun z : ℕ => e * z) hquad
    have h3 := congrArg (fun z : ℕ => e * b * z) hsum
    nlinarith only [h1, h2, h3]
  have hdiv : r ∣ e * x + b ^ 2 + r * (r * e ^ 2) := ⟨_, heq⟩
  exact (Nat.dvd_add_iff_left (dvd_mul_right r (r * e ^ 2))).2 hdiv

private lemma modulus_pos (m : ℕ) : 0 < modulus m :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private lemma coefficient_bound {N h p d a e x t : ℕ}
    (hp : 2 * h < p) (ha : a * p ^ 2 ≤ N) (hm : midpoint h p d a e x t) :
    (t - 1) * p ^ 4 < N * d ^ 3 := by
  obtain ⟨ht, _, heq, hx⟩ := hm
  have hp0 : 0 < p := by omega
  have htail : (2 * p - d) * x < p ^ 2 := by
    calc
      _ ≤ (2 * p) * h := Nat.mul_le_mul (Nat.sub_le ..) hx
      _ = (2 * h) * p := by ring
      _ < p ^ 2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hp hp0
  have ht' := congrArg (fun z : ℕ => z * p ^ 2) (show t - 1 + 1 = t by omega)
  rw [Nat.add_mul, one_mul] at ht'
  have hsmall : (t - 1) * p ^ 2 < a * d ^ 3 := by omega
  calc
    _ = ((t - 1) * p ^ 2) * p ^ 2 := by ring
    _ < (a * d ^ 3) * p ^ 2 := Nat.mul_lt_mul_of_pos_right hsmall (pow_pos hp0 2)
    _ = (a * p ^ 2) * d ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ha

private lemma cover {k m : ℕ} (hl : 1 ≤ Real.log (m : ℝ)) :
    lowerSet k m ⊆ (smallSet (m + height k m) (height k m) (modulus m) ∪
      highCurvature k m) ∪ nearUpperBound k m := by
  rintro p ⟨hpCut, hpPow, p', j, t, hw⟩
  let h := height k m
  let w := modulus m
  let q := cofactor k m
  let d := p' - p
  have hpCore : p ∈ core k m := hw.1.1.2.1.1
  have hhp : h < p := hpCore.1.2.1
  have hlt : p < p' := hw.1.1.2.1.2.2.1.1.1
  have hq : q p' < q p := hw.1.1.2.1.2.2.1.2.1
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hd2 : d ^ 2 ≤ h := hw.2.2.2.1
  have hdle : d ≤ p := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (hd2.trans hhp.le)
  have hmin : Nat.sqrt (h / w ^ 2 / w ^ 2) < d := hw.1.1.2.2.2
  have hw2 : 0 < w ^ 2 := pow_pos (modulus_pos m) 2
  have ha := (Nat.div_lt_iff_lt_mul hw2).1 (Nat.sqrt_lt'.1 hmin)
  have hb := (Nat.div_lt_iff_lt_mul hw2).1 ha
  have hgap : h < d ^ 2 * w ^ 4 := by convert hb using 1; ring
  have hmid : midpoint h p d (q p') (q p - q p') (w * j) t := hw.2.2.2.2.2
  have hfirst : (2 * p - d) * (q p - q p') + t = 4 * d * ((m + h) / (p + d) ^ 2) := by
    have hsum : p + d = p' := Nat.add_sub_of_le hlt.le
    rw [hsum]
    exact hmid.2.1
  have hsecond := midpoint_linear (by omega) hdle hmid
  by_cases ht : t ≤ coefficientLimit h w w d
  · left
    left
    left
    exact ⟨hhp, d, t, q p - q p', w * j, hd, Nat.le_sqrt'.2 hd2, hd2, hgap, hmid.1, ht,
      Nat.sub_pos_of_lt hq, hmid.2.2.2, hfirst, hsecond⟩
  · have hM : 0 ≤ scale k m := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hfloor : 2 * h ≤ ⌊2 * scale k m * Real.sqrt (Real.log (m : ℝ))⌋₊ := by
      apply Nat.le_floor
      push_cast
      calc
        _ ≤ 2 * scale k m :=
          mul_le_mul_of_nonneg_left (Nat.floor_le hM) (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hl)
    have hhp2 := hfloor.trans_lt hpCore.1.2.2.2.2.1
    have ha : q p' * p ^ 2 ≤ m + h :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 2)).trans (Nat.div_mul_le_self _ _)
    have hcoef := coefficient_bound hhp2 ha hmid
    by_cases hb : p ^ 4 * w ≤ (m + h) * h
    · exact Or.inl (Or.inr ⟨⟨hpCut, hpPow, p', j, t, hw, lt_of_not_ge ht, hcoef⟩, hb⟩)
    · have hnear : (t - 1) * h < d ^ 3 * w := by
        have hprod : ((t - 1) * h) * (m + h) < (d ^ 3 * w) * (m + h) := by
          calc
            _ = (t - 1) * ((m + h) * h) := by ring
            _ ≤ (t - 1) * (p ^ 4 * w) := Nat.mul_le_mul_left _ (le_of_lt (lt_of_not_ge hb))
            _ = ((t - 1) * p ^ 4) * w := by ring
            _ < ((m + h) * d ^ 3) * w := Nat.mul_lt_mul_of_pos_right hcoef (modulus_pos m)
            _ = _ := by ring
        exact Nat.lt_of_mul_lt_mul_right hprod
      let R := Nat.sqrt h
      by_cases hdShort : d * (2 * w) ≤ R
      · left
        left
        right
        have hw := modulus_pos m
        have hR : 2 ≤ R := by
          have hmul : 2 * w ≤ d * (2 * w) := Nat.le_mul_of_pos_left _ hd
          omega
        have hscale : (d * w) * (R + 2) ≤ h := by
          calc
            _ ≤ (d * w) * (2 * R) := Nat.mul_le_mul_left _ (by omega)
            _ = (d * (2 * w)) * R := by ring
            _ ≤ R * R := Nat.mul_le_mul_right _ hdShort
            _ ≤ h := Nat.sqrt_le h
        have hprod : ((t - 1) * (R + 2)) * (d * w) < d ^ 2 * (d * w) := by
          calc
            _ = (t - 1) * ((d * w) * (R + 2)) := by ring
            _ ≤ (t - 1) * h := Nat.mul_le_mul_left _ hscale
            _ < d ^ 3 * w := hnear
            _ = _ := by ring
        have hbound : (t - 1) * (R + 2) < d ^ 2 := Nat.lt_of_mul_lt_mul_right hprod
        have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < R + 2)).2 hbound.le
        have htShort : t ≤ coefficientLimit h w 1 d := by
          have hw1 : 1 ≤ w := hw
          simpa only [coefficientLimit, mul_one] using
            (show t ≤ d ^ 2 / (R + 2) + w by omega)
        exact ⟨hhp, d, t, q p - q p', w * j, hd, (Nat.le_div_iff_mul_le (by omega)).2 hdShort,
          hd2, hgap, hmid.1, htShort, Nat.sub_pos_of_lt hq, hmid.2.2.2, hfirst, hsecond⟩
      · right
        refine ⟨hpCut, lt_of_not_ge hb, hpPow, p', j, t, hw, lt_of_not_ge ht,
          lt_of_not_ge hdShort, hnear, ?_⟩
        have hm : 1 ≤ m := by
          by_contra hn
          have hm0 : m = 0 := by omega
          simp [hm0] at hl
          linarith
        have hh : 1 ≤ h := (Nat.one_le_floor_iff _).mpr
          (Real.one_le_rpow (by exact_mod_cast hm) (by positivity))
        have hp2 : 2 < p := by omega
        have hpPrime : p.Prime := hpCore.1.1
        have hp'Prime : p'.Prime := hw.1.1.2.1.2.1.1.1
        have hodd := hpPrime.eq_two_or_odd.resolve_left (by omega)
        have hodd' := hp'Prime.eq_two_or_odd.resolve_left (by omega)
        exact midpoint_congruence (by omega) hdle (by omega) hmid

private lemma tendsto_small (count : H1) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun m : ℕ =>
      ((smallSet (m + height k m) (height k m) (modulus m)).ncard : ℝ) /
        scale k m) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmod : Tendsto modulus atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp hlog)
  have hmodReal : Tendsto (fun m : ℕ => (modulus m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmod
  have hinv : Tendsto (fun m : ℕ => (10 : ℝ) / (modulus m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmodReal
  have hroot (m : ℕ) : Real.sqrt (scale k m) = (m : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
    unfold scale
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hpow : Tendsto (fun m : ℕ => Real.log (m : ℝ) ^ (5 : ℕ) /
      Real.sqrt (scale k m)) atTop (𝓝 0) := by
    simp only [hroot]
    have h := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ)
      (one_div_pos.mpr (by positivity : 0 < 2 * (k : ℝ)))).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop
  have hlim := hinv.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (10 : ℝ)) atTop (𝓝 10)).mul hpow)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1] with m hm hl
  let h := height k m
  let w := modulus m
  let M := scale k m
  let R := Real.sqrt M
  have hM : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hR : 0 < R := Real.sqrt_pos.2 hM
  have hR2 : R ^ 2 = M := Real.sq_sqrt hM.le
  have hw0 : (0 : ℝ) < w := by exact_mod_cast modulus_pos m
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ modulus m from le_max_left _ _)
  have hwL : (w : ℝ) ≤ Real.log (m : ℝ) := by
    change ((max 1 ⌊Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ Real.log (m : ℝ)
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hl (Nat.floor_le (by linarith))
  have hsqrt : (Nat.sqrt h : ℝ) ≤ R := by
    have hc : (Nat.sqrt h : ℝ) ^ 2 ≤ (h : ℝ) := by exact_mod_cast Nat.sqrt_le' h
    exact (Real.le_sqrt (by positivity) hM.le).2 (hc.trans (Nat.floor_le hM.le))
  have hdiv : (↑(5 * Nat.sqrt h / w : ℕ) : ℝ) ≤ 5 * R / w := by
    apply (le_div_iff₀ hw0).2
    have hmul : (↑(5 * Nat.sqrt h / w : ℕ) : ℝ) * w ≤ 5 * (Nat.sqrt h : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (5 * Nat.sqrt h) w
    linarith
  have hpoww : (w : ℝ) ≤ (w : ℝ) ^ 5 := by
    simpa using pow_le_pow_right₀ hw1 (show 1 ≤ (5 : ℕ) by decide)
  let P := 5 * Real.log (m : ℝ) ^ 5
  have hbase : (↑(4 * w ^ 5 + w : ℕ) : ℝ) ≤ P := by
    dsimp only [P]
    push_cast
    linarith [pow_le_pow_left₀ hw0.le hwL 5]
  have hslotsA : (slots h w w : ℝ) ≤ 5 * R / w + P := by
    unfold slots
    push_cast at hbase ⊢
    linarith
  have hslotsB : (slots h w 1 : ℝ) ≤ 5 * R + P := by
    unfold slots
    rw [Nat.div_one]
    push_cast at hbase ⊢
    linarith
  let D := Nat.sqrt h / (2 * w)
  have hD : (D : ℝ) ≤ R / w := by
    apply (le_div_iff₀ hw0).2
    have hnat : D * w ≤ Nat.sqrt h := by
      exact (Nat.mul_le_mul_left D (show w ≤ 2 * w by omega)).trans
        (Nat.div_mul_le_self _ _)
    exact (by exact_mod_cast hnat : (D : ℝ) * w ≤ (Nat.sqrt h : ℝ)).trans hsqrt
  have hDR : (D : ℝ) ≤ R :=
    (by exact_mod_cast Nat.div_le_self (Nat.sqrt h) (2 * w) : (D : ℝ) ≤ (Nat.sqrt h : ℝ)).trans hsqrt
  let A := coefficientSet (m + h) h w (Nat.sqrt h) w
  let B := coefficientSet (m + h) h w D 1
  have hnatA := count (m + h) h w (Nat.sqrt h) w (modulus_pos m)
  have hnatB := count (m + h) h w D 1 Nat.zero_lt_one
  have hA : (A.ncard : ℝ) ≤ R * (5 * R / w + P) :=
    (by exact_mod_cast hnatA :
      (A.ncard : ℝ) ≤ (Nat.sqrt h : ℝ) * slots h w w).trans
      (mul_le_mul hsqrt hslotsA (Nat.cast_nonneg _) hR.le)
  have hB : (B.ncard : ℝ) ≤ R * (5 * R / w + P) := by
    have hcast : (B.ncard : ℝ) ≤ (D : ℝ) * slots h w 1 := by exact_mod_cast hnatB
    calc
      _ ≤ (D : ℝ) * (5 * R + P) :=
        hcast.trans (mul_le_mul_of_nonneg_left hslotsB (Nat.cast_nonneg _))
      _ = (D : ℝ) * (5 * R) + (D : ℝ) * P := mul_add _ _ _
      _ ≤ (R / w) * (5 * R) + R * P :=
        add_le_add (mul_le_mul_of_nonneg_right hD (by positivity))
          (mul_le_mul_of_nonneg_right hDR (by dsimp [P]; positivity))
      _ = _ := by ring
  have hcast : ((smallSet (m + h) h w).ncard : ℝ) ≤ 2 * (R * (5 * R / w + P)) := by
    have hunion := Set.ncard_union_le A B
    have hn : ((smallSet (m + h) h w).ncard : ℝ) ≤ (A.ncard : ℝ) + B.ncard := by
      exact_mod_cast hunion
    linarith
  change ((smallSet (m + h) h w).ncard : ℝ) / M ≤
    10 / (w : ℝ) + 10 * (Real.log (m : ℝ) ^ 5 / R)
  calc
    _ ≤ 2 * (R * (5 * R / w + P)) / M := div_le_div_of_nonneg_right hcast hM.le
    _ = _ := by
      dsimp only [P]
      rw [← hR2]
      field_simp [hw0.ne', hR.ne']
      norm_num

end ReductionLemmas

theorem main : H1 → H2 → H3 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 k hk
  change Tendsto (fun m : ℕ => ((lowerSet k m).ncard : ℝ) / scale k m) atTop (𝓝 0)
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := tendsto_small h1 k (by omega)
  have hsum := (hsmall.add (h2 k hk)).add (h3 k hk)
  simp only [add_zero] at hsum
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hsum
  filter_upwards [hlog.eventually_ge_atTop 1] with m hl
  let small := smallSet (m + height k m) (height k m) (modulus m)
  let high := highCurvature k m
  let near := nearUpperBound k m
  have hfinCoeff (D s : ℕ) :
      (coefficientSet (m + height k m) (height k m) (modulus m) D s).Finite := by
    apply (Set.finite_Iic (m + height k m)).subset
    rintro p ⟨hhp, d, t, e, x, hd, _, hd2, _, ht, _, he, _, hEq, _⟩
    by_contra hn
    have hden : m + height k m < (p + d) ^ 2 := by
      exact (lt_of_not_ge hn).trans_le
        ((Nat.le_add_right p d).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    rw [Nat.div_eq_of_lt hden, mul_zero] at hEq
    omega
  have hfinSmall : small.Finite := (hfinCoeff _ _).union (hfinCoeff _ _)
  have hfinLarge : (largeCoefficientSet k m).Finite := by
    apply (Set.finite_Iic (m + height k m)).subset
    rintro p ⟨_, _, p', j, t, hw, _⟩
    have hp : p ∈ core k m := hw.1.1.2.1.1
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1
  have hfinHigh : high.Finite := hfinLarge.subset (fun _ hp => hp.1)
  have hfinNear : near.Finite := by
    apply (Set.finite_Iic (m + height k m)).subset
    rintro p ⟨_, _, _, p', j, t, hw, _⟩
    have hp : p ∈ core k m := hw.1.1.2.1.1
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1
  have hcount : (lowerSet k m).ncard ≤ small.ncard + high.ncard + near.ncard := by
    have hsub := Set.ncard_le_ncard (cover (k := k) hl) ((hfinSmall.union hfinHigh).union hfinNear)
    change (lowerSet k m).ncard ≤ ((small ∪ high) ∪ near).ncard at hsub
    have hsh := Set.ncard_union_le small high
    have hshn := Set.ncard_union_le (small ∪ high) near
    omega
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
