import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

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

private def largeCoefficientSet (k m : ℕ) : Set ℕ :=
  {p | ⌊cutoff k m⌋₊ < p ∧ p ^ 4 ≤ (m + height k m) * height k m ∧
    ∃ p' j t, witness k m p p' j t ∧
      coefficientLimit (height k m) (modulus m) (modulus m) (p' - p) < t ∧
      (t - 1) * p ^ 4 < (m + height k m) * (p' - p) ^ 3}

-- Separate the large coefficients by the size of the curvature term N divided by p to the fourth power.
private def highCurvature (k m : ℕ) : Set ℕ :=
  {p ∈ largeCoefficientSet k m |
    p ^ 4 * modulus m ≤ (m + height k m) * height k m}

private def coefficientSet (N h A R s offset : ℕ) : Set ℕ :=
  {p | h < p ∧ ∃ d t e x : ℕ,
    A ≤ d ∧ d ≤ R ∧ d ^ 2 ≤ h ∧
    0 < t ∧ t ≤ d / s ∧ 0 < e ∧ x ≤ h ∧
    (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2 - offset * p ^ 2) ∧
    t * (2 * p + d) = d ^ 2 * e + 4 * x}


private noncomputable def fixedCoefficient (k m p p' : ℕ) : ℕ :=
  cofactor k m p' * (p' - p) ^ 3 / p ^ 2 + 1

private noncomputable def slopeDivisor (w : ℕ) : ℕ :=
  max 1 (⌊Real.log (w : ℝ)⌋₊ ^ 2)

private noncomputable def quotientCap (w : ℕ) : ℕ :=
  Nat.sqrt ⌊Real.log (w : ℝ)⌋₊

private def small (k m : ℕ) : Set ℕ :=
  let h := height k m
  let w := modulus m
  ⋃ offset ∈ Finset.range (quotientCap w + 1),
    coefficientSet (m + h) h (Nat.sqrt h / w ^ 2 + 1) (Nat.sqrt h) (slopeDivisor w) offset

-- The two ranges of the remaining midpoint coefficient.
private def normalized (h p d a e x t : ℕ) : Prop :=
  let s := a / p ^ 2
  let a₀ := a % p ^ 2
  let e₀ := e - s * d * (2 * p + d)
  let t₀ := a₀ * d ^ 3 / p ^ 2 + 1
  0 < a₀ ∧ 0 < e₀ ∧ t₀ ≤ d ^ 3 ∧
    t = s * d ^ 3 + t₀ ∧ midpoint h p d a₀ e₀ x t₀

private def tail (k m : ℕ) (bounded : Bool) : Set ℕ :=
  {p | p ^ 4 * modulus m ≤ (m + height k m) * height k m ∧
    ⌊cutoff k m⌋₊ < p ∧ ∃ p' j,
      let d := p' - p
      let t := fixedCoefficient k m p p'
      let x := modulus m * j
      let r := d / 2
      witness k m p p' j t ∧
      coefficientLimit (height k m) (modulus m) (modulus m) d < t ∧
      d / slopeDivisor (modulus m) < t ∧
      (if bounded then t ≤ d ^ 3 else d ^ 3 < t) ∧
      Nat.ModEq (4 * r ^ 3) ((t / 2) * p ^ 2 + r * x) (p * x) ∧
      (if bounded then True else
        normalized (height k m) p d (cofactor k m p')
          (cofactor k m p - cofactor k m p') x t ∧
        (quotientCap (modulus m) < cofactor k m p' / p ^ 2 ∨
          d / slopeDivisor (modulus m) < (cofactor k m p' % p ^ 2) * d ^ 3 / p ^ 2 + 1))}

def H1 : Prop :=
  ∀ N h w s offset : ℕ, 0 < w →
    ((coefficientSet N h (Nat.sqrt h / w ^ 2 + 1) (Nat.sqrt h) s offset).ncard : ℝ) * s ≤
      (h : ℝ) * (1 + 16 * Real.log (w : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ => ((tail k m true).ncard : ℝ) / scale k m) atTop (𝓝 0)

def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ => ((tail k m false).ncard : ℝ) / scale k m) atTop (𝓝 0)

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

private lemma modulus_pos (m : ℕ) : 0 < modulus m :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private lemma log_atTop : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma midpoint_floor {h p d a e x t : ℕ}
    (hp : 2 * h < p) (hd : d ≤ p) (hx : 0 < x)
    (hm : midpoint h p d a e x t) : t = a * d ^ 3 / p ^ 2 + 1 := by
  obtain ⟨ht, _, heq, hxle⟩ := hm
  have hp0 : 0 < p := by omega
  have hb : 0 < 2 * p - d := by omega
  have htail : (2 * p - d) * x < p ^ 2 := by
    calc
      _ ≤ (2 * p) * h := Nat.mul_le_mul (Nat.sub_le ..) hxle
      _ = (2 * h) * p := by ring
      _ < p ^ 2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hp hp0
  have hpos := Nat.mul_pos hb hx
  have heq' := congrArg (fun z : ℕ => z * p ^ 2) (show t - 1 + 1 = t by omega)
  rw [Nat.add_mul, one_mul] at heq'
  have hlow : (t - 1) * p ^ 2 ≤ a * d ^ 3 := by omega
  have hhigh : a * d ^ 3 < t * p ^ 2 := by omega
  have h1 := (Nat.le_div_iff_mul_le (pow_pos hp0 2)).2 hlow
  have h2 := (Nat.div_lt_iff_lt_mul (pow_pos hp0 2)).2 hhigh
  omega

private lemma midpoint_residue {h p d a e x t : ℕ}
    (hdp : d ≤ p) (hd : d % 2 = 0)
    (hm : midpoint h p d a e x t) :
    Nat.ModEq (4 * (d / 2) ^ 3) ((t / 2) * p ^ 2 + (d / 2) * x) (p * x) := by
  let r := d / 2
  let b := t / 2
  have hr : 2 * r = d := by omega
  have hdiff : 2 * (p - r) = 2 * p - d := by omega
  have hfirst := hm.2.1
  rw [← hdiff] at hfirst
  have hfirst' : 2 * ((p - r) * e) + t = 2 * (2 * d * a) := by
    convert hfirst using 1 <;> ring
  have hb : 2 * b = t := by omega
  have heq := hm.2.2.1
  change t * p ^ 2 = a * d ^ 3 + (2 * p - d) * x at heq
  rw [← hb, ← hr] at heq
  have hlinear : (2 * p - 2 * r) + 2 * r = 2 * p := Nat.sub_add_cancel (by omega)
  have hmul := congrArg (fun n : ℕ => n * x) hlinear
  rw [Nat.add_mul] at hmul
  have hid : b * p ^ 2 + r * x = p * x + (4 * r ^ 3) * a := by
    nlinarith only [heq, hmul]
  change Nat.ModEq (4 * r ^ 3) (b * p ^ 2 + r * x) (p * x)
  rw [hid]
  simp [Nat.ModEq]

private lemma normalize_midpoint {h p d a e x t : ℕ}
    (hp : 2 * h < p) (hd : 0 < d) (hdp : d ≤ p) (ha : ¬ p ∣ a)
    (hx : 0 < x) (hm : midpoint h p d a e x t) :
    normalized h p d a e x t := by
  let s := a / p ^ 2
  let a₀ := a % p ^ 2
  let E := s * d * (2 * p + d)
  let e₀ := e - E
  let t₀ := a₀ * d ^ 3 / p ^ 2 + 1
  have hp0 : 0 < p := by omega
  have hp2 : 0 < p ^ 2 := pow_pos hp0 2
  have haeq : a₀ + p ^ 2 * s = a := Nat.mod_add_div a (p ^ 2)
  have ha0 : 0 < a₀ := by
    by_contra! hn
    have hzero : a % p ^ 2 = 0 := Nat.eq_zero_of_le_zero hn
    exact ha (dvd_trans (by rw [pow_two]; exact dvd_mul_right p p) (Nat.dvd_of_mod_eq_zero hzero))
  have ha_lt : a₀ < p ^ 2 := Nat.mod_lt _ hp2
  have ht0pos : 0 < t₀ := Nat.succ_pos _
  have ht0le : t₀ ≤ d ^ 3 := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hp2).2
    simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right ha_lt (pow_pos hd 3)
  have ht_eq : t = s * d ^ 3 + t₀ := by
    have hprod : a * d ^ 3 = p ^ 2 * (s * d ^ 3) + a₀ * d ^ 3 := by rw [← haeq]; ring
    rw [midpoint_floor hp hdp hx hm, hprod, Nat.mul_add_div hp2, Nat.add_assoc]
  have hmain := midpoint_linear hp0 hdp hm
  have hmain' : E * d ^ 2 + t₀ * (2 * p + d) = d ^ 2 * e + 4 * x := by
    calc
      _ = (s * d ^ 3 + t₀) * (2 * p + d) := by dsimp [E]; ring
      _ = _ := ht_eq ▸ hmain
  have hlarge : 4 * x < t₀ * (2 * p + d) := by
    have hhx := hm.2.2.2
    have hlow : 2 * p + d ≤ t₀ * (2 * p + d) := Nat.le_mul_of_pos_left _ ht0pos
    omega
  have hE : E < e := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (d ^ 2) hle
    rw [Nat.mul_comm e] at hmul
    omega
  have he0 : 0 < e₀ := Nat.sub_pos_of_lt hE
  have heq : e₀ + E = e := Nat.sub_add_cancel hE.le
  have hquad : t₀ * p ^ 2 = a₀ * d ^ 3 + (2 * p - d) * x := by
    have heq' := hm.2.2.1
    rw [ht_eq, ← haeq] at heq'
    nlinarith only [heq']
  have hpoly : (2 * p - d) * (2 * p + d) + d ^ 2 = 4 * p ^ 2 := by
    have hsum := Nat.sub_add_cancel (show d ≤ 2 * p by omega)
    have hprod := congrArg (fun u : ℕ => u * (2 * p + d)) hsum
    nlinarith only [hprod]
  have hcancel : (2 * p - d) * E + s * d ^ 3 = 4 * d * (p ^ 2 * s) := by
    calc
      _ = (s * d) * ((2 * p - d) * (2 * p + d) + d ^ 2) := by dsimp [E]; ring
      _ = _ := by rw [hpoly]; ring
  have hlin : (2 * p - d) * e₀ + t₀ = 4 * d * a₀ := by
    have h := hm.2.1
    rw [ht_eq, ← haeq, ← heq] at h
    have h' : ((2 * p - d) * e₀ + t₀) + ((2 * p - d) * E + s * d ^ 3) =
        4 * d * a₀ + 4 * d * (p ^ 2 * s) := by linarith only [h]
    rw [hcancel] at h'
    exact Nat.add_right_cancel h'
  exact ⟨ha0, he0, ht0le, ht_eq, ht0pos, hlin, hquad, hm.2.2.2⟩

private lemma all_cases {k m : ℕ} (hl : 1 ≤ Real.log (m : ℝ)) :
    highCurvature k m ⊆ (small k m ∪ tail k m true) ∪ tail k m false := by
  rintro p ⟨⟨hpCut, _, p', j, t, hw, hcoef, _⟩, hcurv⟩
  let h := height k m
  let w := modulus m
  let q := cofactor k m
  let d := p' - p
  let R := Nat.sqrt h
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
  have hgap : h < (d * w ^ 2) ^ 2 := by convert hb using 1; ring
  have hR : R < d * w ^ 2 := Nat.sqrt_lt'.2 hgap
  have hA : R / w ^ 2 + 1 ≤ d :=
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hw2).2 hR)
  have hmid : midpoint h p d (q p') (q p - q p') (w * j) t := hw.2.2.2.2.2
  by_cases ht : t ≤ d / slopeDivisor w
  · left
    left
    have hfirst : (2 * p - d) * (q p - q p') + t = 4 * d * ((m + h) / (p + d) ^ 2) := by
      have hsum : p + d = p' := Nat.add_sub_of_le hlt.le
      rw [hsum]
      exact hmid.2.1
    have hsecond := midpoint_linear (by omega) hdle hmid
    apply Set.mem_iUnion₂.mpr
    refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), hhp, d, t, q p - q p', w * j,
      hA, Nat.le_sqrt'.2 hd2, hd2, hmid.1, ht, Nat.sub_pos_of_lt hq, hmid.2.2.2, ?_, hsecond⟩
    simpa using hfirst
  · have hM : 0 ≤ scale k m := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hfloor : 2 * h ≤ ⌊2 * scale k m * Real.sqrt (Real.log (m : ℝ))⌋₊ := by
      apply Nat.le_floor
      push_cast
      calc
        _ ≤ 2 * scale k m :=
          mul_le_mul_of_nonneg_left (Nat.floor_le hM) (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hl)
    have hp2 := hfloor.trans_lt hpCore.1.2.2.2.2.1
    have hj : 0 < j := hw.2.2.1.1
    have hpred : t = fixedCoefficient k m p p' :=
      midpoint_floor hp2 hdle (Nat.mul_pos (modulus_pos m) hj) hmid
    have hpGt : 2 < p := by
      have hh : 0 < h := (pow_pos hd 2).trans_le hd2
      omega
    have hpPrime : p.Prime := hpCore.1.1
    have hp'Prime : p'.Prime := hw.1.1.2.1.2.1.1.1
    have hodd := hpPrime.eq_two_or_odd.resolve_left (by omega)
    have hodd' := hp'Prime.eq_two_or_odd.resolve_left (by omega)
    have hres := midpoint_residue hdle (by omega) hmid
    by_cases hbnd : t ≤ d ^ 3
    · left
      right
      exact ⟨hcurv, hpCut, p', j, hpred ▸ hw, hpred ▸ hcoef, hpred ▸ lt_of_not_ge ht,
        hpred ▸ hbnd, hpred ▸ hres, trivial⟩
    · have hndvd : ¬ p ∣ q p' := hw.1.1.2.1.2.2.1.2.2.1
      have hnorm := normalize_midpoint hp2 hd hdle hndvd (Nat.mul_pos (modulus_pos m) hj) hmid
      let a := q p'
      let off := a / p ^ 2
      let a₀ := a % p ^ 2
      let e₀ := q p - a - off * d * (2 * p + d)
      let t₀ := a₀ * d ^ 3 / p ^ 2 + 1
      by_cases hsmall : off ≤ quotientCap w ∧ t₀ ≤ d / slopeDivisor w
      · have hleft : p ∈ small k m := by
          apply Set.mem_iUnion₂.mpr
          have hePos : 0 < e₀ := hnorm.2.1
          have hmid0 : midpoint h p d a₀ e₀ (w * j) t₀ := hnorm.2.2.2.2
          have hmod : a₀ = a - off * p ^ 2 := by
            have heq := Nat.mod_add_div a (p ^ 2)
            change a₀ + p ^ 2 * off = a at heq
            rw [Nat.mul_comm (p ^ 2)] at heq
            calc
              a₀ = (a₀ + off * p ^ 2) - off * p ^ 2 := (Nat.add_sub_cancel _ _).symm
              _ = _ := by rw [heq]
          have hsum : p + d = p' := Nat.add_sub_of_le hlt.le
          have hfirst := hmid0.2.1
          rw [hmod] at hfirst
          change (2 * p - d) * e₀ + t₀ = 4 * d * ((m + h) / p' ^ 2 - off * p ^ 2) at hfirst
          rw [← hsum] at hfirst
          exact ⟨off, Finset.mem_range.mpr (Nat.lt_succ_of_le hsmall.1), hhp, d, t₀, e₀, w * j,
            hA, Nat.le_sqrt'.2 hd2, hd2, hmid0.1, hsmall.2, hePos, hmid0.2.2.2, hfirst,
            midpoint_linear (by omega) hdle hmid0⟩
        exact Or.inl (Or.inl hleft)
      · have htail : quotientCap w < off ∨ d / slopeDivisor w < t₀ := by omega
        exact Or.inr ⟨hcurv, hpCut, p', j, hpred ▸ hw, hpred ▸ hcoef, hpred ▸ lt_of_not_ge ht,
          hpred ▸ lt_of_not_ge hbnd, hpred ▸ hres, hpred ▸ hnorm, htail⟩

private lemma tendsto_small (count : H1) (k : ℕ) :
    Tendsto (fun m : ℕ => ((small k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
  have hmod : Tendsto modulus atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp log_atTop)
  have hmodReal : Tendsto (fun m : ℕ => (modulus m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmod
  have hL := Real.tendsto_log_atTop.comp hmodReal
  have hgeom : Tendsto (fun x : ℝ => (136 : ℝ) / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    (hgeom.comp hL)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hL.eventually_ge_atTop (2 : ℝ)] with m hm hl
  let h := height k m
  let w := modulus m
  let s := slopeDivisor w
  let M := scale k m
  let L := Real.log (w : ℝ)
  let B := quotientCap w
  let R := Nat.sqrt h
  let A := R / w ^ 2 + 1
  let F := coefficientSet (m + h) h A R s
  have hM : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hL2 : 2 ≤ L := hl
  have hL0 : 0 < L := by linarith
  have hfac : 0 ≤ 1 + 16 * L := by linarith
  have hhm : (h : ℝ) ≤ M := Nat.floor_le hM.le
  have hfloor : L < (⌊L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one L
  have hsNat : ⌊L⌋₊ ^ 2 ≤ s := le_max_right _ _
  have hs : (⌊L⌋₊ : ℝ) ^ 2 ≤ s := by exact_mod_cast hsNat
  have hs4 : L ^ 2 ≤ 4 * (s : ℝ) := by
    calc
      _ = 4 * (L / 2) ^ 2 := by ring
      _ ≤ 4 * (⌊L⌋₊ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  have hB : (B : ℝ) + 1 ≤ 2 * Real.sqrt L := by
    have hB2 : (B : ℝ) ^ 2 ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le' ⌊L⌋₊
    have hBle := (Real.le_sqrt (by positivity : 0 ≤ (B : ℝ)) hL0.le).2
      (hB2.trans (Nat.floor_le hL0.le))
    linarith [Real.one_le_sqrt.mpr (show 1 ≤ L by linarith)]
  have hcard : ((small k m).ncard : ℝ) ≤
      ∑ off ∈ Finset.range (B + 1), ((F off).ncard : ℝ) := by
    exact_mod_cast (Finset.range (B + 1)).set_ncard_biUnion_le F
  have hcount : ((small k m).ncard : ℝ) * s ≤
      ((B : ℝ) + 1) * ((h : ℝ) * (1 + 16 * L)) := by
    calc
      _ ≤ (∑ off ∈ Finset.range (B + 1), ((F off).ncard : ℝ)) * s :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ _off ∈ Finset.range (B + 1), (h : ℝ) * (1 + 16 * L) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun off _ => count (m + h) h w s off (modulus_pos m)
      _ = _ := by simp
  have hmajor : ((small k m).ncard : ℝ) * L ^ 2 ≤ 136 * M * (L * Real.sqrt L) := by
    calc
      _ ≤ ((small k m).ncard : ℝ) * (4 * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = 4 * (((small k m).ncard : ℝ) * s) := by ring
      _ ≤ 4 * (((B : ℝ) + 1) * ((h : ℝ) * (1 + 16 * L))) :=
        mul_le_mul_of_nonneg_left hcount (by norm_num)
      _ ≤ 4 * ((2 * Real.sqrt L) * (M * (17 * L))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine mul_le_mul hB (mul_le_mul hhm (by linarith) hfac hM.le) (by positivity) (by positivity)
      _ = _ := by ring
  change ((small k m).ncard : ℝ) / M ≤ 136 / Real.sqrt L
  apply (le_div_iff₀ (Real.sqrt_pos.2 hL0)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hM).2
  apply le_of_mul_le_mul_right _ (pow_pos hL0 2)
  calc
    _ = (((small k m).ncard : ℝ) * L ^ 2) * Real.sqrt L := by ring
    _ ≤ (136 * M * (L * Real.sqrt L)) * Real.sqrt L :=
      mul_le_mul_of_nonneg_right hmajor (Real.sqrt_nonneg _)
    _ = 136 * M * L ^ 2 := by
      rw [show 136 * M * (L * Real.sqrt L) * Real.sqrt L =
        (136 * M * L) * (Real.sqrt L) ^ 2 by ring, Real.sq_sqrt hL0.le]
      ring

private lemma finite_small (k m : ℕ) : (small k m).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  intro p hp
  obtain ⟨off, _, hoff⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨_, d, t, e, x, _, _, _, ht, _, _, _, hEq, _⟩ := hoff
  change p ≤ m + height k m
  by_contra hn
  have hden : m + height k m < (p + d) ^ 2 :=
    (lt_of_not_ge hn).trans_le
      ((Nat.le_add_right p d).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  rw [Nat.div_eq_of_lt hden, Nat.zero_sub, mul_zero] at hEq
  omega

private lemma finite_tail (k m : ℕ) (bounded : Bool) : (tail k m bounded).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  rintro p ⟨_, _, p', j, hw, _⟩
  have hp : p ∈ core k m := hw.1.1.2.1.1
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1

private theorem combined (count : H1) (h2 : H2) (h3 : H3) (k : ℕ) (hk : 6 ≤ k) :
    Tendsto (fun m : ℕ => ((highCurvature k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
  have hs := tendsto_small count k
  have hsum := (hs.add (h2 k hk)).add (h3 k hk)
  simp only [add_zero] at hsum
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hsum
  filter_upwards [log_atTop.eventually_ge_atTop 1] with m hm
  let A := small k m
  let B := tail k m true
  let C := tail k m false
  have hcard : (highCurvature k m).ncard ≤ A.ncard + B.ncard + C.ncard := by
    have hfin : ((A ∪ B) ∪ C).Finite := ((finite_small k m).union (finite_tail k m true)).union
      (finite_tail k m false)
    have hsub : (highCurvature k m).ncard ≤ ((A ∪ B) ∪ C).ncard :=
      Set.ncard_le_ncard (all_cases hm) hfin
    have hAB := Set.ncard_union_le A B
    have hABC := Set.ncard_union_le (A ∪ B) C
    omega
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end ReductionLemmas

theorem main : H1 → H2 → H3 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  exact combined h1 h2 h3 k hk

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
