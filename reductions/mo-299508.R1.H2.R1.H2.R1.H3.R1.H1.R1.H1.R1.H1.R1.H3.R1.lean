import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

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

private def shortPrimeGap (k m : ℕ) : Set ℕ :=
  {p | ∃ p', strongPair k m p p' ∧ commonShift k m p p' ∧
    (p' - p) ^ 2 ≤ height k m ∧ p ^ 8 ≤ (m + height k m) ^ 2 * height k m ^ 3}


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

private def upperSet (k m : ℕ) : Set ℕ :=
  {p | ⌊cutoff k m⌋₊ < p ∧ (m + height k m) * height k m < p ^ 4 ∧
    p ^ 4 ≤ (m + height k m) * height k m * modulus m ^ 6 ∧
    ∃ p' j t, witness k m p p' j t ∧ t ≤ p' - p}

private def coefficientSet (N h w : ℕ) : Set ℕ :=
  {p | h < p ∧ p ≤ N ∧ ∃ d t e x : ℕ,
    Nat.sqrt (h / w ^ 2 / w ^ 2) < d ∧ d ≤ Nat.sqrt h ∧
    0 < t ∧ t ≤ Nat.sqrt h / w ^ 6 + 1 ∧ 0 < e ∧ x ≤ h ∧
    (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2) ∧
    t * (2 * p + d) = d ^ 2 * e + 4 * x}

private def farSet (k m : ℕ) : Set ℕ :=
  coefficientSet (m + height k m) (height k m) (modulus m)

def H1 : Prop := ∀ k : ℕ, 6 ≤ k →
  Tendsto (fun m : ℕ => (Nat.primeCounting ⌊cutoff k m⌋₊ : ℝ) / scale k m) atTop (𝓝 0)

def H2 : Prop := ∀ k : ℕ, 6 ≤ k →
  Tendsto (fun m : ℕ => ((lowerSet k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

def H3 : Prop := ∀ k : ℕ, 6 ≤ k →
  Tendsto (fun m : ℕ => ((upperSet k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

def H4 : Prop := ∀ k : ℕ, 6 ≤ k →
  Tendsto (fun m : ℕ => ((farSet k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

section ReductionLemmas

private lemma midpoint_exists {h p d a e x : ℕ} (_hp : h < p)
    (hd : 0 < d) (hdle : d ≤ p) (ha : 0 < a) (hx : x ≤ h)
    (heq : a * (p + d) ^ 2 = (a + e) * p ^ 2 + x) :
    ∃ t, midpoint h p d a e x t := by
  let b := 2 * p - d
  have hb : b + d = 2 * p := Nat.sub_add_cancel (by omega)
  have hpoly : b * (2 * p + d) + d ^ 2 = 4 * p ^ 2 := by
    have h := congrArg (fun n : ℕ => n * (2 * p + d)) hb
    nlinarith only [h]
  have he : e * p ^ 2 + x = a * d * (2 * p + d) := by nlinarith only [heq]
  have hidentity : (b * e) * p ^ 2 + (a * d ^ 3 + b * x) = (4 * d * a) * p ^ 2 := by
    calc
      _ = b * (e * p ^ 2 + x) + a * d ^ 3 := by ring
      _ = a * d * (b * (2 * p + d) + d ^ 2) := by rw [he]; ring
      _ = _ := by rw [hpoly]; ring
  have htail : 0 < a * d ^ 3 + b * x := by positivity
  have hlt : b * e < 4 * d * a := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ 2)
    omega
  let t := 4 * d * a - b * e
  have ht : b * e + t = 4 * d * a := Nat.add_sub_of_le hlt.le
  have hmul := congrArg (fun n : ℕ => n * p ^ 2) ht
  rw [Nat.add_mul] at hmul
  refine ⟨t, Nat.sub_pos_of_lt hlt, ht, ?_, hx⟩
  change t * p ^ 2 = a * d ^ 3 + b * x
  omega

private lemma midpoint_le_gap {N h p p' d a e x t : ℕ}
    (hp : 2 * h < p) (hpp : p ≤ p') (hd : d ^ 2 ≤ h)
    (ha : a * p' ^ 2 ≤ N) (hlarge : N * h < p ^ 4)
    (hc : midpoint h p d a e x t) : t ≤ d := by
  have hp0 : 0 < p := by omega
  obtain ⟨_, _, he, hx⟩ := hc
  have htail : (2 * p - d) * x < p ^ 2 := by
    calc
      _ ≤ (2 * p) * h := Nat.mul_le_mul (Nat.sub_le ..) hx
      _ = (2 * h) * p := by ring
      _ < p ^ 2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hp hp0
  by_contra htdNot
  have htd : d + 1 ≤ t := by omega
  have hmul := Nat.mul_le_mul_right (p ^ 2) htd
  rw [Nat.add_mul, one_mul, he] at hmul
  have hdp : d * p ^ 2 < a * d ^ 3 := by omega
  have hd0 : 0 < d := by
    by_contra hh
    have hh' : d = 0 := by omega
    simp [hh'] at hdp
  have hscale := Nat.mul_lt_mul_of_pos_right hdp (pow_pos hp0 2)
  have hbound : (a * d ^ 3) * p ^ 2 ≤ (N * h) * d := by
    calc
      _ = (a * p ^ 2) * (d ^ 2 * d) := by ring
      _ ≤ N * (h * d) := Nat.mul_le_mul
        ((Nat.mul_le_mul_left a (Nat.pow_le_pow_left hpp 2)).trans ha)
        (Nat.mul_le_mul_right d hd)
      _ = _ := by ring
  have hlt := Nat.mul_lt_mul_of_pos_right hlarge hd0
  have heq : (d * p ^ 2) * p ^ 2 = p ^ 4 * d := by ring
  omega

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

private lemma midpoint_small {N h p p' d a e x t v : ℕ}
    (hp : 2 * h < p) (hpp : p ≤ p') (hd : d ^ 2 ≤ h)
    (ha : a * p' ^ 2 ≤ N) (hlarge : N * h * v < p ^ 4)
    (hv : 0 < v) (hc : midpoint h p d a e x t) :
    t ≤ d / v + 1 := by
  have hp0 : 0 < p := by omega
  obtain ⟨_, _, he, hx⟩ := hc
  have htail : (2 * p - d) * x < p ^ 2 := by
    calc
      _ ≤ (2 * p) * h := Nat.mul_le_mul (Nat.sub_le ..) hx
      _ = (2 * h) * p := by ring
      _ < p ^ 2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hp hp0
  by_contra hbad
  have htd : d ≤ (t - 1) * v := by
    apply le_of_lt
    exact (Nat.div_lt_iff_lt_mul hv).1 (by omega)
  have ht1 : 0 < t - 1 := Nat.sub_pos_of_lt
    ((Nat.succ_le_succ (Nat.zero_le (d / v))).trans_lt (lt_of_not_ge hbad))
  have hmul := Nat.mul_le_mul_right (p ^ 2) (show (t - 1) + 1 ≤ t by omega)
  rw [Nat.add_mul, one_mul, he] at hmul
  have hdp : (t - 1) * p ^ 2 < a * d ^ 3 := by omega
  have hscale := Nat.mul_lt_mul_of_pos_right hdp (pow_pos hp0 2)
  have hbound : (a * d ^ 3) * p ^ 2 ≤ (N * h * v) * (t - 1) := by
    calc
      _ = (a * p ^ 2) * (d ^ 2 * d) := by ring
      _ ≤ N * (h * ((t - 1) * v)) := Nat.mul_le_mul
        ((Nat.mul_le_mul_left a (Nat.pow_le_pow_left hpp 2)).trans ha)
        (Nat.mul_le_mul hd htd)
      _ = _ := by ring
  have hlt := Nat.mul_lt_mul_of_pos_right hlarge ht1
  have heq : ((t - 1) * p ^ 2) * p ^ 2 = p ^ 4 * (t - 1) := by ring
  omega

private lemma in_core {k m p p' : ℕ} (hp : strongPair k m p p') : p ∈ core k m :=
  hp.1.2.1.1

private lemma core_finite (k m : ℕ) : (core k m).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  intro p hp
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1

private lemma short_subset {k m : ℕ} (hlog : 1 ≤ Real.log (m : ℝ)) :
    shortPrimeGap k m ⊆ (((Nat.primesLE ⌊cutoff k m⌋₊ : Set ℕ) ∪ lowerSet k m) ∪ upperSet k m) ∪ farSet k m := by
  rintro p ⟨p', hs, hcommon, hshort, hpow⟩
  have hp := in_core hs
  by_cases hcut : ⌊cutoff k m⌋₊ < p
  swap
  · exact Or.inl (Or.inl (Or.inl (Nat.mem_primesLE.mpr ⟨le_of_not_gt hcut, hp.1.1⟩)))
  have hcommonData := hcommon
  obtain ⟨j, hj, _⟩ := hcommonData
  let h := height k m
  let d := p' - p
  let a := cofactor k m p'
  let e := cofactor k m p - a
  let x := modulus m * j
  have hlt : p < p' := hs.1.2.1.2.2.1.1.1
  have hq : a < cofactor k m p := hs.1.2.1.2.2.1.2.1
  have hsum : p + d = p' := Nat.add_sub_of_le hlt.le
  have hsumq : a + e = cofactor k m p := Nat.add_sub_of_le hq.le
  have hdx : d ^ 2 ≤ h := hshort
  have hdh : d ≤ h := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hdx
  have hM : 0 ≤ scale k m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2h : 2 * h < p := by
    have hh : 2 * h ≤ ⌊2 * scale k m * Real.sqrt (Real.log (m : ℝ))⌋₊ := by
      apply Nat.le_floor
      push_cast
      calc
        _ ≤ 2 * scale k m :=
          mul_le_mul_of_nonneg_left (Nat.floor_le hM) (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by norm_num) hM) (Real.one_le_sqrt.mpr hlog)
    exact hh.trans_lt hp.1.2.2.2.2.1
  have hapos : 0 < a := by
    have hp'0 : 0 < p' := by omega
    have hcube : p' ^ 3 ≤ m + h := hs.1.2.1.2.1.1.2.2.1
    change 0 < (m + h) / p' ^ 2
    apply Nat.div_pos
    · exact (Nat.pow_le_pow_right hp'0 (by decide : 2 ≤ 3)).trans hcube
    · exact pow_pos hp'0 2
  have heq : a * (p + d) ^ 2 = (a + e) * p ^ 2 + x := by
    simpa only [hsum, hsumq] using hj.2.2
  obtain ⟨t, ht⟩ := midpoint_exists hp.1.2.1 (Nat.sub_pos_of_lt hlt)
    (by omega : d ≤ p) hapos hj.2.1 heq
  have hw : witness k m p p' j t := ⟨hs, hcommon, hj, hshort, hpow, ht⟩
  by_cases hb : p ^ 4 ≤ (m + h) * h
  · exact Or.inl (Or.inl (Or.inr ⟨hcut, hb, p', j, t, hw⟩))
  have ha : a * p' ^ 2 ≤ m + h := Nat.div_mul_le_self _ _
  by_cases hm : p ^ 4 ≤ (m + h) * h * modulus m ^ 6
  · have htd := midpoint_le_gap h2h hlt.le hdx ha (lt_of_not_ge hb) ht
    exact Or.inl (Or.inr ⟨hcut, lt_of_not_ge hb, hm, p', j, t, hw, htd⟩)
  have hw0 : 0 < modulus m :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have htt := midpoint_small h2h hlt.le hdx ha (lt_of_not_ge hm) (pow_pos hw0 6) ht
  have hle : d ≤ Nat.sqrt h := Nat.le_sqrt'.2 hdx
  have hdg : Nat.sqrt (h / modulus m ^ 2 / modulus m ^ 2) < d :=
    hs.1.2.2.2
  have hq' : 0 < e := Nat.sub_pos_of_lt hq
  have hpp : p ≤ m + h := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1
  have halin := midpoint_linear (show 0 < p by omega) (show d ≤ p by omega) ht
  have hcoef : (2 * p - d) * e + t = 4 * d * ((m + h) / (p + d) ^ 2) := by
    rw [hsum]
    exact ht.2.1
  exact Or.inr ⟨hp.1.2.1, hpp, d, t, e, x, hdg, hle, ht.1,
    htt.trans (Nat.add_le_add_right (Nat.div_le_div_right hle) 1),
    hq', hj.2.1, hcoef, halin⟩

end ReductionLemmas

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 k hk
  change Tendsto (fun m : ℕ => ((shortPrimeGap k m).ncard : ℝ) / scale k m) atTop (𝓝 0)
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (((h1 k hk).add (h2 k hk)).add (h3 k hk)).add (h4 k hk)
  simp only [add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [hlog.eventually_ge_atTop 1] with m hm
  let S : Set ℕ := Nat.primesLE ⌊cutoff k m⌋₊
  have hS : S.Finite := Finset.finite_toSet _
  have hA : (lowerSet k m).Finite := (core_finite k m).subset (by
    rintro p ⟨_, _, p', j, t, ht⟩
    exact in_core ht.1)
  have hB : (upperSet k m).Finite := (core_finite k m).subset (by
    rintro p ⟨_, _, _, p', j, t, ht, _⟩
    exact in_core ht.1)
  have hF : (farSet k m).Finite := (Set.finite_Iic (m + height k m)).subset
    (fun _ hp => hp.2.1)
  have hcount : (shortPrimeGap k m).ncard ≤
      S.ncard + (lowerSet k m).ncard + (upperSet k m).ncard + (farSet k m).ncard := by
    have ha : (shortPrimeGap k m).ncard ≤ (((S ∪ lowerSet k m) ∪ upperSet k m) ∪ farSet k m).ncard :=
      Set.ncard_le_ncard (short_subset (k := k) hm) (((hS.union hA).union hB).union hF)
    have hb := Set.ncard_union_le S (lowerSet k m)
    have hc := Set.ncard_union_le (S ∪ lowerSet k m) (upperSet k m)
    have hf := Set.ncard_union_le ((S ∪ lowerSet k m) ∪ upperSet k m) (farSet k m)
    omega
  have hS_eq : S.ncard = Nat.primeCounting ⌊cutoff k m⌋₊ := by
    simp [S, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]
  rw [hS_eq] at hcount
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
