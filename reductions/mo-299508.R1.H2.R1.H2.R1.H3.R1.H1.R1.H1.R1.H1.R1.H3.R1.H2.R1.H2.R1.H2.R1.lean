import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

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


private def coefficientLimit (h w s d : ℕ) : ℕ :=
  d ^ 2 / ((Nat.sqrt h + 2) * s) + w

private noncomputable def fixedCoefficient (k m p p' : ℕ) : ℕ :=
  cofactor k m p' * (p' - p) ^ 3 / p ^ 2 + 1

private noncomputable def slopeDivisor (w : ℕ) : ℕ :=
  max 1 (⌊Real.log (w : ℝ)⌋₊ ^ 2)


private def denominatorCap (h : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt h))

private def indices (h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (denominatorCap h)).product (Finset.Icc 1 (denominatorCap h))

private def bounded (k m : ℕ) (condition : ℕ → ℕ → ℕ → Prop) : Set ℕ :=
  {p | p ^ 4 * modulus m ≤ (m + height k m) * height k m ∧
    ⌊cutoff k m⌋₊ < p ∧ ∃ p' j,
      let d := p' - p
      let t := fixedCoefficient k m p p'
      let x := modulus m * j
      let r := d / 2
      witness k m p p' j t ∧
      coefficientLimit (height k m) (modulus m) (modulus m) d < t ∧
      d / slopeDivisor (modulus m) < t ∧
      t ≤ d ^ 3 ∧
      Nat.ModEq (4 * r ^ 3) ((t / 2) * p ^ 2 + r * x) (p * x) ∧
      condition p p' j}

-- The windows remove neighborhoods of fourth roots indexed by small rational ratios.
private noncomputable def center (m : ℕ) (uv : ℕ × ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ((m : ℝ) * uv.2 / uv.1))

private noncomputable def radius (k m : ℕ) : ℝ :=
  let S := Real.sqrt (scale k m)
  S * Real.sqrt S / modulus m

private def window (z R : ℝ) : Set ℕ :=
  Set.Icc ⌊max 0 (z - R)⌋₊ ⌊z + R⌋₊

private def windows (k m : ℕ) : Set ℕ :=
  ⋃ uv ∈ indices (height k m), window (center m uv) (radius k m)

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ => ((windows k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ =>
      ((bounded k m (fun p p' j => p ∉ windows k m ∧
        (fixedCoefficient k m p p').gcd ((p' - p) ^ 3) ∣ 8 * (modulus m * j))).ncard : ℝ) /
        scale k m) atTop (𝓝 0)

section ReductionLemmas
private lemma coefficient_gcd_dvd {p d a t x : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hdp : d < p)
    (hmid : t * p ^ 2 = a * d ^ 3 + (2 * p - d) * x) :
    t.gcd (d ^ 3) ∣ 8 * x := by
  let g := t.gcd (d ^ 3)
  let b := (2 * p) ^ 2 + 2 * p * d + d ^ 2
  let c := 2 * p - d
  have hg : g ∣ d ^ 3 := Nat.gcd_dvd_right _ _
  have hmul : g ∣ t * p ^ 2 := (Nat.gcd_dvd_left t (d ^ 3)).mul_right (p ^ 2)
  have hterm : g ∣ a * d ^ 3 := hg.mul_left a
  rw [hmid] at hmul
  have hsub : g ∣ c * x := (Nat.dvd_add_iff_right hterm).mpr hmul
  have hc : c + d = 2 * p := Nat.sub_add_cancel (by omega)
  have hfactor : c * b + d ^ 3 = (2 * p) ^ 3 := by
    have h := congrArg (fun y : ℕ => y * b) hc
    dsimp only [b] at h ⊢
    nlinarith only [h]
  have hcop : (d ^ 3).Coprime (p ^ 3) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hdp) (Nat.le_of_dvd hd h))).symm.pow 3 3
  apply (hcop.coprime_dvd_left hg).dvd_of_dvd_mul_left
  calc
    _ ∣ (c * x) * b + d ^ 3 * x := dvd_add (hsub.mul_right b) (hg.mul_right x)
    _ = _ := by
      calc
        _ = (c * b + d ^ 3) * x := by ring
        _ = _ := by rw [hfactor]; ring

private lemma witness_gcd_dvd {k m p p' j t : ℕ} (hw : witness k m p p' j t) :
    t.gcd ((p' - p) ^ 3) ∣ 8 * (modulus m * j) := by
  let d := p' - p
  have hp : p ∈ core k m := hw.1.1.2.1.1
  have hlt : p < p' := hw.1.1.2.1.2.2.1.1.1
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hd2 : d ^ 2 ≤ height k m := hw.2.2.2.1
  have hdp : d < p := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt
    (hd2.trans_lt hp.1.2.1)
  exact coefficient_gcd_dvd hp.1.1 hd hdp hw.2.2.2.2.2.2.2.1

private lemma bounded_finite (k m : ℕ) (condition : ℕ → ℕ → ℕ → Prop) :
    (bounded k m condition).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  rintro p ⟨_, _, p', j, hw, _⟩
  have hp : p ∈ core k m := hw.1.1.2.1.1
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1

private lemma windows_finite (k m : ℕ) : (windows k m).Finite :=
  (indices (height k m)).finite_toSet.biUnion fun _ _ => Set.finite_Icc _ _

end ReductionLemmas

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  change Tendsto (fun m : ℕ => ((bounded k m (fun _ _ _ => True)).ncard : ℝ) /
    scale k m) atTop (𝓝 0)
  have hlim := (h1 k hk).add (h2 k hk)
  simp only [add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  apply Filter.Eventually.of_forall
  intro m
  let A := windows k m
  let B := bounded k m (fun p p' j => p ∉ windows k m ∧
        (fixedCoefficient k m p p').gcd ((p' - p) ^ 3) ∣ 8 * (modulus m * j))
  have hcover : bounded k m (fun _ _ _ => True) ⊆ A ∪ B := by
    rintro p ⟨hcurv, hcut, p', j, hw, hc, ht, hb, hm, _⟩
    by_cases h : p ∈ windows k m
    · exact Or.inl h
    · exact Or.inr ⟨hcurv, hcut, p', j, hw, hc, ht, hb, hm, h, witness_gcd_dvd hw⟩
  have hcard := (Set.ncard_le_ncard hcover ((windows_finite k m).union
    (bounded_finite k m _))).trans (Set.ncard_union_le A B)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
