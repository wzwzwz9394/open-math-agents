import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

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

private def targetSet (k m : ℕ) : Set ℕ :=
  {p | ⌊primeCutoff k m⌋₊ < p ∧ ∃ p', pairData k m p p'}

-- The same pair supplies all three bounds.
private def strongPair (k m p p' : ℕ) : Prop :=
  let q := cofactor k m
  let d := p' - p
  let e := q p - q p'
  pair k m p p' ∧ 2 * q p' * d ≤ e * p ∧
    p ^ 2 ≤ q p' * d ^ 3 ∧ m ^ 2 ≤ (d * e) ^ 9

private def shiftFiber (k m j : ℕ) : Set ℕ :=
  {p | ∃ p', pair k m p p' ∧ shift k m p p' j}

private def rareFiber (k m j : ℕ) : Set ℕ :=
  if (shiftFiber k m j).ncard ≤ Nat.sqrt (modulus m) then shiftFiber k m j else ∅

private def rareShifts (k m : ℕ) : Set ℕ :=
  ⋃ j ∈ Finset.Icc 1 (height k m / modulus m), rareFiber k m j

private def commonShift (k m p p' : ℕ) : Prop :=
  ∃ j, shift k m p p' j ∧ Nat.sqrt (modulus m) < (shiftFiber k m j).ncard

private def shortPrimeGap (k m : ℕ) : Set ℕ :=
  {p | ∃ p', strongPair k m p p' ∧ commonShift k m p p' ∧
    (p' - p) ^ 2 ≤ height k m ∧ p ^ 8 ≤ (m + height k m) ^ 2 * height k m ^ 3}

private def longPrimeGap (k m : ℕ) : Set ℕ :=
  {p | ∃ p', strongPair k m p p' ∧ commonShift k m p p' ∧
    height k m < (p' - p) ^ 2 ∧ height k m * (frequency k m - 1) ^ 2 < p ^ 2}

def H1 : Prop :=
  ∀ h p d a e x : ℕ,
    0 < d → Even d → h < p → 2 * h ≤ p → x ≤ h → p + d ≤ a →
    a * (p + d) ^ 2 = (a + e) * p ^ 2 + x →
    2 * a * d ≤ e * p ∧ p ^ 2 ≤ a * d ^ 3 ∧
      (a * (p + d) ^ 2) ^ 2 ≤ (d * e) ^ 9

def H2 : Prop :=
  ∀ (bound cap : ℕ) (fiber : ℕ → Set ℕ),
    (⋃ j ∈ Finset.Icc 1 bound,
      if (fiber j).ncard ≤ cap then fiber j else ∅).ncard ≤ bound * cap

def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Tendsto (fun m : ℕ => ((shortPrimeGap k m).ncard : ℝ) / scale k m)
    atTop (𝓝 0)

def H4 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Tendsto (fun m : ℕ => ((longPrimeGap k m).ncard : ℝ) / scale k m)
    atTop (𝓝 0)

section ReductionLemmas

private lemma pair_strong (bounds : H1) {k m p p' : ℕ} (hm : 1 ≤ m)
    (hlog : 1 ≤ Real.log (m : ℝ)) (hpair : pair k m p p') :
    strongPair k m p p' := by
  let h := height k m
  let d := p' - p
  let a := cofactor k m p'
  let e := cofactor k m p - a
  have hpdata := hpair
  rcases hpdata with ⟨_, ⟨hp, hp', ⟨⟨hpp', _⟩, hq, _, _⟩, j, _, hj, hshift⟩, _⟩
  have hd : 0 < d := Nat.sub_pos_of_lt hpp'
  have hhd : p + d = p' := Nat.add_sub_of_le hpp'.le
  have hae : a + e = cofactor k m p := Nat.add_sub_of_le hq.le
  have hM : 1 ≤ scale k m :=
    Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
  have hh1 : 1 ≤ h := (Nat.one_le_floor_iff _).2 hM
  have hPh : 2 * h ≤ ⌊2 * scale k m * Real.sqrt (Real.log (m : ℝ))⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ 2 * scale k m :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hlog)
  have h2h : 2 * h < p := hPh.trans_lt hp.1.2.2.2.2.1
  obtain ⟨u, hu⟩ := hp.1.1.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := hp'.1.1.odd_of_ne_two (by omega)
  have hdEven : Even d := ⟨v - u, by omega⟩
  have hp'0 : 0 < p' := by omega
  have ha : p' ≤ a := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp'0 2)).2
    simpa only [pow_succ, mul_comm] using hp'.1.2.2.1
  have hshift' : a * (p + d) ^ 2 = (a + e) * p ^ 2 + modulus m * j := by
    simpa only [hhd, hae] using hshift
  have ha' : p + d ≤ a := by rw [hhd]; exact ha
  obtain ⟨hslope, hcubic, hproduct⟩ :=
    bounds h p d a e (modulus m * j) hd hdEven hp.1.2.1 h2h.le hj ha' hshift'
  have hm' : m ≤ a * p' ^ 2 := by
    have ht : m - 1 < a * p' ^ 2 :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp'0 2)).1 hp'.1.2.2.2.1
    omega
  refine ⟨hpair, hslope, hcubic, ?_⟩
  exact (Nat.pow_le_pow_left hm' 2).trans (by simpa only [hhd] using hproduct)

private lemma short_gap_bound {k m p p' : ℕ}
    (hpair : strongPair k m p p') (hd : (p' - p) ^ 2 ≤ height k m) :
    p ^ 8 ≤ (m + height k m) ^ 2 * height k m ^ 3 := by
  let d := p' - p
  let a := cofactor k m p'
  have hlt : p < p' := hpair.1.2.1.2.2.1.1.1
  have hcubic : p ^ 2 ≤ a * d ^ 3 := hpair.2.2.1
  have hnext : a * p' ^ 2 ≤ m + height k m := Nat.div_mul_le_self _ _
  have hfourth : p ^ 4 ≤ (m + height k m) * d ^ 3 := by
    calc
      _ = p ^ 2 * p ^ 2 := by ring
      _ ≤ (a * d ^ 3) * p' ^ 2 :=
        Nat.mul_le_mul hcubic (Nat.pow_le_pow_left hlt.le 2)
      _ = (a * p' ^ 2) * d ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hnext
  calc
    _ = (p ^ 4) ^ 2 := by ring
    _ ≤ ((m + height k m) * d ^ 3) ^ 2 := Nat.pow_le_pow_left hfourth 2
    _ = (m + height k m) ^ 2 * (d ^ 2) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3)

private lemma long_gap_bound {k m p p' : ℕ}
    (hpair : strongPair k m p p') (hd : height k m < (p' - p) ^ 2) :
    height k m * (frequency k m - 1) ^ 2 < p ^ 2 := by
  let f := frequency k m
  let d := p' - p
  obtain ⟨hlt, hclose⟩ := hpair.1.2.1.2.2.1.1
  have hf : f - 1 + 1 = f := Nat.sub_add_cancel (le_max_left _ _)
  have hmul := congrArg (fun t : ℕ => d * t) hf
  rw [Nat.mul_add, mul_one] at hmul
  have hpd : p + d = p' := Nat.add_sub_of_le hlt.le
  have hclose' : d * f < p' := hclose
  have hcut : d * (f - 1) < p := by omega
  calc
    _ ≤ d ^ 2 * (f - 1) ^ 2 := Nat.mul_le_mul_right _ hd.le
    _ = (d * (f - 1)) ^ 2 := by ring
    _ < p ^ 2 := Nat.pow_lt_pow_left hcut (by decide)

private lemma in_core {k m p p' : ℕ} (hp : pair k m p p') : p ∈ core k m :=
  hp.2.1.1

private lemma core_finite (k m : ℕ) : (core k m).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  intro p hp
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hp.1.2.2.1

private lemma rare_in_core {k m p : ℕ} (hp : p ∈ rareShifts k m) : p ∈ core k m := by
  classical
  simp only [rareShifts, Set.mem_iUnion] at hp
  obtain ⟨j, _, hj⟩ := hp
  unfold rareFiber at hj
  split at hj
  · obtain ⟨p', hpair, _⟩ := hj
    exact in_core hpair
  · exact hj.elim

private lemma target_subset (bounds : H1) {k m : ℕ}
    (hm : 1 ≤ m) (hmLog : 1 ≤ Real.log (m : ℝ)) :
    targetSet k m ⊆ (rareShifts k m ∪ shortPrimeGap k m) ∪ longPrimeGap k m := by
  classical
  rintro p ⟨hcut, p', hpData⟩
  have hp : pair k m p p' := ⟨hcut, hpData⟩
  obtain ⟨j, hj⟩ := hp.2.1.2.2.2
  by_cases hfiber : (shiftFiber k m j).ncard ≤ Nat.sqrt (modulus m)
  · apply Or.inl
    apply Or.inl
    have hw : 0 < modulus m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hjbound : j ≤ height k m / modulus m :=
      (Nat.le_div_iff_mul_le hw).2 (by simpa only [mul_comm] using hj.2.1)
    have hjmem : j ∈ Finset.Icc 1 (height k m / modulus m) :=
      Finset.mem_Icc.mpr ⟨hj.1, hjbound⟩
    have hjfiber : p ∈ shiftFiber k m j := ⟨p', hp, hj⟩
    have hjrare : p ∈ rareFiber k m j := by simpa only [rareFiber, if_pos hfiber] using hjfiber
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hjmem, hjrare⟩⟩
  have hcommon : commonShift k m p p' := ⟨j, hj, lt_of_not_ge hfiber⟩
  have hs := pair_strong bounds hm hmLog hp
  by_cases hd : (p' - p) ^ 2 ≤ height k m
  · exact Or.inl (Or.inr ⟨p', hs, hcommon, hd, short_gap_bound hs hd⟩)
  · have hd' : height k m < (p' - p) ^ 2 := lt_of_not_ge hd
    exact Or.inr ⟨p', hs, hcommon, hd', long_gap_bound hs hd'⟩

private lemma tendsto_rare (counts : H2) (k : ℕ) :
    Tendsto (fun m : ℕ => ((rareShifts k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfloor := tendsto_nat_floor_atTop.comp hlog
  have hmod : Tendsto modulus atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hfloor
  have hroot : Tendsto (fun m : ℕ => Nat.sqrt (modulus m)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hmod.eventually_ge_atTop (b ^ 2)] with m hm
    exact Nat.le_sqrt'.2 hm
  have hlim : Tendsto (fun m : ℕ => (1 : ℝ) / (Nat.sqrt (modulus m) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hroot)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  let J := height k m / modulus m
  let r := Nat.sqrt (modulus m)
  have hr : 0 < (r : ℝ) := by
    exact_mod_cast Nat.sqrt_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hM : 0 < scale k m :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hcount : (rareShifts k m).ncard ≤ J * r := counts J r (shiftFiber k m)
  have hnat : (rareShifts k m).ncard * r ≤ height k m := by
    calc
      _ ≤ (J * r) * r := Nat.mul_le_mul_right _ hcount
      _ = J * r ^ 2 := by ring
      _ ≤ J * modulus m := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ ≤ _ := Nat.div_mul_le_self _ _
  change ((rareShifts k m).ncard : ℝ) / scale k m ≤ 1 / (r : ℝ)
  rw [div_le_div_iff₀ hM hr, one_mul]
  exact (by exact_mod_cast hnat : ((rareShifts k m).ncard : ℝ) * r ≤ (height k m : ℝ)).trans
    (Nat.floor_le hM.le)

end ReductionLemmas

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro bounds hRare hShort hLong k hk
  change Tendsto (fun m : ℕ => ((targetSet k m).ncard : ℝ) / scale k m) atTop (𝓝 0)
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsum := ((tendsto_rare hRare k).add (hShort k hk)).add (hLong k hk)
  simp only [add_zero] at hsum
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hsum
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1] with m hm hmLog
  have hfinUnion : ((rareShifts k m ∪ shortPrimeGap k m) ∪ longPrimeGap k m).Finite := by
    apply (core_finite k m).subset
    rintro p ((hp | ⟨p', hp, _, _, _⟩) | ⟨p', hp, _, _, _⟩)
    · exact rare_in_core hp
    · exact in_core hp.1
    · exact in_core hp.1
  have hcount : (targetSet k m).ncard ≤
      (rareShifts k m).ncard + (shortPrimeGap k m).ncard + (longPrimeGap k m).ncard := by
    have hsub := Set.ncard_le_ncard (target_subset bounds hm hmLog) hfinUnion
    have hfirst := Set.ncard_union_le (rareShifts k m) (shortPrimeGap k m)
    have hlast := Set.ncard_union_le (rareShifts k m ∪ shortPrimeGap k m) (longPrimeGap k m)
    omega
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
