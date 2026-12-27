import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Count prime starts by their gap and shift. Remove repeated cells and rectangles
before counting incidences among the remaining gaps and shifts.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private def eligible (k m p p' j : ℕ) : Prop :=
  let d := p' - p
  let t := fixedCoefficient k m p p'
  let x := modulus m * j
  let r := d / 2
  p ^ 4 * modulus m ≤ (m + height k m) * height k m ∧
  ⌊cutoff k m⌋₊ < p ∧
  witness k m p p' j t ∧
  coefficientLimit (height k m) (modulus m) (modulus m) d < t ∧
  d / slopeDivisor (modulus m) < t ∧
  t ≤ d ^ 3 ∧
  Nat.ModEq (4 * r ^ 3) ((t / 2) * p ^ 2 + r * x) (p * x) ∧
  p ∉ windows k m ∧ t.gcd (d ^ 3) ∣ 8 * x


private noncomputable def startValue (k m p : ℕ) : ℕ :=
  cofactor k m p * p ^ 2

private lemma cofactor_lt_square {k m p p' j : ℕ} (hp : eligible k m p p' j) :
    cofactor k m p' < p ^ 2 := by
  obtain ⟨_, _, hw, _, _, ht, _⟩ := hp
  have hprime : p.Prime := hw.1.1.2.1.1.1.1
  let d := p' - p
  have hpd : 0 < p ^ 2 := pow_pos hprime.pos 2
  have hdiv : cofactor k m p' * d ^ 3 / p ^ 2 < d ^ 3 :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ht
  have hmul := (Nat.div_lt_iff_lt_mul hpd).mp hdiv
  rw [Nat.mul_comm (d ^ 3)] at hmul
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma partner_unique {k m p p' q q' j : ℕ}
    (hp : eligible k m p p' j) (hq : eligible k m q q' j)
    (hval : startValue k m p = startValue k m q) : p' = q' := by
  have hpw := hp.2.2.1
  have hqw := hq.2.2.1
  have hpPrime : p'.Prime := hpw.1.1.2.1.2.1.1.1
  have hqPrime : q'.Prime := hqw.1.1.2.1.2.1.1.1
  have hpLt : p < p' := hpw.1.1.2.1.2.2.1.1.1
  have hqLt : q < q' := hqw.1.1.2.1.2.2.1.1.1
  have hvp := hpw.2.2.1.2.2
  have hvq := hqw.2.2.1.2.2
  change cofactor k m p' * p' ^ 2 = startValue k m p + modulus m * j at hvp
  change cofactor k m q' * q' ^ 2 = startValue k m q + modulus m * j at hvq
  have hmul : cofactor k m p' * p' ^ 2 = cofactor k m q' * q' ^ 2 := by rw [hvp, hvq, hval]
  by_contra hne
  have hcop := ((Nat.coprime_primes hpPrime hqPrime).mpr hne).pow 2 2
  have hq_dvd : q' ^ 2 ∣ cofactor k m p' := by
    apply hcop.symm.dvd_of_dvd_mul_right
    rw [hmul]
    exact dvd_mul_left _ _
  have hp_dvd : p' ^ 2 ∣ cofactor k m q' := by
    apply hcop.dvd_of_dvd_mul_right
    rw [← hmul]
    exact dvd_mul_left _ _
  have hp_pos : 0 < cofactor k m p' := by
    have hp_core : p' ∈ core k m := hpw.1.1.2.1.2.1
    exact (Nat.zero_le _).trans_lt hp_core.1.2.2.2.1
  have hq_pos : 0 < cofactor k m q' := by
    have hq_core : q' ∈ core k m := hqw.1.1.2.1.2.1
    exact (Nat.zero_le _).trans_lt hq_core.1.2.2.2.1
  have hpq : p' ^ 2 < q ^ 2 := (Nat.le_of_dvd hq_pos hp_dvd).trans_lt (cofactor_lt_square hq)
  have hqp : q' ^ 2 < p ^ 2 := (Nat.le_of_dvd hp_pos hq_dvd).trans_lt (cofactor_lt_square hp)
  have hpp := Nat.pow_le_pow_left hpLt.le 2
  have hqq := Nat.pow_le_pow_left hqLt.le 2
  omega

private def edge (k m d j : ℕ) : Set ℕ :=
  {p | ∃ p', eligible k m p p' j ∧ p' - p = d}

private theorem edge_start_inj {k m d j p q : ℕ} (hp : p ∈ edge k m d j) (hq : q ∈ edge k m d j)
    (hval : startValue k m p = startValue k m q) : p = q := by
  obtain ⟨p', hp, hd⟩ := hp
  obtain ⟨q', hq, hd'⟩ := hq
  have heq := partner_unique hp hq hval
  have hpLt : p < p' := hp.2.2.1.1.1.2.1.2.2.1.1.1
  have hqLt : q < q' := hq.2.2.1.1.1.2.1.2.2.1.1.1
  omega

private def collision (k m : ℕ) : Set ℕ :=
  {p | ∃ d j, p ∈ edge k m d j ∧ ∃ q ∈ edge k m d j, startValue k m q ≠ startValue k m p}

private def rectangle (k m : ℕ) : Set ℕ :=
  {p | ∃ d d' j j', p ∈ edge k m d j ∧ d ≠ d' ∧ j ≠ j' ∧
    (edge k m d' j).Nonempty ∧ (edge k m d j').Nonempty ∧ (edge k m d' j').Nonempty}

private def cleanEdge (k m d j : ℕ) : Set ℕ :=
  edge k m d j \ (collision k m ∪ rectangle k m)

private noncomputable def gapIndices (k m : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Nat.sqrt (height k m))

private noncomputable def shiftIndices (k m : ℕ) : Finset ℕ :=
  Finset.Icc 1 (height k m / modulus m)

private def clean (k m : ℕ) : Set ℕ :=
  ⋃ j ∈ shiftIndices k m, ⋃ d ∈ gapIndices k m, cleanEdge k m d j

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ => ((collision k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ => ((rectangle k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

/-- Count incidences when two distinct columns share at most one row. -/
def H3 : Prop :=
  ∀ (D J : Finset ℕ) (neighbors : ℕ → Finset ℕ) (K : ℕ),
    (∀ j, neighbors j ⊆ D) →
    (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' →
      Disjoint (neighbors j).offDiag (neighbors j').offDiag) →
    (∑ j ∈ J, (neighbors j).card) * K ≤ J.card * K ^ 2 + D.card * D.card

section ReductionLemmas
private lemma eligible_bounds {k m p p' j : ℕ} (hp : eligible k m p p' j) :
    p ≤ m + height k m ∧ p' - p ∈ Finset.Icc 1 (Nat.sqrt (height k m)) ∧
      j ∈ Finset.Icc 1 (height k m / modulus m) := by
  have hw := hp.2.2.1
  have hpCore : p ∈ core k m := hw.1.1.2.1.1
  have hpLt : p < p' := hw.1.1.2.1.2.2.1.1.1
  have hmod : 0 < modulus m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨(Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hpCore.1.2.2.1,
    Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt'.mpr hw.2.2.2.1⟩,
    Finset.mem_Icc.mpr ⟨hw.2.2.1.1, (Nat.le_div_iff_mul_le hmod).mpr ?_⟩⟩
  exact (Nat.mul_comm _ _).trans_le hw.2.2.1.2.1


private lemma collision_finite (k m : ℕ) : (collision k m).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  rintro p ⟨d, j, ⟨p', hp, _⟩, _⟩
  exact (eligible_bounds hp).1

private lemma rectangle_finite (k m : ℕ) : (rectangle k m).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  rintro p ⟨d, d', j, j', ⟨p', hp, _⟩, _⟩
  exact (eligible_bounds hp).1

private lemma clean_finite (k m : ℕ) : (clean k m).Finite := by
  apply (Set.finite_Iic (m + height k m)).subset
  intro p hp
  obtain ⟨j, _, hp⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨d, _, ⟨⟨p', hp, _⟩, _⟩⟩ := Set.mem_iUnion₂.mp hp
  exact (eligible_bounds hp).1

private lemma cover (k m : ℕ) :
    bounded k m (fun p p' j => p ∉ windows k m ∧
      (fixedCoefficient k m p p').gcd ((p' - p) ^ 3) ∣ 8 * (modulus m * j)) ⊆
      (collision k m ∪ rectangle k m) ∪ clean k m := by
  rintro p ⟨hcurv, hcut, p', j, hw, hc, ht, hb, hm, hcnd⟩
  let d := p' - p
  have hp : eligible k m p p' j := ⟨hcurv, hcut, hw, hc, ht, hb, hm, hcnd⟩
  have ⟨_, hd, hj⟩ := eligible_bounds hp
  by_cases hbad : p ∈ collision k m ∪ rectangle k m
  · exact Or.inl hbad
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj,
      Set.mem_iUnion₂.mpr ⟨d, hd, ⟨⟨p', hp, rfl⟩, hbad⟩⟩⟩)

open Finset

private noncomputable def neighbors (k m j : ℕ) : Finset ℕ := by
  classical
  exact (gapIndices k m).filter (fun d => (cleanEdge k m d j).Nonempty)

private lemma mem_neighbors {k m d j : ℕ} :
    d ∈ neighbors k m j ↔ d ∈ gapIndices k m ∧ (cleanEdge k m d j).Nonempty := by
  classical
  simp [neighbors]

private lemma cleanEdge_subsingleton (k m d j : ℕ) : (cleanEdge k m d j).Subsingleton := by
  intro p hp q hq
  by_contra hn
  apply hp.2
  refine Or.inl ⟨d, j, hp.1, q, hq.1, fun heq => hn ?_⟩
  exact edge_start_inj hp.1 hq.1 heq.symm

private lemma cleanEdge_union_count (k m j : ℕ) :
    (⋃ d ∈ gapIndices k m, cleanEdge k m d j).ncard ≤ (neighbors k m j).card := by
  classical
  have hsum := (gapIndices k m).set_ncard_biUnion_le (fun d => cleanEdge k m d j)
  have hs (d : ℕ) : (cleanEdge k m d j).ncard ≤
      if (cleanEdge k m d j).Nonempty then 1 else 0 := by
    by_cases h : (cleanEdge k m d j).Nonempty
    · rw [if_pos h]
      have hsub := cleanEdge_subsingleton k m d j
      exact (Set.ncard_le_one hsub.finite).mpr hsub
    · rw [if_neg h, Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
  calc
    _ ≤ ∑ d ∈ gapIndices k m, (cleanEdge k m d j).ncard := hsum
    _ ≤ ∑ d ∈ gapIndices k m, (if (cleanEdge k m d j).Nonempty then 1 else 0) :=
      Finset.sum_le_sum fun d _ => hs d
    _ = _ := by rw [neighbors, Finset.card_filter]

private lemma neighbors_disjoint {k m j j' : ℕ} (hne : j ≠ j') :
    Disjoint (neighbors k m j).offDiag (neighbors k m j').offDiag := by
  apply Finset.disjoint_left.mpr
  rintro ⟨d, d'⟩ hj hj'
  obtain ⟨hd, hd', hdd⟩ := Finset.mem_offDiag.mp hj
  obtain ⟨hj'd, hj'd', _⟩ := Finset.mem_offDiag.mp hj'
  obtain ⟨p, hp⟩ := (mem_neighbors.mp hd).2
  obtain ⟨q, hq⟩ := (mem_neighbors.mp hd').2
  obtain ⟨u, hu⟩ := (mem_neighbors.mp hj'd).2
  obtain ⟨v, hv⟩ := (mem_neighbors.mp hj'd').2
  exact hp.2 (Or.inr ⟨d, d', j, j', hp.1, hdd, hne, ⟨q, hq.1⟩, ⟨u, hu.1⟩, ⟨v, hv.1⟩⟩)

private lemma clean_bound (h3 : H3) (k m : ℕ) :
    (clean k m).ncard * Nat.sqrt (modulus m) ≤ 2 * height k m := by
  let h := height k m
  let w := modulus m
  let K := Nat.sqrt w
  let D := gapIndices k m
  let J := shiftIndices k m
  have hcard : (clean k m).ncard ≤ ∑ j ∈ J, (neighbors k m j).card := by
    calc
      _ ≤ ∑ j ∈ J, (⋃ d ∈ D, cleanEdge k m d j).ncard := J.set_ncard_biUnion_le _
      _ ≤ _ := Finset.sum_le_sum fun j _ => cleanEdge_union_count k m j
  have hd : D.card = Nat.sqrt h := by simp [D, gapIndices, h]
  have hj : J.card = h / w := by simp [J, shiftIndices, h, w]
  have hright : J.card * K ^ 2 ≤ h := by
    rw [hj]
    exact (Nat.mul_le_mul_left (h / w) (Nat.sqrt_le' w)).trans (Nat.div_mul_le_self h w)
  have hleft : D.card * D.card ≤ h := by
    rw [hd]
    exact Nat.sqrt_le h
  calc
    _ ≤ (∑ j ∈ J, (neighbors k m j).card) * K := Nat.mul_le_mul_right K hcard
    _ ≤ J.card * K ^ 2 + D.card * D.card :=
      h3 D J (neighbors k m) K (fun _ _ hd => (mem_neighbors.mp hd).1)
        (fun _ _ _ _ hne => neighbors_disjoint hne)
    _ ≤ 2 * h := by omega

private lemma scale_nonneg (k m : ℕ) : 0 ≤ scale k m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma clean_tendsto (h3 : H3) (k : ℕ) :
    Tendsto (fun m : ℕ => ((clean k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmod : Tendsto modulus atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp hlog)
  have hroot : Tendsto (fun m : ℕ => Nat.sqrt (modulus m)) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hmod.eventually_ge_atTop (n ^ 2)] with m hm
    exact Nat.le_sqrt'.2 hm
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) / (Nat.sqrt (modulus m) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hroot)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (scale_nonneg k m)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hM : 0 < scale k m := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hmodOne : 1 ≤ modulus m := le_max_left _ _
  have hone : 1 ≤ Nat.sqrt (modulus m) :=
    Nat.le_sqrt'.2 (by simpa only [one_pow] using hmodOne)
  have hK : (0 : ℝ) < Nat.sqrt (modulus m) := by
    exact_mod_cast (show 0 < Nat.sqrt (modulus m) by omega)
  apply (div_le_div_iff₀ hM hK).mpr
  have hcast : ((clean k m).ncard : ℝ) * (Nat.sqrt (modulus m) : ℝ) ≤
      2 * (height k m : ℝ) := by exact_mod_cast clean_bound h3 k m
  exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hM.le) (by norm_num))

end ReductionLemmas

theorem main : H1 → H2 → H3 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 k hk
  change Tendsto (fun m : ℕ =>
    ((bounded k m (fun p p' j => p ∉ windows k m ∧
      (fixedCoefficient k m p p').gcd ((p' - p) ^ 3) ∣ 8 * (modulus m * j))).ncard : ℝ) /
      scale k m) atTop (𝓝 0)
  have hlim := ((h1 k hk).add (h2 k hk)).add (clean_tendsto h3 k)
  simp only [add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (scale_nonneg k m)) ?_ hlim
  apply Filter.Eventually.of_forall
  intro m
  have hfin := ((collision_finite k m).union (rectangle_finite k m)).union (clean_finite k m)
  have hsub := Set.ncard_le_ncard (cover k m) hfin
  have hleft := Set.ncard_union_le (collision k m) (rectangle k m)
  have hall := Set.ncard_union_le (collision k m ∪ rectangle k m) (clean k m)
  have hcard : (bounded k m (fun p p' j => p ∉ windows k m ∧
      (fixedCoefficient k m p p').gcd ((p' - p) ^ 3) ∣ 8 * (modulus m * j))).ncard ≤
      (collision k m).ncard + (rectangle k m).ncard + (clean k m).ncard := by omega
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (scale_nonneg k m)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
