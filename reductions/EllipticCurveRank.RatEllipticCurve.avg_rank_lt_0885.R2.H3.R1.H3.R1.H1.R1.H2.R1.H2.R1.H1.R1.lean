import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped Topology BigOperators

open private heightLE_finite positiveLocus selmerExcess from
  OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

private def ReducedPair (a b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ a ∧ p ^ 6 ∣ b)

private noncomputable def goodPairs (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ioc 0 n ×ˢ Finset.Ioc 0 (n ^ 2)).filter
    fun z => 27 * z.2 ^ 2 < 4 * z.1 ^ 3 ∧ ReducedPair z.1 z.2)

private noncomputable def density : ℝ :=
  4 / 5 * Real.sqrt (4 / 27) / (riemannZeta 10).re

private def signedB (s : Bool) (b : ℕ) : ℤ :=
  if s then (b : ℤ) else -(b : ℤ)

private lemma signedB_abs (s : Bool) (b : ℕ) : (signedB s b).natAbs = b := by
  cases s <;> simp [signedB]

private lemma signedB_square (s : Bool) (b : ℕ) : signedB s b ^ 2 = (b : ℤ) ^ 2 := by
  cases s <;> simp [signedB]

private lemma pair_spec {n : ℕ} (z : goodPairs n) :
    0 < z.val.1 ∧ z.val.1 ≤ n ∧ 0 < z.val.2 ∧
      27 * z.val.2 ^ 2 < 4 * z.val.1 ^ 3 ∧ ReducedPair z.val.1 z.val.2 := by
  have h := z.property
  simp only [goodPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
    Finset.mem_Ioc] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.2.1, h.2.2⟩

private def toCurve {n : ℕ} (s : Bool) (z : goodPairs n) : RatEllipticCurve where
  A := -(z.val.1 : ℤ)
  B := signedB s z.val.2
  reduced p hp h := by
    apply (pair_spec z).2.2.2.2 p hp
    rcases h with ⟨ha, hb⟩
    have ha' := Int.natAbs_dvd_natAbs.mpr ha
    have hb' := Int.natAbs_dvd_natAbs.mpr hb
    simpa [signedB_abs] using And.intro ha' hb'
  Δ_ne_zero := by
    rw [signedB_square]
    have h : 27 * (z.val.2 : ℤ) ^ 2 < 4 * (z.val.1 : ℤ) ^ 3 := by
      exact_mod_cast (pair_spec z).2.2.2.1
    rw [neg_pow]
    norm_num
    linarith

private lemma curve_discr {n : ℕ} (s : Bool) (z : goodPairs n) :
    4 * (toCurve s z).A ^ 3 + 27 * (toCurve s z).B ^ 2 < 0 := by
  change 4 * (-(z.val.1 : ℤ)) ^ 3 + 27 * signedB s z.val.2 ^ 2 < 0
  rw [signedB_square, neg_pow]
  norm_num
  have h : 27 * (z.val.2 : ℤ) ^ 2 < 4 * (z.val.1 : ℤ) ^ 3 := by
    exact_mod_cast (pair_spec z).2.2.2.1
  linarith

private lemma height_eq {E : RatEllipticCurve} (h : 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) :
    E.naiveHeight = 4 * E.A.natAbs ^ 3 := by
  have hn : E.A < 0 := by
    by_contra! hnon
    exact (not_lt_of_ge (by positivity : 0 ≤ 4 * E.A ^ 3 + 27 * E.B ^ 2)) h
  have ha : (E.A.natAbs : ℤ) = -E.A := by omega
  have hB (b : ℤ) : (b.natAbs : ℤ) ^ 2 = b ^ 2 := by
    by_cases hb : 0 ≤ b
    · rw [show (b.natAbs : ℤ) = b by omega]
    · rw [show (b.natAbs : ℤ) = -b by omega]
      ring
  have hlt : (27 : ℤ) * (E.B.natAbs : ℤ) ^ 2 ≤ 4 * (E.A.natAbs : ℤ) ^ 3 := by
    rw [ha, hB, neg_pow]
    norm_num
    linarith
  exact max_eq_left (by exact_mod_cast hlt)

private def embed (n : ℕ) (x : Bool × ↥(goodPairs n)) : positiveLocus (4 * n ^ 3) :=
  ⟨toCurve x.1 x.2, by
    have hd := curve_discr x.1 x.2
    refine ⟨?_, hd⟩
    change (toCurve x.1 x.2).naiveHeight ≤ 4 * n ^ 3
    rw [height_eq hd]
    change 4 * (-(x.2.val.1 : ℤ)).natAbs ^ 3 ≤ 4 * n ^ 3
    simpa using Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (pair_spec x.2).2.1 3)⟩

private lemma embed_injective (n : ℕ) : Function.Injective (embed n) := by
  rintro ⟨s, z⟩ ⟨t, w⟩ h
  have ha : z.val.1 = w.val.1 := by
    have ha' := congrArg (fun E : positiveLocus (4 * n ^ 3) => E.val.A.natAbs) h
    simpa [embed, toCurve] using ha'
  have hb : z.val.2 = w.val.2 := by
    have hb' := congrArg (fun E : positiveLocus (4 * n ^ 3) => E.val.B.natAbs) h
    simpa [embed, toCurve, signedB_abs] using hb'
  have hz : z = w := Subtype.ext (Prod.ext ha hb)
  subst w
  have hB : signedB s z.val.2 = signedB t z.val.2 :=
    congrArg (fun E : positiveLocus (4 * n ^ 3) => E.val.B) h
  have hpos : 0 < z.val.2 := (pair_spec z).2.2.1
  have hs : s = t := by cases s <;> cases t <;> simp_all [signedB]
  subst t
  rfl

private lemma count_le (n : ℕ) :
    2 * ((goodPairs n).card : ℝ) ≤ ((positiveLocus (4 * n ^ 3)).ncard : ℝ) := by
  have hp := (heightLE_finite (4 * n ^ 3)).subset
    (show positiveLocus (4 * n ^ 3) ⊆ heightLE (4 * n ^ 3) from fun _ h => h.1)
  letI : Finite ↥(positiveLocus (4 * n ^ 3)) := hp
  have h := Nat.card_le_card_of_injective (embed n) (embed_injective n)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Nat.card_eq_fintype_card (α := ↥(goodPairs n)), Fintype.card_coe, Nat.card_coe_set_eq] at h
  norm_num at h
  exact_mod_cast h

private def cutoff (H : ℕ) : ℕ := Nat.findGreatest (fun n => 4 * n ^ 3 ≤ H) H

private lemma cutoff_spec (H : ℕ) : 4 * cutoff H ^ 3 ≤ H :=
  Nat.findGreatest_spec (P := fun n => 4 * n ^ 3 ≤ H) (Nat.zero_le H) (by simp)

private lemma cutoff_le (H n : ℕ) (h : 4 * n ^ 3 ≤ H) : n ≤ cutoff H := by
  have hpow : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  exact Nat.le_findGreatest (P := fun n => 4 * n ^ 3 ≤ H) (by omega) h

private lemma cutoff_tendsto : Tendsto cutoff atTop atTop :=
  tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (4 * n ^ 3)).mono fun H h => cutoff_le H n h

private lemma locus_eq (H : ℕ) : positiveLocus H = positiveLocus (4 * cutoff H ^ 3) := by
  ext E
  change (E.naiveHeight ≤ H ∧ _) ↔ (E.naiveHeight ≤ 4 * cutoff H ^ 3 ∧ _)
  constructor
  · rintro ⟨hh, hd⟩
    rw [height_eq hd] at hh ⊢
    exact ⟨Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (cutoff_le H _ hh) 3), hd⟩
  · rintro ⟨hh, hd⟩
    exact ⟨hh.trans (cutoff_spec H), hd⟩

/-- The nontrivial Selmer-class volume bound at cubic heights.
The classical estimate is the positive-discriminant case of Bhargava–Shankar,
arXiv:1312.7859, Section 4.2. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∑ᶠ E : positiveLocus (4 * n ^ 3), selmerExcess E.1) ≤
      (5 + ε) * density * (n : ℝ) ^ (5 / 2 : ℝ)

/-- Lower density of reduced pairs in the positive quadrant of the coefficient region. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (1 - δ) * density * (n : ℝ) ^ (5 / 2 : ℝ) ≤ 2 * ((goodPairs n).card : ℝ)

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hMean hCount ε hε
  let t := ε / (6 + ε)
  have ht : 0 < t := div_pos hε (by positivity)
  have hcoeff : (5 + ε) * (1 - t) = 5 + t := by
    dsimp [t]
    field_simp
    ring
  have hCubic : ∀ᶠ n : ℕ in atTop,
      (∑ᶠ E : positiveLocus (4 * n ^ 3), selmerExcess E.1) ≤
        (5 + ε) * ((positiveLocus (4 * n ^ 3)).ncard : ℝ) := by
    filter_upwards [hMean t ht, hCount t ht] with n hM hN
    calc
      _ ≤ (5 + t) * density * (n : ℝ) ^ (5 / 2 : ℝ) := hM
      _ = (5 + ε) * ((1 - t) * density * (n : ℝ) ^ (5 / 2 : ℝ)) := by rw [← hcoeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN.trans (count_le n)) (by positivity)
  filter_upwards [cutoff_tendsto.eventually hCubic] with H hH
  change (∑ᶠ E : positiveLocus H, selmerExcess E.1) ≤ (5 + ε) * ((positiveLocus H).ncard : ℝ)
  rw [locus_eq H]
  exact hH

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
