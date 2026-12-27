import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1
import Mathlib

/-! Transfer positive squarefree Selmer density bounds across signs and local square classes. -/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1

open EllipticCurveRank Filter
open scoped BigOperators Topology

open private largeCorank in
  OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1.H1

private def reflectedModel (E : RatEllipticCurve) : RatEllipticCurve where
  A := E.A
  B := -E.B
  reduced p hp := by simpa only [dvd_neg] using E.reduced p hp
  Δ_ne_zero := by simpa only [neg_sq] using E.Δ_ne_zero

private lemma reflected_twist (E : RatEllipticCurve) (d : ℤ) :
    (reflectedModel E).quadraticTwist (-d) = E.quadraticTwist d := by
  ext <;> simp [reflectedModel, RatEllipticCurve.quadraticTwist] <;> ring

private def hasRoot (E : RatEllipticCurve) : Prop :=
  ∃ x : ℚ, x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) = 0

private def positiveExceptions (E : RatEllipticCurve) (H : ℕ) : Set ℤ :=
  {d ∈ RatEllipticCurve.twistIndexLE H | 0 < d ∧ Squarefree d ∧ largeCorank E d}

private noncomputable def positiveDensity (E : RatEllipticCurve) (H : ℕ) : ℝ :=
  (positiveExceptions E H).ncard / (RatEllipticCurve.twistIndexLE H).ncard

open Polynomial in
private lemma hensel_square {p : ℕ} [Fact p.Prime] (u x : ℤ)
    (h : ‖((x * x - u : ℤ) : ℤ_[p])‖ < ‖((2 * x : ℤ) : ℤ_[p])‖ ^ 2) :
    IsSquare (u : ℤ_[p]) := by
  let F : Polynomial ℤ := X * X - C u
  have he (a : ℤ_[p]) : F.aeval a = a * a - u := by simp [F]
  have hd (a : ℤ_[p]) : F.derivative.aeval a = 2 * a := by
    simp [F, derivative_mul]
    ring
  have hb : ‖F.aeval (x : ℤ_[p])‖ < ‖F.derivative.aeval (x : ℤ_[p])‖ ^ 2 := by
    rw [he, hd]
    push_cast at h
    exact h
  obtain ⟨z, hz, _⟩ := hensels_lemma hb
  exact ⟨z, (sub_eq_zero.mp ((he z).symm.trans hz)).symm⟩

private lemma local_square_of_unit_congruence {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (h : (p : ℤ) ^ 3 ∣ x - y) :
    IsSquare ((x * y : ℤ) : ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  have hunit : ‖(x : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (le_of_not_gt ((PadicInt.norm_int_lt_one_iff_dvd _).not.mpr hx))
  have htwo : (p : ℝ)⁻¹ ≤ ‖(2 : ℤ_[p])‖ := by
    by_cases hp2 : p = 2
    · subst p
      exact (PadicInt.norm_p (p := 2)).symm.le
    · have hnd : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        intro hd
        have hd' : p ∣ 2 := by exact_mod_cast hd
        exact ((Nat.dvd_prime Nat.prime_two).mp hd').elim hp.ne_one hp2
      have hnorm : ‖(2 : ℤ_[p])‖ = 1 := by
        change ‖((2 : ℤ) : ℤ_[p])‖ = 1
        exact le_antisymm (PadicInt.norm_le_one _)
          (le_of_not_gt ((PadicInt.norm_int_lt_one_iff_dvd _).not.mpr hnd))
      have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      rw [hnorm]
      exact (inv_lt_one_of_one_lt₀ hp').le
  have hder : (p : ℝ)⁻¹ ≤ ‖((2 * x : ℤ) : ℤ_[p])‖ := by
    rw [Int.cast_mul, norm_mul, hunit, mul_one]
    exact htwo
  have hres : (p : ℤ) ^ 3 ∣ x * x - x * y := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right h x
  have herr := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (n := 3) (k := x * x - x * y)).mpr hres
  rw [zpow_neg, zpow_natCast, ← inv_pow] at herr
  have hinvPos : 0 < (p : ℝ)⁻¹ := by have := hp.pos; positivity
  have hinvLt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hstrict : ((p : ℝ)⁻¹) ^ 3 < ((p : ℝ)⁻¹) ^ 2 := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) hinvLt
  have hsq := hensel_square (x * y) x
    (herr.trans_lt (hstrict.trans_le (pow_le_pow_left₀ hinvPos.le hder 2)))
  exact hsq.map PadicInt.Coe.ringHom

private lemma local_square_of_squarefree_congruence {p : ℕ} [Fact p.Prime]
    {x y : ℤ} (hx : Squarefree x) (h : (p : ℤ) ^ 4 ∣ x - y) :
    IsSquare ((x * y : ℤ) : ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp3 : (p : ℤ) ^ 3 ∣ x - y := (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans h
  by_cases hpx : (p : ℤ) ∣ x
  · have hp_diff : (p : ℤ) ∣ x - y := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans hp3
    have hpy : (p : ℤ) ∣ y := by simpa using dvd_sub hpx hp_diff
    obtain ⟨u, hu⟩ := hpx
    obtain ⟨v, hv⟩ := hpy
    have hunit : ¬ (p : ℤ) ∣ u := by
      rintro ⟨w, hw⟩
      have hdiv : (p : ℤ) * p ∣ x := ⟨w, by rw [hu, hw, mul_assoc]⟩
      exact hp.not_isUnit (Int.ofNat_isUnit.mp (hx p hdiv))
    have hcongr : (p : ℤ) ^ 3 ∣ u - v := by
      rw [hu, hv, ← mul_sub, pow_succ'] at h
      exact (mul_dvd_mul_iff_left hp0).mp h
    rw [hu, hv, mul_mul_mul_comm, Int.cast_mul]
    exact (show IsSquare (((p : ℤ) * p : ℤ) : ℚ_[p]) from by
      rw [Int.cast_mul]
      exact ⟨_, rfl⟩).mul (local_square_of_unit_congruence hunit hcongr)
  · exact local_square_of_unit_congruence hpx hp3

private def badPrimeBound (E : RatEllipticCurve) : ℕ :=
  2 * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs

private def residueModulus (E : RatEllipticCurve) : ℕ :=
  badPrimeBound E ^ 4

private def residueExceptions (E : RatEllipticCurve) (r : ZMod (residueModulus E))
    (H : ℕ) : Set ℤ :=
  {d ∈ positiveExceptions E H | (d : ZMod (residueModulus E)) = r}

private noncomputable def residueDensity (E : RatEllipticCurve)
    (r : ZMod (residueModulus E)) (H : ℕ) : ℝ :=
  (residueExceptions E r H).ncard / (RatEllipticCurve.twistIndexLE H).ncard

private def localExceptions (E : RatEllipticCurve) (d₀ : ℤ) (H : ℕ) : Set ℤ :=
  {d ∈ positiveExceptions E H | ∀ (p : ℕ) [Fact p.Prime], p ∣ badPrimeBound E →
    IsSquare ((d * d₀ : ℤ) : ℚ_[p])}

private noncomputable def localDensity (E : RatEllipticCurve) (d₀ : ℤ) (H : ℕ) : ℝ :=
  (localExceptions E d₀ H).ncard / (RatEllipticCurve.twistIndexLE H).ncard

private lemma limit_of_local_class (E : RatEllipticCurve)
    (h : ∀ d₀ : ℤ, 0 < d₀ → Squarefree d₀ → Tendsto (localDensity E d₀) atTop (𝓝 0))
    (r : ZMod (residueModulus E)) : Tendsto (residueDensity E r) atTop (𝓝 0) := by
  by_cases hex : ∃ d₀ : ℤ, 0 < d₀ ∧ Squarefree d₀ ∧ (d₀ : ZMod (residueModulus E)) = r
  · obtain ⟨d₀, hp₀, hs₀, hr₀⟩ := hex
    refine squeeze_zero' (Eventually.of_forall fun H ↦ by unfold residueDensity; positivity)
      ?_ (h d₀ hp₀ hs₀)
    refine Eventually.of_forall fun H ↦ ?_
    unfold residueDensity localDensity
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    have finiteIndex : (RatEllipticCurve.twistIndexLE H).Finite :=
      (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).subset fun _ hd ↦ abs_le.mp hd.2
    refine Set.ncard_le_ncard ?_ (finiteIndex.subset fun _ hd ↦ hd.1.1)
    rintro d ⟨hd, hr⟩
    refine ⟨hd, fun p _ hp ↦ ?_⟩
    have hmod : (residueModulus E : ℤ) ∣ d - d₀ := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, hr, hr₀, sub_self]
    have hpow : (p : ℤ) ^ 4 ∣ (residueModulus E : ℤ) := by
      exact_mod_cast (show p ^ 4 ∣ residueModulus E from pow_dvd_pow_of_dvd hp 4)
    exact local_square_of_squarefree_congruence hd.2.2.1 (hpow.trans hmod)
  · have hempty (H : ℕ) : residueExceptions E r H = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro d ⟨hd, hr⟩
      exact hex ⟨d, hd.2.1, hd.2.2.1, hr⟩
    have hzero : residueDensity E r = (fun _ ↦ 0) := by
      funext H
      simp [residueDensity, hempty H]
    rw [hzero]
    exact tendsto_const_nhds

private lemma positive_of_residues (E : RatEllipticCurve)
    (h : ∀ r, Tendsto (residueDensity E r) atTop (𝓝 0)) :
    Tendsto (positiveDensity E) atTop (𝓝 0) := by
  have hd : 0 < (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs := Int.natAbs_pos.mpr E.Δ_ne_zero
  let : NeZero (residueModulus E) := ⟨by unfold residueModulus badPrimeBound; positivity⟩
  have hsum : Tendsto
      (fun H : ℕ ↦ ∑ r : ZMod (residueModulus E), ((residueExceptions E r H).ncard : ℝ) /
        (RatEllipticCurve.twistIndexLE H).ncard) atTop (𝓝 0) := by
    simpa only [residueDensity, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun r _ ↦ h r)
  refine squeeze_zero' (Eventually.of_forall fun H ↦ by unfold positiveDensity; positivity) ?_ hsum
  refine Eventually.of_forall fun H ↦ ?_
  rw [positiveDensity, ← Finset.sum_div, ← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have hcover : positiveExceptions E H = ⋃ r : ZMod (residueModulus E), residueExceptions E r H := by
    ext d
    constructor
    · intro hd
      exact Set.mem_iUnion.mpr ⟨(d : ZMod (residueModulus E)), hd, rfl⟩
    · intro hd
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hd
      exact hr.1
  rw [hcover]
  exact Set.ncard_iUnion_le_of_fintype _

private lemma count_le (E : RatEllipticCurve) (H : ℕ) :
    {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ largeCorank E d}.ncard ≤
      (positiveExceptions E H).ncard + (positiveExceptions (reflectedModel E) H).ncard := by
  let P := positiveExceptions E H
  let R := positiveExceptions (reflectedModel E) H
  have finiteIndex : (RatEllipticCurve.twistIndexLE H).Finite :=
    (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).subset fun _ hd ↦ abs_le.mp hd.2
  have finiteP : P.Finite := finiteIndex.subset fun _ hd ↦ hd.1
  have finiteR : R.Finite := finiteIndex.subset fun _ hd ↦ hd.1
  have cover :
      {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ largeCorank E d} ⊆
        P ∪ (fun d : ℤ ↦ -d) '' R := by
    rintro d ⟨hd, hsq, hcorank⟩
    by_cases hp : 0 < d
    · exact Or.inl ⟨hd, hp, hsq, hcorank⟩
    · right
      have hn : 0 < -d := by have := hd.1; omega
      have hb : -d ∈ RatEllipticCurve.twistIndexLE H := by
        exact ⟨neg_ne_zero.mpr hd.1, by simpa only [abs_neg] using hd.2⟩
      have hs : Squarefree (-d) := by
        rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.squarefree_natAbs]
        exact hsq
      have hc : largeCorank (reflectedModel E) (-d) := by
        unfold largeCorank
        rw [reflected_twist]
        exact hcorank
      exact ⟨-d, ⟨hb, hn, hs, hc⟩, neg_neg d⟩
  calc
    _ ≤ (P ∪ (fun d : ℤ ↦ -d) '' R).ncard :=
      Set.ncard_le_ncard cover (finiteP.union (finiteR.image _))
    _ ≤ P.ncard + ((fun d : ℤ ↦ -d) '' R).ncard := Set.ncard_union_le _ _
    _ = _ := by rw [Set.ncard_image_of_injective R neg_injective]

/-- Positive squarefree twist density for cubics with no rational root. -/
def H1 : Prop := ∀ E : RatEllipticCurve, ¬ hasRoot E →
  Tendsto (positiveDensity E) atTop (𝓝 0)

/-- Positive squarefree twists in each local square class for curves with a rational root. -/
def H2 : Prop := ∀ E : RatEllipticCurve, hasRoot E →
  ∀ d₀ : ℤ, 0 < d₀ → Squarefree d₀ → Tendsto (localDensity E d₀) atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1.H1 := by
  intro hNoRoot hRoot E
  classical
  have hPos (F : RatEllipticCurve) : Tendsto (positiveDensity F) atTop (𝓝 0) := by
    by_cases h : hasRoot F
    · exact positive_of_residues F (limit_of_local_class F (hRoot F h))
    · exact hNoRoot F h
  have hUpper : Tendsto (fun H ↦ positiveDensity E H + positiveDensity (reflectedModel E) H)
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hPos E).add (hPos (reflectedModel E))
  change Tendsto (fun H : ℕ ↦
    ({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ largeCorank E d}.ncard : ℝ) /
      (RatEllipticCurve.twistIndexLE H).ncard) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hUpper
  refine Eventually.of_forall fun H ↦ ?_
  simp only [positiveDensity, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_le E H)) (Nat.cast_nonneg _)

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1
