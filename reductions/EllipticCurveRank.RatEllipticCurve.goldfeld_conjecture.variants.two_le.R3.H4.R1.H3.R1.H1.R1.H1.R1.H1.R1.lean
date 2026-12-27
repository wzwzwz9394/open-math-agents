import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1
 
/-! Reduce the primary Selmer rank tail to a first moment of the classical two-Selmer group. -/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1

open EllipticCurveRank Filter WeierstrassCurve
open scoped BigOperators Topology

open private trivialTwoTorsion initialTail density in
  OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1.H1

open private corankAtLeastTwo in OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H3
open private selmerTwoInf in corankAtLeastTwo
open private toPrimaryH1 in OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H1
open private hasRank in initialTail
open private stableSel in OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H2
open private sel in stableSel

/-- The coefficient inclusion maps the finite Selmer group onto the two-torsion
of the primary Selmer group. -/
private def coefficientLift : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ), d ≠ 0 →
    ∀ x : selmerTwoInf (E.quadraticTwist d), (2 : ℕ) • x = 0 →
      ∃ y : sel (E.quadraticTwist d) 0, toPrimaryH1 (E.quadraticTwist d) 1 y.1 = x.1

private noncomputable def positiveSquarefree (H : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc 1 (H : ℤ)).filter Squarefree

private noncomputable def finiteSelmerMoment (E : RatEllipticCurve) (H : ℕ) : ℝ :=
  (∑ d ∈ positiveSquarefree H, (Nat.card (sel (E.quadraticTwist d) 0) : ℝ)) /
    (RatEllipticCurve.twistIndexLE H).ncard

private lemma card_bound (hLift : coefficientLift) (E : RatEllipticCurve)
    {d : ℤ} (hd : d ≠ 0) {r : ℕ} (hr : hasRank E d 0 r)
    [Finite (sel (E.quadraticTwist d) 0)] :
    2 ^ r ≤ Nat.card (sel (E.quadraticTwist d) 0) := by
  classical
  obtain ⟨f, hf⟩ := hr
  have killed (v : Fin r → ZMod (2 ^ (0 + 1))) : (2 : ℕ) • f v = 0 := by
    rw [← map_nsmul, show (2 : ℕ) • v = 0 from ?_, map_zero]
    funext i
    change (2 : ℕ) • (v i : ZMod 2) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  choose lift hlift using fun v ↦ hLift E d hd (f v) (killed v)
  have hInjective : Function.Injective lift := by
    intro a b h
    apply hf
    apply Subtype.ext
    exact (hlift a).symm.trans ((congrArg (fun y : sel (E.quadraticTwist d) 0 ↦
      toPrimaryH1 (E.quadraticTwist d) 1 y.1) h).trans (hlift b))
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, Nat.zero_add, pow_one] using Nat.card_le_card_of_injective lift hInjective

open private twists in density

private lemma mem_positiveSquarefree {H : ℕ} {d : ℤ} :
    d ∈ positiveSquarefree H ↔ d ∈ RatEllipticCurve.twistIndexLE H ∧ 0 < d ∧ Squarefree d := by
  classical
  simp only [positiveSquarefree, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, hH⟩, hs⟩
    have hp : 0 < d := by omega
    exact ⟨⟨ne_of_gt hp, by simpa only [abs_of_pos hp] using hH⟩, hp, hs⟩
  · rintro ⟨hd, hp, hs⟩
    exact ⟨⟨by omega, by simpa only [abs_of_pos hp] using hd.2⟩, hs⟩

private lemma moment_bound (hLift : coefficientLift) (E : RatEllipticCurve)
    (hFinite : ∀ d : ℤ, 0 < d → Squarefree d → Finite (sel (E.quadraticTwist d) 0))
    (B H : ℕ) :
    (B : ℝ) * density (initialTail E B) H ≤ finiteSelmerMoment E H := by
  classical
  let high := (positiveSquarefree H).filter (initialTail E B)
  have heq : twists (initialTail E B) H = ↑high := by
    ext d
    change (d ∈ RatEllipticCurve.twistIndexLE H ∧ 0 < d ∧ Squarefree d ∧ initialTail E B d) ↔
      d ∈ high
    rw [show d ∈ high ↔ d ∈ positiveSquarefree H ∧ initialTail E B d by simp [high],
      mem_positiveSquarefree]
    tauto
  rw [density, heq, Set.ncard_coe_finset, ← mul_div_assoc, finiteSelmerMoment]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    (B : ℝ) * (high.card : ℝ) = ∑ _d ∈ high, (B : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ high, (Nat.card (sel (E.quadraticTwist d) 0) : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have ⟨hm, hr⟩ := Finset.mem_filter.mp hd
      have ⟨hi, hp, hs⟩ := mem_positiveSquarefree.mp hm
      haveI := hFinite d hp hs
      have hLower := card_bound hLift E hi.1 (show hasRank E d 0 (B + 3) from hr)
      have hPow := Nat.lt_two_pow_self (n := B + 3)
      exact Nat.cast_le.mpr (by omega)
    _ ≤ ∑ d ∈ positiveSquarefree H, (Nat.card (sel (E.quadraticTwist d) 0) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ Nat.cast_nonneg _)

def H1 : Prop := coefficientLift

/-- Finiteness and a bounded first moment of the classical two-Selmer group.
For trivial rational two-torsion the coefficient module is irreducible. The
Tamagawa ratios in Smith, arXiv:2207.05143, Theorem 2.6, are then one. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve, trivialTwoTorsion E →
    (∀ d : ℤ, 0 < d → Squarefree d → Finite (sel (E.quadraticTwist d) 0)) ∧
      ∃ C : ℝ, ∀ᶠ H in atTop, finiteSelmerMoment E H ≤ C

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro hLift hMoment E hE ε hε
  obtain ⟨hFinite, C, hC⟩ := hMoment E hE
  obtain ⟨B, hB⟩ := exists_nat_gt (C / ε)
  have hεB : C < (B : ℝ) * ε := (div_lt_iff₀ hε).mp hB
  refine ⟨B, ?_⟩
  filter_upwards [hC] with H hH
  have hm := (moment_bound hLift E hFinite B H).trans hH
  by_contra! h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B)).trans hm)) hεB

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
