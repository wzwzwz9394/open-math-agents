import OMAReductions.R_oeis_a290653_R1

namespace OMA.R_oeis_a290653_R1_H2_R1

open OMA.S_oeis_a290653

/-- Exclude the three smallest tile counts left by the parent reduction. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → n ≤ 11 → ¬ HasPerfectDissection n


/-- For twelve, thirteen or fourteen tiles, a dissection would give a common integer
scale, increasing signed widths, and integer base heights along three axes.
Outgoing widths balance at each height. The difference between incoming and
outgoing edge counts records the two outer endpoints. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n < 15 → HasPerfectDissection n →
  ∃ (D : ℕ) (w : Fin n ↪o ℤ) (a : Fin 3 → Fin n → ℤ), 0 < D ∧ D^2 ≤ 3^n ∧
    (∀ v, w v ≠ 0) ∧ 7 ≤ (Finset.univ.filter (fun v => 0 < w v)).card ∧
    4 ≤ (Finset.univ.filter (fun v => w v < 0)).card ∧
    (∀ i, (∀ v, 0 ≤ a i v ∧ a i v < D ∧ 0 ≤ a i v + w v ∧ a i v + w v ≤ D) ∧
      (∀ h, (∑ v, if a i v = h then w v else 0) = if h = 0 then (D : ℤ) else 0) ∧
      (∀ h, ((Finset.univ.filter (fun v => a i v + w v = h)).card : ℤ) -
        (Finset.univ.filter (fun v => a i v = h)).card =
        (if (D : ℤ) = h then 1 else 0) - (if 0 = h then 1 else 0)) ∧
      2 ≤ (Finset.univ.filter (fun v => a i v = 0)).card) ∧
    ∀ v, w v + ∑ i, a i v = D

/-- The finite three-axis flow problem has no solution at these tile counts. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → n < 15 → ¬ (
  ∃ (D : ℕ) (w : Fin n ↪o ℤ) (a : Fin 3 → Fin n → ℤ), 0 < D ∧ D^2 ≤ 3^n ∧
    (∀ v, w v ≠ 0) ∧ 7 ≤ (Finset.univ.filter (fun v => 0 < w v)).card ∧
    4 ≤ (Finset.univ.filter (fun v => w v < 0)).card ∧
    (∀ i, (∀ v, 0 ≤ a i v ∧ a i v < D ∧ 0 ≤ a i v + w v ∧ a i v + w v ≤ D) ∧
      (∀ h, (∑ v, if a i v = h then w v else 0) = if h = 0 then (D : ℤ) else 0) ∧
      (∀ h, ((Finset.univ.filter (fun v => a i v + w v = h)).card : ℤ) -
        (Finset.univ.filter (fun v => a i v = h)).card =
        (if (D : ℤ) = h then 1 else 0) - (if 0 = h then 1 else 0)) ∧
      2 ≤ (Finset.univ.filter (fun v => a i v = 0)).card) ∧
    ∀ v, w v + ∑ i, a i v = D)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a290653_R1.H2 := by
  intro small fromGeometry noFlows n low high tiling
  by_cases h : n ≤ 11
  · exact small n low h tiling
  · exact noFlows n (by omega) (by omega) (fromGeometry n (by omega) (by omega) tiling)

end OMA.R_oeis_a290653_R1_H2_R1
