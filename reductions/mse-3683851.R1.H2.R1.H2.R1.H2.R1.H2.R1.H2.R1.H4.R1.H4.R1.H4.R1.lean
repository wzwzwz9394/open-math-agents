import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1
-- Credit: @bigdegenenergy

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    44 ≤ k → k ≤ 47 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

def H2 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    48 ≤ k → k ≤ 53 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

def H3 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    54 ≤ k → k ≤ 59 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

def H4 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id →
    60 ≤ k →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n k S A hc hsq hk hanchor h0 hlast hcard
  by_cases hk47 : k ≤ 47
  · exact h1 n k hc hsq hk hk47 hanchor h0 hlast hcard
  by_cases hk53 : k ≤ 53
  · exact h2 n k hc hsq (by omega) hk53 hanchor h0 hlast hcard
  by_cases hk59 : k ≤ 59
  · exact h3 n k hc hsq (by omega) hk59 hanchor h0 hlast hcard
  obtain ⟨i, hi, hd⟩ := hanchor
  have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hL_dvd :
      (((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).erase i).lcm
        (fun j => max (i - j) (j - i)) ∣ (Finset.Icc 1 (k - 1)).lcm id := by
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hne, hjm⟩ := Finset.mem_erase.mp hj
    have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hjm).1
    apply Finset.dvd_lcm (f := id)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hn_le : n ≤ (Finset.Icc 1 (k - 1)).lcm id := by
    have hpos := Nat.pos_of_ne_zero (OMA.R_mse_3683851_R1_H2_R1.lcm_ne_zero k)
    have hle := Nat.le_of_dvd hpos (hd.trans hL_dvd)
    omega
  exact h4 n k hc hsq hn_le (by omega) ⟨i, hi, hd⟩ h0 hlast hcard

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
