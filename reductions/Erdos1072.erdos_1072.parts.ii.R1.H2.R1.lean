import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R1

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R1_H2_R1

open Finset Filter
open scoped Classical

/-- A prime divisor of the initial product has an early factorial witness. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → p ∣ (∏ n ∈ range (m + 1), (Nat.factorial n + 1)) →
    Erdos1072.f p ≤ m

/-- Local prime coverage by one integer per scale. The cutoff is uniform
throughout the half interval and does not depend on the tested prime. -/
def H2 : Prop :=
  ∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    D * ((Ico (N / 2) N).filter (fun p : ℕ => p.Prime ∧
      ¬ p ∣ (∏ n ∈ range (N / 2 / K + 1), (Nat.factorial n + 1)))).card ≤
      ((Ico (N / 2) N).filter Nat.Prime).card

lemma product_bound : H1 := by
  intro p m hp hd
  obtain ⟨n, hn, hdv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hf : Erdos1072.f p ≤ n := Nat.sInf_le
    (s := {j : ℕ | Nat.factorial j + 1 ≡ 0 [MOD p]}) (Nat.modEq_zero_iff_dvd.mpr hdv)
  exact hf.trans (Nat.le_of_lt_succ (mem_range.mp hn))

lemma split_count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((range N).filter P).card = ((range (N / 2)).filter P).card +
      ((Ico (N / 2) N).filter P).card := by
  rw [range_eq_Ico, range_eq_Ico, ← Ico_union_Ico_eq_Ico
    (Nat.zero_le (N / 2)) (Nat.div_le_self N 2), filter_union, card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (Ico_disjoint_Ico_consecutive _ _ _)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_ii_R1.H2 := by
  intro hprod hlocal K D hK hD
  obtain ⟨B, hB⟩ := hlocal K (2 * D) hK (by omega)
  let bad := fun p : ℕ => p.Prime ∧ p < K * Erdos1072.f p
  have bound (N : ℕ) : 2 * D * ((range N).filter bad).card ≤
      ((range N).filter Nat.Prime).card + 2 * D * B := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases small : N ≤ B
      · have hc := (card_filter_le (range N) bad).trans ((card_range N).le.trans small)
        exact (Nat.mul_le_mul_left _ hc).trans (Nat.le_add_left _ _)
      have prev := ih (N / 2) (by omega)
      have block : 2 * D * ((Ico (N / 2) N).filter bad).card ≤
          ((Ico (N / 2) N).filter Nat.Prime).card := by
        refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hB N (by omega))
        intro p hp
        obtain ⟨hi, hprime, hlt⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨hi, hprime, fun hd => ?_⟩
        have hf := hprod p _ hprime hd
        exact (not_le_of_gt hlt) ((Nat.mul_le_mul_left K hf).trans
          ((Nat.mul_div_le _ _).trans (mem_Ico.mp hi).1))
      rw [split_count bad N, split_count Nat.Prime N, Nat.mul_add]
      omega
  obtain ⟨M, hm⟩ := eventually_atTop.1 (Nat.tendsto_primeCounting'.eventually
    (eventually_ge_atTop (2 * D * B)))
  refine ⟨M, fun N hN => ?_⟩
  have hc := hm N hN
  rw [Nat.primeCounting', Nat.count_eq_card_filter_range] at hc
  have hc' : 2 * D * B ≤ ((range N).filter Nat.Prime).card := hc
  clear hc
  have hb := bound N
  rw [Nat.mul_assoc 2 D] at hb
  change D * ((range N).filter bad).card ≤ _
  omega

end OMA.R_Erdos1072_erdos_1072_parts_ii_R1_H2_R1
