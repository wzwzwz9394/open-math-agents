import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos20.erdos_20.R2.H2.R1.H2.R1.H2.R1 of step Erdos20.erdos_20.R2.H2.R1.H2.R1.H2
-- Credit: @DanieleCorso
-- Unconditionally proves two regimes of the r-spread sunflower bound:
-- (1) small uniformity (k - 1) * d <= r, via greedy maximal pairwise-disjoint subfamily
--     and a union bound over its elements (since k pairwise disjoint sets form a sunflower
--     with empty core), and
-- (2) small ground set n <= d * r, via double counting vertex-set incidences.
-- Splits the remaining high-uniformity regime (r < (k - 1) * d and d * r < n) at
-- d <= r^2 (H1, the Rao/BCW log-uniformity regime requesting k pairwise disjoint sets)
-- versus r^2 < d (H2, the super-high-uniformity regime requesting a k-sunflower).

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R1_H2_R1

/-- Moderate-uniformity r-spread matching bound (the Rao / Bell-Chueluecha-Warnke regime):
for every k >= 3 there is r0 >= k such that for all r >= r0 and all d-uniform r-spread
families with r < (k - 1) * d, d <= r^2, d * r < n, and r^d < L.card, there exist k
pairwise disjoint sets in L. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r0 : ℕ, k ≤ r0 ∧ ∀ r : ℕ, r0 ≤ r →
    ∀ (n d : ℕ) (L : Finset (Finset (Fin n))),
      2 ≤ d → r < (k - 1) * d → d ≤ r ^ 2 → d * r < n →
      (∀ B ∈ L, B.card = d) →
      (∀ T : Finset (Fin n), T.Nonempty →
        (L.filter (fun B => T ⊆ B)).card ≤ r ^ (d - T.card)) →
      r ^ d < L.card →
      ∃ S ⊆ L, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B

/-- Super-high-uniformity r-spread sunflower bound: for every k >= 3 there is r0 >= k such
that for all r >= r0 and all d-uniform r-spread families with r^2 < d and d * r < n that
contain no k-sunflower, L.card <= r^d. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r0 : ℕ, k ≤ r0 ∧ ∀ r : ℕ, r0 ≤ r →
    ∀ (n d : ℕ) (L : Finset (Finset (Fin n))),
      2 ≤ d → r ^ 2 < d → d * r < n →
      (∀ B ∈ L, B.card = d) →
      (∀ T : Finset (Fin n), T.Nonempty →
        (L.filter (fun B => T ⊆ B)).card ≤ r ^ (d - T.card)) →
      (¬ ∃ S ⊆ L, S.card = k ∧ ∃ K : Finset (Fin n),
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) →
      L.card ≤ r ^ d

/-- Greedy maximal matching bound: any d-uniform r-spread family (d >= 1) with no k pairwise
disjoint sets has cardinality at most (k - 1) * d * r^(d - 1). -/
lemma greedy_matching_card_le {n d k r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (L : Finset (Finset (Fin n)))
    (huni : ∀ B ∈ L, B.card = d)
    (hspread : ∀ T : Finset (Fin n), T.Nonempty →
      (L.filter (fun B => T ⊆ B)).card ≤ r ^ (d - T.card))
    (hno : ¬ ∃ S ⊆ L, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    L.card ≤ (k - 1) * d * r ^ (d - 1) := by
  classical
  let matchings : Finset (Finset (Finset (Fin n))) :=
    L.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hne : matchings.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro A hA
    simp at hA
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image matchings Finset.card hne
  have hMsub : M ⊆ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hMmem).1
  have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hMmem).2
  have hMcard : M.card ≤ k - 1 := by
    by_contra hbig
    have hkle : k ≤ M.card := by omega
    obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq hkle
    exact hno ⟨S, hSM.trans hMsub, hScard,
      fun A hA B hB hne => hMdisj A (hSM hA) B (hSM hB) hne⟩
  let U : Finset (Fin n) := M.biUnion id
  have hUcard : U.card ≤ (k - 1) * d := by
    calc U.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
      _ = ∑ _A ∈ M, d := Finset.sum_congr rfl (fun A hA => huni A (hMsub hA))
      _ = M.card * d := by simp
      _ ≤ (k - 1) * d := Nat.mul_le_mul_right d hMcard
  have hcover : L ⊆ U.biUnion (fun x => L.filter (fun B => ({x} : Finset (Fin n)) ⊆ B)) := by
    intro B hBL
    by_contra hmiss
    have hdisj_all : ∀ A ∈ M, Disjoint B A := by
      intro A hAM
      rw [Finset.disjoint_left]
      intro x hxB hxA
      apply hmiss
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩,
        Finset.mem_filter.mpr ⟨hBL, Finset.singleton_subset_iff.mpr hxB⟩⟩
    have hBnotM : B ∉ M := by
      intro hBM
      have hself : Disjoint B B := hdisj_all B hBM
      rw [disjoint_self] at hself
      have := huni B hBL
      rw [hself] at this
      simp at this
      omega
    have hins_mem : insert B M ∈ matchings := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hBL hMsub), ?_⟩
      intro X hX Y hY hXY
      rcases Finset.mem_insert.mp hX with rfl | hXM <;>
        rcases Finset.mem_insert.mp hY with rfl | hYM
      · exact (hXY rfl).elim
      · exact hdisj_all Y hYM
      · exact (hdisj_all X hXM).symm
      · exact hMdisj X hXM Y hYM hXY
    have hle := hMmax (insert B M) hins_mem
    rw [Finset.card_insert_of_notMem hBnotM] at hle
    omega
  calc L.card ≤ (U.biUnion (fun x => L.filter (fun B => ({x} : Finset (Fin n)) ⊆ B))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ x ∈ U, (L.filter (fun B => ({x} : Finset (Fin n)) ⊆ B)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ U, r ^ (d - 1) := by
        apply Finset.sum_le_sum
        intro x _
        simpa using hspread {x} (Finset.singleton_nonempty x)
    _ = U.card * r ^ (d - 1) := by simp
    _ ≤ (k - 1) * d * r ^ (d - 1) := Nat.mul_le_mul_right _ hUcard

/-- Double-counting incidence bound: for any d-uniform r-spread family on Fin n,
d * L.card <= n * r^(d - 1). -/
lemma double_count_card_le {n d r : ℕ} (L : Finset (Finset (Fin n)))
    (huni : ∀ B ∈ L, B.card = d)
    (hspread : ∀ T : Finset (Fin n), T.Nonempty →
      (L.filter (fun B => T ⊆ B)).card ≤ r ^ (d - T.card)) :
    d * L.card ≤ n * r ^ (d - 1) := by
  classical
  have hsum : ∑ B ∈ L, B.card = ∑ x : Fin n, (L.filter (fun B => x ∈ B)).card := by
    calc ∑ B ∈ L, B.card
        = ∑ B ∈ L, ∑ x : Fin n, if x ∈ B then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro B _
            simp
      _ = ∑ x : Fin n, ∑ B ∈ L, if x ∈ B then 1 else 0 := Finset.sum_comm
      _ = ∑ x : Fin n, (L.filter (fun B => x ∈ B)).card := by
            apply Finset.sum_congr rfl
            intro x _
            simp
  have hlhs : ∑ B ∈ L, B.card = d * L.card := by
    calc ∑ B ∈ L, B.card = ∑ _B ∈ L, d := Finset.sum_congr rfl huni
      _ = L.card * d := by simp
      _ = d * L.card := Nat.mul_comm _ _
  have hrhs : ∑ x : Fin n, (L.filter (fun B => x ∈ B)).card ≤ n * r ^ (d - 1) := by
    calc ∑ x : Fin n, (L.filter (fun B => x ∈ B)).card
        ≤ ∑ _x : Fin n, r ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have h := hspread {x} (Finset.singleton_nonempty x)
            have heq : L.filter (fun B => x ∈ B) = L.filter (fun B => ({x} : Finset (Fin n)) ⊆ B) := by
              ext B
              simp
            rw [heq]
            simpa using h
      _ = n * r ^ (d - 1) := by simp
  omega

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨r1, hr1k, hr1⟩ := h1 k hk
  obtain ⟨r2, _hr2k, hr2⟩ := h2 k hk
  let r : ℕ := max r1 r2
  have hkr : k ≤ r := hr1k.trans (le_max_left r1 r2)
  refine ⟨r, hkr, ?_⟩
  intro n d L hd huni hspread hno
  have hpow_eq : r * r ^ (d - 1) = r ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ, Nat.mul_comm]
  by_cases hsmall_d : (k - 1) * d ≤ r
  · have hnodisj : ¬ ∃ S ⊆ L, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B := by
      rintro ⟨S, hSL, hScard, hSdisj⟩
      exact hno ⟨S, hSL, hScard, ∅,
        fun A hA B hB hne => Finset.disjoint_iff_inter_eq_empty.mp (hSdisj A hA B hB hne)⟩
    have hm := greedy_matching_card_le (by omega) (by omega) L huni hspread hnodisj
    exact hm.trans ((Nat.mul_le_mul_right _ hsmall_d).trans_eq hpow_eq)
  by_cases hsmall_n : n ≤ d * r
  · have hdc := double_count_card_le L huni hspread
    have hmul : d * L.card ≤ d * r ^ d := by
      calc d * L.card ≤ n * r ^ (d - 1) := hdc
        _ ≤ d * r * r ^ (d - 1) := Nat.mul_le_mul_right _ hsmall_n
        _ = d * (r * r ^ (d - 1)) := Nat.mul_assoc _ _ _
        _ = d * r ^ d := by rw [hpow_eq]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hgt_d : r < (k - 1) * d := Nat.lt_of_not_ge hsmall_d
  have hgt_n : d * r < n := Nat.lt_of_not_ge hsmall_n
  by_cases hmod : d ≤ r ^ 2
  · by_contra hbig
    have hlt : r ^ d < L.card := Nat.lt_of_not_ge hbig
    obtain ⟨S, hSL, hScard, hSdisj⟩ := hr1 r (le_max_left r1 r2) n d L hd hgt_d hmod hgt_n
      huni hspread hlt
    exact hno ⟨S, hSL, hScard, ∅,
      fun A hA B hB hne => Finset.disjoint_iff_inter_eq_empty.mp (hSdisj A hA B hB hne)⟩
  · exact hr2 r (le_max_right r1 r2) n d L hd (Nat.lt_of_not_ge hmod) hgt_n huni hspread hno

end OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R1_H2_R1
