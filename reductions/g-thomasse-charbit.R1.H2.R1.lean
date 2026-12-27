import OMAReductions.R_g_thomasse_charbit_R1

-- Reduction g-thomasse-charbit.R1.H2.R1 of step g-thomasse-charbit.R1.H2
-- Credit: @qixingyiguan

/-!
Forget the orders. An arc carries a set of deletion labels, the voters who
do not support it. Thin all predecessor sets to the minimum indegree, and
retain just t*s+1 test labels even when there are more voters. A surviving
source-free set for one label is impossible in that voter's linear order.
-/

namespace OMA.R_g_thomasse_charbit_R1_H2_R1

open Finset

/-- Each arc can disappear for at most one label. -/
def H1 : Prop :=
  ∀ (t N d k : ℕ), 5 ≤ t → t + 3 < N → N ≤ t*d →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∀ J : Finset (Fin k), J.card = t+1 →
    ∀ B : Fin N → Fin N → Finset (Fin k), (∀ v, ∀ u ∈ D v, (B u v).card ≤ 1) →
    ∃ i ∈ J, ∃ S : Finset (Fin N), S.Nonempty ∧
      ∀ v ∈ S, ∃ u ∈ S, u ∈ D v ∧ i ∉ B u v

/-- Several deletions per arc, with only one more test label than t times the budget. -/
def H2 : Prop :=
  ∀ (t N d k s : ℕ), 5 ≤ t → t + 3 < N → N ≤ t*d → 2 ≤ s →
    ∀ D : Fin N → Finset (Fin N), (∀ v, (D v).card = d) →
    ∀ J : Finset (Fin k), J.card = t*s+1 →
    ∀ B : Fin N → Fin N → Finset (Fin k), (∀ v, ∀ u ∈ D v, (B u v).card ≤ s) →
    ∃ i ∈ J, ∃ S : Finset (Fin N), S.Nonempty ∧
      ∀ v ∈ S, ∃ u ∈ S, u ∈ D v ∧ i ∉ B u v

theorem main : H1 → H2 → OMA.R_g_thomasse_charbit_R1.H2 := by
  intro one many t N k ht hN hk r
  by_contra! h
  let A (v : Fin N) := univ.filter fun u : Fin N =>
    (t-1)*k < t*(univ.filter fun i : Fin k => r i u < r i v).card
  have non : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨w, _, hw⟩ := exists_min_image univ (fun v => (A v).card) non
  let d := (A w).card
  have hd : N ≤ t*d := h w
  choose D sub size using fun v => exists_subset_card_eq (hw v (mem_univ _))
  let s := (k-1)/t
  have pos : 0 < t := by omega
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le pos).mpr (by rw [one_mul]; omega)
  have fit : t*s + 1 ≤ (univ : Finset (Fin k)).card := by
    have hm : s*t ≤ k-1 := Nat.div_mul_le_self _ _
    rw [card_univ, Fintype.card_fin, Nat.mul_comm t s]
    omega
  obtain ⟨J, _, card⟩ := exists_subset_card_eq fit
  let B (u v : Fin N) := univ.filter fun i : Fin k => ¬ r i u < r i v
  have cap (v : Fin N) (u : Fin N) (hu : u ∈ D v) : (B u v).card ≤ s := by
    have votes : (t-1)*k < t*(univ.filter fun i : Fin k => r i u < r i v).card :=
      (mem_filter.mp (sub v hu)).2
    have part : (univ.filter fun i : Fin k => r i u < r i v).card + (B u v).card = k := by
      simpa only [card_univ, Fintype.card_fin, B] using
        card_filter_add_card_filter_not (s := univ) (fun i : Fin k => r i u < r i v)
    have eq := congrArg (fun z : ℕ => t*z) part
    rw [Nat.mul_add] at eq
    rw [Nat.sub_mul, one_mul] at votes
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  have surv : ∃ i ∈ J, ∃ S : Finset (Fin N), S.Nonempty ∧
      ∀ v ∈ S, ∃ u ∈ S, u ∈ D v ∧ i ∉ B u v := by
    by_cases e : s = 1
    · exact one t N d k ht hN hd D size J (by simpa [e] using card) B
        (fun v u hu => (cap v u hu).trans e.le)
    · exact many t N d k s ht hN hd (by omega) D size J card B cap
  obtain ⟨i, _, S, ne, incoming⟩ := surv
  obtain ⟨v, hv, least⟩ := exists_min_image S (fun u => r i u) ne
  obtain ⟨u, hu, _, kept⟩ := incoming v hv
  exact kept (mem_filter.mpr ⟨mem_univ _, not_lt_of_ge (least u hu)⟩)

end OMA.R_g_thomasse_charbit_R1_H2_R1
