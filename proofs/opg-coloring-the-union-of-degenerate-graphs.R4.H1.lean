import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R4

/-!
# Proof of opg-coloring-the-union-of-degenerate-graphs.R4.H1

Every `k`-degenerate graph satisfies `∑_{v ∈ S} deg_S(v) ≤ 2 k |S| - k (k + 1)`
whenever `|S| ≥ k`. For `A` 1-degenerate and `B` 2-degenerate, any nonempty `S`
with minimum induced degree at least 5 in `A ⊔ B` has `|S| ≥ 6`, hence
`∑_{v ∈ S} deg_S(v) ≤ (2|S| - 2) + (4|S| - 6) = 6|S| - 8`. Splitting vertices of
degree 5 from those of degree at least 6 yields at least 8 vertices of degree 5.
-/

namespace OMA.P_opg_coloring_the_union_of_degenerate_graphs_R4_H1

open OMA.S_opg_coloring_the_union_of_degenerate_graphs

private lemma sum_deg_erase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    ∑ u ∈ S, (S.filter fun w => G.Adj u w).card =
      ∑ u ∈ S.erase v, ((S.erase v).filter fun w => G.Adj u w).card +
        2 * (S.filter fun w => G.Adj v w).card := by
  rw [← Finset.add_sum_erase S _ hv]
  have hterm : ∀ u ∈ S.erase v,
      (S.filter fun w => G.Adj u w).card =
        ((S.erase v).filter fun w => G.Adj u w).card + if G.Adj v u then 1 else 0 := by
    intro u _
    have hsplit : S.filter (fun w => G.Adj u w) =
        ((S.erase v).filter fun w => G.Adj u w) ∪
          (if G.Adj v u then {v} else ∅) := by
      ext w
      by_cases hwv : w = v
      · rw [hwv]
        by_cases hvu : G.Adj v u
        · simp [hvu, hvu.symm, hv]
        · simp [hvu, show ¬ G.Adj u v from fun h => hvu h.symm]
      · simp [hwv, Finset.mem_erase]
        split_ifs <;> simp [hwv]
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [Finset.disjoint_singleton_right]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hdeg : ∑ u ∈ S.erase v, (if G.Adj v u then 1 else 0) =
      (S.filter fun w => G.Adj v w).card := by
    rw [Finset.card_filter, ← Finset.add_sum_erase S _ hv]
    simp
  omega

private lemma sum_deg_le {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hdeg : IsDegenerate G k) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → k ≤ n →
      ∑ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 2 * k * n - k * (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro S hS hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp
  | succ m ih =>
    intro S hS hk
    by_cases heq : m + 1 = k
    · have hbase : ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ k - 1 := by
        intro v hv
        have hsub : S.filter (fun w => G.Adj v w) ⊆ S.erase v := by
          intro w hw
          have ⟨hwS, hvw⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, hwS⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hS] at hle
        omega
      calc
        ∑ v ∈ S, (S.filter fun w => G.Adj v w).card
            ≤ ∑ _v ∈ S, (k - 1) := Finset.sum_le_sum hbase
        _ = (m + 1) * (k - 1) := by simp [hS]
        _ = 2 * k * (m + 1) - k * (k + 1) := by
          rw [heq]
          cases k with
          | zero => simp
          | succ j =>
            have hadd : (j + 1) * j + (j + 1) * (j + 1 + 1) = 2 * (j + 1) * (j + 1) := by ring
            exact Nat.eq_sub_of_add_eq hadd
    · have hkm : k ≤ m := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv, hdv⟩ := hdeg S hne
      have hcard' : (S.erase v).card = m := by
        rw [Finset.card_erase_of_mem hv, hS]
        omega
      have hih := ih (S.erase v) hcard' hkm
      rw [sum_deg_erase G S hv]
      have hmul : k * (k + 1) ≤ 2 * k * m := by
        cases k with
        | zero => simp
        | succ j =>
          have h1 : j + 2 ≤ 2 * m := by omega
          calc (j + 1) * (j + 2) ≤ (j + 1) * (2 * m) := Nat.mul_le_mul_left _ h1
            _ = 2 * (j + 1) * m := by ring
      have hstep : 2 * k * (m + 1) = 2 * k * m + 2 * k := by ring
      omega

end OMA.P_opg_coloring_the_union_of_degenerate_graphs_R4_H1

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R4.H1 := by
  intro V _ _ A B _ _ hA hB S hS hmin
  obtain ⟨v₀, hv₀⟩ := hS
  have hS6 : 6 ≤ S.card := by
    have h5 := hmin v₀ hv₀
    have hsub : S.filter (fun w => (A ⊔ B).Adj v₀ w) ⊆ S.erase v₀ := by
      intro w hw
      have ⟨hwS, hvw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨((A ⊔ B).ne_of_adj hvw).symm, hwS⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv₀] at hle
    omega
  have hsumA := OMA.P_opg_coloring_the_union_of_degenerate_graphs_R4_H1.sum_deg_le A hA S.card S rfl (by omega)
  have hsumB := OMA.P_opg_coloring_the_union_of_degenerate_graphs_R4_H1.sum_deg_le B hB S.card S rfl (by omega)
  have hdegAB : ∀ v ∈ S,
      (S.filter fun w => (A ⊔ B).Adj v w).card ≤
        (S.filter fun w => A.Adj v w).card + (S.filter fun w => B.Adj v w).card := by
    intro v _
    have hsub : S.filter (fun w => (A ⊔ B).Adj v w) ⊆
        (S.filter fun w => A.Adj v w) ∪ (S.filter fun w => B.Adj v w) := by
      intro w hw
      have ⟨hwS, hab⟩ := Finset.mem_filter.mp hw
      rcases hab with ha | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS, ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hb⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hupper : ∑ v ∈ S, (S.filter fun w => (A ⊔ B).Adj v w).card ≤ 6 * S.card - 8 := by
    have h1 := (Finset.sum_le_sum hdegAB).trans_eq Finset.sum_add_distrib
    omega
  let S5 := S.filter fun v => (S.filter fun w => (A ⊔ B).Adj v w).card = 5
  let S6 := S.filter fun v => ¬ (S.filter fun w => (A ⊔ B).Adj v w).card = 5
  have hpart : S5.card + S6.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hsum_split :
      (∑ v ∈ S5, (S.filter fun w => (A ⊔ B).Adj v w).card) +
        (∑ v ∈ S6, (S.filter fun w => (A ⊔ B).Adj v w).card) =
          ∑ v ∈ S, (S.filter fun w => (A ⊔ B).Adj v w).card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h5 : 5 * S5.card ≤ ∑ v ∈ S5, (S.filter fun w => (A ⊔ B).Adj v w).card := by
    calc 5 * S5.card = ∑ _v ∈ S5, 5 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]
  have h6 : 6 * S6.card ≤ ∑ v ∈ S6, (S.filter fun w => (A ⊔ B).Adj v w).card := by
    calc 6 * S6.card = ∑ _v ∈ S6, 6 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv => by
        have ⟨hvS, hne5⟩ := Finset.mem_filter.mp hv
        have := hmin v hvS
        omega
  change 8 ≤ S5.card
  omega
