import OMAReductions.R_Erdos600_erdos_600_parts_i_R1

namespace OMA.R_Erdos600_erdos_600_parts_i_R1_H2_R1

open scoped Classical

-- The nonedges of codegree 1 through r in some extremizer
-- have unbounded vertex cover number.
def H1 : Prop :=
  ∀ r B : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n),
      (∀ u v : Fin n, G.Adj u v →
        (Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w).card ∈ Finset.Ico 1 r) ∧
      (∀ F : SimpleGraph (Fin n), (∀ u v : Fin n, F.Adj u v →
        (Finset.univ.filter fun w => F.Adj u w ∧ F.Adj v w).card ∈ Finset.Ico 1 r) →
        F.edgeFinset.card ≤ G.edgeFinset.card) ∧
      ∀ S : Finset (Fin n), S.card ≤ B →
        ∃ x y : Fin n, x ∉ S ∧ y ∉ S ∧ x ≠ y ∧ ¬ G.Adj x y ∧
          (Finset.univ.filter fun w => G.Adj x w ∧ G.Adj y w).card ∈ Finset.Icc 1 r

-- Insert xy. Only x, y and their common neighbors can see any
-- change to their neighborhood or to an incident edge's codegree.
def H2 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → ∀ F : SimpleGraph (Fin n),
    (∀ u v : Fin n, F.Adj u v →
      (Finset.univ.filter fun w => F.Adj u w ∧ F.Adj v w).card ∈ Finset.Icc 1 r) →
    ∀ x y : Fin n, x ≠ y → ¬ F.Adj x y →
    (Finset.univ.filter fun w => F.Adj x w ∧ F.Adj y w).card ∈ Finset.Icc 1 r →
    (∀ u v : Fin n, (u = x ∨ u = y) → F.Adj u v →
      (Finset.univ.filter fun w => F.Adj u w ∧ F.Adj v w).card < r) →
    ∃ H : SimpleGraph (Fin n), F.edgeFinset.card + 1 ≤ H.edgeFinset.card ∧
      (∀ u v : Fin n, H.Adj u v →
        (Finset.univ.filter fun w => H.Adj u w ∧ H.Adj v w).card ∈ Finset.Icc 1 r) ∧
      ∃ T : Finset (Fin n), T.card ≤ r + 2 ∧
        ∀ u : Fin n, u ∉ T → ∀ v : Fin n, (H.Adj u v ↔ F.Adj u v) ∧
          (H.Adj u v →
            (Finset.univ.filter fun w => H.Adj u w ∧ H.Adj v w).card =
            (Finset.univ.filter fun w => F.Adj u w ∧ F.Adj v w).card)

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_i_R1.H2 := by
  intro structureThm step r M hr
  obtain ⟨N, hN⟩ := structureThm r (M * (r + 2)) hr
  refine ⟨N, ?_⟩
  rintro n hn e ⟨A, he, hA⟩
  obtain ⟨G, hG, hmax, pairs⟩ := hN n hn
  have base := he.trans (hmax A fun u v h => Finset.mem_Ico.mpr (hA u v h))
  have grow : ∀ k : ℕ, k ≤ M →
      ∃ F : SimpleGraph (Fin n), e + k ≤ F.edgeFinset.card ∧
        (∀ u v : Fin n, F.Adj u v →
          (Finset.univ.filter fun w => F.Adj u w ∧ F.Adj v w).card ∈ Finset.Icc 1 r) ∧
        ∃ S : Finset (Fin n), S.card ≤ k * (r + 2) ∧
          ∀ u : Fin n, u ∉ S → ∀ v : Fin n, (F.Adj u v ↔ G.Adj u v) ∧
            (F.Adj u v → (Finset.univ.filter fun w => F.Adj u w ∧ F.Adj v w).card < r) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨G, base, ?_, ∅, by simp, ?_⟩
      · intro u v h
        obtain ⟨a, b⟩ := Finset.mem_Ico.mp (hG u v h)
        exact Finset.mem_Icc.mpr ⟨a, b.le⟩
      · exact fun u _ v => ⟨Iff.rfl, fun h => (Finset.mem_Ico.mp (hG u v h)).2⟩
    | succ k ih =>
      intro hk
      have hkm : k ≤ M := by omega
      obtain ⟨F, hf, good, S, small, fresh⟩ := ih hkm
      obtain ⟨x, y, hx, hy, ne, miss, count⟩ :=
        pairs S (small.trans (Nat.mul_le_mul_right _ hkm))
      have eq : (Finset.univ.filter fun w => F.Adj x w ∧ F.Adj y w) =
          (Finset.univ.filter fun w => G.Adj x w ∧ G.Adj y w) := by
        ext w
        simp only [Finset.mem_filter, (fresh x hx w).1, (fresh y hy w).1]
      obtain ⟨H, gain, valid, T, size, stable⟩ :=
        step n r hr F good x y ne (fun h => miss ((fresh x hx y).1.mp h))
          (by rw [eq]; exact count) (by
            rintro u v (rfl | rfl)
            · exact (fresh u hx v).2
            · exact (fresh u hy v).2)
      refine ⟨H, (Nat.add_le_add_right hf 1).trans gain, valid, S ∪ T, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le S T).trans (Nat.add_le_add small size)
      · intro u hu v
        obtain ⟨a, b⟩ := not_or.mp (mt Finset.mem_union.mpr hu)
        obtain ⟨p, q⟩ := stable u b v
        obtain ⟨s, t⟩ := fresh u a v
        exact ⟨p.trans s, fun h => (q h).trans_lt (t (p.mp h))⟩
  obtain ⟨H, h, valid, _⟩ := grow M le_rfl
  refine ⟨H, h, ?_⟩
  intro u v huv
  obtain ⟨a, b⟩ := Finset.mem_Icc.mp (valid u v huv)
  exact ⟨a, Nat.lt_succ_of_le b⟩

end OMA.R_Erdos600_erdos_600_parts_i_R1_H2_R1
