import OMAReductions.R_Erdos600_erdos_600_parts_ii_R1

namespace OMA.R_Erdos600_erdos_600_parts_ii_R1_H2_R1

open scoped Classical

-- Delete all saturated edges, then discard edges in no surviving triangle.
-- Each deleted saturated edge spoils at most r triangles.
def H1 : Prop :=
  ∀ r n : ℕ, 2 ≤ r → ∀ G : SimpleGraph (Fin n),
    (∀ u v : Fin n, G.Adj u v →
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∈ Finset.Icc 1 r) →
    let b := (G.edgeFinset.filter fun a => ∃ u v : Fin n, a = s(u,v) ∧
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card = r).card
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧
      G.edgeFinset.card ≤ F.edgeFinset.card + (2*r+1)*b ∧
      ∀ u v : Fin n, F.Adj u v →
        (Finset.univ.filter fun w : Fin n => F.Adj u w ∧ F.Adj v w).card ∈ Finset.Ico 1 r

-- When saturated edges are frequent, improve the penalized edge count.
-- The replacement may still have saturated edges.
def H2 : Prop :=
  ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let good := fun G : SimpleGraph (Fin n) => ∀ u v : Fin n, G.Adj u v →
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∈ Finset.Icc 1 r
    let bad := fun G : SimpleGraph (Fin n) =>
      (G.edgeFinset.filter fun a => ∃ u v : Fin n, a = s(u,v) ∧
        (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card = r).card
    ∀ G : SimpleGraph (Fin n), good G →
      G.edgeFinset.card < k * ((2*r+1) * bad G) →
      ∃ F : SimpleGraph (Fin n), good F ∧
        k * G.edgeFinset.card - bad G < k * F.edgeFinset.card - bad F

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_ii_R1.H2 := by
  intro clean improve r m hr hm
  let k := 2 * (m+1)
  have hk : 2 ≤ k := by omega
  obtain ⟨N, hN⟩ := improve r k hr hk
  refine ⟨N, ?_⟩
  intro n hn e force H size cover
  by_contra fail
  let good := fun G : SimpleGraph (Fin n) => ∀ u v : Fin n, G.Adj u v →
    (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∈ Finset.Icc 1 r
  let bad := fun G : SimpleGraph (Fin n) =>
    (G.edgeFinset.filter fun a => ∃ u v : Fin n, a = s(u,v) ∧
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card = r).card
  let score := fun G : SimpleGraph (Fin n) => k * G.edgeFinset.card - bad G
  have hH : good H := by
    intro u v huv
    exact Finset.mem_Icc.mpr ⟨cover u v huv, Nat.le_of_not_gt fun h =>
      fail ⟨u, v, huv, h⟩⟩
  let S := Finset.univ.filter good
  have mem : ∀ G : SimpleGraph (Fin n), G ∈ S ↔ good G := by
    intro G
    simp [S]
  obtain ⟨G, hG, best⟩ := S.exists_max_image score ⟨H, (mem H).mpr hH⟩
  have valid := (mem G).mp hG
  have sparse : k * ((2*r+1) * bad G) ≤ G.edgeFinset.card := by
    by_contra! dense
    obtain ⟨F, hF, better⟩ := hN n hn G valid dense
    exact (best F ((mem F).mpr hF)).not_gt better
  obtain ⟨F, _, loss, safe⟩ := clean r n hr G valid
  change G.edgeFinset.card ≤ F.edgeFinset.card + (2*r+1)*bad G at loss
  have bound : bad H ≤ H.edgeFinset.card := Finset.card_filter_le _ _
  have cmp := best H ((mem H).mpr hH)
  unfold score at cmp
  have b := Nat.mul_le_mul_left k loss
  rw [Nat.mul_add] at b
  have b := b.trans (Nat.add_le_add le_rfl sparse)
  have f : e ≤ F.edgeFinset.card := by
    suffices h : k * e ≤ k * F.edgeFinset.card from Nat.le_of_mul_le_mul_left h (by omega)
    dsimp [k] at cmp b ⊢
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at cmp b size ⊢
    rcases le_total H.edgeFinset.card G.edgeFinset.card with h | h
    · have t := Nat.mul_le_mul_left m h
      omega
    · omega
  obtain ⟨u,v,huv,large⟩ := force F f fun x y h => (Finset.mem_Ico.mp (safe x y h)).1
  exact (Finset.mem_Ico.mp (safe u v huv)).2.not_ge large

end OMA.R_Erdos600_erdos_600_parts_ii_R1_H2_R1
