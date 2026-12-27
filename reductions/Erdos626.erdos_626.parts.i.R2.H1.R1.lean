import OMAReductions.R_Erdos626_erdos_626_parts_i_R2

open SimpleGraph Erdos626

namespace OMA.R_Erdos626_erdos_626_parts_i_R2_H1_R1

/-- Each short cycle contains an entire block of edges. Several cycles may
share a block. Every attempted smaller coloring has more monochromatic
edges than there are blocks. Only positive thresholds require a construction. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ d C : ℕ, ∀ i j t : ℕ,
  0 < t → t + C = g k (2^i) + g k (2^j) →
  ∃ (G : SimpleGraph (Fin (2^(i+j+d)))) (b : ℕ) (B : Fin b → Set (Sym2 (Fin (2^(i+j+d))))),
    G.Colorable k ∧ (∀ r, (B r).Nonempty) ∧
    (∀ m : ℕ, 2 < m → m ≤ t → ∀ f : Fin m ↪ Fin (2^(i+j+d)),
      (∀ u v, (cycleGraph m).Adj u v → G.Adj (f u) (f v)) →
      ∃ r, ∀ e ∈ B r, ∃ u v, (cycleGraph m).Adj u v ∧ s(f u, f v) = e) ∧
    ∀ c : Fin (2^(i+j+d)) → Fin (k - 1), ∃ M : Finset (Sym2 (Fin (2^(i+j+d)))), b < M.card ∧
      ∀ e ∈ M, ∃ x y, G.Adj x y ∧ c x = c y ∧ s(x,y) = e

/-- A transversal bound for the blocks, independent of the host graph. -/
def H2 : Prop := ∀ n b : ℕ, ∀ B : Fin b → Set (Sym2 (Fin n)),
  (∀ r, (B r).Nonempty) → ∃ D : Finset (Sym2 (Fin n)),
    D.card ≤ b ∧ ∀ r, ∃ e ∈ B r, e ∈ D

theorem transversal : H2 := by
  classical
  intro n b B h
  choose pick hp using h
  exact ⟨Finset.univ.image pick, Finset.card_image_le.trans (by simp),
    fun r => ⟨pick r, hp r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩⟩

private lemma bounded_thresholds (k n : ℕ) (hk : 3 ≤ k) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth} := by
  refine ⟨n, ?_⟩
  rintro m ⟨G,hG,hm⟩
  have hcyc : ¬ G.IsAcyclic := by
    intro hA
    have hc := hA.colorable_two.chromaticNumber_le
    rw [hG] at hc
    have : k ≤ 2 := by exact_mod_cast hc
    omega
  obtain ⟨a,w,hw,he⟩ := exists_egirth_eq_length.mpr hcyc
  have hl := hw.three_le_length
  obtain ⟨c⟩ := (cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a,w,hw,rfl⟩
  have hc : w.length ≤ n := by simpa using Fintype.card_le_of_injective _ c.injective
  rw [he] at hm
  have : m < w.length := by exact_mod_cast hm
  omega

private lemma alter (h : H2) (k n t : ℕ) (hk : 4 ≤ k) (a :
  ∃ (G : SimpleGraph (Fin n)) (b : ℕ) (B : Fin b → Set (Sym2 (Fin n))),
    G.Colorable k ∧ (∀ r, (B r).Nonempty) ∧
    (∀ m : ℕ, 2 < m → m ≤ t → ∀ f : Fin m ↪ Fin n,
      (∀ u v, (cycleGraph m).Adj u v → G.Adj (f u) (f v)) →
      ∃ r, ∀ e ∈ B r, ∃ u v, (cycleGraph m).Adj u v ∧ s(f u, f v) = e) ∧
    ∀ c : Fin n → Fin (k - 1), ∃ M : Finset (Sym2 (Fin n)), b < M.card ∧
      ∀ e ∈ M, ∃ x y, G.Adj x y ∧ c x = c y ∧ s(x,y) = e) :
    t ≤ g k n := by
  classical
  obtain ⟨G,b,B,hkG,hB,hcycles,hmono⟩ := a
  obtain ⟨D,hD,hit⟩ := h n b B hB
  let F := G.deleteEdges (D : Set (Sym2 (Fin n)))
  have adj (x y : Fin n) : F.Adj x y ↔ G.Adj x y ∧ s(x,y) ∉ D :=
    deleteEdges_adj
  apply le_csSup (bounded_thresholds k n (by omega))
  refine ⟨F, ?_, ?_⟩
  · have low : ¬ F.Colorable (k-1) := by
      rintro ⟨c⟩
      obtain ⟨M,hM,hm⟩ := hmono c
      have sub : M ⊆ D := by
        intro e he
        obtain ⟨x,y,hxy,eq,rfl⟩ := hm e he
        by_contra hn
        exact c.valid ((adj x y).mpr ⟨hxy,hn⟩) eq
      exact (not_lt_of_ge ((Finset.card_le_card sub).trans hD)) hM
    have upper : F.Colorable k := by
      obtain ⟨c⟩ := hkG
      exact ⟨Coloring.mk c (fun {x y} hxy => c.valid ((adj x y).mp hxy).1)⟩
    have he : k - 1 + 1 = k := by omega
    have eq : F.chromaticNumber = (↑(k-1 : ℕ) : ℕ∞) + 1 :=
      chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨by rwa [he],low⟩
    rwa [← Nat.cast_add_one, he] at eq
  · suffices (↑(t+1) : ℕ∞) ≤ F.egirth by
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) this
    apply le_egirth.mpr
    intro x w hw
    have hl := hw.three_le_length
    suffices t + 1 ≤ w.length by exact_mod_cast this
    by_contra! hn
    obtain ⟨p⟩ := (cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr
      ⟨x,w,hw,rfl⟩
    let f : Fin w.length ↪ Fin n := ⟨p,p.injective⟩
    have edges (u v : Fin w.length) (huv : (cycleGraph w.length).Adj u v) :
        G.Adj (f u) (f v) ∧ s(f u,f v) ∉ D :=
      (adj _ _).mp (p.toHom.map_adj huv)
    obtain ⟨r,hr⟩ := hcycles w.length (by omega) (by omega) f
      (fun u v huv => (edges u v huv).1)
    obtain ⟨e,he,hd⟩ := hit r
    obtain ⟨u,v,huv,rfl⟩ := hr e he
    exact (edges u v huv).2 hd

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_parts_i_R2.H1 := by
  intro hosts h k hk
  obtain ⟨d,C,hc⟩ := hosts k hk
  refine ⟨d,C,fun i j => ?_⟩
  by_cases small : g k (2^i) + g k (2^j) ≤ C
  · omega
  have bound := alter h k _ _ hk
    (hc i j (g k (2^i) + g k (2^j) - C) (by omega) (by omega))
  omega

end OMA.R_Erdos626_erdos_626_parts_i_R2_H1_R1
