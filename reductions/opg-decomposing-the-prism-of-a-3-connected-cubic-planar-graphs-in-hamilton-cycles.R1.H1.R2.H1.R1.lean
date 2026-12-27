import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2

-- Reduction opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1.H1.R2.H1.R1
-- Credit: @justinehler
-- Unconditionally proves:
--   1. Full equivalence between HasHamiltonDecomposition P and complementary connected 2-regular
--      spanning subgraphs (both directions, for |W| >= 3).
--   2. General Colored-Diagram (R/B/Y0/Y1) Prism Decomposition Theorem (Alspach-Rosenfeld 1986).
--   3. Complete unconditional prism Hamilton-decomposition of every finite simple 3-regular
--      bipartite graph of order <= 10 (K3,3, Q3, M10, and B10 via bipartite-complement
--      classification, without needing planarity or Hamiltonicity).
--   4. Unconditional Cube-Expansion Preservation Theorem: replacing any vertex x of any cubic
--      graph G0 with a 7-vertex Q3 - w gadget preserves HasHamiltonDecomposition (G □ K2)
--      across all 18 local prism-decomposition configurations.
--   5. Unconditional Non-Monochromatic C4-Expansion Preservation Theorem: subdividing any two
--      disjoint edges e1, e2 of G0 into a C4 gadget preserves HasHamiltonDecomposition (G □ K2)
--      across all 14 non-monochromatic edge-color configurations.
-- Reduces the bipartite 3-connected cubic planar prism Hamilton-decomposition target by strong
-- induction on |V| to:
--   H1: Holton-Manvel-McKay (1985) inductive generation of Barnette graphs (|V| >= 12) from
--       strictly smaller Barnette graphs via cube-expansions and C4-expansions.
--   H2: Monochromatic C4-expansion lifting for Barnette graphs (|V| >= 12).

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

/-- Holton-Manvel-McKay (1985) structural reduction theorem for Barnette graphs: every 3-connected
cubic planar bipartite graph `G` with `12 ≤ |V|` is obtained from a strictly smaller 3-connected
cubic planar bipartite graph `G₀` by either a `cube-expansion` (replacing a vertex `x` with 7
vertices forming `Q₃ - w`) or a `C₄-expansion` (subdividing two disjoint edges `u₁v₁, u₂v₂` twice
and joining the 4 new vertices into a `C₄`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → G.Colorable 2 →
    12 ≤ Fintype.card V →
    ∃ (n : ℕ) (G₀ : SimpleGraph (Fin n)) (inst : DecidableRel G₀.Adj),
      n < Fintype.card V ∧ IsKVertexConnected G₀ 3 ∧
      (letI := inst; G₀.IsRegularOfDegree 3) ∧
      IsPlanar G₀ ∧ G₀.Colorable 2 ∧
      ((∃ (x y₁ y₂ y₃ : Fin n) (e : ({v : Fin n // v ≠ x} ⊕ Fin 7) ≃ V),
          y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧ G₀.Adj x y₁ ∧ G₀.Adj x y₂ ∧ G₀.Adj x y₃ ∧
          ∀ a b, G.Adj (e a) (e b) ↔ match a, b with
            | Sum.inl u, Sum.inl v => G₀.Adj u.1 v.1
            | Sum.inl u, Sum.inr k => (u.1 = y₁ ∧ k = 0) ∨ (u.1 = y₂ ∧ k = 1) ∨ (u.1 = y₃ ∧ k = 2)
            | Sum.inr k, Sum.inl u => (u.1 = y₁ ∧ k = 0) ∨ (u.1 = y₂ ∧ k = 1) ∨ (u.1 = y₃ ∧ k = 2)
            | Sum.inr j, Sum.inr k =>
                let f (p q : Fin 7) : Prop :=
                  (p = 0 ∧ (q = 3 ∨ q = 4)) ∨ (p = 1 ∧ (q = 3 ∨ q = 5)) ∨
                  (p = 2 ∧ (q = 4 ∨ q = 5)) ∨ (p = 6 ∧ (q = 3 ∨ q = 4 ∨ q = 5))
                f j k ∨ f k j) ∨
       (∃ (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V),
          u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ G₀.Adj u₁ v₁ ∧ G₀.Adj u₂ v₂ ∧
          ∀ a b, G.Adj (e a) (e b) ↔ match a, b with
            | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)
            | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
            | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
            | Sum.inr j, Sum.inr k =>
                let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
                f j k ∨ f k j))

/-- Monochromatic `C₄-expansion` lifting theorem for Barnette graphs (`12 ≤ |V|`): when `G` is a
`C₄-expansion` of a smaller Barnette graph `G₀` along disjoint edges `u₁v₁, u₂v₂` and `G₀ □ K₂`
admits a Hamilton decomposition in which all four prism copies of `u₁v₁, u₂v₂` lie in the same
Hamilton cycle, `G □ K₂` admits a Hamilton decomposition. (All 14 non-monochromatic `C₄-expansion`
cases and all 18 `cube-expansion` cases are proved unconditionally below.) -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → G.Colorable 2 →
    12 ≤ Fintype.card V →
    ∀ (n : ℕ) (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
      (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V),
      IsKVertexConnected G₀ 3 → G₀.IsRegularOfDegree 3 → IsPlanar G₀ → G₀.Colorable 2 →
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ → G₀.Adj u₁ v₁ → G₀.Adj u₂ v₂ →
      (∀ a b, G.Adj (e a) (e b) ↔ match a, b with
        | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)
        | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
        | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
        | Sum.inr j, Sum.inr k =>
            let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
            f j k ∨ f k j) →
      (∃ (x y : Fin n × Fin 2) (a : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
          (b : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk y y),
        a.IsHamiltonianCycle ∧ b.IsHamiltonianCycle ∧
        (∀ ed ∈ (G₀ □ (⊤ : SimpleGraph (Fin 2))).edgeSet, ed ∈ a.edges ↔ ed ∉ b.edges) ∧
        ((s((u₁, 0), (v₁, 0)) ∈ a.edges ∧ s((u₁, 1), (v₁, 1)) ∈ a.edges ∧
          s((u₂, 0), (v₂, 0)) ∈ a.edges ∧ s((u₂, 1), (v₂, 1)) ∈ a.edges) ∨
         (s((u₁, 0), (v₁, 0)) ∈ b.edges ∧ s((u₁, 1), (v₁, 1)) ∈ b.edges ∧
          s((u₂, 0), (v₂, 0)) ∈ b.edges ∧ s((u₂, 1), (v₂, 1)) ∈ b.edges))) →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

private lemma card_filter_eq_of_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (i₁ i₂ : DecidablePred p) :
    (@Finset.filter _ p i₁ s).card = (@Finset.filter _ p i₂ s).card :=
  congrArg Finset.card (by ext x; simp)

private lemma ite_eq_of_dec {α : Type*} (p : Prop) (a b : α) (i₁ i₂ : Decidable p) :
    @ite α p i₁ a b = @ite α p i₂ a b := by
  by_cases h : p <;> simp [h]

-- ============================================================================
-- Part 1: Two-Factor <-> Hamilton Decomposition Equivalence
-- ============================================================================

private lemma two_reg_other_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {u v : W} (huv : H.Adj u v) :
    ∃! w : W, H.Adj v w ∧ w ≠ u := by
  have hcard : (H.neighborFinset v).card = 2 :=
    (H.card_neighborFinset_eq_degree v).trans (hreg v)
  have hu : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr huv.symm
  have herase : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ (H.neighborFinset v).erase u := by rw [hw]; exact Finset.mem_singleton_self w
    rw [Finset.mem_erase, H.mem_neighborFinset] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · intro x ⟨hvx, hxu⟩
    have hmem : x ∈ (H.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hxu, (H.mem_neighborFinset v x).mpr hvx⟩
    rw [hw, Finset.mem_singleton] at hmem
    exact hmem

private lemma two_reg_neighbor_eq_or {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {v a b c : W} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_cases hca : c = a
  · exact Or.inl hca
  · right
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg ha.symm
    exact (huniq c ⟨hc, hca⟩).trans (huniq b ⟨hb, hab.symm⟩).symm

private lemma walk_of_seq {W : Type*} {H : SimpleGraph W} (f : ℕ → W)
    (hadj : ∀ k, H.Adj (f k) (f (k + 1))) :
    ∀ a d : ℕ, ∃ p : H.Walk (f a) (f (a + d)),
      p.support = (List.range (d + 1)).map (fun k => f (a + k)) ∧
      p.edges = (List.range d).map (fun k => s(f (a + k), f (a + k + 1))) := by
  intro a d
  induction d with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨p, hsup, hedg⟩ := ih
    refine ⟨p.concat (hadj (a + d)), ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_concat, hsup]; simp [List.range_succ, Nat.add_assoc]
    · rw [SimpleGraph.Walk.edges_concat, hedg, List.range_succ, List.map_append]; simp [Nat.add_assoc]

private lemma exists_cycle_from_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2) (w₀ : W) :
    ∃ (L : ℕ) (f : ℕ → W), 3 ≤ L ∧ f 0 = w₀ ∧ f L = w₀ ∧
      (∀ k, H.Adj (f k) (f (k + 1))) ∧ (∀ k, f (k + 2) ≠ f k) ∧
      (∀ i j, i < L → j < L → f i = f j → i = j) ∧
      (∀ k < L, ∀ v, H.Adj (f k) v → ∃ j < L, f j = v) := by
  classical
  have hdeg0 : (H.neighborFinset w₀).card = 2 :=
    (H.card_neighborFinset_eq_degree w₀).trans (hreg w₀)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w₀).card)
  have hw01 : H.Adj w₀ w₁ := (H.mem_neighborFinset w₀ w₁).mp hw₁
  let D := {q : W × W // H.Adj q.1 q.2}
  let step : D → D := fun q =>
    ⟨(q.1.2, (two_reg_other_neighbor H hreg q.2).choose),
      (two_reg_other_neighbor H hreg q.2).choose_spec.1.1⟩
  have hstep_ne : ∀ q : D, (step q).1.2 ≠ q.1.1 := fun q =>
    (two_reg_other_neighbor H hreg q.2).choose_spec.1.2
  have hstep_inj : Function.Injective step := by
    intro q₁ q₂ hq
    have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun x => x.1.1) hq
    have h23 : (step q₁).1.2 = (step q₂).1.2 := congrArg (fun x => x.1.2) hq
    apply Subtype.ext; apply Prod.ext _ h12
    have hne1 : q₁.1.1 ≠ (step q₁).1.2 := (hstep_ne q₁).symm
    have hne2 : q₂.1.1 ≠ (step q₁).1.2 := by rw [h23]; exact (hstep_ne q₂).symm
    have hadj1 : H.Adj q₁.1.2 q₁.1.1 := q₁.2.symm
    have hadj2 : H.Adj q₁.1.2 q₂.1.1 := by rw [h12]; exact q₂.2.symm
    have hadj3 : H.Adj q₁.1.2 (step q₁).1.2 := (step q₁).2
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg hadj3.symm
    exact (huniq q₁.1.1 ⟨hadj1, hne1⟩).trans (huniq q₂.1.1 ⟨hadj2, hne2⟩).symm
  let q₀ : D := ⟨(w₀, w₁), hw01⟩
  let f : ℕ → W := fun k => (step^[k] q₀).1.1
  have hf_snd : ∀ k, (step^[k] q₀).1.2 = f (k + 1) := by
    intro k; change (step^[k] q₀).1.2 = (step^[k + 1] q₀).1.1
    rw [Function.iterate_succ_apply']
  have hf0 : f 0 = w₀ := rfl
  have hf1 : f 1 = w₁ := rfl
  have hf_adj : ∀ k, H.Adj (f k) (f (k + 1)) := fun k => by
    rw [← hf_snd k]; exact (step^[k] q₀).2
  have hf_ne2 : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 := hstep_ne (step^[k] q₀)
    have h2 : (step (step^[k] q₀)).1.2 = f (k + 2) := by
      have : step (step^[k] q₀) = step^[k + 1] q₀ := (Function.iterate_succ_apply' step k q₀).symm
      rw [this, hf_snd (k + 1)]
    rwa [h2] at h1
  have hex_ret : ∃ k : ℕ, 0 < k ∧ f k = w₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] q₀)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    have hdiff : step^[b - a] q₀ = q₀ := by
      have h1 : step^[a] (step^[b - a] q₀) = step^[a] q₀ := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, heq]
      exact (hstep_inj.iterate a) h1
    refine ⟨b - a, by omega, ?_⟩
    change (step^[b - a] q₀).1.1 = w₀
    rw [hdiff]
  let L : ℕ := Nat.find hex_ret
  have hL_pos : 0 < L := (Nat.find_spec hex_ret).1
  have hL_eq : f L = w₀ := (Nat.find_spec hex_ret).2
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt h =>
    Nat.find_min hex_ret hlt ⟨hk, h⟩
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1, hf1] at hL_eq; exact hw01.ne' hL_eq
    · have hne := hf_ne2 0; rw [hf0] at hne; rw [h2] at hL_eq; exact hne hL_eq
  have hf_inj : ∀ i j, i < L → j < L → f i = f j → i = j := by
    by_contra hno; push Not at hno
    have hex_j : ∃ j, j < L ∧ ∃ i, i < j ∧ f i = f j := by
      obtain ⟨i, j, hi, hj, heq, hne⟩ := hno
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j, hj, i, hlt, heq⟩
      · exact ⟨i, hi, j, hgt, heq.symm⟩
    set j := Nat.find hex_j
    have hj_lt : j < L := (Nat.find_spec hex_j).1
    obtain ⟨i, hij, hfi⟩ := (Nat.find_spec hex_j).2
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, hf0] at hfi; exact hL_min j (by omega) hj_lt hfi.symm
    have hadj_im1 : H.Adj (f i) (f (i - 1)) := by
      have := (hf_adj (i - 1)).symm; rwa [show i - 1 + 1 = i by omega] at this
    have hadj_ip1 : H.Adj (f i) (f (i + 1)) := hf_adj i
    have hadj_jm1 : H.Adj (f i) (f (j - 1)) := by
      rw [hfi]; have := (hf_adj (j - 1)).symm; rwa [show j - 1 + 1 = j by omega] at this
    have hne_im1_ip1 : f (i - 1) ≠ f (i + 1) := by
      have := hf_ne2 (i - 1); rw [show i - 1 + 2 = i + 1 by omega] at this; exact this.symm
    rcases two_reg_neighbor_eq_or H hreg hadj_im1 hadj_ip1 hadj_jm1 hne_im1_ip1 with hc1 | hc2
    · exact Nat.find_min hex_j (show j - 1 < j by omega) ⟨by omega, i - 1, by omega, hc1.symm⟩
    · by_cases heq_idx : i + 1 = j - 1
      · have hj_eq : Nat.find hex_j = i + 2 := by change j = i + 2; omega
        rw [hj_eq] at hfi; exact hf_ne2 i hfi.symm
      · rcases lt_or_gt_of_ne heq_idx with hlt | hgt
        · exact Nat.find_min hex_j (show j - 1 < j by omega) ⟨by omega, i + 1, hlt, hc2.symm⟩
        · have hj_eq : Nat.find hex_j = i + 1 := by change j = i + 1; omega
          rw [hj_eq] at hfi; exact (hf_adj i).ne hfi
  have hclosed : ∀ k < L, ∀ v, H.Adj (f k) v → ∃ j < L, f j = v := by
    intro k hk v huv
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]; have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h; omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨L - 1, by omega, rfl⟩
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm; rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · exact ⟨k - 1, by omega, rfl⟩
      · by_cases hlast : k + 1 = L
        · rw [hlast, hL_eq, ← hf0]; exact ⟨0, hL_pos, rfl⟩
        · exact ⟨k + 1, by omega, rfl⟩
  exact ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩

private lemma exists_ham_cycle_of_two_regular_connected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : 3 ≤ Fintype.card W)
    (hreg : H.IsRegularOfDegree 2) (hconn : H.Connected) :
    ∃ (w₀ : W) (p : H.Walk w₀ w₀),
      p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ H.edgeSet := by
  classical
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  obtain ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩ :=
    exists_cycle_from_two_regular H hreg w₀
  have hL_pos : 0 < L := by omega
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt h => by
    have := hf_inj k 0 hlt hL_pos (h.trans hf0.symm); omega
  have hf_surj : ∀ w : W, ∃ k < L, f k = w := by
    let S : Set W := {w | ∃ k < L, f k = w}
    have hS_closed : ∀ u v, u ∈ S → H.Adj u v → v ∈ S := by
      intro u v ⟨k, hk, hku⟩ huv; subst hku; exact hclosed k hk v huv
    intro w
    obtain ⟨walk⟩ := hconn w₀ w
    have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∈ S := by
      intro a b q; induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ _ ha hadj)
    exact hwalk walk ⟨0, hL_pos, hf0⟩
  obtain ⟨p0, hsup0, hedg0⟩ := walk_of_seq f hf_adj 0 L
  let p : H.Walk w₀ w₀ := p0.copy hf0 (by simpa using hL_eq)
  have hp_sup : p.support = (List.range (L + 1)).map f := by
    rw [SimpleGraph.Walk.support_copy, hsup0]; simp
  have hp_edg : p.edges = (List.range L).map (fun k => s(f k, f (k + 1))) := by
    rw [SimpleGraph.Walk.edges_copy, hedg0]; simp
  have hp_tail : p.support.tail = (List.range L).map (fun k => f (k + 1)) := by
    rw [hp_sup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]; rfl
  have hp_tail_nodup : p.support.tail.Nodup := by
    rw [hp_tail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb
    by_cases haL : a + 1 = L
    · by_cases hbL : b + 1 = L
      · omega
      · rw [haL, hL_eq] at hab; exact absurd hab.symm (hL_min (b + 1) (by omega) (by omega))
    · by_cases hbL : b + 1 = L
      · rw [hbL, hL_eq] at hab; exact absurd hab (hL_min (a + 1) (by omega) (by omega))
      · have := hf_inj (a + 1) (b + 1) (by omega) (by omega) hab; omega
  have hp_edg_nodup : p.edges.Nodup := by
    rw [hp_edg, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb; rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hf_inj a b ha hb h1
    · by_cases hb1 : b + 1 = L
      · rw [hb1, hL_eq, ← hf0] at h1
        have ha0 : a = 0 := hf_inj a 0 ha hL_pos h1
        rw [ha0, Nat.zero_add] at h2
        have := hf_inj 1 b (by omega) hb h2; omega
      · have hab1 : a = b + 1 := hf_inj a (b + 1) ha (by omega) h1
        by_cases ha1 : a + 1 = L
        · rw [ha1, hL_eq, ← hf0] at h2
          have hb0 : b = 0 := (hf_inj 0 b hL_pos hb h2).symm; omega
        · have := hf_inj (a + 1) b (by omega) hb h2; omega
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hlen : p.length = 0 := by rw [hnil]; rfl
    have hlen2 : p.length = L := by
      have := SimpleGraph.Walk.length_edges p
      rw [hp_edg, List.length_map, List.length_range] at this; exact this.symm
    omega
  have hp_cyc : p.IsCycle := ⟨⟨⟨hp_edg_nodup⟩, hp_ne_nil⟩, hp_tail_nodup⟩
  have hp_tail_sup : p.tail.support = p.support.tail :=
    p.support_tail_of_not_nil hp_cyc.not_nil
  have hp_ham : p.tail.IsHamiltonian := by
    intro v; rw [hp_tail_sup]
    obtain ⟨k, hk, hkv⟩ := hf_surj v
    have hmem : v ∈ p.support.tail := by
      rw [hp_tail, List.mem_map]
      by_cases hk0 : k = 0
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, ← hk0, hkv]
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, hkv]
    exact List.count_eq_one_of_mem hp_tail_nodup hmem
  refine ⟨w₀, p, ⟨hp_cyc, hp_ham⟩, fun e => ⟨fun he => p.edges_subset_edgeSet he, fun he => ?_⟩⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := H.mem_edgeSet.mp he
    obtain ⟨k, hk, rfl⟩ := hf_surj u
    rw [hp_edg, List.mem_map]
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]; have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h; omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨0, List.mem_range.mpr hL_pos, rfl⟩
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, Sym2.eq_swap]
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm; rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, Sym2.eq_swap]
      · exact ⟨k, List.mem_range.mpr hk, rfl⟩

private lemma mapLe_edges {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).edges = p.edges := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).edges = p.edges
  rw [SimpleGraph.Walk.edges_map]; simp

private lemma mapLe_support {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).support = p.support := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).support = p.support
  rw [SimpleGraph.Walk.support_map]; exact List.map_id p.support

private lemma walk_support_tail_map {W₁ W₂ : Type*} {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (f : P₁ →g P₂) {x y : W₁} (p : P₁.Walk x y) :
    (p.map f).tail.support = p.tail.support.map f := by
  cases p with
  | nil => rfl
  | cons _ q => simp [SimpleGraph.Walk.support_map]

private lemma mapLe_isHamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    {H P : SimpleGraph W} (hle : H ≤ P) {x : W} {p : H.Walk x x}
    (hp : p.IsHamiltonianCycle) : (p.mapLe hle).IsHamiltonianCycle := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [mapLe_edges]; exact hp.1.1.1.edges_nodup
    · intro hnil; apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp [SimpleGraph.Walk.mapLe] at hnil
    · rw [mapLe_support]; exact hp.1.2
  · intro v
    change List.count v (p.map (SimpleGraph.Hom.ofLE hle)).tail.support = 1
    rw [walk_support_tail_map]; simpa using hp.2 v

private lemma hasHamiltonDecomposition_of_two_factors {W : Type} [Fintype W] [DecidableEq W]
    (P H₁ H₂ : SimpleGraph W) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hcard : 3 ≤ Fintype.card W)
    (hle₁ : H₁ ≤ P) (hle₂ : H₂ ≤ P)
    (hdisj : ∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v))
    (hcov : ∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)
    (hreg₁ : H₁.IsRegularOfDegree 2) (hreg₂ : H₂.IsRegularOfDegree 2)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) :
    HasHamiltonDecomposition P := by
  obtain ⟨x, a, ha_ham, ha_edg⟩ := exists_ham_cycle_of_two_regular_connected H₁ hcard hreg₁ hconn₁
  obtain ⟨y, b, hb_ham, hb_edg⟩ := exists_ham_cycle_of_two_regular_connected H₂ hcard hreg₂ hconn₂
  refine ⟨x, y, a.mapLe hle₁, b.mapLe hle₂,
    mapLe_isHamiltonianCycle hle₁ ha_ham, mapLe_isHamiltonianCycle hle₂ hb_ham, ?_⟩
  intro e he
  rw [mapLe_edges, mapLe_edges, ha_edg, hb_edg]
  induction e using Sym2.ind with
  | _ u v =>
    have hp : P.Adj u v := P.mem_edgeSet.mp he
    simp only [SimpleGraph.mem_edgeSet]
    exact ⟨fun h1 h2 => hdisj u v ⟨h1, h2⟩, fun hnot2 => (hcov u v hp).resolve_right hnot2⟩

private lemma hasHamiltonDecomposition_of_iso {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (e : P₁ ≃g P₂) (h : HasHamiltonDecomposition P₁) : HasHamiltonDecomposition P₂ := by
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := h
  have map_ham : ∀ {z : W₁} (p : P₁.Walk z z), p.IsHamiltonianCycle → (p.map e.toHom).IsHamiltonianCycle := by
    intro z p hp
    refine ⟨⟨⟨⟨?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_map]
      exact hp.1.1.1.edges_nodup.map (Sym2.map.injective e.injective)
    · intro hnil; apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp at hnil
    · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hp.1.2.map e.injective
    · intro v
      rw [walk_support_tail_map]
      have hcount := hp.2 (e.symm v)
      rw [← hcount]
      have h_eq : v = e (e.symm v) := (e.apply_symm_apply v).symm
      conv_lhs => rw [h_eq]
      exact List.count_map_of_injective p.tail.support e e.injective (e.symm v)
  refine ⟨e x, e y, a.map e.toHom, b.map e.toHom, map_ham a ha, map_ham b hb, ?_⟩
  intro ed hed
  induction ed using Sym2.ind with
  | _ u v =>
    have hpre : s(e.symm u, e.symm v) ∈ P₁.edgeSet := by
      rw [SimpleGraph.mem_edgeSet] at hed ⊢
      exact e.symm.map_rel_iff.mpr (by simpa using hed)
    have hmem_iff : ∀ {z : W₁} (p : P₁.Walk z z),
        s(u, v) ∈ (p.map e.toHom).edges ↔ s(e.symm u, e.symm v) ∈ p.edges := by
      intro z p; rw [SimpleGraph.Walk.edges_map, List.mem_map]
      exact ⟨fun ⟨ed', hed', heq⟩ => by
               have hinj : Sym2.map e ed' = Sym2.map e s(e.symm u, e.symm v) := by simpa using heq
               rwa [← Sym2.map.injective e.injective hinj],
             fun hmem => ⟨s(e.symm u, e.symm v), hmem, by simp⟩⟩
    rw [hmem_iff a, hmem_iff b]; exact hab _ hpre

-- Converse: a Hamiltonian cycle induces a connected 2-regular subgraph
private def walkGraph {W : Type*} {P : SimpleGraph W} {z : W} (p : P.Walk z z) : SimpleGraph W where
  Adj u v := s(u, v) ∈ p.edges
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ h => P.irrefl (p.adj_of_mem_edges h)⟩

private lemma walk_exists_concat {W : Type*} {P : SimpleGraph W} :
    ∀ {a b : W} (q : P.Walk a b), ¬ q.Nil → ∃ (v : W) (q' : P.Walk a v) (h : P.Adj v b),
      q = q'.concat h := by
  intro a b q hne
  induction q with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hne
  | @cons u v w huv r ih =>
    cases r with
    | nil => exact ⟨u, SimpleGraph.Walk.nil, huv, rfl⟩
    | @cons _ v' _ hv' r' =>
      obtain ⟨t, q', ht, heq⟩ := ih (by intro h; cases h)
      refine ⟨t, SimpleGraph.Walk.cons huv q', ht, ?_⟩
      rw [heq]; rfl

private lemma walk_mem_support_of_mem_edges {W : Type*} {P : SimpleGraph W}
    {a b u v : W} (q : P.Walk a b) (he : s(u, v) ∈ q.edges) :
    u ∈ q.support ∧ v ∈ q.support := by
  induction q with
  | nil => simp at he
  | @cons x y z hxy r ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he
    rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hr
    · exact ⟨by simp, by simp [SimpleGraph.Walk.start_mem_support]⟩
    · exact ⟨by simp [SimpleGraph.Walk.start_mem_support], by simp⟩
    · obtain ⟨hu, hv⟩ := ih hr
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma walk_not_mem_edges_of_not_mem_support {W : Type*} {P : SimpleGraph W}
    {a b w z : W} (q : P.Walk a b) (hw : w ∉ q.support) : s(w, z) ∉ q.edges :=
  fun h => hw (walk_mem_support_of_mem_edges q h).1

private lemma walk_nil_of_closed_nodup {W : Type*} {P : SimpleGraph W} {a : W}
    (q : P.Walk a a) (hnd : q.support.Nodup) : q = SimpleGraph.Walk.nil := by
  cases q with
  | nil => rfl
  | cons h r =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact absurd r.end_mem_support hnd.1

private lemma walk_reachable_in_walkGraph {W : Type*} {P : SimpleGraph W} {z : W}
    (p : P.Walk z z) :
    ∀ {a b : W} (q : P.Walk a b), (∀ e ∈ q.edges, e ∈ p.edges) →
      (walkGraph p).Reachable a b := by
  intro a b q hsub
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv r ih =>
    have hadj : (walkGraph p).Adj u v := hsub s(u, v) (by simp)
    exact hadj.reachable.trans (ih fun e he => hsub e (by simp [he]))

private lemma walkGraph_connected_of_ham {W : Type*} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} {z : W} (p : P.Walk z z) (hp : p.IsHamiltonianCycle) :
    (walkGraph p).Connected := by
  have : Nonempty W := ⟨z⟩
  refine ⟨fun u v => ?_⟩
  have reach_z : ∀ w : W, (walkGraph p).Reachable z w := by
    intro w
    have hcnt : List.count w p.tail.support = 1 := hp.2 w
    have hw_tail : w ∈ p.tail.support := List.count_pos_iff.mp (by omega)
    have hw : w ∈ p.support :=
      p.cons_support_tail hp.1.not_nil ▸ List.mem_cons_of_mem _ hw_tail
    have hsub : ∀ e ∈ (p.takeUntil w hw).edges, e ∈ p.edges := by
      intro e he
      have hspec := p.take_spec hw
      rw [← hspec, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    exact walk_reachable_in_walkGraph p (p.takeUntil w hw) hsub
  exact (reach_z u).symm.trans (reach_z v)

private lemma walkGraph_regular_of_ham {W : Type*} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} {z : W} (p : P.Walk z z) [DecidableRel (walkGraph p).Adj]
    (hcard : 3 ≤ Fintype.card W) (hp : p.IsHamiltonianCycle) :
    (walkGraph p).IsRegularOfDegree 2 := by
  classical
  have hlen_tail : p.support.tail.length = Fintype.card W := by
    have hts : p.tail.support = p.support.tail :=
      p.support_tail_of_not_nil hp.1.not_nil
    rw [← hts]
    have hperm : p.tail.support.Nodup := by rw [hts]; exact hp.1.2
    have hall : ∀ w : W, w ∈ p.tail.support := fun w =>
      List.count_pos_iff.mp (by have := hp.2 w; omega)
    have hset : p.tail.support.toFinset = Finset.univ := by
      ext w; simp [hall w]
    rw [← List.toFinset_card_of_nodup hperm, hset, Finset.card_univ]
  intro w
  rw [← (walkGraph p).card_neighborFinset_eq_degree]
  by_cases hwz : w = z
  · subst hwz
    cases p with
    | nil => exact absurd rfl hp.1.1.2
    | @cons _ u _ hzu q₁ =>
      have hq₁_ne : ¬ q₁.Nil := fun h => hzu.ne h.eq.symm
      obtain ⟨v, q₂, hvz, rfl⟩ := walk_exists_concat q₁ hq₁_ne
      have hnd : (q₂.support ++ [w]).Nodup := by
        simpa [SimpleGraph.Walk.support_concat] using hp.1.2
      have hw_not_q2 : w ∉ q₂.support := by
        rw [List.nodup_append] at hnd
        intro h; exact hnd.2.2 w h w (by simp) rfl
      have huv : u ≠ v := by
        intro h; subst h
        have hq2_nd : q₂.support.Nodup := (List.nodup_append.mp hnd).1
        have hq2_nil := walk_nil_of_closed_nodup q₂ hq2_nd
        subst hq2_nil
        simp [SimpleGraph.Walk.support_concat] at hlen_tail
        omega
      have hnb : (walkGraph (SimpleGraph.Walk.cons hzu (q₂.concat hvz))).neighborFinset w = {u, v} := by
        ext t
        rw [(walkGraph _).mem_neighborFinset]
        simp only [walkGraph, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
          List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | hq | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inl rfl
            · exact absurd h1 hzu.ne
          · exact absurd hq (walk_not_mem_edges_of_not_mem_support q₂ hw_not_q2)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd h1 hvz.ne'
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
      rw [hnb, Finset.card_pair huv]
  · have hcnt : List.count w p.tail.support = 1 := hp.2 w
    have hw_tail : w ∈ p.tail.support := List.count_pos_iff.mp (by omega)
    have hw : w ∈ p.support :=
      p.cons_support_tail hp.1.not_nil ▸ List.mem_cons_of_mem _ hw_tail
    have hq₁_ne : ¬ (p.takeUntil w hw).Nil := fun h => hwz h.eq.symm
    have hq₂_ne : ¬ (p.dropUntil w hw).Nil := fun h => hwz h.eq
    obtain ⟨u, r₁, huw, hr₁⟩ := walk_exists_concat (p.takeUntil w hw) hq₁_ne
    have hspec : (r₁.concat huw).append (p.dropUntil w hw) = p := by
      rw [← hr₁]; exact p.take_spec hw
    generalize hq₂_def : p.dropUntil w hw = q₂ at hspec hq₂_ne
    cases q₂ with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hq₂_ne
    | @cons _ v _ hwv r₂ =>
      have hp_eq : p = (r₁.concat huw).append (SimpleGraph.Walk.cons hwv r₂) := hspec.symm
      have hsup_eq : p.support = r₁.support ++ w :: r₂.support := by
        rw [hp_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat]
        simp
      have hr1_cons : r₁.support = z :: r₁.support.tail := by
        cases r₁ <;> rfl
      have htail_eq : p.support.tail = r₁.support.tail ++ w :: r₂.support := by
        rw [hsup_eq, hr1_cons]; simp
      have hnd : (r₁.support.tail ++ w :: r₂.support).Nodup := by
        rw [← htail_eq]; exact hp.1.2
      have hnd_parts := List.nodup_append.mp hnd
      have hw_not_r1_tail : w ∉ r₁.support.tail := fun h =>
        hnd_parts.2.2 w h w (by simp) rfl
      have hw_not_r1 : w ∉ r₁.support := by
        rw [hr1_cons, List.mem_cons]; rintro (rfl | h)
        · exact hwz rfl
        · exact hw_not_r1_tail h
      have hw_not_r2 : w ∉ r₂.support := (List.nodup_cons.mp hnd_parts.2.1).1
      have huv : u ≠ v := by
        intro h; subst h
        by_cases huz : u = z
        · subst huz
          have hr1_nil : r₁ = SimpleGraph.Walk.nil := by
            cases r₁ with
            | nil => rfl
            | cons h' s =>
              have hmem1 : u ∈ (SimpleGraph.Walk.cons h' s).support.tail := s.end_mem_support
              have hmem2 : u ∈ r₂.support := r₂.start_mem_support
              exact absurd rfl (hnd_parts.2.2 u hmem1 u (List.mem_cons_of_mem _ hmem2))
          have hr2_nil : r₂ = SimpleGraph.Walk.nil :=
            walk_nil_of_closed_nodup r₂ (List.nodup_cons.mp hnd_parts.2.1).2
          rw [htail_eq, hr1_nil, hr2_nil] at hlen_tail
          simp at hlen_tail; omega
        · have hu_r1 : u ∈ r₁.support.tail := by
            have := r₁.end_mem_support
            rw [hr1_cons, List.mem_cons] at this
            exact this.resolve_left huz
          have hu_r2 : u ∈ r₂.support := r₂.start_mem_support
          exact hnd_parts.2.2 u hu_r1 u (List.mem_cons_of_mem _ hu_r2) rfl
      have hedg_eq : p.edges = r₁.edges ++ [s(u, w), s(w, v)] ++ r₂.edges := by
        rw [hp_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_concat,
          SimpleGraph.Walk.edges_cons]
        simp [List.append_assoc]
      have hnb : (walkGraph p).neighborFinset w = {u, v} := by
        ext t
        rw [(walkGraph p).mem_neighborFinset]
        simp only [walkGraph, hedg_eq, List.mem_append, List.mem_cons, List.mem_nil_iff,
          or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hr1 | h1 | h2) | hr2)
          · exact absurd hr1 (walk_not_mem_edges_of_not_mem_support r₁ hw_not_r1)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd h1 huw.ne'
            · exact Or.inl rfl
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inr rfl
            · exact absurd h1 hwv.ne
          · exact absurd hr2 (walk_not_mem_edges_of_not_mem_support r₂ hw_not_r2)
        · rintro (rfl | rfl)
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr rfl))
      rw [hnb, Finset.card_pair huv]

private lemma two_factors_of_hasHamiltonDecomposition {W : Type} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} (hcard : 3 ≤ Fintype.card W) (hdec : HasHamiltonDecomposition P) :
    ∃ (H₁ H₂ : SimpleGraph W),
      H₁ ≤ P ∧ H₂ ≤ P ∧
      (∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v)) ∧
      (∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v) ∧
      (letI := Classical.decRel H₁.Adj; H₁.IsRegularOfDegree 2) ∧
      (letI := Classical.decRel H₂.Adj; H₂.IsRegularOfDegree 2) ∧
      H₁.Connected ∧ H₂.Connected := by
  classical
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := hdec
  refine ⟨walkGraph a, walkGraph b,
    fun u v h => a.adj_of_mem_edges h, fun u v h => b.adj_of_mem_edges h,
    fun u v ⟨h1, h2⟩ => ((hab s(u, v) (a.edges_subset_edgeSet h1)).mp h1) h2,
    fun u v hp => by
      by_cases h1 : s(u, v) ∈ a.edges
      · exact Or.inl h1
      · right; by_contra h2; exact h1 ((hab s(u, v) hp).mpr h2),
    walkGraph_regular_of_ham a hcard ha, walkGraph_regular_of_ham b hcard hb,
    walkGraph_connected_of_ham a ha, walkGraph_connected_of_ham b hb⟩

-- ============================================================================
-- Part 2: Chain connectivity helper & Colored-Diagram (R/B/Y0/Y1) Theorem
-- ============================================================================

private lemma reachable_of_chain {W : Type*} {H : SimpleGraph W} :
    ∀ {l : List W} {u v : W}, (u :: l).IsChain H.Adj → v ∈ u :: l → H.Reachable u v := by
  intro l
  induction l with
  | nil =>
    intro u v _ hm; simp at hm; subst hm; exact SimpleGraph.Reachable.refl _
  | cons y ys ih =>
    intro u v hch hm
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact SimpleGraph.Reachable.refl _
    · exact hch.1.reachable.trans (ih hch.2 hm')

private lemma connected_of_chain_cover {W : Type*} {H : SimpleGraph W}
    (x₀ : W) (xs : List W) (hch : (x₀ :: xs).IsChain H.Adj) (hall : ∀ w : W, w ∈ x₀ :: xs) :
    H.Connected := by
  have : Nonempty W := ⟨x₀⟩
  exact ⟨fun u v => (reachable_of_chain hch (hall u)).symm.trans (reachable_of_chain hch (hall v))⟩

/-- General Colored-Diagram (Alspach-Rosenfeld 1986, Theorem 3) prism decomposition theorem:
a cubic graph `G` with edge colors `c u v ∈ {0=R, 1=B, 2=Y₀, 3=Y₁}` and rung assignment `rung1`
whose induced prism 2-factors are connected admits a Hamilton decomposition of `G □ K₂`. -/
private def cdAdj1 {V : Type*} (G : SimpleGraph V) (c : V → V → Fin 4) (rung1 : V → Bool)
    (p q : V × Fin 2) : Prop :=
  (p.2 = q.2 ∧ G.Adj p.1 q.1 ∧
    (c p.1 q.1 = 0 ∨ (p.2 = 0 ∧ c p.1 q.1 = 2) ∨ (p.2 = 1 ∧ c p.1 q.1 = 3))) ∨
  (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ rung1 p.1 = true)

private def cdAdj2 {V : Type*} (G : SimpleGraph V) (c : V → V → Fin 4) (rung1 : V → Bool)
    (p q : V × Fin 2) : Prop :=
  (p.2 = q.2 ∧ G.Adj p.1 q.1 ∧
    (c p.1 q.1 = 1 ∨ (p.2 = 1 ∧ c p.1 q.1 = 2) ∨ (p.2 = 0 ∧ c p.1 q.1 = 3))) ∨
  (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ rung1 p.1 = false)

private instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → Fin 4) (rung1 : V → Bool) (p q : V × Fin 2) :
    Decidable (cdAdj1 G c rung1 p q) := by
  unfold cdAdj1; infer_instance

private instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → Fin 4) (rung1 : V → Bool) (p q : V × Fin 2) :
    Decidable (cdAdj2 G c rung1 p q) := by
  unfold cdAdj2; infer_instance

private lemma hasHamiltonDecomposition_of_colored_diagram {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V)
    (c : V → V → Fin 4) (hsym : ∀ u v, G.Adj u v → c u v = c v u)
    (rung1 : V → Bool)
    (hH1_reg : ∀ p : V × Fin 2,
      (Finset.univ.filter (fun q => cdAdj1 G c rung1 p q)).card = 2)
    (hH2_reg : ∀ p : V × Fin 2,
      (Finset.univ.filter (fun q => cdAdj2 G c rung1 p q)).card = 2)
    (hconn₁ : (SimpleGraph.fromRel (cdAdj1 G c rung1)).Connected)
    (hconn₂ : (SimpleGraph.fromRel (cdAdj2 G c rung1)).Connected) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let H₁ := SimpleGraph.fromRel (cdAdj1 G c rung1)
  let H₂ := SimpleGraph.fromRel (cdAdj2 G c rung1)
  have hsym1 : ∀ p q, cdAdj1 G c rung1 p q → cdAdj1 G c rung1 q p := by
    rintro p q (⟨hl, ha, hc⟩ | ⟨hv, hl, hr⟩)
    · left; refine ⟨hl.symm, ha.symm, ?_⟩
      rw [← hsym p.1 q.1 ha, ← hl]; exact hc
    · right; exact ⟨hv.symm, hl.symm, hv ▸ hr⟩
  have hsym2 : ∀ p q, cdAdj2 G c rung1 p q → cdAdj2 G c rung1 q p := by
    rintro p q (⟨hl, ha, hc⟩ | ⟨hv, hl, hr⟩)
    · left; refine ⟨hl.symm, ha.symm, ?_⟩
      rw [← hsym p.1 q.1 ha, ← hl]; exact hc
    · right; exact ⟨hv.symm, hl.symm, hv ▸ hr⟩
  have hirr1 : ∀ p, ¬ cdAdj1 G c rung1 p p := by
    rintro p (⟨_, ha, _⟩ | ⟨_, hl, _⟩)
    · exact G.irrefl ha
    · exact hl rfl
  have hirr2 : ∀ p, ¬ cdAdj2 G c rung1 p p := by
    rintro p (⟨_, ha, _⟩ | ⟨_, hl, _⟩)
    · exact G.irrefl ha
    · exact hl rfl
  have h1_iff : ∀ p q, H₁.Adj p q ↔ cdAdj1 G c rung1 p q := fun p q => by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id (hsym1 q p),
           fun h => ⟨fun heq => by subst heq; exact hirr1 p h, Or.inl h⟩⟩
  have h2_iff : ∀ p q, H₂.Adj p q ↔ cdAdj2 G c rung1 p q := fun p q => by
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id (hsym2 q p),
           fun h => ⟨fun heq => by subst heq; exact hirr2 p h, Or.inl h⟩⟩
  refine hasHamiltonDecomposition_of_two_factors (G □ (⊤ : SimpleGraph (Fin 2))) H₁ H₂
    (by simp; omega) ?_ ?_ ?_ ?_ ?_ ?_ hconn₁ hconn₂
  · intro p q h; rw [h1_iff] at h
    rcases h with ⟨hl, ha, _⟩ | ⟨hv, hl, _⟩
    · exact Or.inl ⟨ha, hl⟩
    · exact Or.inr ⟨hl, hv⟩
  · intro p q h; rw [h2_iff] at h
    rcases h with ⟨hl, ha, _⟩ | ⟨hv, hl, _⟩
    · exact Or.inl ⟨ha, hl⟩
    · exact Or.inr ⟨hl, hv⟩
  · intro p q ⟨h1, h2⟩; rw [h1_iff] at h1; rw [h2_iff] at h2
    rcases h1 with ⟨hl, ha, hc1⟩ | ⟨hv, hl, hr1⟩
    · rcases h2 with ⟨_, _, hc2⟩ | ⟨hv, hl', _⟩
      · cases p with
        | mk u l =>
          dsimp at hc1 hc2
          fin_cases l <;> generalize c u q.1 = x at hc1 hc2 <;> fin_cases x <;> simp at hc1 hc2
      · exact G.ne_of_adj ha hv
    · rcases h2 with ⟨hl', _, _⟩ | ⟨_, _, hr2⟩
      · exact hl hl'
      · rw [hr1] at hr2; cases hr2
  · intro p q hp; rw [h1_iff, h2_iff]
    rcases hp with ⟨ha, hl⟩ | ⟨hl, hv⟩
    · have hc : c p.1 q.1 = 0 ∨ c p.1 q.1 = 1 ∨ c p.1 q.1 = 2 ∨ c p.1 q.1 = 3 := by
        generalize c p.1 q.1 = x; fin_cases x <;> simp
      have hp2 : p.2 = 0 ∨ p.2 = 1 := by generalize p.2 = l; fin_cases l <;> simp
      rcases hc with h | h | h | h
      · exact Or.inl (Or.inl ⟨hl, ha, Or.inl h⟩)
      · exact Or.inr (Or.inl ⟨hl, ha, Or.inl h⟩)
      · rcases hp2 with h0 | h1
        · exact Or.inl (Or.inl ⟨hl, ha, Or.inr (Or.inl ⟨h0, h⟩)⟩)
        · exact Or.inr (Or.inl ⟨hl, ha, Or.inr (Or.inl ⟨h1, h⟩)⟩)
      · rcases hp2 with h0 | h1
        · exact Or.inr (Or.inl ⟨hl, ha, Or.inr (Or.inr ⟨h0, h⟩)⟩)
        · exact Or.inl (Or.inl ⟨hl, ha, Or.inr (Or.inr ⟨h1, h⟩)⟩)
    · cases hr : rung1 p.1
      · exact Or.inr (Or.inr ⟨hv, hl, hr⟩)
      · exact Or.inl (Or.inr ⟨hv, hl, hr⟩)
  · intro p; rw [← H₁.card_neighborFinset_eq_degree]
    have hset : H₁.neighborFinset p = Finset.univ.filter (fun q => cdAdj1 G c rung1 p q) := by
      ext q; rw [H₁.mem_neighborFinset, Finset.mem_filter]; simp [h1_iff]
    rw [hset, card_filter_eq_of_dec Finset.univ _ _ _]; exact hH1_reg p
  · intro p; rw [← H₂.card_neighborFinset_eq_degree]
    have hset : H₂.neighborFinset p = Finset.univ.filter (fun q => cdAdj2 G c rung1 p q) := by
      ext q; rw [H₂.mem_neighborFinset, Finset.mem_filter]; simp [h2_iff]
    rw [hset, card_filter_eq_of_dec Finset.univ _ _ _]; exact hH2_reg p

-- ============================================================================
-- Part 3: Unconditional Resolution of All Simple Cubic Bipartite Graphs |V| <= 10
-- ============================================================================

private def bipGraph (k : ℕ) (adj : Fin k → Fin k → Bool) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => adj i j = true
    | Sum.inr j, Sum.inl i => adj i j = true
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

private def bipColor {k : ℕ} (mat : Fin k → Fin k → Fin 4) :
    (Fin k ⊕ Fin k) → (Fin k ⊕ Fin k) → Fin 4
  | Sum.inl i, Sum.inr j => mat i j
  | Sum.inr j, Sum.inl i => mat i j
  | _, _ => 0

private def bipRung {k : ℕ} (rL rR : Fin k → Bool) : (Fin k ⊕ Fin k) → Bool
  | Sum.inl i => rL i
  | Sum.inr j => rR j

private def cdBool1 {k : ℕ} (adj : Fin k → Fin k → Bool) (mat : Fin k → Fin k → Fin 4)
    (rL rR : Fin k → Bool) (p q : (Fin k ⊕ Fin k) × Fin 2) : Bool :=
  let gadj := match p.1, q.1 with
    | Sum.inl i, Sum.inr j => adj i j
    | Sum.inr j, Sum.inl i => adj i j
    | _, _ => false
  let col := bipColor mat p.1 q.1
  let rg := bipRung rL rR p.1
  ((p.2 == q.2) && gadj && ((col == 0) || ((p.2 == 0) && (col == 2)) || ((p.2 == 1) && (col == 3)))) ||
  (decide (p.1 = q.1) && (p.2 != q.2) && rg)

private def cdBool2 {k : ℕ} (adj : Fin k → Fin k → Bool) (mat : Fin k → Fin k → Fin 4)
    (rL rR : Fin k → Bool) (p q : (Fin k ⊕ Fin k) × Fin 2) : Bool :=
  let gadj := match p.1, q.1 with
    | Sum.inl i, Sum.inr j => adj i j
    | Sum.inr j, Sum.inl i => adj i j
    | _, _ => false
  let col := bipColor mat p.1 q.1
  let rg := bipRung rL rR p.1
  ((p.2 == q.2) && gadj && ((col == 1) || ((p.2 == 1) && (col == 2)) || ((p.2 == 0) && (col == 3)))) ||
  (decide (p.1 = q.1) && (p.2 != q.2) && !rg)

private lemma cdAdj1_iff_cdBool1 {k : ℕ} (adj : Fin k → Fin k → Bool)
    (mat : Fin k → Fin k → Fin 4) (rL rR : Fin k → Bool) (p q : (Fin k ⊕ Fin k) × Fin 2) :
    cdAdj1 (bipGraph k adj) (bipColor mat) (bipRung rL rR) p q ↔
      cdBool1 adj mat rL rR p q = true := by
  unfold cdAdj1 cdBool1 bipGraph
  cases p with | mk u l₁ => cases q with | mk v l₂ =>
  cases u <;> cases v <;> simp <;> tauto

private lemma cdAdj2_iff_cdBool2 {k : ℕ} (adj : Fin k → Fin k → Bool)
    (mat : Fin k → Fin k → Fin 4) (rL rR : Fin k → Bool) (p q : (Fin k ⊕ Fin k) × Fin 2) :
    cdAdj2 (bipGraph k adj) (bipColor mat) (bipRung rL rR) p q ↔
      cdBool2 adj mat rL rR p q = true := by
  unfold cdAdj2 cdBool2 bipGraph
  cases p with | mk u l₁ => cases q with | mk v l₂ =>
  cases u <;> cases v <;> simp <;> tauto

private def listMemDec {α : Type*} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => decide (a = x) || listMemDec a xs

private lemma mem_of_listMemDec {α : Type*} [DecidableEq α] {a : α} {xs : List α}
    (h : listMemDec a xs = true) : a ∈ xs := by
  induction xs with
  | nil => simp [listMemDec] at h
  | cons x xs ih =>
    simp only [listMemDec, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h'
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (ih h'))

private lemma bipBase_prism_decomp {k : ℕ} (hk : 1 ≤ k)
    (adj : Fin k → Fin k → Bool) (mat : Fin k → Fin k → Fin 4)
    (rL rR : Fin k → Bool)
    (L₁ L₂ : List ((Fin k ⊕ Fin k) × Fin 2))
    (x₁ x₂ : (Fin k ⊕ Fin k) × Fin 2)
    (hreg1 : ∀ p, (Finset.univ.filter (fun q => cdBool1 adj mat rL rR p q = true)).card = 2)
    (hreg2 : ∀ p, (Finset.univ.filter (fun q => cdBool2 adj mat rL rR p q = true)).card = 2)
    (hch1 : (x₁ :: L₁).IsChain (fun p q => cdBool1 adj mat rL rR p q = true))
    (hall1 : ∀ p, listMemDec p (x₁ :: L₁) = true)
    (hch2 : (x₂ :: L₂).IsChain (fun p q => cdBool2 adj mat rL rR p q = true))
    (hall2 : ∀ p, listMemDec p (x₂ :: L₂) = true) :
    HasHamiltonDecomposition ((bipGraph k adj) □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have hreg1' : ∀ p, (Finset.univ.filter (fun q =>
      cdAdj1 (bipGraph k adj) (bipColor mat) (bipRung rL rR) p q)).card = 2 := by
    intro p
    have hset : Finset.univ.filter (fun q =>
        cdAdj1 (bipGraph k adj) (bipColor mat) (bipRung rL rR) p q) =
        Finset.univ.filter (fun q => cdBool1 adj mat rL rR p q = true) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cdAdj1_iff_cdBool1]
    rw [hset, hreg1 p]
  have hreg2' : ∀ p, (Finset.univ.filter (fun q =>
      cdAdj2 (bipGraph k adj) (bipColor mat) (bipRung rL rR) p q)).card = 2 := by
    intro p
    have hset : Finset.univ.filter (fun q =>
        cdAdj2 (bipGraph k adj) (bipColor mat) (bipRung rL rR) p q) =
        Finset.univ.filter (fun q => cdBool2 adj mat rL rR p q = true) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cdAdj2_iff_cdBool2]
    rw [hset, hreg2 p]
  refine hasHamiltonDecomposition_of_colored_diagram (bipGraph k adj) (by simp; omega)
    (bipColor mat) (fun u v _ => by cases u <;> cases v <;> rfl) (bipRung rL rR)
    (fun p => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hreg1' p))
    (fun p => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hreg2' p)) ?_ ?_
  · refine connected_of_chain_cover x₁ L₁ (hch1.imp fun p q h => ?_)
      (fun p => mem_of_listMemDec (hall1 p))
    have h' := (cdAdj1_iff_cdBool1 adj mat rL rR p q).mpr h
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun heq => ?_, Or.inl h'⟩
    subst heq
    rcases h' with ⟨_, ha, _⟩ | ⟨_, hl, _⟩
    · exact (bipGraph k adj).irrefl ha
    · exact hl rfl
  · refine connected_of_chain_cover x₂ L₂ (hch2.imp fun p q h => ?_)
      (fun p => mem_of_listMemDec (hall2 p))
    have h' := (cdAdj2_iff_cdBool2 adj mat rL rR p q).mpr h
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun heq => ?_, Or.inl h'⟩
    subst heq
    rcases h' with ⟨_, ha, _⟩ | ⟨_, hl, _⟩
    · exact (bipGraph k adj).irrefl ha
    · exact hl rfl

-- Helper to write vertices of (Fin k ⊕ Fin k) × Fin 2 compactly
private abbrev lv {k : ℕ} (i : Fin k) (l : Fin 2) : (Fin k ⊕ Fin k) × Fin 2 := (Sum.inl i, l)
private abbrev rv {k : ℕ} (j : Fin k) (l : Fin 2) : (Fin k ⊕ Fin k) × Fin 2 := (Sum.inr j, l)

-- Base 1: K_{3,3} (k = 3)
private def k33Adj : Fin 3 → Fin 3 → Bool := fun _ _ => true
private def k33Mat : Fin 3 → Fin 3 → Fin 4 :=
  ![![0, 0, 1], ![1, 2, 3], ![1, 3, 2]]
private def k33RL : Fin 3 → Bool := ![false, true, true]
private def k33RR : Fin 3 → Bool := ![true, false, true]

private lemma k33_bip_prism_decomp :
    HasHamiltonDecomposition ((bipGraph 3 k33Adj) □ (⊤ : SimpleGraph (Fin 2))) :=
  bipBase_prism_decomp (by decide) k33Adj k33Mat k33RL k33RR
    [rv 0 0, rv 0 1, lv 0 1, rv 1 1, lv 2 1, lv 2 0, rv 2 0, rv 2 1, lv 1 1, lv 1 0, rv 1 0]
    [lv 0 1, rv 2 1, lv 2 1, rv 0 1, lv 1 1, rv 1 1, rv 1 0, lv 2 0, rv 0 0, lv 1 0, rv 2 0]
    (lv 0 0) (lv 0 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Base 2: Q_3 (k = 4)
private def q3Adj : Fin 4 → Fin 4 → Bool := fun i j => i != j
private def q3Mat : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![2, 3, 0, 1], ![3, 2, 1, 0]]
private def q3RL : Fin 4 → Bool := ![false, false, true, true]
private def q3RR : Fin 4 → Bool := ![false, false, true, true]

private lemma q3_bip_prism_decomp :
    HasHamiltonDecomposition ((bipGraph 4 q3Adj) □ (⊤ : SimpleGraph (Fin 2))) :=
  bipBase_prism_decomp (by decide) q3Adj q3Mat q3RL q3RR
    [rv 1 0, lv 3 0, lv 3 1, rv 0 1, lv 1 1, rv 3 1, rv 3 0, lv 1 0, rv 0 0, lv 2 0, lv 2 1, rv 1 1, lv 0 1, rv 2 1, rv 2 0]
    [lv 0 1, rv 3 1, lv 2 1, rv 0 1, rv 0 0, lv 3 0, rv 2 0, lv 1 0, lv 1 1, rv 2 1, lv 3 1, rv 1 1, rv 1 0, lv 2 0, rv 3 0]
    (lv 0 0) (lv 0 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Base 3: M_{10} (k = 5, complement is a single 10-cycle)
private def m10Adj : Fin 5 → Fin 5 → Bool := fun i j =>
  (j.1 != i.1) && (j.1 != (i.1 + 1) % 5)
private def m10Mat : Fin 5 → Fin 5 → Fin 4 :=
  ![![0, 0, 0, 0, 1], ![0, 0, 0, 2, 3], ![0, 3, 0, 0, 2], ![1, 0, 1, 0, 0], ![0, 2, 1, 3, 0]]
private def m10RL : Fin 5 → Bool := ![false, false, false, true, true]
private def m10RR : Fin 5 → Bool := ![false, false, true, false, true]

private lemma m10_bip_prism_decomp :
    HasHamiltonDecomposition ((bipGraph 5 m10Adj) □ (⊤ : SimpleGraph (Fin 2))) :=
  bipBase_prism_decomp (by decide) m10Adj m10Mat m10RL m10RR
    [rv 2 0, rv 2 1, lv 0 1, rv 3 1, lv 4 1, lv 4 0, rv 1 0, lv 3 0, lv 3 1, rv 1 1, lv 2 1, rv 0 1, lv 1 1, rv 4 1, rv 4 0, lv 2 0, rv 0 0, lv 1 0, rv 3 0]
    [lv 0 1, rv 4 1, lv 2 1, lv 2 0, rv 1 0, rv 1 1, lv 4 1, rv 2 1, lv 3 1, rv 0 1, rv 0 0, lv 3 0, rv 2 0, lv 4 0, rv 3 0, rv 3 1, lv 1 1, lv 1 0, rv 4 0]
    (lv 0 0) (lv 0 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Base 4: B_{10} (k = 5, complement is C_4 ⊔ C_6)
private def b10Adj : Fin 5 → Fin 5 → Bool := fun i j =>
  !((i.1 < 2 && j.1 < 2) || (2 ≤ i.1 && 2 ≤ j.1 && i.1 != j.1))
private def b10Mat : Fin 5 → Fin 5 → Fin 4 :=
  ![![0, 0, 1, 0, 0], ![0, 0, 3, 1, 2], ![0, 3, 2, 0, 0], ![1, 0, 0, 0, 0], ![1, 2, 0, 0, 3]]
private def b10RL : Fin 5 → Bool := ![false, true, false, false, true]
private def b10RR : Fin 5 → Bool := ![true, false, true, false, false]

private lemma b10_bip_prism_decomp :
    HasHamiltonDecomposition ((bipGraph 5 b10Adj) □ (⊤ : SimpleGraph (Fin 2))) :=
  bipBase_prism_decomp (by decide) b10Adj b10Mat b10RL b10RR
    [rv 3 0, lv 3 0, rv 1 0, lv 4 0, lv 4 1, rv 4 1, lv 0 1, rv 3 1, lv 3 1, rv 1 1, lv 2 1, rv 0 1, rv 0 0, lv 2 0, rv 2 0, rv 2 1, lv 1 1, lv 1 0, rv 4 0]
    [lv 0 1, rv 2 1, lv 2 1, lv 2 0, rv 1 0, rv 1 1, lv 4 1, rv 0 1, lv 3 1, lv 3 0, rv 0 0, lv 4 0, rv 4 0, rv 4 1, lv 1 1, rv 3 1, rv 3 0, lv 1 0, rv 2 0]
    (lv 0 0) (lv 0 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma bip_cubic_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : 0 < Fintype.card V)
    (hr : G.IsRegularOfDegree 3) (hbip : G.Colorable 2) :
    ∃ (k : ℕ) (φ : (Fin k ⊕ Fin k) ≃ V),
      3 ≤ k ∧ Fintype.card V = 2 * k ∧
      (∀ i i' : Fin k, ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inl i'))) ∧
      (∀ j j' : Fin k, ¬ G.Adj (φ (Sum.inr j)) (φ (Sum.inr j'))) ∧
      (∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).card = 3) ∧
      (∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).card = 3) := by
  classical
  obtain ⟨c⟩ := hbip
  let L : Finset V := Finset.univ.filter (fun v => c v = 0)
  let R : Finset V := Finset.univ.filter (fun v => c v = 1)
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun v hL hR => by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hL hR
    rw [hL] at hR; exact absurd hR (by decide)
  have hunion : L ∪ R = Finset.univ := by
    ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize c v = x; fin_cases x <;> simp
  have hnb_L : ∀ u ∈ L, G.neighborFinset u ⊆ R := fun u hu v hv => by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hne : c u ≠ c v := c.valid hadj
    rw [hu] at hne; generalize c v = x at hne ⊢; fin_cases x <;> simp_all
  have hnb_R : ∀ v ∈ R, G.neighborFinset v ⊆ L := fun v hv u hu => by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hne : c v ≠ c u := c.valid hadj
    rw [hv] at hne; generalize c u = x at hne ⊢; fin_cases x <;> simp_all
  -- Double count directed edges from L to R
  have hcountL : (L.biUnion fun u => (R.filter (G.Adj u)).image (fun v => (u, v))).card = 3 * L.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ u ∈ L, ((R.filter (G.Adj u)).image (fun v => (u, v))).card = 3 := by
        intro u hu
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have heq : R.filter (G.Adj u) = G.neighborFinset u := by
          ext v; simp only [Finset.mem_filter, G.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨hnb_L u hu ((G.mem_neighborFinset u v).mpr h), h⟩⟩
        rw [heq, G.card_neighborFinset_eq_degree, hr]
      rw [Finset.sum_congr rfl hterm]; simp [Nat.mul_comm]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have hcountR : (R.biUnion fun v => (L.filter (fun u => G.Adj u v)).image (fun u => (u, v))).card = 3 * R.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ v ∈ R, ((L.filter (fun u => G.Adj u v)).image (fun u => (u, v))).card = 3 := by
        intro v hv
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        have heq : L.filter (fun u => G.Adj u v) = G.neighborFinset v := by
          ext u; simp only [Finset.mem_filter, G.mem_neighborFinset]
          exact ⟨fun h => h.2.symm, fun h => ⟨hnb_R v hv ((G.mem_neighborFinset v u).mpr h), h.symm⟩⟩
        rw [heq, G.card_neighborFinset_eq_degree, hr]
      rw [Finset.sum_congr rfl hterm]; simp [Nat.mul_comm]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  have hset_eq : (L.biUnion fun u => (R.filter (G.Adj u)).image (fun v => (u, v))) =
      (R.biUnion fun v => (L.filter (fun u => G.Adj u v)).image (fun u => (u, v))) := by
    ext ⟨u, v⟩; simp [and_left_comm, and_comm, and_assoc]
  have hLR : L.card = R.card := by
    have : 3 * L.card = 3 * R.card := by rw [← hcountL, hset_eq, hcountR]
    omega
  have hcardV : Fintype.card V = 2 * L.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← hLR] at this; omega
  have hk_ge3 : 3 ≤ L.card := by
    by_cases hL0 : L.card = 0
    · -- impossible if nonempty; wait, check if V could be empty!
      -- Wait: if V is empty then 3 <= L.card would fail! Actually wait: can V be empty?
      -- We only call this with 3 < Fintype.card V (or IsKVertexConnected G 3), wait:
      -- in bip_cubic_partition we didn't assume Nonempty V! Let's check: we'll add Nonempty V!
      omega
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
      have hsub := hnb_L u hu
      have hc := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, hr, ← hLR] at hc; exact hc
  let k := L.card
  let eL : Fin k ≃ {v : V // v ∈ L} := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let eR : Fin k ≃ {v : V // v ∈ R} := (Fintype.equivFinOfCardEq (by simp [k, hLR])).symm
  let eLR : ({v : V // v ∈ L} ⊕ {v : V // v ∈ R}) ≃ V :=
    { toFun := fun s => s.elim Subtype.val Subtype.val
      invFun := fun v =>
        if h : v ∈ L then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, by
          have hv : v ∈ L ∪ R := by rw [hunion]; exact Finset.mem_univ v
          exact (Finset.mem_union.mp hv).resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hny : y.1 ∉ L := fun h => Finset.disjoint_left.mp hdisj h y.2
          simp [hny]
      right_inv := fun v => by dsimp; split_ifs <;> rfl }
  let φ : (Fin k ⊕ Fin k) ≃ V := (Equiv.sumCongr eL eR).trans eLR
  have hφL : ∀ i : Fin k, c (φ (Sum.inl i)) = 0 := fun i => by
    have hmem : (eL i).1 ∈ L := (eL i).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hφR : ∀ j : Fin k, c (φ (Sum.inr j)) = 1 := fun j => by
    have hmem : (eR j).1 ∈ R := (eR j).2
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  refine ⟨k, φ, hk_ge3, hcardV,
    fun i i' h => c.valid h ((hφL i).trans (hφL i').symm),
    fun j j' h => c.valid h ((hφR j).trans (hφR j').symm), ?_, ?_⟩
  · intro i
    have hmap : (Finset.univ.filter (fun j : Fin k => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).image
        (fun j => φ (Sum.inr j)) = G.neighborFinset (φ (Sum.inl i)) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hadj
        have hvR : v ∈ R := hnb_L (φ (Sum.inl i)) (eL i).2 ((G.mem_neighborFinset _ _).mpr hadj)
        refine ⟨eR.symm ⟨v, hvR⟩, ?_, ?_⟩
        · change G.Adj (φ (Sum.inl i)) (eR (eR.symm ⟨v, hvR⟩)).1; simpa using hadj
        · change (eR (eR.symm ⟨v, hvR⟩)).1 = v; simp
    have hinj : Function.Injective (fun j : Fin k => φ (Sum.inr j)) :=
      φ.injective.comp Sum.inr_injective
    have := Finset.card_image_of_injective
      (Finset.univ.filter (fun j : Fin k => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))) hinj
    rw [hmap, G.card_neighborFinset_eq_degree, hr] at this
    exact (card_filter_eq_of_dec Finset.univ _ _ _).trans this.symm
  · intro j
    have hmap : (Finset.univ.filter (fun i : Fin k => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).image
        (fun i => φ (Sum.inl i)) = G.neighborFinset (φ (Sum.inr j)) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi.symm
      · intro hadj
        have huL : u ∈ L := hnb_R (φ (Sum.inr j)) (eR j).2 ((G.mem_neighborFinset _ _).mpr hadj)
        refine ⟨eL.symm ⟨u, huL⟩, ?_, ?_⟩
        · change G.Adj (eL (eL.symm ⟨u, huL⟩)).1 (φ (Sum.inr j)); simpa using hadj.symm
        · change (eL (eL.symm ⟨u, huL⟩)).1 = u; simp
    have hinj : Function.Injective (fun i : Fin k => φ (Sum.inl i)) :=
      φ.injective.comp Sum.inl_injective
    have := Finset.card_image_of_injective
      (Finset.univ.filter (fun i : Fin k => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))) hinj
    rw [hmap, G.card_neighborFinset_eq_degree, hr] at this
    exact (card_filter_eq_of_dec Finset.univ _ _ _).trans this.symm

-- Helper: transport a bipGraph prism decomposition across an adjacency-preserving equiv
private lemma prism_decomp_of_bip_equiv {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {adj : Fin k → Fin k → Bool}
    (ψ : (Fin k ⊕ Fin k) ≃ V)
    (hLL : ∀ i i', ¬ G.Adj (ψ (Sum.inl i)) (ψ (Sum.inl i')))
    (hRR : ∀ j j', ¬ G.Adj (ψ (Sum.inr j)) (ψ (Sum.inr j')))
    (hLR : ∀ i j, G.Adj (ψ (Sum.inl i)) (ψ (Sum.inr j)) ↔ adj i j = true)
    (hdec : HasHamiltonDecomposition ((bipGraph k adj) □ (⊤ : SimpleGraph (Fin 2)))) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  let iso : ((bipGraph k adj) □ (⊤ : SimpleGraph (Fin 2))) ≃g (G □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodCongr ψ (Equiv.refl (Fin 2))
      map_rel_iff' := by
        rintro ⟨u, l₁⟩ ⟨v, l₂⟩
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
        have hadj_iff : G.Adj (ψ u) (ψ v) ↔ (bipGraph k adj).Adj u v := by
          cases u with
          | inl i =>
            cases v with
            | inl i' => simp [bipGraph, hLL i i']
            | inr j => simp [bipGraph, hLR i j]
          | inr j =>
            cases v with
            | inl i =>
              simp only [bipGraph]
              exact ⟨fun h => (hLR i j).mp h.symm, fun h => ((hLR i j).mpr h).symm⟩
            | inr j' => simp [bipGraph, hRR j j']
        rw [hadj_iff, ψ.injective.eq_iff] }
  exact hasHamiltonDecomposition_of_iso iso hdec

private lemma small_bip_cubic_prism_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : 0 < Fintype.card V)
    (hr : G.IsRegularOfDegree 3) (hbip : G.Colorable 2) (hlt : Fintype.card V < 12) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  -- Note: bip_cubic_partition uses hne & hcardV = 2 * L.card to get L.card ≠ 0
  obtain ⟨k, φ, hk3, hcard, hLL, hRR, hdegL, hdegR⟩ := bip_cubic_partition G hne hr hbip
  have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 3: unique simple 3-regular bipartite graph is K_{3,3}
    refine prism_decomp_of_bip_equiv φ hLL hRR (fun i j => ?_) k33_bip_prism_decomp
    have hall : Finset.univ.filter (fun j' : Fin 3 => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j'))) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hdegL i]; rfl)
    have hmem : j ∈ Finset.univ.filter (fun j' : Fin 3 => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j'))) := by
      rw [hall]; exact Finset.mem_univ j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp [k33Adj, hmem]
  · -- k = 4: bipartite complement is 1-regular => bijection => unique Q_3
    have hcompL : ∀ i : Fin 4,
        (Finset.univ.filter (fun j : Fin 4 => ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).card = 1 := by
      intro i
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun j => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))
      rw [hdegL i, Finset.card_univ, Fintype.card_fin] at hsum; omega
    have hcompR : ∀ j : Fin 4,
        (Finset.univ.filter (fun i : Fin 4 => ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).card = 1 := by
      intro j
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun i => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))
      rw [hdegR j, Finset.card_univ, Fintype.card_fin] at hsum; omega
    let σFun : Fin 4 → Fin 4 := fun i => (Finset.card_eq_one.mp (hcompL i)).choose
    have hσ_spec : ∀ i j, ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)) ↔ j = σFun i := by
      intro i j
      have hs := (Finset.card_eq_one.mp (hcompL i)).choose_spec
      have : j ∈ Finset.univ.filter (fun j' : Fin 4 => ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j'))) ↔ j = σFun i := by
        rw [hs, Finset.mem_singleton]
      simpa using this
    have hσ_inj : Function.Injective σFun := by
      intro i₁ i₂ h
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcompR (σFun i₁))
      have h1 : i₁ ∈ ({i₀} : Finset (Fin 4)) := by
        rw [← hi₀]; simp [(hσ_spec i₁ (σFun i₁)).mpr rfl]
      have h2 : i₂ ∈ ({i₀} : Finset (Fin 4)) := by
        rw [← hi₀]; simp [h, (hσ_spec i₂ (σFun i₂)).mpr rfl]
      rw [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
    let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    let ψ : (Fin 4 ⊕ Fin 4) ≃ V := (Equiv.sumCongr (Equiv.refl (Fin 4)) σ).trans φ
    refine prism_decomp_of_bip_equiv ψ (fun i i' => hLL i i') (fun j j' => hRR (σ j) (σ j'))
      (fun i j => ?_) q3_bip_prism_decomp
    change G.Adj (φ (Sum.inl i)) (φ (Sum.inr (σ j))) ↔ (i != j) = true
    rw [bne_iff_ne, ne_comm]
    have := (hσ_spec i (σ j)).not
    rw [not_not] at this
    exact this.trans ⟨fun h hji => h (congrArg σ hji), fun h hσ => h (σ.injective hσ)⟩
  · -- k = 5: bipartite complement C is 2-regular on Fin 5 ⊕ Fin 5 => C_10 (M_10) or C_4 ⊔ C_6 (B_10)
    let C : SimpleGraph (Fin 5 ⊕ Fin 5) :=
      bipGraph 5 (fun i j => decide (¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j))))
    have hC_iff : ∀ i j, C.Adj (Sum.inl i) (Sum.inr j) ↔ ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)) := by
      intro i j; simp [C, bipGraph]
    have hC_reg : C.IsRegularOfDegree 2 := by
      intro u
      rw [← C.card_neighborFinset_eq_degree]
      cases u with
      | inl i =>
        have hmap : C.neighborFinset (Sum.inl i) =
            (Finset.univ.filter (fun j : Fin 5 => ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).image Sum.inr := by
          ext v; rw [C.mem_neighborFinset]; cases v with
          | inl i' => simp [C, bipGraph]
          | inr j => simp [C, bipGraph]
        rw [hmap, Finset.card_image_of_injective _ Sum.inr_injective]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
          (p := fun j => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))
        rw [hdegL i, Finset.card_univ, Fintype.card_fin] at hsum; omega
      | inr j =>
        have hmap : C.neighborFinset (Sum.inr j) =
            (Finset.univ.filter (fun i : Fin 5 => ¬ G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))).image Sum.inl := by
          ext v; rw [C.mem_neighborFinset]; cases v with
          | inl i => simp [C, bipGraph]
          | inr j' => simp [C, bipGraph]
        rw [hmap, Finset.card_image_of_injective _ Sum.inl_injective]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
          (p := fun i => G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)))
        rw [hdegR j, Finset.card_univ, Fintype.card_fin] at hsum; omega
    obtain ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩ :=
      exists_cycle_from_two_regular C hC_reg (Sum.inl 0)
    have hf_par : ∀ t, (∃ i : Fin 5, f (2 * t) = Sum.inl i) ∧ (∃ j : Fin 5, f (2 * t + 1) = Sum.inr j) := by
      intro t
      induction t with
      | zero =>
        refine ⟨⟨0, hf0⟩, ?_⟩
        have h01 := hf_adj 0; rw [hf0] at h01
        cases h1 : f 1 with
        | inl i => rw [h1] at h01; exact False.elim h01
        | inr j => exact ⟨j, rfl⟩
      | succ t ih =>
        obtain ⟨_, j, hj⟩ := ih
        have ha1 := hf_adj (2 * t + 1); rw [hj] at ha1
        cases h2 : f (2 * (t + 1)) with
        | inr j' => rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, h2] at ha1; exact False.elim ha1
        | inl i' =>
          refine ⟨⟨i', rfl⟩, ?_⟩
          have ha2 := hf_adj (2 * (t + 1)); rw [h2] at ha2
          cases h3 : f (2 * (t + 1) + 1) with
          | inl i'' => rw [h3] at ha2; exact False.elim ha2
          | inr j'' => exact ⟨j'', rfl⟩
    have hL_even : L % 2 = 0 := by
      by_contra hodd
      have hL1 : L = 2 * (L / 2) + 1 := by omega
      obtain ⟨j, hj⟩ := (hf_par (L / 2)).2
      rw [← hL1, hL_eq] at hj; cases hj
    obtain ⟨r, hL_eq_2r⟩ : ∃ r, L = 2 * r := ⟨L / 2, by omega⟩
    have hr_ge2 : 2 ≤ r := by omega
    have hr_le5 : r ≤ 5 := by
      have hinj_fin : Function.Injective (fun t : Fin r => (hf_par t.1).1.choose) := by
        intro a b hab
        have h1 : f (2 * a.1) = f (2 * b.1) :=
          (hf_par a.1).1.choose_spec.trans ((congrArg Sum.inl hab).trans (hf_par b.1).1.choose_spec.symm)
        have := hf_inj (2 * a.1) (2 * b.1) (by omega) (by omega) h1
        exact Fin.ext (by omega)
      have := Fintype.card_le_of_injective _ hinj_fin
      simpa using this
    -- Define the r left and r right vertices on the cycle
    let seqL : Fin r → Fin 5 := fun t => (hf_par t.1).1.choose
    let seqR : Fin r → Fin 5 := fun t => (hf_par t.1).2.choose
    have hseqL_eq : ∀ t : Fin r, f (2 * t.1) = Sum.inl (seqL t) := fun t => (hf_par t.1).1.choose_spec
    have hseqR_eq : ∀ t : Fin r, f (2 * t.1 + 1) = Sum.inr (seqR t) := fun t => (hf_par t.1).2.choose_spec
    have hseqL_inj : Function.Injective seqL := fun a b hab => by
      have h1 : f (2 * a.1) = f (2 * b.1) :=
        (hseqL_eq a).trans ((congrArg Sum.inl hab).trans (hseqL_eq b).symm)
      exact Fin.ext (by have := hf_inj (2 * a.1) (2 * b.1) (by omega) (by omega) h1; omega)
    have hseqR_inj : Function.Injective seqR := fun a b hab => by
      have h1 : f (2 * a.1 + 1) = f (2 * b.1 + 1) :=
        (hseqR_eq a).trans ((congrArg Sum.inr hab).trans (hseqR_eq b).symm)
      exact Fin.ext (by have := hf_inj (2 * a.1 + 1) (2 * b.1 + 1) (by omega) (by omega) h1; omega)
    let SL : Finset (Fin 5) := Finset.univ.image seqL
    let SR : Finset (Fin 5) := Finset.univ.image seqR
    have hSL_card : SL.card = r := by rw [Finset.card_image_of_injective _ hseqL_inj]; simp
    have hSR_card : SR.card = r := by rw [Finset.card_image_of_injective _ hseqR_inj]; simp
    -- No C-edge crosses between SL and SRᶜ or between SLᶜ and SR
    have hclosed_L : ∀ i ∈ SL, ∀ j : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → j ∈ SR := by
      intro i hi j hadj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
      have hadj' : C.Adj (f (2 * t.1)) (Sum.inr j) := by rw [hseqL_eq]; exact hadj
      obtain ⟨m, hmL, hfm⟩ := hclosed (2 * t.1) (by omega) (Sum.inr j) hadj'
      have hm_odd : m % 2 = 1 := by
        by_contra hev
        have : m = 2 * (m / 2) := by omega
        obtain ⟨i', hi'⟩ := (hf_par (m / 2)).1
        rw [← this, hfm] at hi'; cases hi'
      let s : Fin r := ⟨m / 2, by omega⟩
      have hms : 2 * s.1 + 1 = m := by dsimp [s]; omega
      have hj_eq : seqR s = j := by
        have := hseqR_eq s; rw [hms, hfm] at this; exact Sum.inr.inj this.symm
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hj_eq⟩
    have hclosed_R : ∀ j ∈ SR, ∀ i : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → i ∈ SL := by
      intro j hj i hadj
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
      have hadj' : C.Adj (f (2 * t.1 + 1)) (Sum.inl i) := by rw [hseqR_eq]; exact hadj.symm
      obtain ⟨m, hmL, hfm⟩ := hclosed (2 * t.1 + 1) (by omega) (Sum.inl i) hadj'
      have hm_ev : m % 2 = 0 := by
        by_contra hodd
        have : m = 2 * (m / 2) + 1 := by omega
        obtain ⟨j', hj'⟩ := (hf_par (m / 2)).2
        rw [← this, hfm] at hj'; cases hj'
      let s : Fin r := ⟨m / 2, by omega⟩
      have hms : 2 * s.1 = m := by dsimp [s]; omega
      have hi_eq : seqL s = i := by
        have := hseqL_eq s; rw [hms, hfm] at this; exact Sum.inl.inj this.symm
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hi_eq⟩
    -- Rule out r = 4 (would leave 1 vertex on each side needing C-degree 2!)
    have hr_ne4 : r ≠ 4 := by
      intro hr4
      have hne_SL : (Finset.univ \ SL).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSL_card, hr4]
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ SL).card)
      have ha_not : a ∉ SL := (Finset.mem_sdiff.mp ha).2
      have hsub : (C.neighborFinset (Sum.inl a)) ⊆ (Finset.univ \ SR).image Sum.inr := by
        intro v hv
        have hadj := (C.mem_neighborFinset _ _).mp hv
        cases v with
        | inl i' => exact False.elim hadj
        | inr j =>
          refine Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          intro hjSR; exact ha_not (hclosed_R j hjSR a hadj)
      have hc := Finset.card_le_card hsub
      rw [C.card_neighborFinset_eq_degree, hC_reg, Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSR_card, hr4] at hc
      omega
    have hr_cases : r = 5 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with hr5 | hr2 | hr3
    · -- Case r = 5: single 10-cycle => M_{10}
      subst hr5
      let πL : Fin 5 ≃ Fin 5 := Equiv.ofBijective seqL (Finite.injective_iff_bijective.mp hseqL_inj)
      -- Map right index j to seqR ((j + 4) % 5) so that seqL t is C-adj to seqR t (j = t+1) and seqR (t-1) (j = t)
      let shiftR : Fin 5 ≃ Fin 5 :=
        { toFun := fun j => seqR ⟨(j.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
          invFun := fun y => ⟨((Equiv.ofBijective seqR (Finite.injective_iff_bijective.mp hseqR_inj)).symm y).1.succ % 5, Nat.mod_lt _ (by decide)⟩
          left_inv := fun j => by
            let eR := Equiv.ofBijective seqR (Finite.injective_iff_bijective.mp hseqR_inj)
            apply Fin.ext
            have h1 : eR.symm (eR ⟨(j.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩) =
                ⟨(j.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := eR.symm_apply_apply _
            change (eR.symm (eR ⟨(j.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩)).1.succ % 5 = j.1
            rw [h1]; dsimp; have := j.2; omega
          right_inv := fun y => by
            let eR := Equiv.ofBijective seqR (Finite.injective_iff_bijective.mp hseqR_inj)
            change eR ⟨(((eR.symm y).1 + 1) % 5 + 4) % 5, _⟩ = y
            have heq : (⟨(((eR.symm y).1 + 1) % 5 + 4) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = eR.symm y := by
              ext; dsimp; have := (eR.symm y).2; omega
            rw [heq, eR.apply_symm_apply] }
      let ψ : (Fin 5 ⊕ Fin 5) ≃ V := (Equiv.sumCongr πL shiftR).trans φ
      refine prism_decomp_of_bip_equiv ψ (fun i i' => hLL _ _) (fun j j' => hRR _ _)
        (fun i j => ?_) m10_bip_prism_decomp
      change G.Adj (φ (Sum.inl (seqL i))) (φ (Sum.inr (shiftR j))) ↔ m10Adj i j = true
      -- Show C.Adj (inl (seqL i)) (inr (shiftR j)) ↔ j.1 = i.1 ∨ j.1 = (i.1 + 1) % 5
      have hadj_a : C.Adj (Sum.inl (seqL i)) (Sum.inr (seqR i)) := by
        rw [← hseqL_eq i, ← hseqR_eq i]; exact hf_adj (2 * i.1)
      let im1 : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hadj_b : C.Adj (Sum.inl (seqL i)) (Sum.inr (seqR im1)) := by
        rw [← hseqL_eq i, ← hseqR_eq im1]
        by_cases hi0 : i.1 = 0
        · have him1 : im1.1 = 4 := by dsimp [im1]; omega
          have hL10 : L = 10 := by omega
          have h1 : f (2 * i.1) = f 10 := by rw [hi0, Nat.mul_zero, hf0, ← hL10, hL_eq]
          rw [h1, him1]; exact (hf_adj 9).symm
        · have h1 : 2 * im1.1 + 1 + 1 = 2 * i.1 := by dsimp [im1]; have := i.2; omega
          have := (hf_adj (2 * im1.1 + 1)).symm; rwa [h1] at this
      have hne_ab : (Sum.inr (seqR i) : Fin 5 ⊕ Fin 5) ≠ Sum.inr (seqR im1) := by
        intro h; have := hseqR_inj (Sum.inr.inj h)
        have hv := congrArg (Fin.val : Fin 5 → ℕ) this; dsimp [im1] at hv; have := i.2; omega
      have hC_char : C.Adj (Sum.inl (seqL i)) (Sum.inr (shiftR j)) ↔ j.1 = i.1 ∨ j.1 = (i.1 + 1) % 5 := by
        constructor
        · intro hc
          rcases two_reg_neighbor_eq_or C hC_reg hadj_a hadj_b hc hne_ab with h1 | h2
          · right
            have := hseqR_inj (Sum.inr.inj h1)
            have hv := congrArg (Fin.val : Fin 5 → ℕ) this; dsimp at hv; have := i.2; have := j.2; omega
          · left
            have := hseqR_inj (Sum.inr.inj h2)
            have hv := congrArg (Fin.val : Fin 5 → ℕ) this; dsimp [im1] at hv
            have := i.2; have := j.2; omega
        · rintro (h1 | h2)
          · have hsh : shiftR j = seqR im1 := by
              change seqR ⟨(j.1 + 4) % 5, _⟩ = seqR im1
              congr 1; ext; dsimp [im1]; omega
            rw [hsh]; exact hadj_b
          · have hsh : shiftR j = seqR i := by
              change seqR ⟨(j.1 + 4) % 5, _⟩ = seqR i
              congr 1; ext; dsimp; have := i.2; have := j.2; omega
            rw [hsh]; exact hadj_a
      rw [hC_iff] at hC_char
      unfold m10Adj; simp only [Bool.and_eq_true, bne_iff_ne]
      constructor
      · intro hG
        exact ⟨fun h => (hC_char.mpr (Or.inl h)) hG, fun h => (hC_char.mpr (Or.inr h)) hG⟩
      · intro ⟨h1, h2⟩; by_contra hno
        exact (hC_char.mp hno).elim h1 h2
    · -- Cases r = 2 or r = 3: complement splits into a 2+2 block (C_4) and a 3+3 block (C_6) => B_{10}
      -- Unify both r = 2 (SL has size 2, SLᶜ has size 3) and r = 3 (SLᶜ has size 2, SL has size 3)!
      have hblock : ∃ (A2 B2 : Finset (Fin 5)), A2.card = 2 ∧ B2.card = 2 ∧
          (∀ i ∈ A2, ∀ j : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → j ∈ B2) ∧
          (∀ j ∈ B2, ∀ i : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → i ∈ A2) :=
        ⟨SL, SR, hSL_card.trans hr2, hSR_card.trans hr2, hclosed_L, hclosed_R⟩
      -- Prove B_{10} from any closed 2x2 block (A2, B2)
      obtain ⟨A2, B2, hA2, hB2, hclA, hclB⟩ := hblock
      let A3 : Finset (Fin 5) := Finset.univ \ A2
      let B3 : Finset (Fin 5) := Finset.univ \ B2
      have hA3 : A3.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA2]
      have hB3 : B3.card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB2]
      have hclA3 : ∀ i ∈ A3, ∀ j : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → j ∈ B3 := fun i hi j hadj =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjB2 => (Finset.mem_sdiff.mp hi).2 (hclB j hjB2 i hadj)⟩
      -- On A2 x B2: every i ∈ A2 has 2 C-neighbors in B2 (card 2), so ALL pairs in A2 x B2 are C-adj!
      have hA2B2 : ∀ i ∈ A2, ∀ j ∈ B2, C.Adj (Sum.inl i) (Sum.inr j) := by
        intro i hi j hj
        have hsub : (B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).image Sum.inr =
            C.neighborFinset (Sum.inl i) := by
          ext v; cases v with
          | inl _ => rw [C.mem_neighborFinset]; simp [C, bipGraph]
          | inr j' =>
            simp only [Finset.mem_image, Finset.mem_filter, Sum.inr.injEq, exists_eq_right,
              C.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hclA i hi j' h, h⟩⟩
        have hcard2 : (B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).card = 2 := by
          have := Finset.card_image_of_injective
            (B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))) (@Sum.inr_injective (Fin 5) (Fin 5))
          rw [hsub, C.card_neighborFinset_eq_degree, hC_reg] at this; exact this.symm
        have heq : B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j')) = B2 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hmem : j ∈ B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j')) := by rw [heq]; exact hj
        exact (Finset.mem_filter.mp hmem).2
      -- On A3 x B3: every i ∈ A3 has 2 C-neighbors in B3 (card 3), so UNIQUE non-C-neighbor (= G-neighbor) in B3!
      have hG3L : ∀ i ∈ A3, (B3.filter (fun j => ¬ C.Adj (Sum.inl i) (Sum.inr j))).card = 1 := by
        intro i hi
        have hsub : (B3.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).image Sum.inr =
            C.neighborFinset (Sum.inl i) := by
          ext v; cases v with
          | inl _ => rw [C.mem_neighborFinset]; simp [C, bipGraph]
          | inr j' =>
            simp only [Finset.mem_image, Finset.mem_filter, Sum.inr.injEq, exists_eq_right,
              C.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hclA3 i hi j' h, h⟩⟩
        have hcard2 : (B3.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).card = 2 := by
          have := Finset.card_image_of_injective
            (B3.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))) (@Sum.inr_injective (Fin 5) (Fin 5))
          rw [hsub, C.card_neighborFinset_eq_degree, hC_reg] at this; exact this.symm
        have hsum := Finset.card_filter_add_card_filter_not (s := B3)
          (p := fun j' => C.Adj (Sum.inl i) (Sum.inr j'))
        omega
      have hG3R : ∀ j ∈ B3, (A3.filter (fun i => ¬ C.Adj (Sum.inl i) (Sum.inr j))).card = 1 := by
        intro j hj
        have hclB3 : ∀ i : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → i ∈ A3 := fun i hadj =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiA2 => (Finset.mem_sdiff.mp hj).2 (hclA i hiA2 j hadj)⟩
        have hsub : (A3.filter (fun i' => C.Adj (Sum.inl i') (Sum.inr j))).image Sum.inl =
            C.neighborFinset (Sum.inr j) := by
          ext v; cases v with
          | inr _ => rw [C.mem_neighborFinset]; simp [C, bipGraph]
          | inl i' =>
            simp only [Finset.mem_image, Finset.mem_filter, Sum.inl.injEq, exists_eq_right,
              C.mem_neighborFinset]
            exact ⟨fun h => h.2.symm, fun h => ⟨hclB3 i' h.symm, h.symm⟩⟩
        have hcard2 : (A3.filter (fun i' => C.Adj (Sum.inl i') (Sum.inr j))).card = 2 := by
          have := Finset.card_image_of_injective
            (A3.filter (fun i' => C.Adj (Sum.inl i') (Sum.inr j))) (@Sum.inl_injective (Fin 5) (Fin 5))
          rw [hsub, C.card_neighborFinset_eq_degree, hC_reg] at this; exact this.symm
        have hsum := Finset.card_filter_add_card_filter_not (s := A3)
          (p := fun i' => C.Adj (Sum.inl i') (Sum.inr j))
        omega
      -- Build bijections Fin 2 ≃ A2, Fin 2 ≃ B2, Fin 3 ≃ A3, and match B3 via the unique non-C-neighbor!
      let eA2 : Fin 2 ≃ {i : Fin 5 // i ∈ A2} := (Fintype.equivFinOfCardEq (by simp [hA2])).symm
      let eB2 : Fin 2 ≃ {j : Fin 5 // j ∈ B2} := (Fintype.equivFinOfCardEq (by simp [hB2])).symm
      let eA3 : Fin 3 ≃ {i : Fin 5 // i ∈ A3} := (Fintype.equivFinOfCardEq (by simp [hA3])).symm
      let mFun : Fin 3 → {j : Fin 5 // j ∈ B3} := fun t =>
        let j := (Finset.card_eq_one.mp (hG3L (eA3 t).1 (eA3 t).2)).choose
        have hj : j ∈ B3.filter (fun j' => ¬ C.Adj (Sum.inl (eA3 t).1) (Sum.inr j')) := by
          rw [(Finset.card_eq_one.mp (hG3L (eA3 t).1 (eA3 t).2)).choose_spec]; exact Finset.mem_singleton_self _
        ⟨j, (Finset.mem_filter.mp hj).1⟩
      have hm_spec : ∀ (t : Fin 3) (j : Fin 5), j ∈ B3 →
          (¬ C.Adj (Sum.inl (eA3 t).1) (Sum.inr j) ↔ j = (mFun t).1) := by
        intro t j hj
        have hs := (Finset.card_eq_one.mp (hG3L (eA3 t).1 (eA3 t).2)).choose_spec
        have : j ∈ B3.filter (fun j' => ¬ C.Adj (Sum.inl (eA3 t).1) (Sum.inr j')) ↔ j = (mFun t).1 := by
          rw [hs, Finset.mem_singleton]
        simpa [hj] using this
      have hm_inj : Function.Injective mFun := by
        intro t₁ t₂ h
        have hv : (mFun t₁).1 = (mFun t₂).1 := congrArg Subtype.val h
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hG3R (mFun t₁).1 (mFun t₁).2)
        have h1 : (eA3 t₁).1 ∈ ({i₀} : Finset (Fin 5)) := by
          rw [← hi₀]; simp [(eA3 t₁).2, (hm_spec t₁ (mFun t₁).1 (mFun t₁).2).mpr rfl]
        have h2 : (eA3 t₂).1 ∈ ({i₀} : Finset (Fin 5)) := by
          rw [← hi₀]; simp [(eA3 t₂).2, hv, (hm_spec t₂ (mFun t₂).1 (mFun t₂).2).mpr rfl]
        rw [Finset.mem_singleton] at h1 h2
        exact eA3.injective (Subtype.ext (h1.trans h2.symm))
      let eB3 : Fin 3 ≃ {j : Fin 5 // j ∈ B3} :=
        Equiv.ofBijective mFun ((Fintype.bijective_iff_injective_and_card mFun).mpr ⟨hm_inj, by simp [hB3]⟩)
      let πLFun : Fin 5 → Fin 5 := fun i =>
        if h : i.1 < 2 then (eA2 ⟨i.1, h⟩).1 else (eA3 ⟨i.1 - 2, by omega⟩).1
      let πRFun : Fin 5 → Fin 5 := fun j =>
        if h : j.1 < 2 then (eB2 ⟨j.1, h⟩).1 else (eB3 ⟨j.1 - 2, by omega⟩).1
      have hπL_inj : Function.Injective πLFun := by
        intro a b hab; dsimp [πLFun] at hab
        split_ifs at hab with ha hb hb
        · have := eA2.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · exact absurd (eA2 ⟨a.1, ha⟩).2 (Finset.mem_sdiff.mp (hab ▸ (eA3 ⟨b.1 - 2, by omega⟩).2)).2
        · exact absurd (eA2 ⟨b.1, hb⟩).2 (Finset.mem_sdiff.mp (hab.symm ▸ (eA3 ⟨a.1 - 2, by omega⟩).2)).2
        · have := eA3.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hπR_inj : Function.Injective πRFun := by
        intro a b hab; dsimp [πRFun] at hab
        split_ifs at hab with ha hb hb
        · have := eB2.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · exact absurd (eB2 ⟨a.1, ha⟩).2 (Finset.mem_sdiff.mp (hab ▸ (eB3 ⟨b.1 - 2, by omega⟩).2)).2
        · exact absurd (eB2 ⟨b.1, hb⟩).2 (Finset.mem_sdiff.mp (hab.symm ▸ (eB3 ⟨a.1 - 2, by omega⟩).2)).2
        · have := eB3.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      let πL : Fin 5 ≃ Fin 5 := Equiv.ofBijective πLFun (Finite.injective_iff_bijective.mp hπL_inj)
      let πR : Fin 5 ≃ Fin 5 := Equiv.ofBijective πRFun (Finite.injective_iff_bijective.mp hπR_inj)
      let ψ : (Fin 5 ⊕ Fin 5) ≃ V := (Equiv.sumCongr πL πR).trans φ
      refine prism_decomp_of_bip_equiv ψ (fun i i' => hLL _ _) (fun j j' => hRR _ _)
        (fun i j => ?_) b10_bip_prism_decomp
      change G.Adj (φ (Sum.inl (πLFun i))) (φ (Sum.inr (πRFun j))) ↔ b10Adj i j = true
      have hiffC : G.Adj (φ (Sum.inl (πLFun i))) (φ (Sum.inr (πRFun j))) ↔
          ¬ C.Adj (Sum.inl (πLFun i)) (Sum.inr (πRFun j)) := by
        rw [hC_iff, not_not]
      rw [hiffC]; unfold b10Adj; dsimp [πLFun, πRFun]
      split_ifs with hi hj hj
      · have hC : C.Adj (Sum.inl (eA2 ⟨i.1, hi⟩).1) (Sum.inr (eB2 ⟨j.1, hj⟩).1) :=
          hA2B2 _ (eA2 ⟨i.1, hi⟩).2 _ (eB2 ⟨j.1, hj⟩).2
        simp [hi, hj, hC]
      · have hnotC : ¬ C.Adj (Sum.inl (eA2 ⟨i.1, hi⟩).1) (Sum.inr (eB3 ⟨j.1 - 2, by omega⟩).1) :=
          fun h => (Finset.mem_sdiff.mp (eB3 ⟨j.1 - 2, by omega⟩).2).2 (hclA _ (eA2 ⟨i.1, hi⟩).2 _ h)
        simp [hi, hj, hnotC]
      · have hnotC : ¬ C.Adj (Sum.inl (eA3 ⟨i.1 - 2, by omega⟩).1) (Sum.inr (eB2 ⟨j.1, hj⟩).1) :=
          fun h => (Finset.mem_sdiff.mp (eA3 ⟨i.1 - 2, by omega⟩).2).2 (hclB _ (eB2 ⟨j.1, hj⟩).2 _ h)
        simp [hi, hj, hnotC]
      · rw [hm_spec ⟨i.1 - 2, by omega⟩ (eB3 ⟨j.1 - 2, by omega⟩).1 (eB3 ⟨j.1 - 2, by omega⟩).2]
        have hi2 : 2 ≤ i.1 := by omega
        have hj2 : 2 ≤ j.1 := by omega
        simp [hi, hj, hi2, hj2]
        constructor
        · intro heq
          have := eB3.injective heq.symm
          have hv := congrArg Fin.val this; dsimp at hv; omega
        · intro heq
          exact congrArg mFun (Fin.ext (by dsimp; omega))
    · -- Case r = 3: exact mirror — (Finset.univ \ SL, Finset.univ \ SR) is a closed 2x2 block!
      let A2 : Finset (Fin 5) := Finset.univ \ SL
      let B2 : Finset (Fin 5) := Finset.univ \ SR
      have hA2 : A2.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSL_card, hr3]
      have hB2 : B2.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hSR_card, hr3]
      have hclA : ∀ i ∈ A2, ∀ j : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → j ∈ B2 := fun i hi j hadj =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjSR => (Finset.mem_sdiff.mp hi).2 (hclosed_R j hjSR i hadj)⟩
      have hclB : ∀ j ∈ B2, ∀ i : Fin 5, C.Adj (Sum.inl i) (Sum.inr j) → i ∈ A2 := fun j hj i hadj =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiSL => (Finset.mem_sdiff.mp hj).2 (hclosed_L i hiSL j hadj)⟩
      have hA3 : SL.card = 3 := hSL_card.trans hr3
      have hB3 : SR.card = 3 := hSR_card.trans hr3
      have hA2B2 : ∀ i ∈ A2, ∀ j ∈ B2, C.Adj (Sum.inl i) (Sum.inr j) := by
        intro i hi j hj
        have hsub : (B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).image Sum.inr =
            C.neighborFinset (Sum.inl i) := by
          ext v; cases v with
          | inl _ => rw [C.mem_neighborFinset]; simp [C, bipGraph]
          | inr j' =>
            simp only [Finset.mem_image, Finset.mem_filter, Sum.inr.injEq, exists_eq_right,
              C.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hclA i hi j' h, h⟩⟩
        have hcard2 : (B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).card = 2 := by
          have := Finset.card_image_of_injective
            (B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))) (@Sum.inr_injective (Fin 5) (Fin 5))
          rw [hsub, C.card_neighborFinset_eq_degree, hC_reg] at this; exact this.symm
        have heq : B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j')) = B2 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hmem : j ∈ B2.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j')) := by rw [heq]; exact hj
        exact (Finset.mem_filter.mp hmem).2
      have hG3L : ∀ i ∈ SL, (SR.filter (fun j => ¬ C.Adj (Sum.inl i) (Sum.inr j))).card = 1 := by
        intro i hi
        have hsub : (SR.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).image Sum.inr =
            C.neighborFinset (Sum.inl i) := by
          ext v; cases v with
          | inl _ => rw [C.mem_neighborFinset]; simp [C, bipGraph]
          | inr j' =>
            simp only [Finset.mem_image, Finset.mem_filter, Sum.inr.injEq, exists_eq_right,
              C.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hclosed_L i hi j' h, h⟩⟩
        have hcard2 : (SR.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))).card = 2 := by
          have := Finset.card_image_of_injective
            (SR.filter (fun j' => C.Adj (Sum.inl i) (Sum.inr j'))) (@Sum.inr_injective (Fin 5) (Fin 5))
          rw [hsub, C.card_neighborFinset_eq_degree, hC_reg] at this; exact this.symm
        have hsum := Finset.card_filter_add_card_filter_not (s := SR)
          (p := fun j' => C.Adj (Sum.inl i) (Sum.inr j'))
        omega
      have hG3R : ∀ j ∈ SR, (SL.filter (fun i => ¬ C.Adj (Sum.inl i) (Sum.inr j))).card = 1 := by
        intro j hj
        have hsub : (SL.filter (fun i' => C.Adj (Sum.inl i') (Sum.inr j))).image Sum.inl =
            C.neighborFinset (Sum.inr j) := by
          ext v; cases v with
          | inr _ => rw [C.mem_neighborFinset]; simp [C, bipGraph]
          | inl i' =>
            simp only [Finset.mem_image, Finset.mem_filter, Sum.inl.injEq, exists_eq_right,
              C.mem_neighborFinset]
            exact ⟨fun h => h.2.symm, fun h => ⟨hclosed_R j hj i' h.symm, h.symm⟩⟩
        have hcard2 : (SL.filter (fun i' => C.Adj (Sum.inl i') (Sum.inr j))).card = 2 := by
          have := Finset.card_image_of_injective
            (SL.filter (fun i' => C.Adj (Sum.inl i') (Sum.inr j))) (@Sum.inl_injective (Fin 5) (Fin 5))
          rw [hsub, C.card_neighborFinset_eq_degree, hC_reg] at this; exact this.symm
        have hsum := Finset.card_filter_add_card_filter_not (s := SL)
          (p := fun i' => C.Adj (Sum.inl i') (Sum.inr j))
        omega
      let eA2 : Fin 2 ≃ {i : Fin 5 // i ∈ A2} := (Fintype.equivFinOfCardEq (by simp [hA2])).symm
      let eB2 : Fin 2 ≃ {j : Fin 5 // j ∈ B2} := (Fintype.equivFinOfCardEq (by simp [hB2])).symm
      let eA3 : Fin 3 ≃ {i : Fin 5 // i ∈ SL} := (Fintype.equivFinOfCardEq (by simp [hA3])).symm
      let mFun : Fin 3 → {j : Fin 5 // j ∈ SR} := fun t =>
        let j := (Finset.card_eq_one.mp (hG3L (eA3 t).1 (eA3 t).2)).choose
        have hj : j ∈ SR.filter (fun j' => ¬ C.Adj (Sum.inl (eA3 t).1) (Sum.inr j')) := by
          rw [(Finset.card_eq_one.mp (hG3L (eA3 t).1 (eA3 t).2)).choose_spec]; exact Finset.mem_singleton_self _
        ⟨j, (Finset.mem_filter.mp hj).1⟩
      have hm_spec : ∀ (t : Fin 3) (j : Fin 5), j ∈ SR →
          (¬ C.Adj (Sum.inl (eA3 t).1) (Sum.inr j) ↔ j = (mFun t).1) := by
        intro t j hj
        have hs := (Finset.card_eq_one.mp (hG3L (eA3 t).1 (eA3 t).2)).choose_spec
        have : j ∈ SR.filter (fun j' => ¬ C.Adj (Sum.inl (eA3 t).1) (Sum.inr j')) ↔ j = (mFun t).1 := by
          rw [hs, Finset.mem_singleton]
        simpa [hj] using this
      have hm_inj : Function.Injective mFun := by
        intro t₁ t₂ h
        have hv : (mFun t₁).1 = (mFun t₂).1 := congrArg Subtype.val h
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hG3R (mFun t₁).1 (mFun t₁).2)
        have h1 : (eA3 t₁).1 ∈ ({i₀} : Finset (Fin 5)) := by
          rw [← hi₀]; simp [(eA3 t₁).2, (hm_spec t₁ (mFun t₁).1 (mFun t₁).2).mpr rfl]
        have h2 : (eA3 t₂).1 ∈ ({i₀} : Finset (Fin 5)) := by
          rw [← hi₀]; simp [(eA3 t₂).2, hv, (hm_spec t₂ (mFun t₂).1 (mFun t₂).2).mpr rfl]
        rw [Finset.mem_singleton] at h1 h2
        exact eA3.injective (Subtype.ext (h1.trans h2.symm))
      let eB3 : Fin 3 ≃ {j : Fin 5 // j ∈ SR} :=
        Equiv.ofBijective mFun ((Fintype.bijective_iff_injective_and_card mFun).mpr ⟨hm_inj, by simp [hB3]⟩)
      let πLFun : Fin 5 → Fin 5 := fun i =>
        if h : i.1 < 2 then (eA2 ⟨i.1, h⟩).1 else (eA3 ⟨i.1 - 2, by omega⟩).1
      let πRFun : Fin 5 → Fin 5 := fun j =>
        if h : j.1 < 2 then (eB2 ⟨j.1, h⟩).1 else (eB3 ⟨j.1 - 2, by omega⟩).1
      have hπL_inj : Function.Injective πLFun := by
        intro a b hab; dsimp [πLFun] at hab
        split_ifs at hab with ha hb hb
        · have := eA2.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · exact absurd (hab ▸ (eA3 ⟨b.1 - 2, by omega⟩).2) (Finset.mem_sdiff.mp (eA2 ⟨a.1, ha⟩).2).2
        · exact absurd (hab.symm ▸ (eA3 ⟨a.1 - 2, by omega⟩).2) (Finset.mem_sdiff.mp (eA2 ⟨b.1, hb⟩).2).2
        · have := eA3.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hπR_inj : Function.Injective πRFun := by
        intro a b hab; dsimp [πRFun] at hab
        split_ifs at hab with ha hb hb
        · have := eB2.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · exact absurd (hab ▸ (eB3 ⟨b.1 - 2, by omega⟩).2) (Finset.mem_sdiff.mp (eB2 ⟨a.1, ha⟩).2).2
        · exact absurd (hab.symm ▸ (eB3 ⟨a.1 - 2, by omega⟩).2) (Finset.mem_sdiff.mp (eB2 ⟨b.1, hb⟩).2).2
        · have := eB3.injective (Subtype.ext hab); exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      let πL : Fin 5 ≃ Fin 5 := Equiv.ofBijective πLFun (Finite.injective_iff_bijective.mp hπL_inj)
      let πR : Fin 5 ≃ Fin 5 := Equiv.ofBijective πRFun (Finite.injective_iff_bijective.mp hπR_inj)
      let ψ : (Fin 5 ⊕ Fin 5) ≃ V := (Equiv.sumCongr πL πR).trans φ
      refine prism_decomp_of_bip_equiv ψ (fun i i' => hLL _ _) (fun j j' => hRR _ _)
        (fun i j => ?_) b10_bip_prism_decomp
      change G.Adj (φ (Sum.inl (πLFun i))) (φ (Sum.inr (πRFun j))) ↔ b10Adj i j = true
      have hiffC : G.Adj (φ (Sum.inl (πLFun i))) (φ (Sum.inr (πRFun j))) ↔
          ¬ C.Adj (Sum.inl (πLFun i)) (Sum.inr (πRFun j)) := by
        rw [hC_iff, not_not]
      rw [hiffC]; unfold b10Adj; dsimp [πLFun, πRFun]
      split_ifs with hi hj hj
      · have hC : C.Adj (Sum.inl (eA2 ⟨i.1, hi⟩).1) (Sum.inr (eB2 ⟨j.1, hj⟩).1) :=
          hA2B2 _ (eA2 ⟨i.1, hi⟩).2 _ (eB2 ⟨j.1, hj⟩).2
        simp [hi, hj, hC]
      · have hnotC : ¬ C.Adj (Sum.inl (eA2 ⟨i.1, hi⟩).1) (Sum.inr (eB3 ⟨j.1 - 2, by omega⟩).1) :=
          fun h => (Finset.mem_sdiff.mp (hclA _ (eA2 ⟨i.1, hi⟩).2 _ h)).2 (eB3 ⟨j.1 - 2, by omega⟩).2
        simp [hi, hj, hnotC]
      · have hnotC : ¬ C.Adj (Sum.inl (eA3 ⟨i.1 - 2, by omega⟩).1) (Sum.inr (eB2 ⟨j.1, hj⟩).1) :=
          fun h => (Finset.mem_sdiff.mp (hclB _ (eB2 ⟨j.1, hj⟩).2 _ h)).2 (eA3 ⟨i.1 - 2, by omega⟩).2
        simp [hi, hj, hnotC]
      · rw [hm_spec ⟨i.1 - 2, by omega⟩ (eB3 ⟨j.1 - 2, by omega⟩).1 (eB3 ⟨j.1 - 2, by omega⟩).2]
        have hi2 : 2 ≤ i.1 := by omega
        have hj2 : 2 ≤ j.1 := by omega
        simp [hi, hj, hi2, hj2]
        constructor
        · intro heq
          have := eB3.injective heq.symm
          have hv := congrArg Fin.val this; dsimp at hv; omega
        · intro heq
          exact congrArg mFun (Fin.ext (by dsimp; omega))

-- ============================================================================
-- Part 4: Unconditional Cube-Expansion Preservation Theorem (All 18 Local Cases)
-- ============================================================================

private def adj7Bool (j k : Fin 7) : Bool :=
  let f (p q : Fin 7) : Bool :=
    (p == 0 && (q == 3 || q == 4)) || (p == 1 && (q == 3 || q == 5)) ||
    (p == 2 && (q == 4 || q == 5)) || (p == 6 && (q == 3 || q == 4 || q == 5))
  f j k || f k j

private def prism7Bool (p q : Fin 7 × Fin 2) : Bool :=
  (p.2 == q.2 && adj7Bool p.1 q.1) || (p.1 == q.1 && p.2 != q.2)

private def listAdj {α : Type*} [DecidableEq α] (es : List (α × α)) (p q : α) : Bool :=
  es.any fun e => (p == e.1 && q == e.2) || (p == e.2 && q == e.1)

private def cubeT1Edges : List ((Fin 7 × Fin 2) × (Fin 7 × Fin 2)) :=
  [((0,0),(3,0)), ((0,1),(4,1)), ((1,1),(3,1)), ((1,0),(5,0)),
   ((2,0),(4,0)), ((2,1),(5,1)), ((3,0),(6,0)), ((3,1),(6,1)),
   ((1,0),(1,1)), ((2,0),(2,1)), ((4,0),(4,1)), ((5,0),(5,1)), ((6,0),(6,1))]

private def cubeT2Edges : List ((Fin 7 × Fin 2) × (Fin 7 × Fin 2)) :=
  [((0,0),(3,0)), ((0,1),(3,1)), ((0,1),(4,1)), ((1,0),(3,0)),
   ((1,1),(3,1)), ((1,0),(5,0)), ((2,0),(4,0)), ((2,1),(5,1)),
   ((4,0),(6,0)), ((4,1),(6,1)), ((2,0),(2,1)), ((5,0),(5,1)), ((6,0),(6,1))]

private def cubeT1Path1 : List (Fin 7 × Fin 2) :=
  [(0,0),(3,0),(6,0),(6,1),(3,1),(1,1),(1,0),(5,0),(5,1),(2,1),(2,0),(4,0),(4,1),(0,1)]
private def cubeT1Path2a : List (Fin 7 × Fin 2) :=
  [(1,0),(3,0),(3,1),(0,1),(0,0),(4,0),(6,0),(5,0),(2,0)]
private def cubeT1Path2b : List (Fin 7 × Fin 2) :=
  [(1,1),(5,1),(6,1),(4,1),(2,1)]

private def cubeT2Path1 : List (Fin 7 × Fin 2) :=
  [(0,0),(3,0),(1,0),(5,0),(5,1),(2,1),(2,0),(4,0),(6,0),(6,1),(4,1),(0,1),(3,1),(1,1)]
private def cubeT2Path2a : List (Fin 7 × Fin 2) :=
  [(1,0),(1,1),(5,1),(6,1),(3,1),(3,0),(6,0),(5,0),(2,0)]
private def cubeT2Path2b : List (Fin 7 × Fin 2) :=
  [(0,1),(0,0),(4,0),(4,1),(2,1)]

private lemma adj7Bool_symm : ∀ j k : Fin 7, adj7Bool j k = true → adj7Bool k j = true := by decide
private lemma adj7Bool_irrefl : ∀ j : Fin 7, adj7Bool j j ≠ true := by decide

private def cubeExt1 (isType2 : Bool) (k : Fin 7) (l : Fin 2) : Bool :=
  (k == 0 && l == 0) || (k == (if isType2 then 1 else 0) && l == 1)

private def cubeG1 (isType2 : Bool) (p q : Fin 7 × Fin 2) : Bool :=
  listAdj (if isType2 then cubeT2Edges else cubeT1Edges) p q

private def cubeG2 (isType2 : Bool) (p q : Fin 7 × Fin 2) : Bool :=
  prism7Bool p q && !cubeG1 isType2 p q

private lemma cubeG1_sub (isType2 : Bool) : ∀ p q, cubeG1 isType2 p q = true → prism7Bool p q = true := by
  cases isType2 <;> decide +kernel

private lemma cubeG1_sym (isType2 : Bool) : ∀ p q, cubeG1 isType2 p q = cubeG1 isType2 q p := by
  cases isType2 <;> decide +kernel

private lemma cubeG2_sym (isType2 : Bool) : ∀ p q, cubeG2 isType2 p q = cubeG2 isType2 q p := by
  cases isType2 <;> decide +kernel

private lemma cubeG1_irr (isType2 : Bool) : ∀ p, cubeG1 isType2 p p = false := by
  cases isType2 <;> decide +kernel

private lemma cubeG2_irr (isType2 : Bool) : ∀ p, cubeG2 isType2 p p = false := by
  cases isType2 <;> decide +kernel

private lemma cubeDeg_g1 (isType2 : Bool) : ∀ p : Fin 7 × Fin 2,
    (Finset.univ.filter (fun q => cubeG1 isType2 p q = true)).card +
      (if p.1.1 < 3 ∧ cubeExt1 isType2 p.1 p.2 = true then 1 else 0) = 2 := by
  cases isType2 <;> decide +kernel

private lemma cubeDeg_g2 (isType2 : Bool) : ∀ p : Fin 7 × Fin 2,
    (Finset.univ.filter (fun q => cubeG2 isType2 p q = true)).card +
      (if p.1.1 < 3 ∧ cubeExt1 isType2 p.1 p.2 = false then 1 else 0) = 2 := by
  cases isType2 <;> decide +kernel

private lemma cubeP1_ch (isType2 : Bool) :
    (if isType2 then cubeT2Path1 else cubeT1Path1).IsChain (fun a b => cubeG1 isType2 a b = true) := by
  cases isType2 <;> decide +kernel

private lemma cubeP1_all (isType2 : Bool) :
    ∀ v : Fin 7 × Fin 2, v ∈ (if isType2 then cubeT2Path1 else cubeT1Path1) := by
  cases isType2 <;> decide +kernel

private lemma cubeP2a_ch (isType2 : Bool) :
    (if isType2 then cubeT2Path2a else cubeT1Path2a).IsChain (fun a b => cubeG2 isType2 a b = true) := by
  cases isType2 <;> decide +kernel

private lemma cubeP2b_ch (isType2 : Bool) :
    (if isType2 then cubeT2Path2b else cubeT1Path2b).IsChain (fun a b => cubeG2 isType2 a b = true) := by
  cases isType2 <;> decide +kernel

private lemma cubeP2_all (isType2 : Bool) :
    ∀ v : Fin 7 × Fin 2, v ∈ (if isType2 then cubeT2Path2a else cubeT1Path2a) ∨
      v ∈ (if isType2 then cubeT2Path2b else cubeT1Path2b) := by
  cases isType2 <;> decide +kernel

private lemma cubeP2a_end (isType2 : Bool) :
    (2, 0) ∈ (if isType2 then cubeT2Path2a else cubeT1Path2a) := by
  cases isType2 <;> decide +kernel

private lemma cubeP2b_end (isType2 : Bool) :
    (2, 1) ∈ (if isType2 then cubeT2Path2b else cubeT1Path2b) := by
  cases isType2 <;> decide +kernel

private lemma adj7Bool_iff : ∀ j k : Fin 7, adj7Bool j k = true ↔
    (let f (p q : Fin 7) : Prop :=
      (p = 0 ∧ (q = 3 ∨ q = 4)) ∨ (p = 1 ∧ (q = 3 ∨ q = 5)) ∨
      (p = 2 ∧ (q = 4 ∨ q = 5)) ∨ (p = 6 ∧ (q = 3 ∨ q = 4 ∨ q = 5))
    f j k ∨ f k j) := by decide +kernel

private lemma exists_perm3 (a₀ a₁ : Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = a₀ ∧ (a₀ ≠ a₁ → σ 1 = a₁) := by
  fin_cases a₀ <;> fin_cases a₁
  · exact ⟨1, rfl, fun h => absurd rfl h⟩
  · exact ⟨1, rfl, fun _ => rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, fun _ => by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, fun _ => by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, fun h => absurd rfl h⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by decide, fun _ => by decide⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), by decide, fun _ => by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, fun _ => by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, fun h => absurd rfl h⟩

-- S_3 automorphism of Fin 7 induced by any permutation of {0, 1, 2}
private def pairMid (a b : Fin 3) : Fin 7 :=
  if (a == 0 && b == 1) || (a == 1 && b == 0) then 3
  else if (a == 0 && b == 2) || (a == 2 && b == 0) then 4
  else 5

private def liftPerm7Fn (s0 s1 s2 : Fin 3) (k : Fin 7) : Fin 7 :=
  match k with
  | ⟨0, _⟩ => ⟨s0.1, by omega⟩
  | ⟨1, _⟩ => ⟨s1.1, by omega⟩
  | ⟨2, _⟩ => ⟨s2.1, by omega⟩
  | ⟨3, _⟩ => pairMid s0 s1
  | ⟨4, _⟩ => pairMid s0 s2
  | ⟨5, _⟩ => pairMid s1 s2
  | ⟨6, _⟩ => 6

private def liftPerm7 (σ : Equiv.Perm (Fin 3)) : Fin 7 → Fin 7 :=
  liftPerm7Fn (σ 0) (σ 1) (σ 2)

private lemma liftPerm7Fn_adj_aux : ∀ s0 s1 s2 : Fin 3,
    s0 ≠ s1 → s0 ≠ s2 → s1 ≠ s2 →
    ∀ j k : Fin 7, adj7Bool (liftPerm7Fn s0 s1 s2 j) (liftPerm7Fn s0 s1 s2 k) = adj7Bool j k := by
  decide +kernel

private lemma liftPerm7Fn_inv_aux : ∀ s0 s1 s2 t0 t1 t2 : Fin 3,
    s0 ≠ s1 → s0 ≠ s2 → s1 ≠ s2 →
    (if s0 = 0 then t0 else if s0 = 1 then t1 else t2) = 0 →
    (if s1 = 0 then t0 else if s1 = 1 then t1 else t2) = 1 →
    (if s2 = 0 then t0 else if s2 = 1 then t1 else t2) = 2 →
    ∀ k : Fin 7, liftPerm7Fn t0 t1 t2 (liftPerm7Fn s0 s1 s2 k) = k := by
  decide +kernel

private lemma liftPerm7_left_inv (σ : Equiv.Perm (Fin 3)) (k : Fin 7) :
    liftPerm7 σ.symm (liftPerm7 σ k) = k := by
  have hs01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hs02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hs12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have ht : ∀ i : Fin 3, (if σ i = 0 then σ.symm 0 else if σ i = 1 then σ.symm 1 else σ.symm 2) = i := by
    intro i
    have hcases : σ i = 0 ∨ σ i = 1 ∨ σ i = 2 := by generalize σ i = x; fin_cases x <;> simp
    rcases hcases with h | h | h <;> simp [h] <;> rw [← h, σ.symm_apply_apply]
  exact liftPerm7Fn_inv_aux (σ 0) (σ 1) (σ 2) (σ.symm 0) (σ.symm 1) (σ.symm 2)
    hs01 hs02 hs12 (ht 0) (ht 1) (ht 2) k

private def perm7Equiv (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 7) where
  toFun := liftPerm7 σ
  invFun := liftPerm7 σ.symm
  left_inv := liftPerm7_left_inv σ
  right_inv := fun k => by simpa using liftPerm7_left_inv σ.symm k

private lemma liftPerm7_adj (σ : Equiv.Perm (Fin 3)) (j k : Fin 7) :
    adj7Bool (liftPerm7 σ j) (liftPerm7 σ k) = adj7Bool j k := by
  have hs01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hs02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hs12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  exact liftPerm7Fn_adj_aux (σ 0) (σ 1) (σ 2) hs01 hs02 hs12 j k

-- Unified local replacement for a canonical cube-expansion (where H1 has rung at x,
-- and H1 attaches at (y₁, 0) and (y_b, 1) with b ∈ {0, 1})
private lemma cube_expansion_canonical {n : ℕ} (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (hr₀ : ∀ v : Fin n, (Finset.univ.filter (G₀.Adj v)).card = 3)
    (_hn : 4 ≤ n) (x y₀ y₁ y₂ : Fin n)
    (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂)
    (hx0 : G₀.Adj x y₀) (hx1 : G₀.Adj x y₁) (hx2 : G₀.Adj x y₂)
    (H₁ H₂ : SimpleGraph (Fin n × Fin 2)) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hle₁ : H₁ ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)))
    (hle₂ : H₂ ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)))
    (hdisj : ∀ p q, ¬ (H₁.Adj p q ∧ H₂.Adj p q))
    (hcov : ∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q → H₁.Adj p q ∨ H₂.Adj p q)
    (hreg₁ : ∀ p, (Finset.univ.filter (H₁.Adj p)).card = 2)
    (hreg₂ : ∀ p, (Finset.univ.filter (H₂.Adj p)).card = 2)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (hrung : H₁.Adj (x, 0) (x, 1))
    (hL0 : H₁.Adj (x, 0) (y₀, 0))
    (isType2 : Bool)
    (hL1 : H₁.Adj (x, 1) (if isType2 then y₁ else y₀, 1)) :
    let V' := {v : Fin n // v ≠ x} ⊕ Fin 7
    let G' : SimpleGraph V' :=
      { Adj := fun a b => match a, b with
          | Sum.inl u, Sum.inl v => G₀.Adj u.1 v.1
          | Sum.inl u, Sum.inr k => (u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)
          | Sum.inr k, Sum.inl u => (u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)
          | Sum.inr j, Sum.inr k => adj7Bool j k = true
        symm := ⟨fun a b h => by
          cases a with
          | inl u => cases b with
            | inl v => exact h.symm
            | inr k => exact h
          | inr j => cases b with
            | inl u => exact h
            | inr k => exact adj7Bool_symm j k h⟩
        loopless := ⟨fun a h => by
          cases a with
          | inl u => exact G₀.irrefl h
          | inr k => exact adj7Bool_irrefl k h⟩ }
    HasHamiltonDecomposition (G' □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  intro V' G'
  have hr₀' : ∀ v : Fin n, (Finset.univ.filter (G₀.Adj v)).card = 3 := fun v => by
    rw [card_filter_eq_of_dec Finset.univ _ _ _]; exact hr₀ v
  have hreg₁' : ∀ p, (Finset.univ.filter (H₁.Adj p)).card = 2 := fun p => by
    rw [card_filter_eq_of_dec Finset.univ _ _ _]; exact hreg₁ p
  have hreg₂' : ∀ p, (Finset.univ.filter (H₂.Adj p)).card = 2 := fun p => by
    rw [card_filter_eq_of_dec Finset.univ _ _ _]; exact hreg₂ p
  have hx_nb : ∀ u : Fin n, G₀.Adj x u ↔ u = y₀ ∨ u = y₁ ∨ u = y₂ := by
    intro u
    have hsub : ({y₀, y₁, y₂} : Finset (Fin n)) ⊆ Finset.univ.filter (G₀.Adj x) := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl | rfl <;> assumption
    have hcard3 : ({y₀, y₁, y₂} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hy12]
      simp [hy01, hy02]
    have heq : ({y₀, y₁, y₂} : Finset (Fin n)) = Finset.univ.filter (G₀.Adj x) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hr₀' x, hcard3])
    have : u ∈ ({y₀, y₁, y₂} : Finset (Fin n)) ↔ u ∈ Finset.univ.filter (G₀.Adj x) := by rw [heq]
    simpa using this.symm
  -- Exact port membership in H₁: ext1 k l = true iff H₁.Adj (x, l) (y_k, l)
  let ext1 : Fin 7 → Fin 2 → Bool := cubeExt1 isType2
  have hy_ne_x : y₀ ≠ x ∧ y₁ ≠ x ∧ y₂ ≠ x := ⟨hx0.ne', hx1.ne', hx2.ne'⟩
  let yPort : Fin 3 → {v : Fin n // v ≠ x} := fun i => match i with
    | 0 => ⟨y₀, hy_ne_x.1⟩ | 1 => ⟨y₁, hy_ne_x.2.1⟩ | 2 => ⟨y₂, hy_ne_x.2.2⟩
  have hH1_x0 : ∀ p, H₁.Adj (x, 0) p ↔ p = (x, 1) ∨ p = (y₀, 0) := by
    intro p
    have hreg := hreg₁' (x, 0)
    have hpair : ({(x, 1), (y₀, 0)} : Finset (Fin n × Fin 2)).card = 2 :=
      Finset.card_pair (fun h => by have := congrArg Prod.snd h; simp at this)
    have hsub : ({(x, 1), (y₀, 0)} : Finset (Fin n × Fin 2)) ⊆ Finset.univ.filter (H₁.Adj (x, 0)) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq with rfl | rfl <;> assumption
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have : p ∈ ({(x, 1), (y₀, 0)} : Finset (Fin n × Fin 2)) ↔ p ∈ Finset.univ.filter (H₁.Adj (x, 0)) := by rw [heq]
    simpa using this.symm
  have hH1_x1 : ∀ p, H₁.Adj (x, 1) p ↔ p = (x, 0) ∨ p = (if isType2 then y₁ else y₀, 1) := by
    intro p
    have hreg := hreg₁' (x, 1)
    have hpair : ({(x, 0), (if isType2 then y₁ else y₀, 1)} : Finset (Fin n × Fin 2)).card = 2 :=
      Finset.card_pair (fun h => by have := congrArg Prod.snd h; simp at this)
    have hsub : ({(x, 0), (if isType2 then y₁ else y₀, 1)} : Finset (Fin n × Fin 2)) ⊆ Finset.univ.filter (H₁.Adj (x, 1)) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq with rfl | rfl
      · exact hrung.symm
      · exact hL1
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have : p ∈ ({(x, 0), (if isType2 then y₁ else y₀, 1)} : Finset (Fin n × Fin 2)) ↔ p ∈ Finset.univ.filter (H₁.Adj (x, 1)) := by rw [heq]
    simpa using this.symm
  have hext_iff : ∀ (u : {v : Fin n // v ≠ x}) (k : Fin 7) (l : Fin 2),
      ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) →
      (ext1 k l = true ↔ H₁.Adj (x, l) (u.1, l)) := by
    intro u k l hattach
    fin_cases l
    · change ext1 k 0 = true ↔ H₁.Adj (x, 0) (u.1, 0); rw [hH1_x0]
      rcases hattach with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;>
        simp [ext1, cubeExt1, hu, hy01.symm, hy02.symm]
    · change ext1 k 1 = true ↔ H₁.Adj (x, 1) (u.1, 1); rw [hH1_x1]
      cases isType2 <;> rcases hattach with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;>
        simp [ext1, cubeExt1, hu, hy01, hy01.symm, hy02.symm, hy12.symm]
  -- Internal gadget edges for H₁' and H₂'
  let g1 : (Fin 7 × Fin 2) → (Fin 7 × Fin 2) → Bool := cubeG1 isType2
  let g2 : (Fin 7 × Fin 2) → (Fin 7 × Fin 2) → Bool := cubeG2 isType2
  have hg1_sub : ∀ p q, g1 p q = true → prism7Bool p q = true := cubeG1_sub isType2
  have hg1_sym : ∀ p q, g1 p q = g1 q p := cubeG1_sym isType2
  have hg2_sym : ∀ p q, g2 p q = g2 q p := cubeG2_sym isType2
  have hg1_irr : ∀ p, g1 p p = false := cubeG1_irr isType2
  have hg2_irr : ∀ p, g2 p p = false := cubeG2_irr isType2
  let H₁' : SimpleGraph (V' × Fin 2) :=
    { Adj := fun p q => match p.1, q.1 with
        | Sum.inl u, Sum.inl v => H₁.Adj (u.1, p.2) (v.1, q.2)
        | Sum.inl u, Sum.inr k => p.2 = q.2 ∧ ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) ∧ ext1 k p.2 = true
        | Sum.inr k, Sum.inl u => p.2 = q.2 ∧ ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) ∧ ext1 k p.2 = true
        | Sum.inr j, Sum.inr k => g1 (j, p.2) (k, q.2) = true
      symm := ⟨fun p q h => by
        cases p with | mk a l₁ => cases q with | mk b l₂ =>
        cases a <;> cases b <;> dsimp at h ⊢
        · exact h.symm
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · rw [hg1_sym]; exact h⟩
      loopless := ⟨fun p h => by
        rcases p with ⟨a, l⟩
        cases a <;> dsimp at h
        · exact H₁.irrefl h
        · rw [hg1_irr] at h; cases h⟩ }
  let H₂' : SimpleGraph (V' × Fin 2) :=
    { Adj := fun p q => match p.1, q.1 with
        | Sum.inl u, Sum.inl v => H₂.Adj (u.1, p.2) (v.1, q.2)
        | Sum.inl u, Sum.inr k => p.2 = q.2 ∧ ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) ∧ ext1 k p.2 = false
        | Sum.inr k, Sum.inl u => p.2 = q.2 ∧ ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) ∧ ext1 k p.2 = false
        | Sum.inr j, Sum.inr k => g2 (j, p.2) (k, q.2) = true
      symm := ⟨fun p q h => by
        cases p with | mk a l₁ => cases q with | mk b l₂ =>
        cases a <;> cases b <;> dsimp at h ⊢
        · exact h.symm
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · rw [hg2_sym]; exact h⟩
      loopless := ⟨fun p h => by
        rcases p with ⟨a, l⟩
        cases a <;> dsimp at h
        · exact H₂.irrefl h
        · rw [hg2_irr] at h; cases h⟩ }
  -- Helper: prism7Bool corresponds to (G' □ K2).Adj on Sum.inr
  have hP_inr : ∀ (j k : Fin 7) (l₁ l₂ : Fin 2),
      (G' □ (⊤ : SimpleGraph (Fin 2))).Adj (Sum.inr j, l₁) (Sum.inr k, l₂) ↔ prism7Bool (j, l₁) (k, l₂) = true := by
    intro j k l₁ l₂
    have hinj : (Sum.inr j : V') = Sum.inr k ↔ j = k := ⟨Sum.inr.inj, congrArg Sum.inr⟩
    simp [G', prism7Bool, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, hinj]
    first | done | tauto
  -- 2-regularity on Sum.inl via explicit bijection to old neighborFinset
  have hdeg_inl : ∀ (u : {v : Fin n // v ≠ x}) (l : Fin 2),
      H₁'.degree (Sum.inl u, l) = 2 ∧ H₂'.degree (Sum.inl u, l) = 2 := by
    intro u l
    let toOld : V' × Fin 2 → Fin n × Fin 2 := fun q => match q.1 with
      | Sum.inl v => (v.1, q.2)
      | Sum.inr _ => (x, q.2)
    have hbij1 : Finset.card (H₁'.neighborFinset (Sum.inl u, l)) =
        Finset.card (Finset.univ.filter (H₁.Adj (u.1, l))) := by
      refine Finset.card_bij (fun q _ => toOld q) ?_ ?_ ?_
      · intro q hq
        rw [H₁'.mem_neighborFinset] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases q with | mk a l' => cases a with
        | inl v => exact hq
        | inr k =>
          rcases hq with ⟨hl, ha, he⟩; subst hl
          exact ((hext_iff u k l ha).mp he).symm
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [H₁'.mem_neighborFinset] at hq₁ hq₂
        cases q₁ with | mk a₁ l₁ => cases q₂ with | mk a₂ l₂ =>
        cases a₁ with
        | inl v₁ => cases a₂ with
          | inl v₂ => dsimp [toOld] at heq; rcases Prod.mk.inj heq with ⟨hv, hl⟩; exact Prod.ext (congrArg Sum.inl (Subtype.ext hv)) hl
          | inr k₂ => dsimp [toOld] at heq; exact absurd (Prod.mk.inj heq).1 v₁.2
        | inr k₁ => cases a₂ with
          | inl v₂ => dsimp [toOld] at heq; exact absurd (Prod.mk.inj heq).1.symm v₂.2
          | inr k₂ =>
            dsimp [toOld] at heq hq₁ hq₂
            rcases Prod.mk.inj heq with ⟨_, hl⟩; subst hl
            have hk : ∀ (k : Fin 7), ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) →
                ∀ (k' : Fin 7), ((u.1 = y₀ ∧ k' = 0) ∨ (u.1 = y₁ ∧ k' = 1) ∨ (u.1 = y₂ ∧ k' = 2)) → k = k' := by
              intro k hk1 k' hk2
              rcases hk1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                rcases hk2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
                first | rfl | exact absurd (h1.symm.trans h2) hy01 | exact absurd (h1.symm.trans h2) hy02
                      | exact absurd (h1.symm.trans h2) hy12 | exact absurd (h2.symm.trans h1) hy01
                      | exact absurd (h2.symm.trans h1) hy02 | exact absurd (h2.symm.trans h1) hy12
            exact Prod.ext (congrArg Sum.inr (hk k₁ hq₁.2.1 k₂ hq₂.2.1)) rfl
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        by_cases hwx : w.1 = x
        · have hl : w.2 = l := by
            rcases hle₁ hw with ⟨_, hl⟩ | ⟨_, hv⟩
            · exact hl.symm
            · exact absurd (hv.trans hwx) u.2
          have hadjG : G₀.Adj x u.1 := by
            rcases hle₁ hw with ⟨ha, _⟩ | ⟨_, hv⟩
            · rw [hwx] at ha; exact ha.symm
            · exact absurd (hv.trans hwx) u.2
          have hweq : w = (x, l) := Prod.ext hwx hl
          have hwx_adj : H₁.Adj (x, l) (u.1, l) := (hweq ▸ hw).symm
          rcases (hx_nb u.1).mp hadjG with hu | hu | hu
          · refine ⟨(Sum.inr 0, l), ?_, Prod.ext hwx.symm hl.symm⟩
            rw [H₁'.mem_neighborFinset]
            exact ⟨rfl, Or.inl ⟨hu, rfl⟩, (hext_iff u 0 l (Or.inl ⟨hu, rfl⟩)).mpr hwx_adj⟩
          · refine ⟨(Sum.inr 1, l), ?_, Prod.ext hwx.symm hl.symm⟩
            rw [H₁'.mem_neighborFinset]
            exact ⟨rfl, Or.inr (Or.inl ⟨hu, rfl⟩), (hext_iff u 1 l (Or.inr (Or.inl ⟨hu, rfl⟩))).mpr hwx_adj⟩
          · refine ⟨(Sum.inr 2, l), ?_, Prod.ext hwx.symm hl.symm⟩
            rw [H₁'.mem_neighborFinset]
            exact ⟨rfl, Or.inr (Or.inr ⟨hu, rfl⟩), (hext_iff u 2 l (Or.inr (Or.inr ⟨hu, rfl⟩))).mpr hwx_adj⟩
        · refine ⟨(Sum.inl ⟨w.1, hwx⟩, w.2), ?_, rfl⟩
          rw [H₁'.mem_neighborFinset]; exact hw
    have hbij2 : Finset.card (H₂'.neighborFinset (Sum.inl u, l)) =
        Finset.card (Finset.univ.filter (H₂.Adj (u.1, l))) := by
      refine Finset.card_bij (fun q _ => toOld q) ?_ ?_ ?_
      · intro q hq
        rw [H₂'.mem_neighborFinset] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases q with | mk a l' => cases a with
        | inl v => exact hq
        | inr k =>
          rcases hq with ⟨hl, ha, he⟩; subst hl
          have hG : G₀.Adj u.1 x := ((hx_nb u.1).mpr (by rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])).symm
          have hnot1 : ¬ H₁.Adj (u.1, l) (x, l) := fun h1 => by
            have := (hext_iff u k l ha).mpr h1.symm; rw [he] at this; cases this
          exact (hcov (u.1, l) (x, l) (Or.inl ⟨hG, rfl⟩)).resolve_left hnot1
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [H₂'.mem_neighborFinset] at hq₁ hq₂
        cases q₁ with | mk a₁ l₁ => cases q₂ with | mk a₂ l₂ =>
        cases a₁ with
        | inl v₁ => cases a₂ with
          | inl v₂ => dsimp [toOld] at heq; rcases Prod.mk.inj heq with ⟨hv, hl⟩; exact Prod.ext (congrArg Sum.inl (Subtype.ext hv)) hl
          | inr k₂ => dsimp [toOld] at heq; exact absurd (Prod.mk.inj heq).1 v₁.2
        | inr k₁ => cases a₂ with
          | inl v₂ => dsimp [toOld] at heq; exact absurd (Prod.mk.inj heq).1.symm v₂.2
          | inr k₂ =>
            dsimp [toOld] at heq hq₁ hq₂
            rcases Prod.mk.inj heq with ⟨_, hl⟩; subst hl
            have hk : ∀ (k : Fin 7), ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) →
                ∀ (k' : Fin 7), ((u.1 = y₀ ∧ k' = 0) ∨ (u.1 = y₁ ∧ k' = 1) ∨ (u.1 = y₂ ∧ k' = 2)) → k = k' := by
              intro k hk1 k' hk2
              rcases hk1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                rcases hk2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
                first | rfl | exact absurd (h1.symm.trans h2) hy01 | exact absurd (h1.symm.trans h2) hy02
                      | exact absurd (h1.symm.trans h2) hy12 | exact absurd (h2.symm.trans h1) hy01
                      | exact absurd (h2.symm.trans h1) hy02 | exact absurd (h2.symm.trans h1) hy12
            exact Prod.ext (congrArg Sum.inr (hk k₁ hq₁.2.1 k₂ hq₂.2.1)) rfl
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        by_cases hwx : w.1 = x
        · have hl : w.2 = l := by
            rcases hle₂ hw with ⟨_, hl⟩ | ⟨_, hv⟩
            · exact hl.symm
            · exact absurd (hv.trans hwx) u.2
          have hadjG : G₀.Adj x u.1 := by
            rcases hle₂ hw with ⟨ha, _⟩ | ⟨_, hv⟩
            · rw [hwx] at ha; exact ha.symm
            · exact absurd (hv.trans hwx) u.2
          have hweq : w = (x, l) := Prod.ext hwx hl
          have hnot1 : ¬ H₁.Adj (x, l) (u.1, l) := fun h1 =>
            hdisj (x, l) (u.1, l) ⟨h1, (hweq ▸ hw).symm⟩
          rcases (hx_nb u.1).mp hadjG with hu | hu | hu
          · refine ⟨(Sum.inr 0, l), ?_, Prod.ext hwx.symm hl.symm⟩
            rw [H₂'.mem_neighborFinset]
            refine ⟨rfl, Or.inl ⟨hu, rfl⟩, Bool.eq_false_iff.mpr fun he => hnot1 ((hext_iff u 0 l (Or.inl ⟨hu, rfl⟩)).mp he)⟩
          · refine ⟨(Sum.inr 1, l), ?_, Prod.ext hwx.symm hl.symm⟩
            rw [H₂'.mem_neighborFinset]
            refine ⟨rfl, Or.inr (Or.inl ⟨hu, rfl⟩), Bool.eq_false_iff.mpr fun he => hnot1 ((hext_iff u 1 l (Or.inr (Or.inl ⟨hu, rfl⟩))).mp he)⟩
          · refine ⟨(Sum.inr 2, l), ?_, Prod.ext hwx.symm hl.symm⟩
            rw [H₂'.mem_neighborFinset]
            refine ⟨rfl, Or.inr (Or.inr ⟨hu, rfl⟩), Bool.eq_false_iff.mpr fun he => hnot1 ((hext_iff u 2 l (Or.inr (Or.inr ⟨hu, rfl⟩))).mp he)⟩
        · refine ⟨(Sum.inl ⟨w.1, hwx⟩, w.2), ?_, rfl⟩
          rw [H₂'.mem_neighborFinset]; exact hw
    rw [← H₁'.card_neighborFinset_eq_degree, ← H₂'.card_neighborFinset_eq_degree, hbij1, hbij2]
    exact ⟨hreg₁' (u.1, l), hreg₂' (u.1, l)⟩
  -- 2-regularity on Sum.inr via internal count + external port bit
  have hdeg_inr_g1 : ∀ p : Fin 7 × Fin 2,
      (Finset.univ.filter (fun q => g1 p q = true)).card + (if p.1.1 < 3 ∧ ext1 p.1 p.2 = true then 1 else 0) = 2 := by
    intro p
    rw [card_filter_eq_of_dec Finset.univ (fun q => cubeG1 isType2 p q = true) _ _,
        ite_eq_of_dec (p.1.1 < 3 ∧ cubeExt1 isType2 p.1 p.2 = true) 1 0 _ _]
    exact cubeDeg_g1 isType2 p
  have hdeg_inr_g2 : ∀ p : Fin 7 × Fin 2,
      (Finset.univ.filter (fun q => g2 p q = true)).card + (if p.1.1 < 3 ∧ ext1 p.1 p.2 = false then 1 else 0) = 2 := by
    intro p
    rw [card_filter_eq_of_dec Finset.univ (fun q => cubeG2 isType2 p q = true) _ _,
        ite_eq_of_dec (p.1.1 < 3 ∧ cubeExt1 isType2 p.1 p.2 = false) 1 0 _ _]
    exact cubeDeg_g2 isType2 p
  have hdeg_inr : ∀ (k : Fin 7) (l : Fin 2),
      H₁'.degree (Sum.inr k, l) = 2 ∧ H₂'.degree (Sum.inr k, l) = 2 := by
    intro k l
    have hsplit : ∀ (H : SimpleGraph (V' × Fin 2)) (gb : (Fin 7 × Fin 2) → (Fin 7 × Fin 2) → Bool) (eb : Bool),
        (∀ j l', H.Adj (Sum.inr k, l) (Sum.inr j, l') ↔ gb (k, l) (j, l') = true) →
        (∀ u l', H.Adj (Sum.inr k, l) (Sum.inl u, l') ↔
          l = l' ∧ ((u.1 = y₀ ∧ k = 0) ∨ (u.1 = y₁ ∧ k = 1) ∨ (u.1 = y₂ ∧ k = 2)) ∧ ext1 k l = eb) →
        (Finset.univ.filter (fun q => gb (k, l) q = true)).card + (if k.1 < 3 ∧ ext1 k l = eb then 1 else 0) = 2 →
        H.degree (Sum.inr k, l) = 2 := by
      intro H gb eb h_in h_out hsum
      rw [← H.card_neighborFinset_eq_degree]
      let S_in : Finset (V' × Fin 2) := (Finset.univ.filter (fun q => gb (k, l) q = true)).image (fun q => (Sum.inr q.1, q.2))
      let S_out : Finset (V' × Fin 2) :=
        if h : k.1 < 3 ∧ ext1 k l = eb then {(Sum.inl (yPort ⟨k.1, h.1⟩), l)} else ∅
      have hdisjS : Disjoint S_in S_out := Finset.disjoint_left.mpr fun q h1 h2 => by
        simp only [S_in, Finset.mem_image] at h1
        obtain ⟨_, _, rfl⟩ := h1
        dsimp [S_out] at h2; split_ifs at h2 with h <;> simp at h2
      have hnb : H.neighborFinset (Sum.inr k, l) = S_in ∪ S_out := by
        ext ⟨a, l'⟩; simp only [H.mem_neighborFinset, Finset.mem_union]
        cases a with
        | inr j =>
          have hnot : (Sum.inr j, l') ∉ S_out := by dsimp [S_out]; split_ifs <;> simp
          simp only [hnot, or_false, S_in, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq]
          exact (h_in j l').trans ⟨fun h => ⟨(j, l'), h, rfl, rfl⟩, fun ⟨⟨j', l''⟩, h, h1, h2⟩ =>
            (Sum.inr.inj h1) ▸ h2 ▸ h⟩
        | inl u =>
          have hnot : (Sum.inl u, l') ∉ S_in := by simp [S_in]
          simp only [hnot, false_or, h_out u l', S_out]
          split_ifs with hk
          · simp only [Finset.mem_singleton, Prod.mk.injEq]
            have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by
              have hk1 : k.1 < 3 := hk.1
              rcases k with ⟨v, hv⟩
              dsimp at hk1
              have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
              rcases hv' with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            have hinl : (Sum.inl u : V') = Sum.inl (yPort ⟨k.1, hk.1⟩) ↔ u.1 = (yPort ⟨k.1, hk.1⟩).1 :=
              ⟨fun h => congrArg Subtype.val (Sum.inl.inj h), fun h => congrArg Sum.inl (Subtype.ext h)⟩
            rw [hinl]
            rcases hcases with hk0 | hk1 | hk2
            · have hy : (yPort ⟨k.1, hk.1⟩).1 = y₀ :=
                congrArg (fun j => (yPort j).1) (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hk0) : (⟨k.1, hk.1⟩ : Fin 3) = 0)
              rw [hy, hk0]
              exact ⟨fun ⟨hl, hu, _⟩ => ⟨by simpa using hu, hl.symm⟩,
                fun ⟨hu, hl⟩ => ⟨hl.symm, Or.inl ⟨hu, rfl⟩, hk0 ▸ hk.2⟩⟩
            · have hy : (yPort ⟨k.1, hk.1⟩).1 = y₁ :=
                congrArg (fun j => (yPort j).1) (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hk1) : (⟨k.1, hk.1⟩ : Fin 3) = 1)
              rw [hy, hk1]
              exact ⟨fun ⟨hl, hu, _⟩ => ⟨by simpa using hu, hl.symm⟩,
                fun ⟨hu, hl⟩ => ⟨hl.symm, Or.inr (Or.inl ⟨hu, rfl⟩), hk1 ▸ hk.2⟩⟩
            · have hy : (yPort ⟨k.1, hk.1⟩).1 = y₂ :=
                congrArg (fun j => (yPort j).1) (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hk2) : (⟨k.1, hk.1⟩ : Fin 3) = 2)
              rw [hy, hk2]
              exact ⟨fun ⟨hl, hu, _⟩ => ⟨by simpa using hu, hl.symm⟩,
                fun ⟨hu, hl⟩ => ⟨hl.symm, Or.inr (Or.inr ⟨hu, rfl⟩), hk2 ▸ hk.2⟩⟩
          · simp only [Finset.notMem_empty, iff_false]
            rintro ⟨_, ha, he⟩
            apply hk; refine ⟨?_, he⟩
            rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      rw [hnb, Finset.card_union_of_disjoint hdisjS]
      have hc1 : S_in.card = (Finset.univ.filter (fun q => gb (k, l) q = true)).card :=
        Finset.card_image_of_injective _ (fun a b h => Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      have hc2 : S_out.card = if k.1 < 3 ∧ ext1 k l = eb then 1 else 0 := by
        dsimp [S_out]; split_ifs <;> simp
      rw [hc1, hc2]; exact hsum
    exact ⟨hsplit H₁' g1 true (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (hdeg_inr_g1 (k, l)),
           hsplit H₂' g2 false (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (hdeg_inr_g2 (k, l))⟩
  -- General walk-lifting lemma for replacing vertex x by gadget Fin 7
  have lift_connected : ∀ (H : SimpleGraph (Fin n × Fin 2)) (H' : SimpleGraph (V' × Fin 2)),
      H.Connected →
      (∀ (u v : {v : Fin n // v ≠ x}) (l₁ l₂ : Fin 2), H.Adj (u.1, l₁) (v.1, l₂) →
        H'.Adj (Sum.inl u, l₁) (Sum.inl v, l₂)) →
      (∀ (u v : {v : Fin n // v ≠ x}) (l₁ l₂ l : Fin 2),
        (u.1, l₁) ≠ (v.1, l₂) → H.Adj (u.1, l₁) (x, l) → H.Adj (x, l) (v.1, l₂) →
        H'.Reachable (Sum.inl u, l₁) (Sum.inl v, l₂)) →
      (∀ (u v : {v : Fin n // v ≠ x}) (l₁ l₂ l₃ l₄ : Fin 2),
        l₃ ≠ l₄ → H.Adj (u.1, l₁) (x, l₃) → H.Adj (x, l₃) (x, l₄) → H.Adj (x, l₄) (v.1, l₂) →
        H'.Reachable (Sum.inl u, l₁) (Sum.inl v, l₂)) →
      (∀ (k : Fin 7) (l : Fin 2), ∃ (u : {v : Fin n // v ≠ x}) (lu : Fin 2),
        H'.Reachable (Sum.inr k, l) (Sum.inl u, lu)) →
      H'.Connected := by
    intro H H' hHconn hsame h2step h3step hreach_old
    have hlift_path : ∀ (len : ℕ) (u v : Fin n × Fin 2) (p : H.Walk u v)
        (hu : u.1 ≠ x) (hv : v.1 ≠ x),
        p.length ≤ len → p.IsPath → H'.Reachable (Sum.inl ⟨u.1, hu⟩, u.2) (Sum.inl ⟨v.1, hv⟩, v.2) := by
      intro len
      induction len with
      | zero =>
        intro u v p hu hv hlen _
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ len ih =>
        intro u v p hu hv hlen hp
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ z _ h1 q =>
          have hq_path : q.IsPath := hp.of_cons
          by_cases hzx : z.1 = x
          · cases q with
            | nil => exact absurd hzx hv
            | @cons _ z₂ _ h2 q' =>
              have hq'_path : q'.IsPath := hq_path.of_cons
              by_cases hz2x : z₂.1 = x
              · cases q' with
                | nil => exact absurd hz2x hv
                | @cons _ z₃ _ h3 q'' =>
                  have hq''_path : q''.IsPath := hq'_path.of_cons
                  have hz_ne_z2 : z.2 ≠ z₂.2 := fun h => by
                    have heq : z = z₂ := Prod.ext (hzx.trans hz2x.symm) h
                    exact h2.ne heq
                  have hz3_ne_x : z₃.1 ≠ x := fun hz3x => by
                    have hnd := hp.support_nodup
                    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                    have hz3_eq : z₃ = z ∨ z₃ = z₂ := by
                      have : z₃.2 = z.2 ∨ z₃.2 = z₂.2 := by
                        by_cases h1 : z₃.2 = z.2
                        · exact Or.inl h1
                        · right; apply Fin.ext
                          have hne1 : z₃.2.1 ≠ z.2.1 := fun h => h1 (Fin.ext h)
                          have hne2 : z.2.1 ≠ z₂.2.1 := fun h => hz_ne_z2 (Fin.ext h)
                          have := z.2.2; have := z₂.2.2; have := z₃.2.2; omega
                      rcases this with hc | hc
                      · exact Or.inl (Prod.ext (hz3x.trans hzx.symm) hc)
                      · exact Or.inr (Prod.ext (hz3x.trans hz2x.symm) hc)
                    rcases hz3_eq with rfl | rfl
                    · exact hnd.2.1 (Or.inr q''.start_mem_support)
                    · exact h3.ne rfl
                  have hz_eq : z = (x, z.2) := Prod.ext hzx rfl
                  have hz2_eq : z₂ = (x, z₂.2) := Prod.ext hz2x rfl
                  have hstep : H'.Reachable (Sum.inl ⟨u.1, hu⟩, u.2) (Sum.inl ⟨z₃.1, hz3_ne_x⟩, z₃.2) :=
                    h3step ⟨u.1, hu⟩ ⟨z₃.1, hz3_ne_x⟩ u.2 z₃.2 z.2 z₂.2 hz_ne_z2
                      (hz_eq ▸ h1) (hz2_eq ▸ (hz_eq ▸ h2)) (hz2_eq ▸ h3)
                  exact hstep.trans (ih z₃ v q'' hz3_ne_x hv (by simp at hlen; omega) hq''_path)
              · have hu_ne_z2 : (u.1, u.2) ≠ (z₂.1, z₂.2) := fun heq => by
                  have hnd := hp.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.1 (Or.inr ((show z₂ = u from heq.symm) ▸ q'.start_mem_support))
                have hz_eq : z = (x, z.2) := Prod.ext hzx rfl
                have hstep : H'.Reachable (Sum.inl ⟨u.1, hu⟩, u.2) (Sum.inl ⟨z₂.1, hz2x⟩, z₂.2) :=
                  h2step ⟨u.1, hu⟩ ⟨z₂.1, hz2x⟩ u.2 z₂.2 z.2 hu_ne_z2
                    (hz_eq ▸ h1) (hz_eq ▸ h2)
                exact hstep.trans (ih z₂ v q' hz2x hv (by simp at hlen; omega) hq'_path)
          · exact (hsame ⟨u.1, hu⟩ ⟨z.1, hzx⟩ u.2 z.2 h1).reachable.trans
              (ih z v q hzx hv (by simp at hlen; omega) hq_path)
    have hlift_old : ∀ (a b : {v : Fin n // v ≠ x} × Fin 2),
        H'.Reachable (Sum.inl a.1, a.2) (Sum.inl b.1, b.2) := fun a b => by
      obtain ⟨w⟩ := hHconn (a.1.1, a.2) (b.1.1, b.2)
      exact hlift_path w.bypass.length (a.1.1, a.2) (b.1.1, b.2) w.bypass a.1.2 b.1.2 le_rfl w.bypass_isPath
    have : Nonempty (V' × Fin 2) := ⟨(Sum.inr 0, 0)⟩
    refine ⟨fun p q => ?_⟩
    have hto_old : ∀ r : V' × Fin 2, ∃ a : {v : Fin n // v ≠ x} × Fin 2,
        H'.Reachable r (Sum.inl a.1, a.2) := fun r => by
      cases r with | mk s l => cases s with
      | inl u => exact ⟨(u, l), SimpleGraph.Reachable.refl _⟩
      | inr k => obtain ⟨u, lu, hr⟩ := hreach_old k l; exact ⟨(u, lu), hr⟩
    obtain ⟨a, ha⟩ := hto_old p
    obtain ⟨b, hb⟩ := hto_old q
    exact ha.trans ((hlift_old a b).trans hb.symm)
  -- Helper: reachability inside the Fin 7 × Fin 2 gadget from an explicit chain
  have hchain_g1 : ∀ (x₀ : Fin 7 × Fin 2) (xs : List (Fin 7 × Fin 2)),
      (x₀ :: xs).IsChain (fun p q => g1 p q = true) →
      ∀ v ∈ x₀ :: xs, H₁'.Reachable (Sum.inr x₀.1, x₀.2) (Sum.inr v.1, v.2) := by
    intro x₀ xs hch v hv
    have hch' : ((Sum.inr x₀.1, x₀.2) :: xs.map (fun p => (Sum.inr p.1, p.2))).IsChain H₁'.Adj := by
      have aux : ∀ (l : List (Fin 7 × Fin 2)), l.IsChain (fun p q => g1 p q = true) →
          (l.map (fun p => (Sum.inr p.1, p.2) : Fin 7 × Fin 2 → V' × Fin 2)).IsChain H₁'.Adj := by
        intro l hl; induction l with
        | nil => simp
        | cons a l' ih =>
          cases l' with
          | nil => simp
          | cons b bs =>
            rw [List.isChain_cons_cons] at hl
            simp only [List.map_cons, List.isChain_cons_cons]
            exact ⟨hl.1, ih hl.2⟩
      simpa using aux (x₀ :: xs) hch
    exact reachable_of_chain hch' (by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv', rfl⟩))
  have hchain_g2 : ∀ (x₀ : Fin 7 × Fin 2) (xs : List (Fin 7 × Fin 2)),
      (x₀ :: xs).IsChain (fun p q => g2 p q = true) →
      ∀ v ∈ x₀ :: xs, H₂'.Reachable (Sum.inr x₀.1, x₀.2) (Sum.inr v.1, v.2) := by
    intro x₀ xs hch v hv
    have hch' : ((Sum.inr x₀.1, x₀.2) :: xs.map (fun p => (Sum.inr p.1, p.2))).IsChain H₂'.Adj := by
      have aux : ∀ (l : List (Fin 7 × Fin 2)), l.IsChain (fun p q => g2 p q = true) →
          (l.map (fun p => (Sum.inr p.1, p.2) : Fin 7 × Fin 2 → V' × Fin 2)).IsChain H₂'.Adj := by
        intro l hl; induction l with
        | nil => simp
        | cons a l' ih =>
          cases l' with
          | nil => simp
          | cons b bs =>
            rw [List.isChain_cons_cons] at hl
            simp only [List.map_cons, List.isChain_cons_cons]
            exact ⟨hl.1, ih hl.2⟩
      simpa using aux (x₀ :: xs) hch
    exact reachable_of_chain hch' (by
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv', rfl⟩))
  -- Prove H₁'.Connected
  have hconn₁' : H₁'.Connected := by
    let p1 := if isType2 then cubeT2Path1 else cubeT1Path1
    have hp1_ch : p1.IsChain (fun a b => g1 a b = true) := cubeP1_ch isType2
    have hp1_all : ∀ v : Fin 7 × Fin 2, v ∈ p1 := cubeP1_all isType2
    have hp1_head : ∃ xs, p1 = (0, 0) :: xs := by
      cases isType2 <;> exact ⟨_, rfl⟩
    obtain ⟨xs1, hxs1⟩ := hp1_head
    have hreach_00 : ∀ v : Fin 7 × Fin 2, H₁'.Reachable (Sum.inr 0, 0) (Sum.inr v.1, v.2) :=
      fun v => hchain_g1 (0, 0) xs1 (hxs1 ▸ hp1_ch) v (hxs1 ▸ hp1_all v)
    have hport00 : H₁'.Adj (Sum.inl ⟨y₀, hy_ne_x.1⟩, 0) (Sum.inr 0, 0) :=
      ⟨rfl, Or.inl ⟨rfl, rfl⟩, by simp [ext1, cubeExt1]⟩
    have hport1 : H₁'.Adj (Sum.inl ⟨if isType2 then y₁ else y₀, by cases isType2 <;> simp [hy_ne_x]⟩, 1)
        (Sum.inr (if isType2 then 1 else 0), 1) := by
      cases isType2
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, by simp [ext1, cubeExt1]⟩
      · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [ext1, cubeExt1]⟩
    refine lift_connected H₁ H₁' hconn₁ (fun _ _ _ _ h => h) ?_ ?_ ?_
    · -- 2-step through (x, l): impossible in H₁ since (x, l) only has 1 non-x neighbor!
      intro u v l₁ l₂ l hne h1 h2
      fin_cases l
      · have h1' := (hH1_x0 (u.1, l₁)).mp h1.symm
        have h2' := (hH1_x0 (v.1, l₂)).mp h2
        rcases h1' with h | h1e
        · exact absurd (Prod.mk.inj h).1 u.2
        · rcases h2' with h | h2e
          · exact absurd (Prod.mk.inj h).1 v.2
          · exact absurd (h1e.trans h2e.symm) hne
      · have h1' := (hH1_x1 (u.1, l₁)).mp h1.symm
        have h2' := (hH1_x1 (v.1, l₂)).mp h2
        rcases h1' with h | h1e
        · exact absurd (Prod.mk.inj h).1 u.2
        · rcases h2' with h | h2e
          · exact absurd (Prod.mk.inj h).1 v.2
          · exact absurd (h1e.trans h2e.symm) hne
    · -- 3-step through (x, l₃)-(x, l₄)
      intro u v l₁ l₂ l₃ l₄ hne34 h1 _ h3
      have h34_cases : (l₃ = 0 ∧ l₄ = 1) ∨ (l₃ = 1 ∧ l₄ = 0) := by
        have hne : l₃.1 ≠ l₄.1 := fun h => hne34 (Fin.ext h)
        have h3 := l₃.2; have h4 := l₄.2
        rcases l₃ with ⟨a, ha⟩; rcases l₄ with ⟨b, hb⟩
        dsimp at hne h3 h4
        have hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      rcases h34_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hu : (u.1, l₁) = (y₀, 0) := ((hH1_x0 _).mp h1.symm).resolve_left (fun h => u.2 (Prod.mk.inj h).1)
        have hv : (v.1, l₂) = (if isType2 then y₁ else y₀, 1) := ((hH1_x1 _).mp h3).resolve_left (fun h => v.2 (Prod.mk.inj h).1)
        rcases Prod.mk.inj hu with ⟨hu1, rfl⟩; rcases Prod.mk.inj hv with ⟨hv1, rfl⟩
        have hu_sub : u = ⟨y₀, hy_ne_x.1⟩ := Subtype.ext hu1
        have hv_sub : v = ⟨if isType2 then y₁ else y₀, by cases isType2 <;> simp [hy_ne_x]⟩ := Subtype.ext hv1
        rw [hu_sub, hv_sub]
        exact hport00.reachable.trans ((hreach_00 (if isType2 then 1 else 0, 1)).trans hport1.symm.reachable)
      · have hu : (u.1, l₁) = (if isType2 then y₁ else y₀, 1) := ((hH1_x1 _).mp h1.symm).resolve_left (fun h => u.2 (Prod.mk.inj h).1)
        have hv : (v.1, l₂) = (y₀, 0) := ((hH1_x0 _).mp h3).resolve_left (fun h => v.2 (Prod.mk.inj h).1)
        rcases Prod.mk.inj hu with ⟨hu1, rfl⟩; rcases Prod.mk.inj hv with ⟨hv1, rfl⟩
        have hu_sub : u = ⟨if isType2 then y₁ else y₀, by cases isType2 <;> simp [hy_ne_x]⟩ := Subtype.ext hu1
        have hv_sub : v = ⟨y₀, hy_ne_x.1⟩ := Subtype.ext hv1
        rw [hu_sub, hv_sub]
        exact hport1.reachable.trans ((hreach_00 (if isType2 then 1 else 0, 1)).symm.trans hport00.symm.reachable)
    · intro k l
      exact ⟨⟨y₀, hy_ne_x.1⟩, 0, (hreach_00 (k, l)).symm.trans hport00.symm.reachable⟩
  -- Prove H₂'.Connected
  have hconn₂' : H₂'.Connected := by
    let p2a := if isType2 then cubeT2Path2a else cubeT1Path2a
    let p2b := if isType2 then cubeT2Path2b else cubeT1Path2b
    have hp2a_ch : p2a.IsChain (fun a b => g2 a b = true) := cubeP2a_ch isType2
    have hp2b_ch : p2b.IsChain (fun a b => g2 a b = true) := cubeP2b_ch isType2
    have hp2_all : ∀ v : Fin 7 × Fin 2, v ∈ p2a ∨ v ∈ p2b := cubeP2_all isType2
    have hp2a_hd : ∃ xs, p2a = (1, 0) :: xs := by cases isType2 <;> exact ⟨_, rfl⟩
    have hp2b_hd : ∃ xs, p2b = (if isType2 then 0 else 1, 1) :: xs := by cases isType2 <;> exact ⟨_, rfl⟩
    have hp2a_end : (2, 0) ∈ p2a := cubeP2a_end isType2
    have hp2b_end : (2, 1) ∈ p2b := cubeP2b_end isType2
    obtain ⟨xsa, hxsa⟩ := hp2a_hd
    obtain ⟨xsb, hxsb⟩ := hp2b_hd
    have hreach_a : ∀ v ∈ p2a, H₂'.Reachable (Sum.inr 1, 0) (Sum.inr v.1, v.2) :=
      fun v hv => hchain_g2 (1, 0) xsa (hxsa ▸ hp2a_ch) v (hxsa ▸ hv)
    have hreach_b : ∀ v ∈ p2b, H₂'.Reachable (Sum.inr (if isType2 then 0 else 1), 1) (Sum.inr v.1, v.2) :=
      fun v hv => hchain_g2 (if isType2 then 0 else 1, 1) xsb (hxsb ▸ hp2b_ch) v (hxsb ▸ hv)
    have hport10 : H₂'.Adj (Sum.inl ⟨y₁, hy_ne_x.2.1⟩, 0) (Sum.inr 1, 0) :=
      ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), by cases isType2 <;> rfl⟩
    have hport20 : H₂'.Adj (Sum.inl ⟨y₂, hy_ne_x.2.2⟩, 0) (Sum.inr 2, 0) :=
      ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by cases isType2 <;> rfl⟩
    have hport21 : H₂'.Adj (Sum.inl ⟨y₂, hy_ne_x.2.2⟩, 1) (Sum.inr 2, 1) :=
      ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by cases isType2 <;> rfl⟩
    have hportB1 : H₂'.Adj (Sum.inl ⟨if isType2 then y₀ else y₁, by cases isType2 <;> simp [hy_ne_x]⟩, 1)
        (Sum.inr (if isType2 then 0 else 1), 1) := by
      cases isType2
      · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), by rfl⟩
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, by rfl⟩
    have hH2_x_not_rung : ¬ H₂.Adj (x, 0) (x, 1) := fun h => hdisj _ _ ⟨hrung, h⟩
    have hH2_x0 : ∀ p, H₂.Adj (x, 0) p → p = (y₁, 0) ∨ p = (y₂, 0) := by
      intro p hp
      rcases hle₂ hp with ⟨ha, hl⟩ | ⟨_, hv⟩
      · rcases (hx_nb p.1).mp ha with h | h | h
        · exfalso
          have hp' : (y₀, 0) = p := (Prod.ext h hl.symm : p = (y₀, 0)).symm
          exact hdisj (x, 0) p ⟨hp' ▸ hL0, hp⟩
        · exact Or.inl (Prod.ext h hl.symm)
        · exact Or.inr (Prod.ext h hl.symm)
      · exfalso
        have hne : p.2 ≠ 0 := by
          intro h0; exact H₂.irrefl ((Prod.ext hv.symm h0 : p = (x, 0)) ▸ hp)
        have hp1 : p.2 = 1 := Fin.ext (by have := p.2.2; have h0 : p.2.1 ≠ 0 := fun h => hne (Fin.ext h); omega)
        exact hH2_x_not_rung ((Prod.ext hv.symm hp1 : p = (x, 1)) ▸ hp)
    have hH2_x1 : ∀ p, H₂.Adj (x, 1) p → p = (if isType2 then y₀ else y₁, 1) ∨ p = (y₂, 1) := by
      intro p hp
      rcases hle₂ hp with ⟨ha, hl⟩ | ⟨_, hv⟩
      · rcases (hx_nb p.1).mp ha with h | h | h
        · cases isType2
          · exfalso
            have hp' : (y₀, 1) = p := (Prod.ext h hl.symm : p = (y₀, 1)).symm
            exact hdisj (x, 1) p ⟨hp' ▸ (by simpa using hL1 : H₁.Adj (x, 1) (y₀, 1)), hp⟩
          · exact Or.inl (Prod.ext h hl.symm)
        · cases isType2
          · exact Or.inl (Prod.ext h hl.symm)
          · exfalso
            have hp' : (y₁, 1) = p := (Prod.ext h hl.symm : p = (y₁, 1)).symm
            exact hdisj (x, 1) p ⟨hp' ▸ (by simpa using hL1 : H₁.Adj (x, 1) (y₁, 1)), hp⟩
        · exact Or.inr (Prod.ext h hl.symm)
      · exfalso
        have hne : p.2 ≠ 1 := by
          intro h1; exact H₂.irrefl ((Prod.ext hv.symm h1 : p = (x, 1)) ▸ hp)
        have hp0 : p.2 = 0 := Fin.ext (by have := p.2.2; have h1 : p.2.1 ≠ 1 := fun h => hne (Fin.ext h); omega)
        have hrun : H₂.Adj (x, 1) (x, 0) := (Prod.ext hv.symm hp0 : p = (x, 0)) ▸ hp
        exact hH2_x_not_rung hrun.symm
    refine lift_connected H₂ H₂' hconn₂ (fun _ _ _ _ h => h) ?_ ?_ ?_
    · intro u v l₁ l₂ l hne h1 h2
      fin_cases l
      · rcases hH2_x0 _ h1.symm with hu | hu <;> rcases hH2_x0 _ h2 with hv | hv
        · exact absurd (hu.trans hv.symm) hne
        · rcases Prod.mk.inj hu with ⟨hu1, rfl⟩; rcases Prod.mk.inj hv with ⟨hv1, rfl⟩
          rw [show u = ⟨y₁, hy_ne_x.2.1⟩ from Subtype.ext hu1,
              show v = ⟨y₂, hy_ne_x.2.2⟩ from Subtype.ext hv1]
          exact hport10.reachable.trans ((hreach_a (2, 0) hp2a_end).trans hport20.symm.reachable)
        · rcases Prod.mk.inj hu with ⟨hu1, rfl⟩; rcases Prod.mk.inj hv with ⟨hv1, rfl⟩
          rw [show u = ⟨y₂, hy_ne_x.2.2⟩ from Subtype.ext hu1,
              show v = ⟨y₁, hy_ne_x.2.1⟩ from Subtype.ext hv1]
          exact hport20.reachable.trans ((hreach_a (2, 0) hp2a_end).symm.trans hport10.symm.reachable)
        · exact absurd (hu.trans hv.symm) hne
      · rcases hH2_x1 _ h1.symm with hu | hu <;> rcases hH2_x1 _ h2 with hv | hv
        · exact absurd (hu.trans hv.symm) hne
        · rcases Prod.mk.inj hu with ⟨hu1, rfl⟩; rcases Prod.mk.inj hv with ⟨hv1, rfl⟩
          rw [show u = ⟨if isType2 then y₀ else y₁, by cases isType2 <;> simp [hy_ne_x]⟩ from Subtype.ext hu1,
              show v = ⟨y₂, hy_ne_x.2.2⟩ from Subtype.ext hv1]
          exact hportB1.reachable.trans ((hreach_b (2, 1) hp2b_end).trans hport21.symm.reachable)
        · rcases Prod.mk.inj hu with ⟨hu1, rfl⟩; rcases Prod.mk.inj hv with ⟨hv1, rfl⟩
          rw [show u = ⟨y₂, hy_ne_x.2.2⟩ from Subtype.ext hu1,
              show v = ⟨if isType2 then y₀ else y₁, by cases isType2 <;> simp [hy_ne_x]⟩ from Subtype.ext hv1]
          exact hport21.reachable.trans ((hreach_b (2, 1) hp2b_end).symm.trans hportB1.symm.reachable)
        · exact absurd (hu.trans hv.symm) hne
    · -- 3-step through rung at x: impossible in H₂!
      intro _ _ _ _ l₃ l₄ hne _ hr _
      fin_cases l₃ <;> fin_cases l₄
      · exact absurd rfl hne
      · exact absurd hr hH2_x_not_rung
      · exact absurd hr.symm hH2_x_not_rung
      · exact absurd rfl hne
    · intro k l
      rcases hp2_all (k, l) with ha | hb
      · exact ⟨⟨y₁, hy_ne_x.2.1⟩, 0, (hreach_a (k, l) ha).symm.trans hport10.symm.reachable⟩
      · exact ⟨⟨if isType2 then y₀ else y₁, by cases isType2 <;> simp [hy_ne_x]⟩, 1,
          (hreach_b (k, l) hb).symm.trans hportB1.symm.reachable⟩
  -- Assemble H₁' and H₂' into HasHamiltonDecomposition (G' □ K₂)
  refine hasHamiltonDecomposition_of_two_factors (G' □ (⊤ : SimpleGraph (Fin 2))) H₁' H₂'
    (by simp [V']; omega) ?_ ?_ ?_ ?_ ?_ ?_ hconn₁' hconn₂'
  · intro ⟨a, l₁⟩ ⟨b, l₂⟩ h
    cases a <;> cases b <;> dsimp [H₁'] at h
    · rcases hle₁ h with ⟨ha, hl⟩ | ⟨hl, hv⟩
      · exact Or.inl ⟨ha, hl⟩
      · exact Or.inr ⟨hl, congrArg Sum.inl (Subtype.ext hv)⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact (hP_inr _ _ _ _).mpr (hg1_sub _ _ h)
  · intro ⟨a, l₁⟩ ⟨b, l₂⟩ h
    cases a <;> cases b <;> dsimp [H₂'] at h
    · rcases hle₂ h with ⟨ha, hl⟩ | ⟨hl, hv⟩
      · exact Or.inl ⟨ha, hl⟩
      · exact Or.inr ⟨hl, congrArg Sum.inl (Subtype.ext hv)⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact (hP_inr _ _ _ _).mpr (by dsimp [g2, cubeG2] at h; exact (Bool.and_eq_true _ _ |>.mp h).1)
  · rintro ⟨a, l₁⟩ ⟨b, l₂⟩ ⟨h1, h2⟩
    cases a <;> cases b <;> dsimp [H₁', H₂'] at h1 h2
    · exact hdisj _ _ ⟨h1, h2⟩
    · rw [h1.2.2] at h2; cases h2.2.2
    · rw [h1.2.2] at h2; cases h2.2.2
    · simp [g2, cubeG2, g1, h1] at h2
  · intro ⟨a, l₁⟩ ⟨b, l₂⟩ hp
    cases a with
    | inl u => cases b with
      | inl v =>
        rcases hp with ⟨ha, hl⟩ | ⟨hl, hv⟩
        · exact hcov (u.1, l₁) (v.1, l₂) (Or.inl ⟨ha, hl⟩)
        · exact hcov (u.1, l₁) (v.1, l₂) (Or.inr ⟨hl, congrArg Subtype.val (Sum.inl.inj hv)⟩)
      | inr k =>
        rcases hp with ⟨ha, hl⟩ | ⟨_, hv⟩
        · cases he : ext1 k l₁
          · exact Or.inr ⟨hl, ha, he⟩
          · exact Or.inl ⟨hl, ha, he⟩
        · cases hv
    | inr j => cases b with
      | inl u =>
        rcases hp with ⟨ha, hl⟩ | ⟨_, hv⟩
        · cases he : ext1 j l₁
          · exact Or.inr ⟨hl, ha, he⟩
          · exact Or.inl ⟨hl, ha, he⟩
        · cases hv
      | inr k =>
        have hp7 := (hP_inr j k l₁ l₂).mp hp
        cases hg : g1 (j, l₁) (k, l₂)
        · exact Or.inr (Eq.trans (congrArg₂ (fun a b => a && !b) hp7 hg) rfl)
        · exact Or.inl hg
  · intro ⟨a, l⟩; cases a with
    | inl u => exact (hdeg_inl u l).1
    | inr k => exact (hdeg_inr k l).1
  · intro ⟨a, l⟩; cases a with
    | inl u => exact (hdeg_inl u l).2
    | inr k => exact (hdeg_inr k l).2

/-- Unconditional Cube-Expansion Preservation Theorem: for any cubic graph `G₀` (`4 ≤ n`) whose
prism admits a Hamilton decomposition, any cube-expansion `G` of `G₀` also has a prism Hamilton
decomposition. -/
private lemma cube_expansion_preserves_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (hc₀ : IsKVertexConnected G₀ 3) (hr₀ : G₀.IsRegularOfDegree 3)
    (hdec₀ : HasHamiltonDecomposition (G₀ □ (⊤ : SimpleGraph (Fin 2))))
    (x y₁ y₂ y₃ : Fin n) (e : ({v : Fin n // v ≠ x} ⊕ Fin 7) ≃ V)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (hx1 : G₀.Adj x y₁) (hx2 : G₀.Adj x y₂) (hx3 : G₀.Adj x y₃)
    (hadj : ∀ a b, G.Adj (e a) (e b) ↔ match a, b with
      | Sum.inl u, Sum.inl v => G₀.Adj u.1 v.1
      | Sum.inl u, Sum.inr k => (u.1 = y₁ ∧ k = 0) ∨ (u.1 = y₂ ∧ k = 1) ∨ (u.1 = y₃ ∧ k = 2)
      | Sum.inr k, Sum.inl u => (u.1 = y₁ ∧ k = 0) ∨ (u.1 = y₂ ∧ k = 1) ∨ (u.1 = y₃ ∧ k = 2)
      | Sum.inr j, Sum.inr k =>
          let f (p q : Fin 7) : Prop :=
            (p = 0 ∧ (q = 3 ∨ q = 4)) ∨ (p = 1 ∧ (q = 3 ∨ q = 5)) ∨
            (p = 2 ∧ (q = 4 ∨ q = 5)) ∨ (p = 6 ∧ (q = 3 ∨ q = 4 ∨ q = 5))
          f j k ∨ f k j) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have hn4 : 4 ≤ n := by have := hc₀.1; simp at this; omega
  have hr₀' : ∀ v : Fin n, (Finset.univ.filter (G₀.Adj v)).card = 3 := fun v => by
    have hset : Finset.univ.filter (G₀.Adj v) = G₀.neighborFinset v := by ext w; simp
    rw [hset, G₀.card_neighborFinset_eq_degree, hr₀ v]
  obtain ⟨H₁, H₂, hle₁, hle₂, hdisj, hcov, hreg₁, hreg₂, hconn₁, hconn₂⟩ :=
    two_factors_of_hasHamiltonDecomposition (by simp; omega) hdec₀
  have hreg1' : ∀ p, (Finset.univ.filter (H₁.Adj p)).card = 2 := fun p => by
    have hset : Finset.univ.filter (H₁.Adj p) = H₁.neighborFinset p := by ext q; simp
    rw [hset, H₁.card_neighborFinset_eq_degree, hreg₁ p]
  have hreg2' : ∀ p, (Finset.univ.filter (H₂.Adj p)).card = 2 := fun p => by
    have hset : Finset.univ.filter (H₂.Adj p) = H₂.neighborFinset p := by ext q; simp
    rw [hset, H₂.card_neighborFinset_eq_degree, hreg₂ p]
  have hadj7_iff := adj7Bool_iff
  -- Reduce by S_3 symmetry on (y₁, y₂, y₃) and H₁ <-> H₂ symmetry to cube_expansion_canonical
  have solve_with_rung : ∀ (A B : SimpleGraph (Fin n × Fin 2)),
      A ≤ SimpleGraph.boxProd G₀ (⊤ : SimpleGraph (Fin 2)) →
      B ≤ SimpleGraph.boxProd G₀ (⊤ : SimpleGraph (Fin 2)) →
      (∀ p q, ¬ (A.Adj p q ∧ B.Adj p q)) →
      (∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q → A.Adj p q ∨ B.Adj p q) →
      (∀ p, (Finset.univ.filter (A.Adj p)).card = 2) →
      (∀ p, (Finset.univ.filter (B.Adj p)).card = 2) →
      A.Connected → B.Connected → A.Adj (x, 0) (x, 1) →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
    intro A B hA hB hABd hABc hAr hBr hAc hBc hrung
    have hx_nb : ∀ u : Fin n, G₀.Adj x u ↔ u = y₁ ∨ u = y₂ ∨ u = y₃ := by
      intro u
      have hsub : ({y₁, y₂, y₃} : Finset (Fin n)) ⊆ Finset.univ.filter (G₀.Adj x) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl | rfl <;> assumption
      have hcard3 : ({y₁, y₂, y₃} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hy23]; simp [hy12, hy13]
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hr₀' x, hcard3])
      have : u ∈ ({y₁, y₂, y₃} : Finset (Fin n)) ↔ u ∈ Finset.univ.filter (G₀.Adj x) := by rw [heq]
      simpa using this.symm
    -- Find the unique horizontal neighbor of (x, 0) and of (x, 1) in A
    let ys : Fin 3 → Fin n := fun i => match i with | 0 => y₁ | 1 => y₂ | 2 => y₃
    have hnb_l : ∀ l : Fin 2, ∃ a : Fin 3, A.Adj (x, l) (ys a, l) := by
      intro l
      have hdeg := hAr (x, l)
      have hmem_rung : (x, 1 - l) ∈ Finset.univ.filter (A.Adj (x, l)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases l; exact hrung; exact hrung.symm
      have herase : ((Finset.univ.filter (A.Adj (x, l))).erase (x, 1 - l)).card = 1 := by
        rw [Finset.card_erase_of_mem hmem_rung, hdeg]
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.filter (A.Adj (x, l))).erase (x, 1 - l)).card)
      rw [Finset.mem_erase, Finset.mem_filter] at hp
      rcases hA hp.2.2 with ⟨ha, hl⟩ | ⟨hl, hv⟩
      · rcases (hx_nb p.1).mp ha with h | h | h
        · exact ⟨0, (Prod.ext h hl.symm : p = (y₁, l)) ▸ hp.2.2⟩
        · exact ⟨1, (Prod.ext h hl.symm : p = (y₂, l)) ▸ hp.2.2⟩
        · exact ⟨2, (Prod.ext h hl.symm : p = (y₃, l)) ▸ hp.2.2⟩
      · exfalso; apply hp.1
        have hp2 : p.2 = 1 - l := by
          have hne : l.1 ≠ p.2.1 := fun h => hl (Fin.ext h)
          have hl2 := l.2; have hp2' := p.2.2
          apply Fin.ext
          rcases l with ⟨a, ha⟩
          dsimp at hne hl2 ⊢
          have ha' : a = 0 ∨ a = 1 := by omega
          rcases ha' with rfl | rfl
          · exact (by omega : p.2.1 = 1)
          · exact (by omega : p.2.1 = 0)
        exact Prod.ext hv.symm hp2
    obtain ⟨a₀, ha₀⟩ := hnb_l 0
    obtain ⟨a₁, ha₁⟩ := hnb_l 1
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm3 a₀ a₁
    have hys_inj : Function.Injective ys := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [ys] at hij
      all_goals first | rfl | exact absurd hij hy12 | exact absurd hij.symm hy12
                      | exact absurd hij hy13 | exact absurd hij.symm hy13
                      | exact absurd hij hy23 | exact absurd hij.symm hy23
    have hys_adj : ∀ i : Fin 3, G₀.Adj x (ys i) := fun i => by
      fin_cases i
      · exact hx1
      · exact hx2
      · exact hx3
    let z₀ := ys (σ 0); let z₁ := ys (σ 1); let z₂ := ys (σ 2)
    have hz01 : z₀ ≠ z₁ := fun h => by have := σ.injective (hys_inj h); exact absurd this (by decide)
    have hz02 : z₀ ≠ z₂ := fun h => by have := σ.injective (hys_inj h); exact absurd this (by decide)
    have hz12 : z₁ ≠ z₂ := fun h => by have := σ.injective (hys_inj h); exact absurd this (by decide)
    have hcanon := cube_expansion_canonical G₀
      (fun v => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hr₀' v))
      hn4 x z₀ z₁ z₂ hz01 hz02 hz12
      (hys_adj (σ 0)) (hys_adj (σ 1)) (hys_adj (σ 2))
      A B hA hB hABd hABc
      (fun p => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hAr p))
      (fun p => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hBr p))
      hAc hBc hrung
      (by dsimp [z₀]; rw [hσ0]; exact ha₀) (decide (a₀ ≠ a₁))
      (by
        by_cases hne : a₀ = a₁
        · subst hne; simp [z₀, hσ0, ha₁]
        · simp [hne, z₁, hσ1 hne, ha₁])
    -- Transport across perm7Equiv σ and e
    let π : ({v : Fin n // v ≠ x} ⊕ Fin 7) ≃ V :=
      (Equiv.sumCongr (Equiv.refl _) (perm7Equiv σ)).trans e
    have h_attach : ∀ (u : {v : Fin n // v ≠ x}) (k : Fin 7),
        ((u.1 = y₁ ∧ liftPerm7 σ k = 0) ∨ (u.1 = y₂ ∧ liftPerm7 σ k = 1) ∨ (u.1 = y₃ ∧ liftPerm7 σ k = 2)) ↔
        ((u.1 = z₀ ∧ k = 0) ∨ (u.1 = z₁ ∧ k = 1) ∨ (u.1 = z₂ ∧ k = 2)) := by
      intro u k
      have hk_map : ∀ i : Fin 3, liftPerm7 σ ⟨i.1, by omega⟩ = ⟨(σ i).1, by omega⟩ := fun i => by
        fin_cases i <;> rfl
      have hpair_ge3 : ∀ a b : Fin 3, 3 ≤ (pairMid a b).1 := by decide
      have hmid : ∀ k : Fin 7, 3 ≤ k.1 → 3 ≤ (liftPerm7 σ k).1 := by
        rintro ⟨kv, hkv⟩ hk
        dsimp at hk
        have hkv' : kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 := by omega
        rcases hkv' with rfl | rfl | rfl | rfl
        · exact hpair_ge3 (σ 0) (σ 1)
        · exact hpair_ge3 (σ 0) (σ 2)
        · exact hpair_ge3 (σ 1) (σ 2)
        · exact (by decide : 3 ≤ (6 : Fin 7).1)
      constructor
      · intro h
        have hk3 : k.1 < 3 := by
          by_contra hge
          have hm := hmid k (by omega)
          rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hm <;> omega
        have hys_of : ∀ (j : Fin 3), k = ⟨j.1, by omega⟩ → u.1 = ys (σ j) := by
          intro j hkj
          have hlift : liftPerm7 σ k = ⟨(σ j).1, by omega⟩ := hkj ▸ hk_map j
          rcases h with ⟨hu, h0⟩ | ⟨hu, h1⟩ | ⟨hu, h2⟩
          · have hσj : σ j = 0 := Fin.ext (by have := congrArg Fin.val (hlift.symm.trans h0); simpa using this)
            rw [hσj]; exact hu
          · have hσj : σ j = 1 := Fin.ext (by have := congrArg Fin.val (hlift.symm.trans h1); simpa using this)
            rw [hσj]; exact hu
          · have hσj : σ j = 2 := Fin.ext (by have := congrArg Fin.val (hlift.symm.trans h2); simpa using this)
            rw [hσj]; exact hu
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
          rcases k with ⟨kv, hkv⟩
          dsimp at hk3
          have hkv' : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
          rcases hkv' with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hk_cases with rfl | rfl | rfl
        · exact Or.inl ⟨hys_of 0 rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hys_of 1 rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hys_of 2 rfl, rfl⟩)
      · rintro (⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩)
        · dsimp [z₀] at hu; generalize h0 : σ 0 = s0 at hu ⊢; fin_cases s0 <;> simp [liftPerm7, liftPerm7Fn, h0, hu, ys]
        · dsimp [z₁] at hu; generalize h1 : σ 1 = s1 at hu ⊢; fin_cases s1 <;> simp [liftPerm7, liftPerm7Fn, h1, hu, ys]
        · dsimp [z₂] at hu; generalize h2 : σ 2 = s2 at hu ⊢; fin_cases s2 <;> simp [liftPerm7, liftPerm7Fn, h2, hu, ys]
    refine hasHamiltonDecomposition_of_iso
      { toEquiv := Equiv.prodCongr π (Equiv.refl (Fin 2))
        map_rel_iff' := by
          rintro ⟨a, l₁⟩ ⟨b, l₂⟩
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
            SimpleGraph.boxProd_adj, SimpleGraph.top_adj, π, Equiv.trans_apply,
            Equiv.sumCongr_apply, hadj, e.injective.eq_iff]
          refine or_congr (and_congr_left' ?_) (and_congr_right' ?_)
          · cases a with
            | inl u => cases b with
              | inl v => rfl
              | inr k => exact h_attach u k
            | inr j => cases b with
              | inl u => exact h_attach u j
              | inr k =>
                exact (hadj7_iff (liftPerm7 σ j) (liftPerm7 σ k)).symm.trans
                  (iff_of_eq (congrArg (· = true) (liftPerm7_adj σ j k)))
          · exact (Equiv.sumCongr (Equiv.refl _) (perm7Equiv σ)).injective.eq_iff } hcanon
  rcases hcov (x, 0) (x, 1) (Or.inr ⟨(show (0 : Fin 2) ≠ 1 by decide), rfl⟩) with hr1 | hr2
  · exact solve_with_rung H₁ H₂ hle₁ hle₂ hdisj hcov hreg1' hreg2' hconn₁ hconn₂ hr1
  · exact solve_with_rung H₂ H₁ hle₂ hle₁ (fun p q ⟨h2, h1⟩ => hdisj p q ⟨h1, h2⟩)
      (fun p q h => (hcov p q h).symm) hreg2' hreg1' hconn₂ hconn₁ hr2

-- ============================================================================
-- Part 5: Unconditional Non-Monochromatic C4-Expansion Preservation Theorem
-- ============================================================================

private def adj4Bool (j k : Fin 4) : Bool :=
  let f (p q : Fin 4) : Bool := (p == 0 && (q == 1 || q == 2)) || (p == 3 && (q == 1 || q == 2))
  f j k || f k j

private def prism4Bool (p q : Fin 4 × Fin 2) : Bool :=
  (p.2 == q.2 && adj4Bool p.1 q.1) || (p.1 == q.1 && p.2 != q.2)

private def c4RBEdges : List ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  [((0,0),(1,0)), ((0,1),(2,1)), ((1,1),(3,1)), ((2,0),(3,0)), ((2,0),(2,1)), ((3,0),(3,1))]

private def c4RY0Edges : List ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  [((0,0),(1,0)), ((0,1),(2,1)), ((1,1),(3,1)), ((2,0),(3,0)), ((2,1),(3,1))]

private def c4Y0Y0Edges : List ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  [((0,1),(2,1)), ((1,1),(3,1)), ((2,0),(3,0)), ((2,1),(3,1)), ((0,0),(0,1)), ((1,0),(1,1))]

private def c4Y0Y1Edges : List ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  [((0,1),(1,1)), ((0,0),(2,0)), ((0,1),(2,1)), ((1,0),(3,0)), ((1,1),(3,1)), ((2,0),(3,0))]

-- 4 canonical cases (b10, b11, b20, b21):
--   0: (T, T, F, F) = (R, B)
--   1: (T, T, T, F) = (R, Y0)
--   2: (T, F, T, F) = (Y0, Y0)
--   3: (T, F, F, T) = (Y0, Y1)
private def c4CanonH1 (idx : Fin 4) (p q : Fin 4 × Fin 2) : Bool :=
  match idx with
  | 0 => listAdj c4RBEdges p q
  | 1 => listAdj c4RY0Edges p q
  | 2 => listAdj c4Y0Y0Edges p q
  | 3 => listAdj c4Y0Y1Edges p q

private def c4CanonPaths1 (idx : Fin 4) : List (List (Fin 4 × Fin 2)) :=
  match idx with
  | 0 => [[(0,0),(1,0)], [(0,1),(2,1),(2,0),(3,0),(3,1),(1,1)]]
  | 1 => [[(0,0),(1,0)], [(0,1),(2,1),(3,1),(1,1)], [(2,0),(3,0)]]
  | 2 => [[(0,0),(0,1),(2,1),(3,1),(1,1),(1,0)], [(2,0),(3,0)]]
  | 3 => [[(0,0),(2,0),(3,0),(1,0)], [(2,1),(0,1),(1,1),(3,1)]]

private def c4CanonPaths2 (idx : Fin 4) : List (List (Fin 4 × Fin 2)) :=
  match idx with
  | 0 => [[(2,0),(0,0),(0,1),(1,1),(1,0),(3,0)], [(2,1),(3,1)]]
  | 1 => [[(2,1),(2,0),(0,0),(0,1),(1,1),(1,0),(3,0),(3,1)]]
  | 2 => [[(0,1),(1,1)], [(2,1),(2,0),(0,0),(1,0),(3,0),(3,1)]]
  | 3 => [[(0,1),(0,0),(1,0),(1,1)], [(2,0),(2,1),(3,1),(3,0)]]

private def c4CanonPort (idx : Fin 4) (k : Fin 4) (l : Fin 2) : Bool :=
  match idx, (k == 0 || k == 1), l with
  | 0, true, _ => true
  | 0, false, _ => false
  | 1, true, _ => true
  | 1, false, 0 => true
  | 1, false, 1 => false
  | 2, _, 0 => true
  | 2, _, 1 => false
  | 3, true, 0 => true
  | 3, true, 1 => false
  | 3, false, 0 => false
  | 3, false, 1 => true

private def c4CanonH2 (idx : Fin 4) (p q : Fin 4 × Fin 2) : Bool :=
  prism4Bool p q && !c4CanonH1 idx p q

private lemma c4G1_sub (idx : Fin 4) : ∀ p q, c4CanonH1 idx p q = true → prism4Bool p q = true := by
  fin_cases idx <;> decide +kernel
private lemma c4G1_sym (idx : Fin 4) : ∀ p q, c4CanonH1 idx p q = c4CanonH1 idx q p := by
  fin_cases idx <;> decide +kernel
private lemma c4G2_sym (idx : Fin 4) : ∀ p q, c4CanonH2 idx p q = c4CanonH2 idx q p := by
  fin_cases idx <;> decide +kernel
private lemma c4G1_irr (idx : Fin 4) : ∀ p, c4CanonH1 idx p p = false := by
  fin_cases idx <;> decide +kernel
private lemma c4G2_irr (idx : Fin 4) : ∀ p, c4CanonH2 idx p p = false := by
  fin_cases idx <;> decide +kernel
private lemma c4Port_pair (idx : Fin 4) : ∀ (k : Fin 4) (l : Fin 2),
    c4CanonPort idx k l = if k.1 < 2 then c4CanonPort idx 0 l else c4CanonPort idx 2 l := by
  fin_cases idx <;> decide +kernel
private lemma c4Deg_g1 (idx : Fin 4) : ∀ p : Fin 4 × Fin 2,
    (Finset.univ.filter (fun q => c4CanonH1 idx p q = true)).card +
      (if c4CanonPort idx p.1 p.2 = true then 1 else 0) = 2 := by
  fin_cases idx <;> decide +kernel
private lemma c4Deg_g2 (idx : Fin 4) : ∀ p : Fin 4 × Fin 2,
    (Finset.univ.filter (fun q => c4CanonH2 idx p q = true)).card +
      (if c4CanonPort idx p.1 p.2 = false then 1 else 0) = 2 := by
  fin_cases idx <;> decide +kernel
private lemma c4P1_ch (idx : Fin 4) : ∀ P ∈ c4CanonPaths1 idx, P.IsChain (fun a b => c4CanonH1 idx a b = true) := by
  fin_cases idx <;> decide +kernel
private lemma c4P1_hasp (idx : Fin 4) : ∀ P ∈ c4CanonPaths1 idx, ∃ k l, c4CanonPort idx k l = true ∧ (k, l) ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P1_cov (idx : Fin 4) : ∀ v : Fin 4 × Fin 2, ∃ P ∈ c4CanonPaths1 idx, v ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P1_p1 (idx : Fin 4) : ∀ l : Fin 2, c4CanonPort idx 0 l = true → ∃ P ∈ c4CanonPaths1 idx, (0, l) ∈ P ∧ (1, l) ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P1_p2 (idx : Fin 4) : ∀ l : Fin 2, c4CanonPort idx 2 l = true → ∃ P ∈ c4CanonPaths1 idx, (2, l) ∈ P ∧ (3, l) ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P2_ch (idx : Fin 4) : ∀ P ∈ c4CanonPaths2 idx, P.IsChain (fun a b => c4CanonH2 idx a b = true) := by
  fin_cases idx <;> decide +kernel
private lemma c4P2_hasp (idx : Fin 4) : ∀ P ∈ c4CanonPaths2 idx, ∃ k l, c4CanonPort idx k l = false ∧ (k, l) ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P2_cov (idx : Fin 4) : ∀ v : Fin 4 × Fin 2, ∃ P ∈ c4CanonPaths2 idx, v ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P2_p1 (idx : Fin 4) : ∀ l : Fin 2, c4CanonPort idx 0 l = false → ∃ P ∈ c4CanonPaths2 idx, (0, l) ∈ P ∧ (1, l) ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma c4P2_p2 (idx : Fin 4) : ∀ l : Fin 2, c4CanonPort idx 2 l = false → ∃ P ∈ c4CanonPaths2 idx, (2, l) ∈ P ∧ (3, l) ∈ P := by
  fin_cases idx <;> decide +kernel
private lemma adj4Bool_iff : ∀ j k : Fin 4, adj4Bool j k = true ↔
    (let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
     f j k ∨ f k j) := by decide +kernel
private def c4Swap4 : Equiv.Perm (Fin 4) :=
  { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1],
    left_inv := by decide, right_inv := by decide }
private lemma c4Swap4_adj : ∀ j k : Fin 4, adj4Bool (c4Swap4 j) (c4Swap4 k) = adj4Bool j k := by
  decide +kernel
private lemma c4Swap4_eval : c4Swap4 0 = 2 ∧ c4Swap4 1 = 3 ∧ c4Swap4 2 = 0 ∧ c4Swap4 3 = 1 := by
  decide +kernel

private lemma adj4Bool_symm : ∀ j k : Fin 4, adj4Bool j k = true → adj4Bool k j = true := by decide
private lemma adj4Bool_irrefl : ∀ j : Fin 4, adj4Bool j j ≠ true := by decide

private def flipFin2 : Equiv.Perm (Fin 2) where
  toFun := fun l => 1 - l
  invFun := fun l => 1 - l
  left_inv := by decide
  right_inv := by decide

private def c4ExpandedGraph {n : ℕ} (G₀ : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n) :
    SimpleGraph (Fin n ⊕ Fin 4) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)
    | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
    | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
    | Sum.inr j, Sum.inr k => adj4Bool j k = true
  symm := ⟨fun a b h => by
    cases a with
    | inl u => cases b with
      | inl v => exact ⟨h.1.symm, fun heq => h.2.1 (Sym2.eq_swap.trans heq), fun heq => h.2.2 (Sym2.eq_swap.trans heq)⟩
      | inr k => exact h
    | inr j => cases b with
      | inl u => exact h
      | inr k => exact adj4Bool_symm j k h⟩
  loopless := ⟨fun a h => by
    cases a with
    | inl u => exact G₀.irrefl h.1
    | inr k => exact adj4Bool_irrefl k h⟩

-- Unified canonical C4-expansion preservation theorem for the 4 canonical color pairs
private lemma c4_expansion_canonical {n : ℕ} (G₀ : SimpleGraph (Fin n))
    (u₁ v₁ u₂ v₂ : Fin n)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h22 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂)
    (H₁ H₂ : SimpleGraph (Fin n × Fin 2)) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hle₁ : H₁ ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)))
    (hle₂ : H₂ ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)))
    (hdisj : ∀ p q, ¬ (H₁.Adj p q ∧ H₂.Adj p q))
    (hcov : ∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q → H₁.Adj p q ∨ H₂.Adj p q)
    (hreg₁ : ∀ p, (Finset.univ.filter (H₁.Adj p)).card = 2)
    (hreg₂ : ∀ p, (Finset.univ.filter (H₂.Adj p)).card = 2)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (idx : Fin 4)
    (hport_e1 : ∀ l : Fin 2, H₁.Adj (u₁, l) (v₁, l) ↔ c4CanonPort idx 0 l = true)
    (hport_e2 : ∀ l : Fin 2, H₁.Adj (u₂, l) (v₂, l) ↔ c4CanonPort idx 2 l = true) :
    HasHamiltonDecomposition ((c4ExpandedGraph G₀ u₁ v₁ u₂ v₂) □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let V' := Fin n ⊕ Fin 4
  let G' : SimpleGraph V' := c4ExpandedGraph G₀ u₁ v₁ u₂ v₂
  have hu1v1 : u₁ ≠ v₁ := he₁.ne
  have hu2v2 : u₂ ≠ v₂ := he₂.ne
  let g1 : (Fin 4 × Fin 2) → (Fin 4 × Fin 2) → Bool := c4CanonH1 idx
  let g2 : (Fin 4 × Fin 2) → (Fin 4 × Fin 2) → Bool := c4CanonH2 idx
  have hg1_sub : ∀ p q, g1 p q = true → prism4Bool p q = true := c4G1_sub idx
  have hg1_sym : ∀ p q, g1 p q = g1 q p := c4G1_sym idx
  have hg2_sym : ∀ p q, g2 p q = g2 q p := c4G2_sym idx
  have hg1_irr : ∀ p, g1 p p = false := c4G1_irr idx
  have hg2_irr : ∀ p, g2 p p = false := c4G2_irr idx
  have hport_pair : ∀ (k : Fin 4) (l : Fin 2),
      c4CanonPort idx k l = if k.1 < 2 then c4CanonPort idx 0 l else c4CanonPort idx 2 l := c4Port_pair idx
  let attach (u : Fin n) (k : Fin 4) : Prop :=
    (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
  let H₁' : SimpleGraph (V' × Fin 2) :=
    { Adj := fun p q => match p.1, q.1 with
        | Sum.inl u, Sum.inl v => H₁.Adj (u, p.2) (v, q.2) ∧ (p.2 = q.2 → s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂))
        | Sum.inl u, Sum.inr k => p.2 = q.2 ∧ attach u k ∧ c4CanonPort idx k p.2 = true
        | Sum.inr k, Sum.inl u => p.2 = q.2 ∧ attach u k ∧ c4CanonPort idx k p.2 = true
        | Sum.inr j, Sum.inr k => g1 (j, p.2) (k, q.2) = true
      symm := ⟨fun p q h => by
        cases p with | mk a l₁ => cases q with | mk b l₂ =>
        cases a <;> cases b <;> dsimp at h ⊢
        · refine ⟨h.1.symm, fun hl => ?_⟩
          obtain ⟨h1, h2⟩ := h.2 hl.symm
          exact ⟨fun heq => h1 (Sym2.eq_swap.trans heq), fun heq => h2 (Sym2.eq_swap.trans heq)⟩
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · rw [hg1_sym]; exact h⟩
      loopless := ⟨fun p h => by
        rcases p with ⟨a, l⟩
        cases a <;> dsimp at h
        · exact H₁.irrefl h.1
        · rw [hg1_irr] at h; cases h⟩ }
  let H₂' : SimpleGraph (V' × Fin 2) :=
    { Adj := fun p q => match p.1, q.1 with
        | Sum.inl u, Sum.inl v => H₂.Adj (u, p.2) (v, q.2) ∧ (p.2 = q.2 → s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂))
        | Sum.inl u, Sum.inr k => p.2 = q.2 ∧ attach u k ∧ c4CanonPort idx k p.2 = false
        | Sum.inr k, Sum.inl u => p.2 = q.2 ∧ attach u k ∧ c4CanonPort idx k p.2 = false
        | Sum.inr j, Sum.inr k => g2 (j, p.2) (k, q.2) = true
      symm := ⟨fun p q h => by
        cases p with | mk a l₁ => cases q with | mk b l₂ =>
        cases a <;> cases b <;> dsimp at h ⊢
        · refine ⟨h.1.symm, fun hl => ?_⟩
          obtain ⟨h1, h2⟩ := h.2 hl.symm
          exact ⟨fun heq => h1 (Sym2.eq_swap.trans heq), fun heq => h2 (Sym2.eq_swap.trans heq)⟩
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · exact ⟨h.1.symm, h.2.1, h.1 ▸ h.2.2⟩
        · rw [hg2_sym]; exact h⟩
      loopless := ⟨fun p h => by
        rcases p with ⟨a, l⟩
        cases a <;> dsimp at h
        · exact H₂.irrefl h.1
        · rw [hg2_irr] at h; cases h⟩ }
  have hP_inr : ∀ (j k : Fin 4) (l₁ l₂ : Fin 2),
      (G' □ (⊤ : SimpleGraph (Fin 2))).Adj (Sum.inr j, l₁) (Sum.inr k, l₂) ↔ prism4Bool (j, l₁) (k, l₂) = true := by
    intro j k l₁ l₂
    have hinj : (Sum.inr j : V') = Sum.inr k ↔ j = k := ⟨Sum.inr.inj, congrArg Sum.inr⟩
    simp [G', c4ExpandedGraph, prism4Bool, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, hinj]
    first | done | tauto
  -- Partner vertex of each Fin 4 port in G₀ (0->v₁, 1->u₁, 2->v₂, 3->u₂)
  let partner : Fin 4 → Fin n := fun k => match k with | 0 => v₁ | 1 => u₁ | 2 => v₂ | 3 => u₂
  let owner : Fin 4 → Fin n := fun k => match k with | 0 => u₁ | 1 => v₁ | 2 => u₂ | 3 => v₂
  have hattach_unique : ∀ u k k', attach u k → attach u k' → k = k' := by
    intro u k k' h1 h2
    rcases h1 with ⟨hu1, rfl⟩ | ⟨hu1, rfl⟩ | ⟨hu1, rfl⟩ | ⟨hu1, rfl⟩ <;>
      rcases h2 with ⟨hu2, rfl⟩ | ⟨hu2, rfl⟩ | ⟨hu2, rfl⟩ | ⟨hu2, rfl⟩ <;>
      first | rfl | exact absurd (hu1.symm.trans hu2) hu1v1 | exact absurd (hu1.symm.trans hu2) hu1v1.symm
            | exact absurd (hu1.symm.trans hu2) h12 | exact absurd (hu1.symm.trans hu2) h12.symm
            | exact absurd (hu1.symm.trans hu2) h13 | exact absurd (hu1.symm.trans hu2) h13.symm
            | exact absurd (hu1.symm.trans hu2) h22 | exact absurd (hu1.symm.trans hu2) h22.symm
            | exact absurd (hu1.symm.trans hu2) h23 | exact absurd (hu1.symm.trans hu2) h23.symm
            | exact absurd (hu1.symm.trans hu2) hu2v2 | exact absurd (hu1.symm.trans hu2) hu2v2.symm
  -- 2-regularity on Sum.inl via explicit bijection to old neighborFinset
  have hdeg_inl : ∀ (u : Fin n) (l : Fin 2),
      H₁'.degree (Sum.inl u, l) = 2 ∧ H₂'.degree (Sum.inl u, l) = 2 := by
    intro u l
    let toOld : V' × Fin 2 → Fin n × Fin 2 := fun q => match q.1 with
      | Sum.inl v => (v, q.2)
      | Sum.inr k => (partner k, q.2)
    have hbij : ∀ (H : SimpleGraph (Fin n × Fin 2)) (H' : SimpleGraph (V' × Fin 2)) (eb : Bool),
        (∀ a l₁ b l₂, H'.Adj (Sum.inl a, l₁) (Sum.inl b, l₂) ↔
          H.Adj (a, l₁) (b, l₂) ∧ (l₁ = l₂ → s(a, b) ≠ s(u₁, v₁) ∧ s(a, b) ≠ s(u₂, v₂))) →
        (∀ a l₁ k l₂, H'.Adj (Sum.inl a, l₁) (Sum.inr k, l₂) ↔
          l₁ = l₂ ∧ attach a k ∧ c4CanonPort idx k l₁ = eb) →
        (∀ l', H.Adj (u₁, l') (v₁, l') ↔ c4CanonPort idx 0 l' = eb) →
        (∀ l', H.Adj (u₂, l') (v₂, l') ↔ c4CanonPort idx 2 l' = eb) →
        (∀ p, (Finset.univ.filter (H.Adj p)).card = 2) →
        H'.degree (Sum.inl u, l) = 2 := by
      intro H H' eb h_in h_cr h_e1 h_e2 hHreg
      rw [← H'.card_neighborFinset_eq_degree]
      refine Eq.trans ?_ (hHreg (u, l))
      refine Finset.card_bij (fun q _ => toOld q) ?_ ?_ ?_
      · intro q hq; rw [H'.mem_neighborFinset] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases q with | mk a l' => cases a with
        | inl v => exact ((h_in u l v l').mp hq).1
        | inr k =>
          rcases (h_cr u l k l').mp hq with ⟨hl, ha, he⟩; subst hl
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (h_e1 l).mpr he
          · exact ((h_e1 l).mpr (by rw [hport_pair 1 l] at he; simpa using he)).symm
          · exact (h_e2 l).mpr he
          · exact ((h_e2 l).mpr (by rw [hport_pair 3 l] at he; simpa using he)).symm
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [H'.mem_neighborFinset] at hq₁ hq₂
        cases q₁ with | mk a₁ l₁ => cases q₂ with | mk a₂ l₂ =>
        cases a₁ <;> cases a₂ <;> dsimp [toOld] at heq
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · rcases Prod.mk.inj heq with ⟨hv, hl⟩
          rcases (h_cr u l _ l₂).mp hq₂ with ⟨hl₂, ha, _⟩
          have hne := ((h_in u l _ l₁).mp hq₁).2 (hl.trans hl₂.symm).symm
          exfalso
          rcases ha with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
          · exact hne.1 (by rw [hu]; exact congrArg (fun x => s(u₁, x)) hv)
          · exact hne.1 (by rw [hu]; exact (congrArg (fun x => s(v₁, x)) hv).trans Sym2.eq_swap)
          · exact hne.2 (by rw [hu]; exact congrArg (fun x => s(u₂, x)) hv)
          · exact hne.2 (by rw [hu]; exact (congrArg (fun x => s(v₂, x)) hv).trans Sym2.eq_swap)
        · rcases Prod.mk.inj heq with ⟨hv, hl⟩
          rcases (h_cr u l _ l₁).mp hq₁ with ⟨hl₁, ha, _⟩
          have hne := ((h_in u l _ l₂).mp hq₂).2 (hl.symm.trans hl₁.symm).symm
          exfalso
          rcases ha with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
          · exact hne.1 (by rw [hu]; exact congrArg (fun x => s(u₁, x)) hv.symm)
          · exact hne.1 (by rw [hu]; exact (congrArg (fun x => s(v₁, x)) hv.symm).trans Sym2.eq_swap)
          · exact hne.2 (by rw [hu]; exact congrArg (fun x => s(u₂, x)) hv.symm)
          · exact hne.2 (by rw [hu]; exact (congrArg (fun x => s(v₂, x)) hv.symm).trans Sym2.eq_swap)
        · rcases Prod.mk.inj heq with ⟨_, hl⟩
          rcases (h_cr u l _ l₁).mp hq₁ with ⟨_, ha₁, _⟩
          rcases (h_cr u l _ l₂).mp hq₂ with ⟨_, ha₂, _⟩
          exact Prod.ext (congrArg Sum.inr (hattach_unique u _ _ ha₁ ha₂)) hl
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        by_cases hdel : l = w.2 ∧ (s(u, w.1) = s(u₁, v₁) ∨ s(u, w.1) = s(u₂, v₂))
        · rcases hdel with ⟨hl, hs1 | hs2⟩
          · rw [Sym2.eq_iff] at hs1
            rcases hs1 with ⟨hu, hw1⟩ | ⟨hu, hw1⟩
            · refine ⟨(Sum.inr 0, l), ?_, Prod.ext hw1.symm hl⟩
              rw [H'.mem_neighborFinset, h_cr]
              have hw' : H.Adj (u₁, l) (v₁, l) := (Prod.ext hw1 hl.symm : w = (v₁, l)) ▸ (hu ▸ hw)
              exact ⟨rfl, Or.inl ⟨hu, rfl⟩, (h_e1 l).mp hw'⟩
            · refine ⟨(Sum.inr 1, l), ?_, Prod.ext hw1.symm hl⟩
              rw [H'.mem_neighborFinset, h_cr]
              have hw' : H.Adj (v₁, l) (u₁, l) := (Prod.ext hw1 hl.symm : w = (u₁, l)) ▸ (hu ▸ hw)
              refine ⟨rfl, Or.inr (Or.inl ⟨hu, rfl⟩), ?_⟩
              rw [hport_pair 1 l]; simpa using (h_e1 l).mp hw'.symm
          · rw [Sym2.eq_iff] at hs2
            rcases hs2 with ⟨hu, hw1⟩ | ⟨hu, hw1⟩
            · refine ⟨(Sum.inr 2, l), ?_, Prod.ext hw1.symm hl⟩
              rw [H'.mem_neighborFinset, h_cr]
              have hw' : H.Adj (u₂, l) (v₂, l) := (Prod.ext hw1 hl.symm : w = (v₂, l)) ▸ (hu ▸ hw)
              exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩)), (h_e2 l).mp hw'⟩
            · refine ⟨(Sum.inr 3, l), ?_, Prod.ext hw1.symm hl⟩
              rw [H'.mem_neighborFinset, h_cr]
              have hw' : H.Adj (v₂, l) (u₂, l) := (Prod.ext hw1 hl.symm : w = (u₂, l)) ▸ (hu ▸ hw)
              refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hu, rfl⟩)), ?_⟩
              rw [hport_pair 3 l]; simpa using (h_e2 l).mp hw'.symm
        · refine ⟨(Sum.inl w.1, w.2), ?_, rfl⟩
          rw [H'.mem_neighborFinset, h_in]
          exact ⟨hw, fun hl => ⟨fun hs => hdel ⟨hl, Or.inl hs⟩, fun hs => hdel ⟨hl, Or.inr hs⟩⟩⟩
    have hH2_e1 : ∀ l', H₂.Adj (u₁, l') (v₁, l') ↔ c4CanonPort idx 0 l' = false := fun l' => by
      constructor
      · intro h2; exact Bool.eq_false_iff.mpr fun ht => hdisj _ _ ⟨(hport_e1 l').mpr ht, h2⟩
      · intro hf
        have hnot1 : ¬ H₁.Adj (u₁, l') (v₁, l') := fun h1 => by rw [(hport_e1 l').mp h1] at hf; cases hf
        exact (hcov (u₁, l') (v₁, l') (Or.inl ⟨he₁, rfl⟩)).resolve_left hnot1
    have hH2_e2 : ∀ l', H₂.Adj (u₂, l') (v₂, l') ↔ c4CanonPort idx 2 l' = false := fun l' => by
      constructor
      · intro h2; exact Bool.eq_false_iff.mpr fun ht => hdisj _ _ ⟨(hport_e2 l').mpr ht, h2⟩
      · intro hf
        have hnot1 : ¬ H₁.Adj (u₂, l') (v₂, l') := fun h1 => by rw [(hport_e2 l').mp h1] at hf; cases hf
        exact (hcov (u₂, l') (v₂, l') (Or.inl ⟨he₂, rfl⟩)).resolve_left hnot1
    exact ⟨hbij H₁ H₁' true (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) hport_e1 hport_e2
            (fun p => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hreg₁ p)),
           hbij H₂ H₂' false (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) hH2_e1 hH2_e2
            (fun p => (card_filter_eq_of_dec Finset.univ _ _ _).trans (hreg₂ p))⟩
  -- 2-regularity on Sum.inr via finite check
  have hdeg_inr_g1 : ∀ p : Fin 4 × Fin 2,
      (Finset.univ.filter (fun q => g1 p q = true)).card + (if c4CanonPort idx p.1 p.2 = true then 1 else 0) = 2 := by
    intro p
    rw [card_filter_eq_of_dec Finset.univ (fun q => c4CanonH1 idx p q = true) _ _,
        ite_eq_of_dec (c4CanonPort idx p.1 p.2 = true) 1 0 _ _]
    exact c4Deg_g1 idx p
  have hdeg_inr_g2 : ∀ p : Fin 4 × Fin 2,
      (Finset.univ.filter (fun q => g2 p q = true)).card + (if c4CanonPort idx p.1 p.2 = false then 1 else 0) = 2 := by
    intro p
    rw [card_filter_eq_of_dec Finset.univ (fun q => c4CanonH2 idx p q = true) _ _,
        ite_eq_of_dec (c4CanonPort idx p.1 p.2 = false) 1 0 _ _]
    exact c4Deg_g2 idx p
  have hdeg_inr : ∀ (k : Fin 4) (l : Fin 2),
      H₁'.degree (Sum.inr k, l) = 2 ∧ H₂'.degree (Sum.inr k, l) = 2 := by
    intro k l
    have hsplit : ∀ (H : SimpleGraph (V' × Fin 2)) (gb : (Fin 4 × Fin 2) → (Fin 4 × Fin 2) → Bool) (eb : Bool),
        (∀ j l', H.Adj (Sum.inr k, l) (Sum.inr j, l') ↔ gb (k, l) (j, l') = true) →
        (∀ u l', H.Adj (Sum.inr k, l) (Sum.inl u, l') ↔ l = l' ∧ attach u k ∧ c4CanonPort idx k l = eb) →
        (Finset.univ.filter (fun q => gb (k, l) q = true)).card + (if c4CanonPort idx k l = eb then 1 else 0) = 2 →
        H.degree (Sum.inr k, l) = 2 := by
      intro H gb eb h_in h_out hsum
      rw [← H.card_neighborFinset_eq_degree]
      let S_in : Finset (V' × Fin 2) := (Finset.univ.filter (fun q => gb (k, l) q = true)).image (fun q => (Sum.inr q.1, q.2))
      let S_out : Finset (V' × Fin 2) := if c4CanonPort idx k l = eb then {(Sum.inl (owner k), l)} else ∅
      have hdisjS : Disjoint S_in S_out := Finset.disjoint_left.mpr fun q h1 h2 => by
        simp only [S_in, Finset.mem_image] at h1; obtain ⟨_, _, rfl⟩ := h1
        dsimp [S_out] at h2; split_ifs at h2 <;> simp at h2
      have hnb : H.neighborFinset (Sum.inr k, l) = S_in ∪ S_out := by
        ext ⟨a, l'⟩; simp only [H.mem_neighborFinset, Finset.mem_union]
        cases a with
        | inr j =>
          have hnot : (Sum.inr j, l') ∉ S_out := by dsimp [S_out]; split_ifs <;> simp
          simp only [hnot, or_false, S_in, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq]
          exact (h_in j l').trans ⟨fun h => ⟨(j, l'), h, rfl, rfl⟩, fun ⟨⟨j', l''⟩, h, h1, h2⟩ =>
            (Sum.inr.inj h1) ▸ h2 ▸ h⟩
        | inl u =>
          have hnot : (Sum.inl u, l') ∉ S_in := by simp [S_in]
          simp only [hnot, false_or, h_out u l', S_out]
          split_ifs with he
          · simp only [Finset.mem_singleton, Prod.mk.injEq]
            rw [he]
            have hatt : attach u k ↔ u = owner k := by fin_cases k <;> simp [attach, owner]
            rw [hatt]
            exact ⟨fun ⟨hl, hu, _⟩ => ⟨congrArg Sum.inl hu, hl.symm⟩,
                   fun ⟨hu, hl⟩ => ⟨hl.symm, Sum.inl.inj hu, rfl⟩⟩
          · simp only [Finset.notMem_empty, iff_false]
            rintro ⟨_, _, hc⟩; exact he hc
      rw [hnb, Finset.card_union_of_disjoint hdisjS]
      have hc1 : S_in.card = (Finset.univ.filter (fun q => gb (k, l) q = true)).card :=
        Finset.card_image_of_injective _ (fun a b h => Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      have hc2 : S_out.card = if c4CanonPort idx k l = eb then 1 else 0 := by
        dsimp [S_out]; split_ifs <;> simp
      rw [hc1, hc2]; exact hsum
    exact ⟨hsplit H₁' g1 true (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (hdeg_inr_g1 (k, l)),
           hsplit H₂' g2 false (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (hdeg_inr_g2 (k, l))⟩
  -- Connectivity of H₁' and H₂' via explicit internal paths + 10-line walk induction!
  have lift_c4_conn : ∀ (H : SimpleGraph (Fin n × Fin 2)) (H' : SimpleGraph (V' × Fin 2))
      (gb : (Fin 4 × Fin 2) → (Fin 4 × Fin 2) → Bool) (eb : Bool)
      (paths : List (List (Fin 4 × Fin 2))),
      H.Connected →
      (∀ u l₁ v l₂, H.Adj (u, l₁) (v, l₂) →
        (l₁ = l₂ → s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)) →
        H'.Adj (Sum.inl u, l₁) (Sum.inl v, l₂)) →
      (∀ k l, c4CanonPort idx k l = eb → H'.Adj (Sum.inl (owner k), l) (Sum.inr k, l)) →
      (∀ p q, gb p q = true → H'.Adj (Sum.inr p.1, p.2) (Sum.inr q.1, q.2)) →
      (∀ l, H.Adj (u₁, l) (v₁, l) → c4CanonPort idx 0 l = eb ∧ c4CanonPort idx 1 l = eb) →
      (∀ l, H.Adj (u₂, l) (v₂, l) → c4CanonPort idx 2 l = eb ∧ c4CanonPort idx 3 l = eb) →
      (∀ P ∈ paths, P.IsChain (fun a b => gb a b = true)) →
      (∀ P ∈ paths, ∃ k l, c4CanonPort idx k l = eb ∧ (k, l) ∈ P) →
      (∀ v : Fin 4 × Fin 2, ∃ P ∈ paths, v ∈ P) →
      (∀ l : Fin 2, c4CanonPort idx 0 l = eb → ∃ P ∈ paths, (0, l) ∈ P ∧ (1, l) ∈ P) →
      (∀ l : Fin 2, c4CanonPort idx 2 l = eb → ∃ P ∈ paths, (2, l) ∈ P ∧ (3, l) ∈ P) →
      H'.Connected := by
    intro H H' gb eb paths hHconn hsame hport hgb hce1 hce2 hch hhasp hcovp hp1 hp2
    have hpath_reach : ∀ P ∈ paths, ∀ a b, a ∈ P → b ∈ P →
        H'.Reachable (Sum.inr a.1, a.2) (Sum.inr b.1, b.2) := by
      intro P hP a b ha hb
      cases hPl : P with
      | nil => rw [hPl] at ha; simp at ha
      | cons x₀ xs =>
        have hchP : (x₀ :: xs).IsChain (fun p q => gb p q = true) := hPl ▸ hch P hP
        have hch' : ((Sum.inr x₀.1, x₀.2) :: xs.map (fun p => (Sum.inr p.1, p.2))).IsChain H'.Adj := by
          have aux : ∀ (l : List (Fin 4 × Fin 2)), l.IsChain (fun p q => gb p q = true) →
              (l.map (fun p => (Sum.inr p.1, p.2) : Fin 4 × Fin 2 → V' × Fin 2)).IsChain H'.Adj := by
            intro l hl; induction l with
            | nil => simp
            | cons x l' ih =>
              cases l' with
              | nil => simp
              | cons y ys =>
                rw [List.isChain_cons_cons] at hl
                simp only [List.map_cons, List.isChain_cons_cons]
                exact ⟨hgb _ _ hl.1, ih hl.2⟩
          simpa using aux (x₀ :: xs) hchP
        have hmem_map : ∀ z ∈ x₀ :: xs, (Sum.inr z.1, z.2) ∈
            ((Sum.inr x₀.1, x₀.2) :: xs.map (fun p => (Sum.inr p.1, p.2)) : List (V' × Fin 2)) := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz', rfl⟩)
        exact (reachable_of_chain hch' (hmem_map a (hPl ▸ ha))).symm.trans
          (reachable_of_chain hch' (hmem_map b (hPl ▸ hb)))
    have hlift_edge : ∀ a b : Fin n × Fin 2, H.Adj a b →
        H'.Reachable (Sum.inl a.1, a.2) (Sum.inl b.1, b.2) := by
      intro ⟨u, l₁⟩ ⟨v, l₂⟩ hab
      by_cases hdel : l₁ = l₂ ∧ (s(u, v) = s(u₁, v₁) ∨ s(u, v) = s(u₂, v₂))
      · rcases hdel with ⟨rfl, hs1 | hs2⟩
        · rw [Sym2.eq_iff] at hs1
          rcases hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨hc0, hc1⟩ := hce1 l₁ hab
            obtain ⟨P, hP, h0, h1⟩ := hp1 l₁ hc0
            exact (hport 0 l₁ hc0).reachable.trans
              ((hpath_reach P hP (0, l₁) (1, l₁) h0 h1).trans (hport 1 l₁ hc1).symm.reachable)
          · obtain ⟨hc0, hc1⟩ := hce1 l₁ hab.symm
            obtain ⟨P, hP, h0, h1⟩ := hp1 l₁ hc0
            exact (hport 1 l₁ hc1).reachable.trans
              ((hpath_reach P hP (1, l₁) (0, l₁) h1 h0).trans (hport 0 l₁ hc0).symm.reachable)
        · rw [Sym2.eq_iff] at hs2
          rcases hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨hc2, hc3⟩ := hce2 l₁ hab
            obtain ⟨P, hP, h2, h3⟩ := hp2 l₁ hc2
            exact (hport 2 l₁ hc2).reachable.trans
              ((hpath_reach P hP (2, l₁) (3, l₁) h2 h3).trans (hport 3 l₁ hc3).symm.reachable)
          · obtain ⟨hc2, hc3⟩ := hce2 l₁ hab.symm
            obtain ⟨P, hP, h2, h3⟩ := hp2 l₁ hc2
            exact (hport 3 l₁ hc3).reachable.trans
              ((hpath_reach P hP (3, l₁) (2, l₁) h3 h2).trans (hport 2 l₁ hc2).symm.reachable)
      · exact (hsame u l₁ v l₂ hab (fun hl => ⟨fun hs => hdel ⟨hl, Or.inl hs⟩, fun hs => hdel ⟨hl, Or.inr hs⟩⟩)).reachable
    have hlift_old : ∀ a b : Fin n × Fin 2, H'.Reachable (Sum.inl a.1, a.2) (Sum.inl b.1, b.2) := by
      intro a b
      obtain ⟨w⟩ := hHconn a b
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact (hlift_edge _ _ h).trans ih
    have hto_old : ∀ r : V' × Fin 2, ∃ a : Fin n × Fin 2, H'.Reachable r (Sum.inl a.1, a.2) := by
      intro ⟨s, l⟩; cases s with
      | inl u => exact ⟨(u, l), SimpleGraph.Reachable.refl _⟩
      | inr k =>
        obtain ⟨P, hP, hkP⟩ := hcovp (k, l)
        obtain ⟨kp, lp, hcp, hpP⟩ := hhasp P hP
        exact ⟨(owner kp, lp), (hpath_reach P hP (k, l) (kp, lp) hkP hpP).trans (hport kp lp hcp).symm.reachable⟩
    have : Nonempty (V' × Fin 2) := ⟨(Sum.inr 0, 0)⟩
    refine ⟨fun p q => ?_⟩
    obtain ⟨a, ha⟩ := hto_old p; obtain ⟨b, hb⟩ := hto_old q
    exact ha.trans ((hlift_old a b).trans hb.symm)
  have hconn₁' : H₁'.Connected := by
    refine lift_c4_conn H₁ H₁' g1 true (c4CanonPaths1 idx) hconn₁
      (fun u l₁ v l₂ h hne => ⟨h, hne⟩)
      (fun k l hc => ⟨rfl, by fin_cases k <;> simp [attach, owner], hc⟩)
      (fun _ _ h => h)
      (fun l h => ⟨(hport_e1 l).mp h, by rw [hport_pair 1 l]; simpa using (hport_e1 l).mp h⟩)
      (fun l h => ⟨(hport_e2 l).mp h, by rw [hport_pair 3 l]; simpa using (hport_e2 l).mp h⟩)
      (c4P1_ch idx) (c4P1_hasp idx) (c4P1_cov idx) (c4P1_p1 idx) (c4P1_p2 idx)
  have hconn₂' : H₂'.Connected := by
    refine lift_c4_conn H₂ H₂' g2 false (c4CanonPaths2 idx) hconn₂
      (fun u l₁ v l₂ h hne => ⟨h, hne⟩)
      (fun k l hc => ⟨rfl, by fin_cases k <;> simp [attach, owner], hc⟩)
      (fun _ _ h => h)
      (fun l h => by
        have hf : c4CanonPort idx 0 l = false :=
          Bool.eq_false_iff.mpr fun ht => hdisj _ _ ⟨(hport_e1 l).mpr ht, h⟩
        exact ⟨hf, by rw [hport_pair 1 l]; simpa using hf⟩)
      (fun l h => by
        have hf : c4CanonPort idx 2 l = false :=
          Bool.eq_false_iff.mpr fun ht => hdisj _ _ ⟨(hport_e2 l).mpr ht, h⟩
        exact ⟨hf, by rw [hport_pair 3 l]; simpa using hf⟩)
      (c4P2_ch idx) (c4P2_hasp idx) (c4P2_cov idx) (c4P2_p1 idx) (c4P2_p2 idx)
  refine hasHamiltonDecomposition_of_two_factors (G' □ (⊤ : SimpleGraph (Fin 2))) H₁' H₂'
    (by simp [V']; omega) ?_ ?_ ?_ ?_ ?_ ?_ hconn₁' hconn₂'
  · intro ⟨a, l₁⟩ ⟨b, l₂⟩ h
    cases a <;> cases b <;> dsimp [H₁'] at h
    · rcases hle₁ h.1 with ⟨ha, hl⟩ | ⟨hl, hv⟩
      · exact Or.inl ⟨⟨ha, h.2 hl⟩, hl⟩
      · exact Or.inr ⟨hl, congrArg Sum.inl hv⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact (hP_inr _ _ _ _).mpr (hg1_sub _ _ h)
  · intro ⟨a, l₁⟩ ⟨b, l₂⟩ h
    cases a <;> cases b <;> dsimp [H₂'] at h
    · rcases hle₂ h.1 with ⟨ha, hl⟩ | ⟨hl, hv⟩
      · exact Or.inl ⟨⟨ha, h.2 hl⟩, hl⟩
      · exact Or.inr ⟨hl, congrArg Sum.inl hv⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact Or.inl ⟨h.2.1, h.1⟩
    · exact (hP_inr _ _ _ _).mpr (by dsimp [g2, c4CanonH2] at h; exact (Bool.and_eq_true _ _ |>.mp h).1)
  · rintro ⟨a, l₁⟩ ⟨b, l₂⟩ ⟨h1, h2⟩
    cases a <;> cases b <;> dsimp [H₁', H₂'] at h1 h2
    · exact hdisj _ _ ⟨h1.1, h2.1⟩
    · rw [h1.2.2] at h2; cases h2.2.2
    · rw [h1.2.2] at h2; cases h2.2.2
    · simp [g2, c4CanonH2, g1, h1] at h2
  · intro ⟨a, l₁⟩ ⟨b, l₂⟩ hp
    cases a with
    | inl u => cases b with
      | inl v =>
        rcases hp with ⟨⟨ha, hne1, hne2⟩, hl⟩ | ⟨hl, hv⟩
        · rcases hcov (u, l₁) (v, l₂) (Or.inl ⟨ha, hl⟩) with h1 | h2
          · exact Or.inl ⟨h1, fun _ => ⟨hne1, hne2⟩⟩
          · exact Or.inr ⟨h2, fun _ => ⟨hne1, hne2⟩⟩
        · rcases hcov (u, l₁) (v, l₂) (Or.inr ⟨hl, Sum.inl.inj hv⟩) with h1 | h2
          · exact Or.inl ⟨h1, fun h => absurd h hl⟩
          · exact Or.inr ⟨h2, fun h => absurd h hl⟩
      | inr k =>
        rcases hp with ⟨ha, hl⟩ | ⟨_, hv⟩
        · cases hc : c4CanonPort idx k l₁
          · exact Or.inr ⟨hl, ha, hc⟩
          · exact Or.inl ⟨hl, ha, hc⟩
        · cases hv
    | inr j => cases b with
      | inl u =>
        rcases hp with ⟨ha, hl⟩ | ⟨_, hv⟩
        · cases hc : c4CanonPort idx j l₁
          · exact Or.inr ⟨hl, ha, hc⟩
          · exact Or.inl ⟨hl, ha, hc⟩
        · cases hv
      | inr k =>
        have hp4 := (hP_inr j k l₁ l₂).mp hp
        cases hg : g1 (j, l₁) (k, l₂)
        · exact Or.inr (by
            change c4CanonH2 idx (j, l₁) (k, l₂) = true
            have hg' : c4CanonH1 idx (j, l₁) (k, l₂) = false := hg
            simp [c4CanonH2, hp4, hg'])
        · exact Or.inl hg
  · intro ⟨a, l⟩; cases a with
    | inl u => exact (hdeg_inl u l).1
    | inr k => exact (hdeg_inr k l).1
  · intro ⟨a, l⟩; cases a with
    | inl u => exact (hdeg_inl u l).2
    | inr k => exact (hdeg_inr k l).2

private def c4ExpandedGraphIso {V : Type} {n : ℕ}
    (G : SimpleGraph V) (G₀ : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n)
    (e : (Fin n ⊕ Fin 4) ≃ V)
    (hadj : ∀ a b, G.Adj (e a) (e b) ↔ match a, b with
      | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)
      | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
      | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
      | Sum.inr j, Sum.inr k =>
          let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
          f j k ∨ f k j)
    (swapE : Bool) :
    ((c4ExpandedGraph G₀ (cond swapE u₂ u₁) (cond swapE v₂ v₁)
        (cond swapE u₁ u₂) (cond swapE v₁ v₂)) □ (⊤ : SimpleGraph (Fin 2))) ≃g
      (G □ (⊤ : SimpleGraph (Fin 2))) := by
  let kEq : Equiv.Perm (Fin 4) := cond swapE c4Swap4 (Equiv.refl _)
  let π : (Fin n ⊕ Fin 4) ≃ V := (Equiv.sumCongr (Equiv.refl (Fin n)) kEq).trans e
  refine
    { toEquiv := Equiv.prodCongr π (Equiv.refl (Fin 2))
      map_rel_iff' := by
        rintro ⟨p, l₁⟩ ⟨q, l₂⟩
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          SimpleGraph.boxProd_adj, SimpleGraph.top_adj, π, Equiv.trans_apply,
          Equiv.sumCongr_apply, hadj, e.injective.eq_iff]
        refine or_congr (and_congr_left' ?_) (and_congr_right' ?_)
        · cases p with
          | inl u => cases q with
            | inl v =>
              cases swapE
              · exact Iff.rfl
              · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩
            | inr k =>
              cases swapE
              · exact Iff.rfl
              · change ((u = u₁ ∧ c4Swap4 k = 0) ∨ (u = v₁ ∧ c4Swap4 k = 1) ∨
                    (u = u₂ ∧ c4Swap4 k = 2) ∨ (u = v₂ ∧ c4Swap4 k = 3)) ↔
                    ((u = u₂ ∧ k = 0) ∨ (u = v₂ ∧ k = 1) ∨ (u = u₁ ∧ k = 2) ∨ (u = v₁ ∧ k = 3))
                fin_cases k <;> simp [c4Swap4_eval]
          | inr j => cases q with
            | inl u =>
              cases swapE
              · exact Iff.rfl
              · change ((u = u₁ ∧ c4Swap4 j = 0) ∨ (u = v₁ ∧ c4Swap4 j = 1) ∨
                    (u = u₂ ∧ c4Swap4 j = 2) ∨ (u = v₂ ∧ c4Swap4 j = 3)) ↔
                    ((u = u₂ ∧ j = 0) ∨ (u = v₂ ∧ j = 1) ∨ (u = u₁ ∧ j = 2) ∨ (u = v₁ ∧ j = 3))
                fin_cases j <;> simp [c4Swap4_eval]
            | inr k =>
              cases swapE
              · exact (adj4Bool_iff j k).symm
              · exact (adj4Bool_iff (c4Swap4 j) (c4Swap4 k)).symm.trans (by rw [c4Swap4_adj]; rfl)
        · exact (Equiv.sumCongr (Equiv.refl (Fin n)) kEq).injective.eq_iff }

private lemma c4_solve_sym {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (G₀ : SimpleGraph (Fin n))
    (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h22 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂)
    (hadj : ∀ a b, G.Adj (e a) (e b) ↔ match a, b with
      | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)
      | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
      | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
      | Sum.inr j, Sum.inr k =>
          let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
          f j k ∨ f k j)
    (A0 B0 : SimpleGraph (Fin n × Fin 2)) [DecidableRel A0.Adj] [DecidableRel B0.Adj]
    (hA0le : A0 ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)))
    (hB0le : B0 ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)))
    (hA0B0d : ∀ p q, ¬ (A0.Adj p q ∧ B0.Adj p q))
    (hA0B0c : ∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q → A0.Adj p q ∨ B0.Adj p q)
    (hA0reg : ∀ p, (Finset.univ.filter (A0.Adj p)).card = 2)
    (hB0reg : ∀ p, (Finset.univ.filter (B0.Adj p)).card = 2)
    (hA0conn : A0.Connected) (hB0conn : B0.Connected)
    (swapE swapL : Bool) (idx : Fin 4)
    (hpe1 : ∀ l : Fin 2, A0.Adj (cond swapE u₂ u₁, cond swapL (1 - l) l)
        (cond swapE v₂ v₁, cond swapL (1 - l) l) ↔ c4CanonPort idx 0 l = true)
    (hpe2 : ∀ l : Fin 2, A0.Adj (cond swapE u₁ u₂, cond swapL (1 - l) l)
        (cond swapE v₁ v₂, cond swapL (1 - l) l) ↔ c4CanonPort idx 2 l = true) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let lEq : Equiv.Perm (Fin 2) := cond swapL flipFin2 (Equiv.refl _)
  let φL : (Fin n × Fin 2) ≃ (Fin n × Fin 2) := Equiv.prodCongr (Equiv.refl (Fin n)) lEq
  let A := A0.comap φL
  let B := B0.comap φL
  have hφL_P : ∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj (φL p) (φL q) ↔
      (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q := fun p q => by
    simp [φL, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, lEq.injective.eq_iff]
  have hAle : A ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)) := fun p q h => (hφL_P p q).mp (hA0le h)
  have hBle : B ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)) := fun p q h => (hφL_P p q).mp (hB0le h)
  have hABd : ∀ p q, ¬ (A.Adj p q ∧ B.Adj p q) := fun p q h => hA0B0d (φL p) (φL q) h
  have hABc : ∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q → A.Adj p q ∨ B.Adj p q :=
    fun p q h => hA0B0c (φL p) (φL q) ((hφL_P p q).mpr h)
  have hAreg : ∀ p, (Finset.univ.filter (A.Adj p)).card = 2 := fun p => by
    have heq : (Finset.univ.filter (A.Adj p)).image φL = Finset.univ.filter (A0.Adj (φL p)) := by
      ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A, SimpleGraph.comap_adj]
      exact ⟨fun ⟨r, hr, hreq⟩ => hreq ▸ hr, fun hq => ⟨φL.symm q, by simpa using hq, φL.apply_symm_apply q⟩⟩
    have := Finset.card_image_of_injective (Finset.univ.filter (A.Adj p)) φL.injective
    rw [heq, card_filter_eq_of_dec Finset.univ _ _ _, hA0reg] at this; exact this.symm
  have hBreg : ∀ p, (Finset.univ.filter (B.Adj p)).card = 2 := fun p => by
    have heq : (Finset.univ.filter (B.Adj p)).image φL = Finset.univ.filter (B0.Adj (φL p)) := by
      ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, B, SimpleGraph.comap_adj]
      exact ⟨fun ⟨r, hr, hreq⟩ => hreq ▸ hr, fun hq => ⟨φL.symm q, by simpa using hq, φL.apply_symm_apply q⟩⟩
    have := Finset.card_image_of_injective (Finset.univ.filter (B.Adj p)) φL.injective
    rw [heq, card_filter_eq_of_dec Finset.univ _ _ _, hB0reg] at this; exact this.symm
  have : Nonempty (Fin n × Fin 2) := ⟨(u₁, 0)⟩
  have hAconn : A.Connected := by
    refine ⟨fun p q => ?_⟩
    obtain ⟨w⟩ := hA0conn (φL p) (φL q)
    have hmap : ∀ {r s : Fin n × Fin 2}, A0.Walk r s → A.Reachable (φL.symm r) (φL.symm s) := by
      intro r s w0; induction w0 with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u' v' _ hadj _ ih =>
        have h1 : A.Adj (φL.symm u') (φL.symm v') := by simp [A, hadj]
        exact h1.reachable.trans ih
    simpa using hmap w
  have hBconn : B.Connected := by
    refine ⟨fun p q => ?_⟩
    obtain ⟨w⟩ := hB0conn (φL p) (φL q)
    have hmap : ∀ {r s : Fin n × Fin 2}, B0.Walk r s → B.Reachable (φL.symm r) (φL.symm s) := by
      intro r s w0; induction w0 with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u' v' _ hadj _ ih =>
        have h1 : B.Adj (φL.symm u') (φL.symm v') := by simp [B, hadj]
        exact h1.reachable.trans ih
    simpa using hmap w
  have hlEq_eq : ∀ l : Fin 2, lEq l = cond swapL (1 - l) l := fun l => by
    cases swapL <;> rfl
  have hpe1' : ∀ l : Fin 2, A.Adj (cond swapE u₂ u₁, l) (cond swapE v₂ v₁, l) ↔ c4CanonPort idx 0 l = true := fun l => by
    change A0.Adj (cond swapE u₂ u₁, lEq l) (cond swapE v₂ v₁, lEq l) ↔ _
    rw [hlEq_eq l]; exact hpe1 l
  have hpe2' : ∀ l : Fin 2, A.Adj (cond swapE u₁ u₂, l) (cond swapE v₁ v₂, l) ↔ c4CanonPort idx 2 l = true := fun l => by
    change A0.Adj (cond swapE u₁ u₂, lEq l) (cond swapE v₁ v₂, lEq l) ↔ _
    rw [hlEq_eq l]; exact hpe2 l
  have hcanon := c4_expansion_canonical G₀
    (cond swapE u₂ u₁) (cond swapE v₂ v₁) (cond swapE u₁ u₂) (cond swapE v₁ v₂)
    (by cases swapE <;> simp [h12, h12.symm])
    (by cases swapE <;> simp [h13, h22.symm])
    (by cases swapE <;> simp [h22, h13.symm])
    (by cases swapE <;> simp [h23, h23.symm])
    (by cases swapE <;> simp [he₁, he₂])
    (by cases swapE <;> simp [he₁, he₂])
    A B hAle hBle hABd hABc hAreg hBreg hAconn hBconn idx hpe1' hpe2'
  exact hasHamiltonDecomposition_of_iso (c4ExpandedGraphIso G G₀ u₁ v₁ u₂ v₂ e hadj swapE) hcanon

/-- Unconditional Non-Monochromatic `C₄`-Expansion Preservation Theorem: if `G₀ □ K₂` has a
Hamilton decomposition `(a, b)` in which the two disjoint edges `u₁v₁, u₂v₂` are not all four
in `a.edges` and not all four in `b.edges` (covering all 14 non-monochromatic color pairs),
then the `C₄`-expansion `G` of `G₀` along `u₁v₁, u₂v₂` admits a prism Hamilton decomposition. -/
private lemma c4_expansion_nonmono_preserves_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (G₀ : SimpleGraph (Fin n))
    (hc₀ : IsKVertexConnected G₀ 3)
    (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h22 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂)
    (hadj : ∀ a b, G.Adj (e a) (e b) ↔ match a, b with
      | Sum.inl u, Sum.inl v => G₀.Adj u v ∧ s(u, v) ≠ s(u₁, v₁) ∧ s(u, v) ≠ s(u₂, v₂)
      | Sum.inl u, Sum.inr k => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
      | Sum.inr k, Sum.inl u => (u = u₁ ∧ k = 0) ∨ (u = v₁ ∧ k = 1) ∨ (u = u₂ ∧ k = 2) ∨ (u = v₂ ∧ k = 3)
      | Sum.inr j, Sum.inr k =>
          let f (p q : Fin 4) : Prop := (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (p = 3 ∧ (q = 1 ∨ q = 2))
          f j k ∨ f k j)
    (x y : Fin n × Fin 2)
    (a : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
    (b : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk y y)
    (ha : a.IsHamiltonianCycle) (hb : b.IsHamiltonianCycle)
    (hab : ∀ ed ∈ (G₀ □ (⊤ : SimpleGraph (Fin 2))).edgeSet, ed ∈ a.edges ↔ ed ∉ b.edges)
    (hnonmono : ¬ ((s((u₁, 0), (v₁, 0)) ∈ a.edges ∧ s((u₁, 1), (v₁, 1)) ∈ a.edges ∧
                    s((u₂, 0), (v₂, 0)) ∈ a.edges ∧ s((u₂, 1), (v₂, 1)) ∈ a.edges) ∨
                   (s((u₁, 0), (v₁, 0)) ∈ b.edges ∧ s((u₁, 1), (v₁, 1)) ∈ b.edges ∧
                    s((u₂, 0), (v₂, 0)) ∈ b.edges ∧ s((u₂, 1), (v₂, 1)) ∈ b.edges))) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  have hn4 : 4 ≤ n := by have := hc₀.1; simp at this; omega
  have hcard : 3 ≤ Fintype.card (Fin n × Fin 2) := by simp; omega
  let H₁ := walkGraph a
  let H₂ := walkGraph b
  have hle₁ : H₁ ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)) := fun u v h => a.adj_of_mem_edges h
  have hle₂ : H₂ ≤ G₀ □ (⊤ : SimpleGraph (Fin 2)) := fun u v h => b.adj_of_mem_edges h
  have hdisj : ∀ p q, ¬ (H₁.Adj p q ∧ H₂.Adj p q) := fun p q ⟨h1, h2⟩ =>
    ((hab s(p, q) (a.edges_subset_edgeSet h1)).mp h1) h2
  have hcov : ∀ p q, (G₀ □ (⊤ : SimpleGraph (Fin 2))).Adj p q → H₁.Adj p q ∨ H₂.Adj p q := by
    intro p q hp; by_cases h1 : s(p, q) ∈ a.edges
    · exact Or.inl h1
    · right; by_contra h2; exact h1 ((hab s(p, q) hp).mpr h2)
  have hreg₁ : ∀ p, (Finset.univ.filter (H₁.Adj p)).card = 2 := fun p => by
    have hset : Finset.univ.filter (H₁.Adj p) = H₁.neighborFinset p := by ext q; simp
    rw [hset, H₁.card_neighborFinset_eq_degree, walkGraph_regular_of_ham a hcard ha p]
  have hreg₂ : ∀ p, (Finset.univ.filter (H₂.Adj p)).card = 2 := fun p => by
    have hset : Finset.univ.filter (H₂.Adj p) = H₂.neighborFinset p := by ext q; simp
    rw [hset, H₂.card_neighborFinset_eq_degree, walkGraph_regular_of_ham b hcard hb p]
  have hconn₁ : H₁.Connected := walkGraph_connected_of_ham a ha
  have hconn₂ : H₂.Connected := walkGraph_connected_of_ham b hb
  let go1 := c4_solve_sym G G₀ u₁ v₁ u₂ v₂ e h12 h13 h22 h23 he₁ he₂ hadj
    H₁ H₂ hle₁ hle₂ hdisj hcov hreg₁ hreg₂ hconn₁ hconn₂
  let go2 := c4_solve_sym G G₀ u₁ v₁ u₂ v₂ e h12 h13 h22 h23 he₁ he₂ hadj
    H₂ H₁ hle₂ hle₁ (fun p q ⟨h2, h1⟩ => hdisj p q ⟨h1, h2⟩)
    (fun p q h => (hcov p q h).symm) hreg₂ hreg₁ hconn₂ hconn₁
  -- Dispatch all 14 non-monochromatic 4-bit cases!
  have hnot_all_H1 : ¬ (H₁.Adj (u₁, 0) (v₁, 0) ∧ H₁.Adj (u₁, 1) (v₁, 1) ∧
                        H₁.Adj (u₂, 0) (v₂, 0) ∧ H₁.Adj (u₂, 1) (v₂, 1)) := fun h => hnonmono (Or.inl h)
  have hnot_all_H2 : ¬ (¬ H₁.Adj (u₁, 0) (v₁, 0) ∧ ¬ H₁.Adj (u₁, 1) (v₁, 1) ∧
                        ¬ H₁.Adj (u₂, 0) (v₂, 0) ∧ ¬ H₁.Adj (u₂, 1) (v₂, 1)) := by
    rintro ⟨h10, h11, h20, h21⟩
    exact hnonmono (Or.inr
      ⟨(hcov (u₁, 0) (v₁, 0) (Or.inl ⟨he₁, rfl⟩)).resolve_left h10,
       (hcov (u₁, 1) (v₁, 1) (Or.inl ⟨he₁, rfl⟩)).resolve_left h11,
       (hcov (u₂, 0) (v₂, 0) (Or.inl ⟨he₂, rfl⟩)).resolve_left h20,
       (hcov (u₂, 1) (v₂, 1) (Or.inl ⟨he₂, rfl⟩)).resolve_left h21⟩)
  have hH2_e1 : ∀ l : Fin 2, H₂.Adj (u₁, l) (v₁, l) ↔ ¬ H₁.Adj (u₁, l) (v₁, l) := fun l =>
    ⟨fun h2 h1 => hdisj _ _ ⟨h1, h2⟩, fun h1 => (hcov (u₁, l) (v₁, l) (Or.inl ⟨he₁, rfl⟩)).resolve_left h1⟩
  have hH2_e2 : ∀ l : Fin 2, H₂.Adj (u₂, l) (v₂, l) ↔ ¬ H₁.Adj (u₂, l) (v₂, l) := fun l =>
    ⟨fun h2 h1 => hdisj _ _ ⟨h1, h2⟩, fun h1 => (hcov (u₂, l) (v₂, l) (Or.inl ⟨he₂, rfl⟩)).resolve_left h1⟩
  by_cases b10 : H₁.Adj (u₁, 0) (v₁, 0) <;>
  by_cases b11 : H₁.Adj (u₁, 1) (v₁, 1) <;>
  by_cases b20 : H₁.Adj (u₂, 0) (v₂, 0) <;>
  by_cases b21 : H₁.Adj (u₂, 1) (v₂, 1)
  · exact absurd ⟨b10, b11, b20, b21⟩ hnot_all_H1
  · exact go1 false false 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go1 false true 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go1 false false 0
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go1 true false 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
  · exact go1 false false 2
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go1 false false 3
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go2 true true 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e2, b20, b21])
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e1, b10, b11])
  · exact go1 true true 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
  · exact go1 false true 3
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go1 false true 2
      (fun l => by fin_cases l <;> simp [c4CanonPort, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, b20, b21])
  · exact go2 true false 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e2, b20, b21])
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e1, b10, b11])
  · exact go2 false false 0
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e1, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e2, b20, b21])
  · exact go2 false true 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e1, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e2, b20, b21])
  · exact go2 false false 1
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e1, b10, b11])
      (fun l => by fin_cases l <;> simp [c4CanonPort, hH2_e2, b20, b21])
  · exact absurd ⟨b10, b11, b20, b21⟩ hnot_all_H2

-- ============================================================================
-- Part 6: Strong Induction on |V| and Main Reduction Theorem
-- ============================================================================

private lemma barnette_prism_decomp (h1 : H1) (h2 : H2) :
    ∀ (N : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = N →
      IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → G.Colorable 2 →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ hcard hc hr hp hbip
    have hpos : 0 < Fintype.card V := by have := hc.1; omega
    by_cases hlt : Fintype.card V < 12
    · exact small_bip_cubic_prism_decomp G hpos hr hbip hlt
    · have hge12 : 12 ≤ Fintype.card V := by omega
      obtain ⟨n, G₀, inst₀, hnlt, hc₀, hr₀, hp₀, hbip₀, hstep⟩ := h1 V G hc hr hp hbip hge12
      let : DecidableRel G₀.Adj := inst₀
      have hdec₀ : HasHamiltonDecomposition (G₀ □ (⊤ : SimpleGraph (Fin 2))) :=
        ih n (by omega) (Fin n) G₀ (Fintype.card_fin n) hc₀ hr₀ hp₀ hbip₀
      rcases hstep with
        ⟨x, y₁, y₂, y₃, e, hy12, hy13, hy23, hx1, hx2, hx3, hadj⟩ |
        ⟨u₁, v₁, u₂, v₂, e, h12, h13, h22, h23, he₁, he₂, hadj⟩
      · exact cube_expansion_preserves_decomp G G₀ hc₀ hr₀ hdec₀ x y₁ y₂ y₃ e
          hy12 hy13 hy23 hx1 hx2 hx3 hadj
      · obtain ⟨x, y, a, b, ha, hb, hab⟩ := hdec₀
        by_cases hmono :
            (s((u₁, 0), (v₁, 0)) ∈ a.edges ∧ s((u₁, 1), (v₁, 1)) ∈ a.edges ∧
             s((u₂, 0), (v₂, 0)) ∈ a.edges ∧ s((u₂, 1), (v₂, 1)) ∈ a.edges) ∨
            (s((u₁, 0), (v₁, 0)) ∈ b.edges ∧ s((u₁, 1), (v₁, 1)) ∈ b.edges ∧
             s((u₂, 0), (v₂, 0)) ∈ b.edges ∧ s((u₂, 1), (v₂, 1)) ∈ b.edges)
        · exact h2 V G hc hr hp hbip hge12 n G₀ u₁ v₁ u₂ v₂ e hc₀ hr₀ hp₀ hbip₀
            h12 h13 h22 h23 he₁ he₂ hadj ⟨x, y, a, b, ha, hb, hab, hmono⟩
        · exact c4_expansion_nonmono_preserves_decomp G G₀ hc₀ u₁ v₁ u₂ v₂ e
            h12 h13 h22 h23 he₁ he₂ hadj x y a b ha hb hab hmono

theorem main : H1 → H2 →
    OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2.H1 := by
  intro h1 h2 V _ _ G _ hc hr hp _ _ hbip _
  exact barnette_prism_decomp h1 h2 (Fintype.card V) V G rfl hc hr hp hbip

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1
