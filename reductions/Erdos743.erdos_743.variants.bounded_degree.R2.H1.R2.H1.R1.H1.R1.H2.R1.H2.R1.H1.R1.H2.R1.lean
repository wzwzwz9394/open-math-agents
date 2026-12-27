import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-! Reduce exact tree packing to a forest packing and a matching of leaf edges. -/

-- Credit: @bigdegenenergy
-- The leaf replacement argument adapts the earlier reduction credited to @muhuuh.

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1 (packing_edges)

private abbrev trimmed {S : Finset ℕ} (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset S)
    (leaf root : (j : J) → Fin j.val.val) (k : S) : SimpleGraph (Fin k.val) :=
  if hk : k ∈ J then (T k.val).deleteEdges {s(leaf ⟨k, hk⟩, root ⟨k, hk⟩)} else T k.val

private lemma update_leaf_injective {k n : ℕ} {f : Fin k → Fin n}
    (hi : Function.Injective f) {leaf : Fin k} {y : Fin n}
    (hy : ∀ v, v ≠ leaf → y ≠ f v) :
    Function.Injective (Function.update f leaf y) := by
  intro v w heq
  by_cases hv : v = leaf
  · subst v
    by_contra hw
    exact hy w (Ne.symm hw) (by simpa [Function.update_of_ne (Ne.symm hw)] using heq)
  · by_cases hw : w = leaf
    · subst w
      exact (hy v hv (by simpa [Function.update_of_ne hv] using heq.symm)).elim
    · exact hi (by simpa [Function.update_of_ne hv, Function.update_of_ne hw] using heq)

private lemma leaf_edge_cases {k n : ℕ} (T : SimpleGraph (Fin k))
    (leaf root : Fin k) (f : Fin k → Fin n) (y : Fin n)
    (hleaf : ∀ w, T.Adj leaf w ↔ w = root) {u v : Fin n}
    (h : (T.map (Function.update f leaf y)).Adj u v) :
    ((T.deleteEdges {s(leaf, root)}).map f).Adj u v ∨ s(u, v) = s(f root, y) := by
  obtain ⟨huv, a, b, hab, rfl, rfl⟩ := h
  have hroot : root ≠ leaf := ((hleaf root).mpr rfl).ne.symm
  by_cases ha : a = leaf
  · subst a
    have hb := (hleaf b).mp hab
    subst b
    right
    rw [Function.update_self, Function.update_of_ne hroot, Sym2.eq_swap]
  · by_cases hb : b = leaf
    · subst b
      have ha' := (hleaf a).mp hab.symm
      subst a
      right
      rw [Function.update_self, Function.update_of_ne hroot]
    · left
      rw [Function.update_of_ne ha, Function.update_of_ne hb] at huv ⊢
      refine ⟨huv, a, b, (deleteEdges_adj).mpr ⟨hab, ?_⟩, rfl, rfl⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      exact fun h => h.elim (fun h => ha h.1) (fun h => hb h.2)

private noncomputable def choices {n : ℕ} (R : SimpleGraph (Fin n)) (r : Fin n)
    (available : Fin n → Prop) : Finset (Sym2 (Fin n)) :=
  (univ.filter (fun y => R.Adj r y ∧ available y)).image (fun y => s(r, y))

/-- Pack the forest cores, leaving one edge per middle-band tree for a matching. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      S ⊆ Icc (n / 100 + 1) (n - n / (10000 * d)) →
      59 * n / 100 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
      (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
      ∑ k ∈ S, (k - 1) = G.edgeFinset.card →
      ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
        (∀ v, |(G.degree v : ℝ) - a * n| ≤ (102 / 10000 : ℝ) * n) →
        (∀ u v : Fin n, u ≠ v →
          |((univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card : ℝ) -
            a ^ 2 * n| ≤ (122 / 5000 : ℝ) * n) →
        ∃ (J : Finset S) (leaf root : (j : J) → Fin j.val.val)
          (f : (k : S) → Fin k.val → Fin n),
          (∀ k : S, k ∈ J ↔ k.val ∈ Icc ((n + 7) / 8) (7 * n / 8)) ∧
          (∀ k, Function.Injective (f k)) ∧
          (∀ j w, (T j.val.val).Adj (leaf j) w ↔ w = root j) ∧
          (∀ k l : S, k ≠ l →
            Disjoint ((trimmed T J leaf root k).map (f k)).edgeSet
              ((trimmed T J leaf root l).map (f l)).edgeSet) ∧
          let C : SimpleGraph (Fin n) := ⨆ k : S, (trimmed T J leaf root k).map (f k)
          C ≤ G ∧
          ∀ X : Finset J, X.card ≤ (X.biUnion (fun j =>
            choices (G \ C) (f j.val (root j))
              (fun y => ∀ v, v ≠ leaf j → y ≠ f j.val v))).card

/-- A matching assigns eligible residual edges to the removed leaves. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (R : SimpleGraph (Fin n))
    (r : ι → Fin n) (available : ι → Fin n → Prop),
    (∀ X : Finset ι, X.card ≤ (X.biUnion (fun j => choices R (r j) (available j))).card) →
    ∃ y : ι → Fin n, (∀ j, R.Adj (r j) (y j) ∧ available j (y j)) ∧
      Function.Injective (fun j => s(r j, y j))

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨N, hN⟩ := h1 d hd
  refine ⟨max N 1, ?_⟩
  intro n hn G S T hS hmid hT hsum a ha ha' hdeg hcod
  have hn' : 0 < n := (le_max_right N 1).trans hn
  obtain ⟨J, leaf, root, f, _, hfi, hleaf, hdisj, hCG, hcut⟩ :=
    hN n ((le_max_left N 1).trans hn) G S T hS hmid hT hsum a ha ha' hdeg hcod
  let C : SimpleGraph (Fin n) := ⨆ k : S, (trimmed T J leaf root k).map (f k)
  obtain ⟨y, hyR, hyinj⟩ := h2 n J (G \ C) (fun j => f j.val (root j))
    (fun j y => ∀ v, v ≠ leaf j → y ≠ f j.val v) hcut
  let g (k : S) : Fin k.val → Fin n :=
    if hk : k ∈ J then Function.update (f k) (leaf ⟨k, hk⟩) (y ⟨k, hk⟩) else f k
  have hgi (k : S) : Function.Injective (g k) := by
    by_cases hk : k ∈ J
    · rw [show g k = Function.update (f k) (leaf ⟨k, hk⟩) (y ⟨k, hk⟩) from dif_pos hk]
      exact update_leaf_injective (hfi k) (hyR ⟨k, hk⟩).2
    · rw [show g k = f k from dif_neg hk]
      exact hfi k
  have oldEdge (k : S) {u v : Fin n}
      (h : ((trimmed T J leaf root k).map (f k)).Adj u v) : C.Adj u v :=
    iSup_adj.mpr ⟨k, h⟩
  have edgeCases (k : S) {u v : Fin n} (h : ((T k.val).map (g k)).Adj u v) :
      ((trimmed T J leaf root k).map (f k)).Adj u v ∨
        ∃ j : J, j.val = k ∧ s(u, v) = s(f j.val (root j), y j) := by
    by_cases hk : k ∈ J
    · rw [show g k = Function.update (f k) (leaf ⟨k, hk⟩) (y ⟨k, hk⟩) from dif_pos hk] at h
      rcases leaf_edge_cases (T k.val) (leaf ⟨k, hk⟩) (root ⟨k, hk⟩)
          (f k) (y ⟨k, hk⟩) (hleaf ⟨k, hk⟩) h with h | h
      · exact Or.inl (by simpa only [trimmed, dif_pos hk] using h)
      · exact Or.inr ⟨⟨k, hk⟩, rfl, h⟩
    · rw [show g k = f k from dif_neg hk] at h
      exact Or.inl (by simpa only [trimmed, dif_neg hk] using h)
  have newEdge {j : J} {u v : Fin n} (h : s(u, v) = s(f j.val (root j), y j)) :
      (G \ C).Adj u v := by
    apply (mem_edgeSet (G \ C)).mp
    rw [h]
    exact (mem_edgeSet (G \ C)).mpr (hyR j).1
  have hgdisj (k l : S) (hkl : k ≠ l) :
      Disjoint ((T k).map (g k)).edgeSet ((T l).map (g l)).edgeSet := by
    rw [Set.disjoint_left]
    intro edge
    induction edge using Sym2.ind with
    | _ u v =>
      intro hk hl
      rcases edgeCases k hk with hk | ⟨j, hj, hk⟩ <;>
        rcases edgeCases l hl with hl | ⟨i, hi, hl⟩
      · exact Set.disjoint_left.mp (hdisj k l hkl)
          ((mem_edgeSet _).mpr hk) ((mem_edgeSet _).mpr hl)
      · exact (newEdge hl).2 (oldEdge k hk)
      · exact (newEdge hk).2 (oldEdge l hl)
      · have hji := hyinj (hk.symm.trans hl)
        exact hkl (hj.symm.trans ((congrArg Subtype.val hji).trans hi))
  let P : SimpleGraph (Fin n) := ⨆ k : S, (T k).map (g k)
  have hPG : P ≤ G := by
    apply iSup_le
    intro k u v huv
    rcases edgeCases k huv with h | ⟨j, _, h⟩
    · exact hCG (oldEdge k h)
    · exact (newEdge h).1
  let e (k : ℕ) : Fin k → Fin n :=
    if hk : k ∈ S then g ⟨k, hk⟩ else fun _ => ⟨0, hn'⟩
  have he (k : S) : e k.val = g k := dif_pos k.prop
  have heinj (k : ℕ) (hk : k ∈ S) : Function.Injective (e k) := by
    rw [he ⟨k, hk⟩]
    exact hgi ⟨k, hk⟩
  have hedisj (k : ℕ) (hk : k ∈ S) (l : ℕ) (hl : l ∈ S) (hkl : k ≠ l) :
      Disjoint ((T k).map (e k)).edgeSet ((T l).map (e l)).edgeSet := by
    rw [he ⟨k, hk⟩, he ⟨l, hl⟩]
    exact hgdisj ⟨k, hk⟩ ⟨l, hl⟩ (fun h => hkl (congrArg Subtype.val h))
  have hmaps : (⨆ k : S, (T k).map (e k)) = P :=
    iSup_congr fun k => congrArg (fun m => (T k).map m) (he k)
  have hPcount : P.edgeFinset.card = G.edgeFinset.card := by
    have hc := packing_edges heinj hedisj (fun k hk => (hT k hk).1)
    exact hmaps ▸ hc.trans hsum
  have hPe : P.edgeFinset = G.edgeFinset :=
    eq_of_subset_of_card_le (edgeFinset_mono hPG) hPcount.ge
  refine ⟨g, hgi, hgdisj, ?_⟩
  exact edgeFinset_inj.mp hPe

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
