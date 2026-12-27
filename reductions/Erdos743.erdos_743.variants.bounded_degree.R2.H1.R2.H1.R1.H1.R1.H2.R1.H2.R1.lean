import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The leaf replacement argument follows the bounded degree R3 reduction by @muhuuh.

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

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

/-- Pack the trees after removing one leaf edge from each tree in a growing subfamily.
The uncovered edges lie in a small set and satisfy the cut inequalities for reattaching leaves. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      S ⊆ Icc (n / 100 + 1) (n - n / (10000 * d)) →
      3 * n / 5 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
      (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
      ∑ k ∈ S, (k - 1) = G.edgeFinset.card →
      ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
        (∀ v, |(G.degree v : ℝ) - a * n| ≤ (101 / 10000 : ℝ) * n) →
        (∀ u v : Fin n, u ≠ v →
          |((univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)).card : ℝ) -
            a ^ 2 * n| ≤ (121 / 5000 : ℝ) * n) →
        ∃ (A : Finset (Fin n)) (J : Finset S) (leaf root : (j : J) → Fin j.val.val)
          (f : (k : S) → Fin k.val → Fin n),
          let U (k : S) := if hk : k ∈ J then
            (T k.val).deleteEdges {s(leaf ⟨k, hk⟩, root ⟨k, hk⟩)} else T k.val
          A.card ^ 2 ≤ n ∧ n ≤ (10 * J.card) ^ 2 ∧
          (∀ j : J, j.val.val ∈ Icc ((n + 7) / 8) (7 * n / 8)) ∧
          (∀ k, Function.Injective (f k)) ∧
          (∀ j : J,
            (∀ v, (T j.val.val).Adj (leaf j) v ↔ v = root j) ∧
            (∀ v, v ≠ leaf j → v ≠ root j → f j.val v ∉ A)) ∧
          (∀ k l : S, k ≠ l →
            Disjoint ((U k).map (f k)).edgeSet
              ((U l).map (f l)).edgeSet) ∧
          let C : SimpleGraph (Fin n) := ⨆ k : S, (U k).map (f k)
          ∃ R : SimpleGraph (Fin n), R = G \ C ∧ C ≤ G ∧
          (∀ u v, R.Adj u v → v ∈ A) ∧
          (∀ X : Finset (Fin n),
            (univ.filter fun j : J => f j.val (root j) ∈ X).card ≤ (univ.filter fun e => e ∈ R.edgeSet ∧ ∃ v ∈ X, v ∈ e).card)

/-- Assign distinct leftover edges to prescribed roots under the cut condition. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (R : SimpleGraph (Fin n)) (root : ι → Fin n),
    (∀ X : Finset (Fin n),
      (univ.filter fun j => root j ∈ X).card ≤ (univ.filter fun e => e ∈ R.edgeSet ∧ ∃ v ∈ X, v ∈ e).card) →
    ∃ y : ι → Fin n, (∀ j, R.Adj (root j) (y j)) ∧
      Function.Injective (fun j => s(root j, y j))

theorem main : H1 → H2 →
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨N, hN⟩ := h1 d hd
  refine ⟨max N 1, ?_⟩
  intro n hn G S T hS hmid hT hsum a ha ha' hdeg hcod
  have hn' : 0 < n := (le_max_right N 1).trans hn
  obtain ⟨A, J, leaf, root, f, _, _, _, hfi, hleaf, hdisj, hrest⟩ :=
    hN n ((le_max_left N 1).trans hn) G S T hS hmid hT hsum a ha ha' hdeg hcod
  let C : SimpleGraph (Fin n) := ⨆ k : S, (trimmed T J leaf root k).map (f k)
  obtain ⟨R, hR, hCG, hRA, hcut⟩ := hrest
  have hR' : R = G \ C := hR
  obtain ⟨y, hyR, hyinj⟩ := h2 n J R (fun j => f j.val (root j)) hcut
  let g (k : S) : Fin k.val → Fin n :=
    if hk : k ∈ J then Function.update (f k) (leaf ⟨k, hk⟩) (y ⟨k, hk⟩) else f k
  have hgi (k : S) : Function.Injective (g k) := by
    by_cases hk : k ∈ J
    · rw [show g k = Function.update (f k) (leaf ⟨k, hk⟩) (y ⟨k, hk⟩) from dif_pos hk]
      apply update_leaf_injective (hfi k)
      intro v hv heq
      let j : J := ⟨k, hk⟩
      change y j = f k v at heq
      by_cases hvroot : v = root j
      · subst v
        exact (hyR j).ne heq.symm
      · exact (hleaf j).2 v hv hvroot (heq ▸ hRA _ _ (hyR j))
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
          (f k) (y ⟨k, hk⟩) (hleaf ⟨k, hk⟩).1 h with h | h
      · exact Or.inl (by simpa only [trimmed, dif_pos hk] using h)
      · exact Or.inr ⟨⟨k, hk⟩, rfl, h⟩
    · rw [show g k = f k from dif_neg hk] at h
      exact Or.inl (by simpa only [trimmed, dif_neg hk] using h)
  have newEdge {j : J} {u v : Fin n} (h : s(u, v) = s(f j.val (root j), y j)) :
      (G \ C).Adj u v := by
    rw [← hR']
    apply (mem_edgeSet R).mp
    rw [h]
    exact (mem_edgeSet R).mpr (hyR j)
  let e (k : ℕ) : Fin k → Fin n := if hk : k ∈ S then g ⟨k, hk⟩ else fun _ => ⟨0, hn'⟩
  have he (k : S) : e k.val = g k := dif_pos k.prop
  refine ⟨e, ?_, ?_, ?_⟩
  · intro k hk
    rw [he ⟨k, hk⟩]
    exact hgi ⟨k, hk⟩
  · intro k hk l hl hkl
    rw [he ⟨k, hk⟩, he ⟨l, hl⟩, Set.disjoint_left]
    intro edge
    induction edge using Sym2.ind with
    | _ u v =>
      intro hₖ hₗ
      rcases edgeCases ⟨k, hk⟩ hₖ with hₖ | ⟨j, hj, hₖ⟩ <;>
        rcases edgeCases ⟨l, hl⟩ hₗ with hₗ | ⟨i, hi, hₗ⟩
      · exact Set.disjoint_left.mp
          (hdisj ⟨k, hk⟩ ⟨l, hl⟩ (fun h => hkl (congrArg Subtype.val h)))
          ((mem_edgeSet _).mpr hₖ) ((mem_edgeSet _).mpr hₗ)
      · exact (newEdge hₗ).2 (oldEdge ⟨k, hk⟩ hₖ)
      · exact (newEdge hₖ).2 (oldEdge ⟨l, hl⟩ hₗ)
      · have hji := hyinj (hₖ.symm.trans hₗ)
        exact hkl (congrArg Subtype.val (hj.symm.trans ((congrArg Subtype.val hji).trans hi)))
  · apply iSup_le
    intro k u v huv
    rw [he k] at huv
    rcases edgeCases k huv with h | ⟨j, _, h⟩
    · exact hCG (oldEdge k h)
    · exact (newEdge h).1

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
