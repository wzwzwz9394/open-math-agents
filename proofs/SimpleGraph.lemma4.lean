import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
Erdős, Fajtlowicz and Staton, Degree sequences in triangle-free graphs, Lemma 4.
Use a single bridge to an auxiliary bipartite graph. To compute the multiplicities
on the new vertices, count the degrees in the induced graph directly by transporting
the sum to the eight blocks. The degree ranges have multiplicities 3, 2, 3.

The original solution is credited to DarkWingMcQuack in PR 316. The block graph and the
bridge, and parts of the degree calculations, are from the previous LTS proofs.
-/

-- Source: https://doi.org/10.1016/0012-365X(91)90269-8
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7b9779916d729f27c2ed257cf93680d983a6faf1/proofs/SimpleGraph.lemma4.lean (via LTS Wiki)

open SimpleGraph Finset Fintype

namespace OMA

def blockGraph (n : ℕ) : SimpleGraph ((Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => (u.1 = v.1 ∧ u.2.rev ≤ v.2) ∨ (u.1 = 2 ∧ v.1 ≠ 2) ∨ (u.1 = 3 ∧ v.1 ≠ 3) ∨ (u.1 < 2 ∧ v.1 = 3)
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> exact id⟩

def lB (b : Fin 4) : ℕ := if b < 2 then 1 else 3
def rB (b : Fin 4) : ℕ := if b < 2 then 2 else if b = 2 then 1 else 3

lemma sdeg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) [Fintype (G.neighborSet x)] :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [← card_filter, ← card_neighborFinset_eq_degree]; congr 1; ext; simp

lemma deg (n : ℕ) [DecidableRel (blockGraph n).Adj] (x) [Fintype ((blockGraph n).neighborSet x)] : (blockGraph n).degree x =
    Sum.elim (fun p => lB p.1 * n + p.2 + 1) (fun p => rB p.1 * n + p.2 + 1) x := by
  rw [sdeg, sum_sum_type]
  rcases x with ⟨b, i⟩ | ⟨b, i⟩ <;> simp only [sum_prod_type] <;>
    have h (j : Fin n) : j.rev ≤ i ↔ i.rev ≤ j := Fin.rev_le_iff <;>
    fin_cases b <;> simp [Fin.sum_univ_four, blockGraph, lB, rB, h, filter_le_eq_Ici, Fin.card_Ici, Fin.val_rev] <;> omega

end OMA

open OMA

set_option maxHeartbeats 1300000 in
theorem OMA.solution : type_of% @SimpleGraph.lemma4 := by
  intro A _ _ G _ _ hG a
  classical
  let n := 2 * card A
  have hn : 0 < n := Nat.mul_pos two_pos (card_pos_iff.2 ⟨a⟩)
  let l : A ≃ ULift (Fin (card A)) := (equivFin A).trans Equiv.ulift.symm
  have := NeZero.of_pos hn
  let H := (G.comap l.symm).sum (blockGraph n) ⊔ edge (.inl (l a)) (.inr (.inl (0,0)))
  let i : G ↪g H := ⟨l.toEmbedding.trans .inl, by simp [H, edge_adj]⟩
  have hdeg (b) : H.degree (i b) = G.degree b + if b = a then 1 else 0 := by
    change H.degree (.inl (l b)) = _
    rw [← (Iso.comap l.symm G).symm.degree_eq b, sdeg, sdeg, sum_sum_type]
    by_cases hb : b = a <;> simp [H, edge_adj, hb]
  refine ⟨_, inferInstance, H, inferInstance, i, ?_, by simp [hdeg], fun b hb => by simp [hdeg, hb], ?_⟩
  · intro s hs
    obtain ⟨x | x | x, y | y | y, z | z | z, p, q, r, -⟩ := is3Clique_iff.mp hs
    all_goals simp [H, edge_adj, blockGraph] at p q r
    · exact hG _ (is3Clique_triple_iff.2 ⟨p, q, r⟩)
    all_goals grind [SimpleGraph.irrefl]
  · intro K
    let g : blockGraph n ↪g H := ⟨.inr, by simp [H, edge_adj]⟩
    have hr : Set.compl (Set.range i) = Set.range g := by
      rw [show Set.range i = Set.range Sum.inl from l.surjective.range_comp _]
      exact Set.isCompl_range_inl_range_inr.compl_eq
    let f : blockGraph n ≃g K := by unfold K; rw [hr]; exact g.isoInduceRange
    let ds := degreeSequence K
    have hc (d : ℕ) : ds.count d =
        (if n < d ∧ d ≤ n + n then 3 else 0) + (if 2 * n < d ∧ d ≤ 2 * n + n then 2 else 0) +
        (if 3 * n < d ∧ d ≤ 3 * n + n then 3 else 0) := by
      have h (c : ℕ) : (∑ i : Fin n, if c + (i : ℕ) + 1 = d then 1 else 0) =
          if c < d ∧ d ≤ c + n then 1 else 0 := by
        rw [sum_ite_eq_ite_exists _ fun i j hi hj => Fin.ext (by omega)]
        congr 1; exact propext ⟨fun ⟨i, hi⟩ => by have := i.isLt; omega,
          fun h => ⟨⟨d - c - 1, by omega⟩, by dsimp; omega⟩⟩
      have he : ds.count d = countDegreeK K d := by
        simp [ds, degreeSequence, ← Multiset.coe_count, Multiset.count_map,
          countDegreeK, ← filter_val, card_val, eq_comm]
      rw [he, countDegreeK, card_filter, ← Fintype.sum_equiv f.toEquiv
        (fun x => if (blockGraph n).degree x = d then 1 else 0) _ (fun x => by rw [← f.degree_eq x]; congr),
        sum_sum_type]
      simp only [sum_prod_type, deg, Sum.elim_inl, Sum.elim_inr, h]
      simp only [Fin.sum_univ_four, lB, rB]
      norm_num
      split_ifs <;> omega
    refine ⟨?_, ?_⟩
    · have hd : ds.count (n+1) = 3 := by rw [hc]; split_ifs <;> omega
      have hM : (ds.map fun x => ds.count x).max? = some 3 := by
        refine List.max?_eq_some_iff.mpr
          ⟨List.mem_map.mpr ⟨_, List.count_pos_iff.mp (by rw [hd]; decide), hd⟩, fun _ h => ?_⟩
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
        rw [hc]; split_ifs <;> omega
      change ((ds.map fun x => ds.count x).max?).getD 0 = 3
      simp [hM]
    · rw [← f.minDegree_eq]
      refine (blockGraph n).le_minDegree_of_forall_le_degree n fun b => ?_
      rw [deg]
      rcases b with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, lB, rB] <;> split_ifs <;> omega
