import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2 (degree_congr edge_count_congr)
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1 (packing_edges)

private abbrev trim {S : Finset ℕ} (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset S)
    (leaf root : (j : J) → Fin j.val.val) (k : S) : SimpleGraph (Fin k.val) :=
  if hk : k ∈ J then (T k.val).deleteEdges {s(leaf ⟨k, hk⟩, root ⟨k, hk⟩)} else T k.val

private noncomputable def eligible {n : ℕ} (R : SimpleGraph (Fin n)) (r : Fin n)
    (available : Fin n → Prop) : Finset (Sym2 (Fin n)) :=
  (univ.filter (fun y => R.Adj r y ∧ available y)).image (fun y => s(r, y))

private theorem trim_packing {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset S)
    (leaf root : (j : J) → Fin j.val.val) (f : (k : S) → Fin k.val → Fin n)
    (hfi : ∀ k, Function.Injective (f k))
    (hadj : ∀ j, (T j.val.val).Adj (leaf j) (root j))
    (hfd : ∀ k l : S, k ≠ l →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet)
    (hG : (⨆ k : S, (T k).map (f k)) ≤ G) :
    (∀ k l : S, k ≠ l →
      Disjoint ((trim T J leaf root k).map (f k)).edgeSet
        ((trim T J leaf root l).map (f l)).edgeSet) ∧
    let C : SimpleGraph (Fin n) := ⨆ k : S, (trim T J leaf root k).map (f k)
    C ≤ G ∧ ∀ X : Finset J, X.card ≤
      (X.biUnion fun j => eligible (G \ C) (f j.val (root j))
        (fun y => ∀ v, v ≠ leaf j → y ≠ f j.val v)).card := by
  let C : SimpleGraph (Fin n) := ⨆ k : S, (trim T J leaf root k).map (f k)
  let e (j : J) := s(f j.val (root j), f j.val (leaf j))
  have hm (k : S) : (trim T J leaf root k).map (f k) ≤ (T k).map (f k) := by
    apply map_monotone
    unfold trim
    split
    · exact deleteEdges_le _
    · exact le_rfl
  have heAdj (j : J) : ((T j.val).map (f j.val)).Adj
      (f j.val (root j)) (f j.val (leaf j)) :=
    map_adj_apply' (hadj j).symm ((hfi j.val).ne (hadj j).ne.symm)
  have he (j : J) : e j ∈ ((T j.val).map (f j.val)).edgeSet :=
    (mem_edgeSet _).mpr (heAdj j)
  have heFree (j : J) : (G \ C).Adj (f j.val (root j)) (f j.val (leaf j)) := by
    refine ⟨hG (iSup_adj.mpr ⟨j.val, heAdj j⟩), ?_⟩
    intro hc
    obtain ⟨k, hk⟩ := iSup_adj.mp hc
    have hkj : k = j.val := by
      by_contra hne
      exact Set.disjoint_left.mp (hfd k j.val hne) ((mem_edgeSet _).mpr (hm k hk)) (he j)
    subst k
    change ((trim T J leaf root j.val).map (f j.val)).Adj _ _ at hk
    rw [trim, dif_pos j.prop] at hk
    have hdel := (map_adj_apply (f := ⟨f j.val, hfi j.val⟩)).mp hk
    exact (deleteEdges_adj.mp hdel).2 (by rw [Sym2.eq_swap]; exact Set.mem_singleton _)
  have heInj : Function.Injective e := by
    intro j i hij
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hfd j.val i.val hne) (he j) (hij.symm ▸ he i)
  refine ⟨fun k l hkl => (hfd k l hkl).mono (edgeSet_mono (hm k)) (edgeSet_mono (hm l)),
    (iSup_mono hm).trans hG, ?_⟩
  intro X
  apply card_le_card_of_injOn e _ heInj.injOn
  intro j hj
  apply mem_biUnion.mpr
  refine ⟨j, hj, ?_⟩
  simp only [eligible, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨f j.val (leaf j), ⟨heFree j, fun v hv heq => hv ((hfi j.val heq).symm)⟩, rfl⟩

private lemma codegree_drop {n : ℕ} (G P : SimpleGraph (Fin n)) (u v : Fin n) :
    let C := (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
    let D := (univ.filter (fun w => (G \ P).Adj u w ∧ (G \ P).Adj v w)).card
    D ≤ C ∧ C ≤ D + P.degree u + P.degree v := by
  dsimp only
  let C := univ.filter (fun w => G.Adj u w ∧ G.Adj v w)
  let D := univ.filter (fun w => (G \ P).Adj u w ∧ (G \ P).Adj v w)
  change D.card ≤ C.card ∧ C.card ≤ D.card + P.degree u + P.degree v
  have hsub : D ⊆ C := by
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, h.1.1, h.2.1⟩
  have hcover : C \ D ⊆ P.neighborFinset u ∪ P.neighborFinset v := by
    intro w hw
    obtain ⟨hwC, hwD⟩ := mem_sdiff.mp hw
    obtain ⟨hu, hv⟩ := (mem_filter.mp hwC).2
    simp only [mem_union, mem_neighborFinset]
    by_contra! hab
    exact hwD (mem_filter.mpr ⟨mem_univ _, ⟨hu, hab.1⟩, ⟨hv, hab.2⟩⟩)
  have hh := (card_le_card hcover).trans (card_union_le (s := P.neighborFinset u)
    (t := P.neighborFinset v))
  simp only [card_neighborFinset_eq_degree] at hh
  have he := card_sdiff_add_card_eq_card hsub
  exact ⟨card_le_card hsub, by omega⟩

private lemma degree_diff {n : ℕ} {G P : SimpleGraph (Fin n)} (hp : P ≤ G) (v : Fin n) :
    (G \ P).degree v + P.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card (fun w hw =>
    (mem_neighborFinset G v w).mpr (hp ((mem_neighborFinset P v w).mp hw)))

/-- Pack the trees below the middle band with a bound on the degree consumed at each vertex. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → 10000 * d ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ v, 889 * n ≤ 1000 * G.degree v) →
      S ⊆ Icc 2 ((n - 1) / 8) →
      (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
      ∃ f : (k : ℕ) → Fin k → Fin n,
        (∀ k ∈ S, Function.Injective (f k)) ∧
        (∀ k ∈ S, ∀ l ∈ S, k ≠ l →
          Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
        (⨆ k : S, (T k).map (f k)) ≤ G ∧
        ∀ v, (⨆ k : S, (T k).map (f k)).degree v ≤ n / 44 + d

/-- Pack the remaining full trees. Each has order at least one eighth of the host order. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      S ⊆ Icc ((n + 7) / 8) (n - n / (10000 * d)) →
      59 * n / 100 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
      (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
      ∑ k ∈ S, (k - 1) = G.edgeFinset.card →
      ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
        (∀ v, a * n - (331 / 10000 : ℝ) * n ≤ (G.degree v : ℝ) ∧
          (G.degree v : ℝ) ≤ a * n + (102 / 10000 : ℝ) * n) →
        (∀ u v : Fin n, u ≠ v →
          let c : ℝ := (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
          a ^ 2 * n - (351 / 5000 : ℝ) * n ≤ c ∧
            c ≤ a ^ 2 * n + (122 / 5000 : ℝ) * n) →
        ∃ f : (k : ℕ) → Fin k → Fin n,
          (∀ k ∈ S, Function.Injective (f k)) ∧
          (∀ k ∈ S, ∀ l ∈ S, k ≠ l →
            Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
          (⨆ k : S, (T k).map (f k)) ≤ G

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 d hd
  obtain ⟨N, hN⟩ := h2 d hd
  refine ⟨max (10000 * d) N, ?_⟩
  intro n hn G S T hS hmid hT hsum a ha ha' hdeg hcod
  have hnD : 10000 * d ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  let A := S.filter fun k => k < (n + 7) / 8
  let B := S \ A
  let M := Icc ((n + 7) / 8) (7 * n / 8)
  have hAS : A ⊆ S := filter_subset _ _
  have hBS : B ⊆ S := sdiff_subset
  have hA : A ⊆ Icc 2 ((n - 1) / 8) := by
    intro k hk
    obtain ⟨hkS, hkA⟩ := mem_filter.mp hk
    have hk₁ := (mem_Icc.mp (hS hkS)).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hB : B ⊆ Icc ((n + 7) / 8) (n - n / (10000 * d)) := by
    intro k hk
    obtain ⟨hkS, hkA⟩ := mem_sdiff.mp hk
    refine mem_Icc.mpr ⟨le_of_not_gt (fun h => hkA (mem_filter.mpr ⟨hkS, h⟩)),
      (mem_Icc.mp (hS hkS)).2⟩
  have hmidB : B ∩ M = S ∩ M := by
    ext k
    constructor
    · intro hk
      exact mem_inter.mpr ⟨hBS (mem_inter.mp hk).1, (mem_inter.mp hk).2⟩
    · intro hk
      obtain ⟨hkS, hkM⟩ := mem_inter.mp hk
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hkS, ?_⟩, hkM⟩
      exact fun hkA => (not_lt_of_ge (mem_Icc.mp hkM).1) (mem_filter.mp hkA).2
  have hG (v : Fin n) : 889 * n ≤ 1000 * G.degree v := by
    exact_mod_cast (show (889 : ℝ) * n ≤ 1000 * G.degree v by
      linarith [(abs_le.mp (hdeg v)).1, mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n),
        Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨p, hpi, hpd, hpG, hpLoad⟩ := h1 n d hd hnD G A T hG hA
    (fun k hk => hT k (hAS hk))
  let P : SimpleGraph (Fin n) := ⨆ k : A, (T k).map (p k)
  let R := G \ P
  have hPcount : P.edgeFinset.card = ∑ k ∈ A, (k - 1) :=
    packing_edges hpi hpd (fun k hk => (hT k (hAS hk)).1)
  have hcount : ∑ k ∈ B, (k - 1) = R.edgeFinset.card := by
    have hsplit : (∑ k ∈ B, (k - 1)) + ∑ k ∈ A, (k - 1) = ∑ k ∈ S, (k - 1) := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hAS]
    have hdiff : R.edgeFinset.card + P.edgeFinset.card = G.edgeFinset.card := by
      change (G \ P).edgeFinset.card + P.edgeFinset.card = G.edgeFinset.card
      rw [edgeFinset_sdiff]
      exact card_sdiff_add_card_eq_card (edgeFinset_mono hpG)
    omega
  have hload (v : Fin n) : (P.degree v : ℝ) ≤ (229 / 10000 : ℝ) * n := by
    have hz : 10000 * P.degree v ≤ 229 * n := by
      have hv := hpLoad v
      change P.degree v ≤ n / 44 + d at hv
      omega
    have hz' : (10000 : ℝ) * P.degree v ≤ 229 * n := by exact_mod_cast hz
    linarith
  have hRd (v : Fin n) :
      a * n - (331 / 10000 : ℝ) * n ≤ (R.degree v : ℝ) ∧
      (R.degree v : ℝ) ≤ a * n + (102 / 10000 : ℝ) * n := by
    have hv : R.degree v + P.degree v = G.degree v := degree_diff hpG v
    have hv' : (R.degree v : ℝ) + P.degree v = G.degree v := by exact_mod_cast hv
    exact ⟨by linarith [(abs_le.mp (hdeg v)).1, hload v],
      by linarith [(abs_le.mp (hdeg v)).2, Nat.cast_nonneg (α := ℝ) (P.degree v)]⟩
  have hRc (u v : Fin n) (huv : u ≠ v) :
      let c : ℝ := (univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card
      a ^ 2 * n - (351 / 5000 : ℝ) * n ≤ c ∧ c ≤ a ^ 2 * n + (122 / 5000 : ℝ) * n := by
    let x := (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
    let y := (univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card
    have hh : y ≤ x ∧ x ≤ y + P.degree u + P.degree v := codegree_drop G P u v
    have hu : (y : ℝ) ≤ x := by exact_mod_cast hh.1
    have hl : (x : ℝ) ≤ y + P.degree u + P.degree v := by exact_mod_cast hh.2
    have hx : |(x : ℝ) - a ^ 2 * n| ≤ (122 / 5000 : ℝ) * n := hcod u v huv
    exact ⟨by linarith [(abs_le.mp hx).1, hload u, hload v], by linarith [(abs_le.mp hx).2]⟩
  obtain ⟨q, hqi, hqd, hqR⟩ := hN n hnN R B T hB (by rwa [hmidB])
    (fun k hk => hT k (hBS hk))
    (by
      convert hcount using 1
      exact edge_count_congr rfl) a ha ha'
    (fun v => by convert hRd v using 4)
    (fun u v huv => by
      have hh := hRc u v huv
      dsimp only at hh ⊢
      convert hh using 5)
  let f (k : S) : Fin k.val → Fin n := if k.val ∈ A then p k else q k
  have hpEq (k : S) (hk : k.val ∈ A) : f k = p k := if_pos hk
  have hqEq (k : S) (hk : k.val ∉ A) : f k = q k := if_neg hk
  have hcross (k l : ℕ) (hk : k ∈ A) (hl : l ∈ B) :
      Disjoint ((T k).map (p k)).edgeSet ((T l).map (q l)).edgeSet := by
    rw [Set.disjoint_left]
    intro edge
    induction edge using Sym2.ind with
    | _ u v =>
      intro hu hv
      exact (hqR (iSup_adj.mpr ⟨⟨l, hl⟩, hv⟩)).2 (iSup_adj.mpr ⟨⟨k, hk⟩, hu⟩)
  have hfi (k : S) : Function.Injective (f k) := by
    by_cases hk : k.val ∈ A
    · rw [hpEq k hk]
      exact hpi k hk
    · rw [hqEq k hk]
      exact hqi k (mem_sdiff.mpr ⟨k.prop, hk⟩)
  have hfd (k l : S) (hne : k ≠ l) :
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
    have hne' : k.val ≠ l.val := fun h => hne (Subtype.ext h)
    by_cases hk : k.val ∈ A <;> by_cases hl : l.val ∈ A
    · rw [hpEq k hk, hpEq l hl]
      exact hpd k hk l hl hne'
    · rw [hpEq k hk, hqEq l hl]
      exact hcross k l hk (mem_sdiff.mpr ⟨l.prop, hl⟩)
    · rw [hqEq k hk, hpEq l hl]
      exact (hcross l k hl (mem_sdiff.mpr ⟨k.prop, hk⟩)).symm
    · rw [hqEq k hk, hqEq l hl]
      exact hqd k (mem_sdiff.mpr ⟨k.prop, hk⟩) l (mem_sdiff.mpr ⟨l.prop, hl⟩) hne'
  have hfG : (⨆ k : S, (T k).map (f k)) ≤ G := by
    apply iSup_le
    intro k u v hv
    by_cases hk : k.val ∈ A
    · rw [hpEq k hk] at hv
      exact hpG (iSup_adj.mpr ⟨⟨k, hk⟩, hv⟩)
    · rw [hqEq k hk] at hv
      exact (hqR (iSup_adj.mpr ⟨⟨k, mem_sdiff.mpr ⟨k.prop, hk⟩⟩, hv⟩)).1
  let J : Finset S := S.attach.filter fun k => k.val ∈ M
  have hJ (k : S) : k ∈ J ↔ k.val ∈ M := by simp [J]
  have hleaf (j : J) : ∃ l r : Fin j.val.val, ∀ w, (T j.val.val).Adj l w ↔ w = r := by
    have hk := (mem_Icc.mp ((hJ j.val).mp j.prop)).1
    have hcard : 1 < Fintype.card (Fin j.val.val) := by
      rw [Fintype.card_fin]
      omega
    have := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨l, hl⟩ := (hT j.val j.val.prop).1.exists_vert_degree_one_of_nontrivial
    obtain ⟨r, hr, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    exact ⟨l, r, fun w => ⟨huniq w, fun h => h.symm ▸ hr⟩⟩
  choose leaf root hLeaf using hleaf
  obtain ⟨hdisj, hsub, hHall⟩ := trim_packing G T J leaf root f hfi
    (fun j => (hLeaf j _).mpr rfl) hfd hfG
  refine ⟨J, leaf, root, f, hJ, hfi, hLeaf, hdisj, hsub, ?_⟩
  with_unfolding_all exact hHall

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
