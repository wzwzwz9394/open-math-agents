import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Prepack the reserve trees, then decompose the residual graph. -/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2 (degree_congr edge_count_congr)
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1 (packing_edges)

private lemma codegree_drop {n : ℕ} (G L : SimpleGraph (Fin n)) (u v : Fin n)
    [DecidableRel G.Adj] [DecidableRel (G \ L).Adj] :
    let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
    let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
    D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v := by
  dsimp only
  let C := univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj v w)
  let D := univ.filter (fun w : Fin n => (G \ L).Adj u w ∧ (G \ L).Adj v w)
  change D.card ≤ C.card ∧ C.card ≤ D.card + L.degree u + L.degree v
  have hsub : D ⊆ C := by
    intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, h.1.1, h.2.1⟩
  refine ⟨card_le_card hsub, ?_⟩
  have hcover : C \ D ⊆ L.neighborFinset u ∪ L.neighborFinset v := by
    intro w hw
    obtain ⟨hwC, hwD⟩ := mem_sdiff.mp hw
    obtain ⟨hu, hv⟩ := (mem_filter.mp hwC).2
    simp only [mem_union, mem_neighborFinset]
    by_contra! hab
    exact hwD (mem_filter.mpr ⟨mem_univ _, ⟨hu, hab.1⟩, ⟨hv, hab.2⟩⟩)
  have hh := (card_le_card hcover).trans (card_union_le (s := L.neighborFinset u)
    (t := L.neighborFinset v))
  simp only [card_neighborFinset_eq_degree] at hh
  have he := card_sdiff_add_card_eq_card hsub
  omega

private lemma degree_diff {n : ℕ} {G C : SimpleGraph (Fin n)} (hc : C ≤ G) (v : Fin n) :
    (G \ C).degree v + C.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sdiff]
  exact card_sdiff_add_card_eq_card (fun w hw =>
    (mem_neighborFinset G v w).mpr (hc ((mem_neighborFinset C v w).mp hw)))

private abbrev trimmed {S : Finset ℕ} (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset S)
    (leaf root : (j : J) → Fin j.val.val) (k : S) : SimpleGraph (Fin k.val) :=
  if hk : k ∈ J then (T k.val).deleteEdges {s(leaf ⟨k, hk⟩, root ⟨k, hk⟩)} else T k.val

private theorem cut_of_edges {n : ℕ} {ι : Type} [Fintype ι]
    (R : SimpleGraph (Fin n)) (e : ι → Sym2 (Fin n)) (r : ι → Fin n)
    (he : ∀ j, e j ∈ R.edgeSet) (hr : ∀ j, r j ∈ e j) (hei : Function.Injective e)
    (X : Finset (Fin n)) :
    (univ.filter fun j => r j ∈ X).card ≤
      (univ.filter fun w => w ∈ R.edgeSet ∧ ∃ v ∈ X, v ∈ w).card := by
  apply card_le_card_of_injOn e _ hei.injOn
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, he j, r j, (mem_filter.mp hj).2, hr j⟩

private theorem trim_complete {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k)) (A : Finset (Fin n)) (J : Finset S)
    (leaf root : (j : J) → Fin j.val.val) (f : (k : S) → Fin k.val → Fin n)
    (hfi : ∀ k, Function.Injective (f k))
    (hIJ : ∀ j, (T j.val.val).Adj (leaf j) (root j))
    (hA : ∀ j, f j.val (leaf j) ∈ A ∧ f j.val (root j) ∈ A)
    (hfd : ∀ k l : S, k ≠ l →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet)
    (hG : (⨆ k : S, (T k).map (f k)) = G) :
    let U := trimmed T J leaf root
    let C : SimpleGraph (Fin n) := ⨆ k : S, (U k).map (f k)
    (∀ k l : S, k ≠ l → Disjoint ((U k).map (f k)).edgeSet ((U l).map (f l)).edgeSet) ∧
    ∃ R : SimpleGraph (Fin n), R = G \ C ∧ C ≤ G ∧
      (∀ u v, R.Adj u v → v ∈ A) ∧
      (∀ X : Finset (Fin n),
        (univ.filter fun j : J => f j.val (root j) ∈ X).card ≤
          (univ.filter fun e => e ∈ R.edgeSet ∧ ∃ v ∈ X, v ∈ e).card) := by
  dsimp only
  let U := trimmed T J leaf root
  let C : SimpleGraph (Fin n) := ⨆ k : S, (U k).map (f k)
  let R := G \ C
  let e (j : J) := s(f j.val (leaf j), f j.val (root j))
  have hm (k : S) : (U k).map (f k) ≤ (T k).map (f k) := by
    apply map_monotone
    unfold U trimmed
    split
    · exact deleteEdges_le _
    · exact le_rfl
  have hCG : C ≤ G := by
    rw [← hG]
    exact iSup_mono hm
  have he (j : J) : e j ∈ ((T j.val).map (f j.val)).edgeSet :=
    (mem_edgeSet _).mpr (map_adj_apply' (hIJ j) ((hfi j.val).ne (hIJ j).ne))
  have heR (j : J) : e j ∈ R.edgeSet := by
    apply (mem_edgeSet _).mpr
    refine ⟨?_, ?_⟩
    · rw [← hG]
      exact iSup_adj.mpr ⟨j.val, (mem_edgeSet _).mp (he j)⟩
    · intro hc
      obtain ⟨k, hk⟩ := iSup_adj.mp hc
      have hkj : k = j.val := by
        by_contra hne
        exact Set.disjoint_left.mp (hfd k j.val hne) ((mem_edgeSet _).mpr (hm k hk)) (he j)
      subst k
      change ((trimmed T J leaf root j.val).map (f j.val)).Adj _ _ at hk
      rw [trimmed, dif_pos j.prop] at hk
      have hdel := (map_adj_apply (f := ⟨f j.val, hfi j.val⟩)).mp hk
      exact (deleteEdges_adj.mp hdel).2 (Set.mem_singleton _)
  have heInj : Function.Injective e := by
    intro j i hij
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hfd j.val i.val hne) (he j) (hij.symm ▸ he i)
  refine ⟨fun k l hkl => (hfd k l hkl).mono (edgeSet_mono (hm k)) (edgeSet_mono (hm l)),
    R, rfl, hCG, ?_, ?_⟩
  · intro u v h
    have hfull : (⨆ k : S, (T k).map (f k)).Adj u v := by rw [hG]; exact h.1
    obtain ⟨k, hk⟩ := iSup_adj.mp hfull
    have hkj : k ∈ J := by
      by_contra hne
      exact h.2 (iSup_adj.mpr ⟨k, by simpa [U, trimmed, hne] using hk⟩)
    let j : J := ⟨k, hkj⟩
    obtain ⟨hne, a, b, hab, rfl, rfl⟩ := hk
    have hpair : s(a, b) = s(leaf j, root j) := by
      by_contra hdiff
      have hold : ((U k).map (f k)).Adj (f k a) (f k b) := by
        change ((trimmed T J leaf root k).map (f k)).Adj _ _
        rw [trimmed, dif_pos hkj]
        exact ⟨hne, a, b, deleteEdges_adj.mpr ⟨hab, hdiff⟩, rfl, rfl⟩
      exact h.2 (iSup_adj.mpr ⟨k, hold⟩)
    rcases Sym2.eq_iff.mp hpair with hab' | hab'
    · exact hab'.2.symm ▸ (hA j).2
    · exact hab'.2.symm ▸ (hA j).1
  · exact cut_of_edges R e (fun j => f j.val (root j)) heR
      (fun _ => Sym2.mem_iff.mpr (Or.inr rfl)) heInj
/-- Prepack medium trees with one leaf edge apiece on a small reserve. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      3 * n / 5 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
      (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
      (∀ v, 889 * n ≤ 1000 * G.degree v) →
      ∃ (A : Finset (Fin n)) (J : Finset ℕ) (leaf root : (j : J) → Fin j.val)
        (f : (j : J) → Fin j.val → Fin n),
        J ⊆ S ∩ Icc ((n + 7) / 8) (7 * n / 8) ∧
        A.card ^ 2 ≤ n ∧ n ≤ (10 * J.card) ^ 2 ∧ J.card * d ≤ n / 10000 ∧
        (∀ j, Function.Injective (f j)) ∧
        (∀ j : J, (∀ v, (T j).Adj (leaf j) v ↔ v = root j) ∧
          f j (leaf j) ∈ A ∧ f j (root j) ∈ A ∧
          (∀ v, v ≠ leaf j → v ≠ root j → f j v ∉ A)) ∧
        (∀ j k : J, j ≠ k → Disjoint ((T j).map (f j)).edgeSet ((T k).map (f k)).edgeSet) ∧
        (⨆ j : J, (T j).map (f j)) ≤ G ∧
        ∀ v, (⨆ j : J, (T j).map (f j)).degree v ≤ n / 10000

/-- Decompose the remaining graph into the remaining trees. -/
def H2 : Prop :=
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
        ∃ f : (k : S) → Fin k.val → Fin n,
          (∀ k, Function.Injective (f k)) ∧
          (∀ k l : S, k ≠ l →
            Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
          (⨆ k : S, (T k).map (f k)) = G

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hd
  obtain ⟨N₁, hN₁⟩ := h1 d hd
  obtain ⟨N₂, hN₂⟩ := h2 d hd
  refine ⟨max 1000 (max N₁ N₂), ?_⟩
  intro n hn G S T hS hmid hT hsum a ha ha' hdeg hcod
  have hn0 : 1000 ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hG (v : Fin n) : 889 * n ≤ 1000 * G.degree v := by
    have han := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
    have hlow := (abs_le.mp (hdeg v)).1
    exact_mod_cast (show (889 : ℝ) * n ≤ 1000 * G.degree v by linarith)
  obtain ⟨A, J, leaf, root, g, hJ, hA, hnJ, hJd, hgi, hleaf, hgd, hgG, hgload⟩ :=
    hN₁ n hn1 G S T hmid hT hG
  let Q : SimpleGraph (Fin n) := ⨆ j : J, (T j).map (g j)
  let R := G \ Q
  let K := S \ J
  let M := Icc ((n + 7) / 8) (7 * n / 8)
  have hJS : J ⊆ S := fun _ h => (mem_inter.mp (hJ h)).1
  have hKS : K ⊆ S := sdiff_subset
  have hJload : J.card ≤ n / 10000 := by
    exact (show J.card ≤ J.card * d by simpa using Nat.mul_le_mul_left J.card (show 1 ≤ d by omega)).trans hJd
  have hmidK : 59 * n / 100 ≤ (K ∩ M).card := by
    have hEq : K ∩ M = (S ∩ M) \ J := by
      ext k
      simp [K, and_assoc, and_left_comm, and_comm]
    have hCard := card_sdiff_add_card_eq_card hJ
    rw [hEq]
    change 3 * n / 5 ≤ (S ∩ M).card at hmid
    change ((S ∩ M) \ J).card + J.card = (S ∩ M).card at hCard
    omega
  let g' (k : ℕ) : Fin k → Fin n := if hk : k ∈ J then g ⟨k, hk⟩ else fun _ => ⟨0, by omega⟩
  have hg' (j : J) : g' j = g j := dif_pos j.2
  have hQcount : Q.edgeFinset.card = ∑ k ∈ J, (k - 1) := by
    have hq : (⨆ j : J, (T j).map (g' j)) = Q := by
      simp only [Q, hg']
    have he := packing_edges (S := J) (T := T) (f := g')
      (fun j hj => by rw [hg' ⟨j, hj⟩]; exact hgi ⟨j, hj⟩)
      (fun j hj k hk hne => by
        rw [hg' ⟨j, hj⟩, hg' ⟨k, hk⟩]
        exact hgd ⟨j, hj⟩ ⟨k, hk⟩ (fun h => hne (congrArg Subtype.val h)))
      (fun j hj => (hT j (hJS hj)).1)
    exact (edge_count_congr hq.symm).trans he
  have hcount : ∑ k ∈ K, (k - 1) = R.edgeFinset.card := by
    have hsplit : (∑ k ∈ K, (k - 1)) + ∑ k ∈ J, (k - 1) = ∑ k ∈ S, (k - 1) := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hJS]
    have hdiff : R.edgeFinset.card + Q.edgeFinset.card = G.edgeFinset.card := by
      convert (show (G \ Q).edgeFinset.card + Q.edgeFinset.card = G.edgeFinset.card by
        rw [edgeFinset_sdiff]
        exact card_sdiff_add_card_eq_card (edgeFinset_mono hgG)) using 2 <;>
        exact edge_count_congr rfl
    omega
  have hload (v : Fin n) : (Q.degree v : ℝ) ≤ (1 / 10000 : ℝ) * n := by
    have hv : 10000 * Q.degree v ≤ n := by
      have h := hgload v
      change Q.degree v ≤ n / 10000 at h
      omega
    have hv' : (10000 : ℝ) * Q.degree v ≤ n := by exact_mod_cast hv
    linarith
  have hRd (v : Fin n) : |(R.degree v : ℝ) - a * n| ≤ (102 / 10000 : ℝ) * n := by
    have hv : R.degree v + Q.degree v = G.degree v := by
      convert degree_diff hgG v using 2 <;> exact degree_congr v rfl
    have hv' : (R.degree v : ℝ) + Q.degree v = G.degree v := by exact_mod_cast hv
    have hg := abs_le.mp (hdeg v)
    have h0 : (0 : ℝ) ≤ Q.degree v := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith [hg.1, hload v], by linarith [hg.2, Nat.cast_nonneg (α := ℝ) n]⟩
  have hRc (u v : Fin n) (huv : u ≠ v) :
      |((univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ) -
        a ^ 2 * n| ≤ (122 / 5000 : ℝ) * n := by
    let B := (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
    let D := (univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card
    have hh : D ≤ B ∧ B ≤ D + Q.degree u + Q.degree v :=
      @codegree_drop n G Q u v inferInstance (inferInstanceAs (DecidableRel R.Adj))
    have h₁ : (D : ℝ) ≤ B := by exact_mod_cast hh.1
    have h₂ : (B : ℝ) ≤ D + Q.degree u + Q.degree v := by exact_mod_cast hh.2
    have h₃ : |(B : ℝ) - a ^ 2 * n| ≤ (121 / 5000 : ℝ) * n := hcod u v huv
    change |(D : ℝ) - a ^ 2 * n| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₃).1, hload u, hload v],
      by linarith [(abs_le.mp h₃).2, Nat.cast_nonneg (α := ℝ) n]⟩
  obtain ⟨p, hpi, hpd, hpR⟩ := hN₂ n hn2 R K T (hKS.trans hS) hmidK
    (fun k hk => hT k (hKS hk))
    (by convert hcount using 1 <;> exact edge_count_congr rfl) a ha ha'
    (fun v => by convert hRd v using 4 <;> exact degree_congr v rfl)
    (fun u v huv => by convert hRc u v huv using 5 <;> ext w <;> simp only [mem_filter])
  let JA : Finset S := S.attach.filter (fun k => k.val ∈ J)
  have hmem (k : S) : k ∈ JA ↔ k.val ∈ J := by simp [JA]
  let toJ (j : JA) : J := ⟨j.val.val, (hmem j.val).mp j.2⟩
  let fromJ (j : J) : JA :=
    ⟨⟨j.val, hJS j.2⟩, (hmem ⟨j.val, hJS j.2⟩).mpr j.2⟩
  have hcardJA : JA.card = J.card := by
    let eqv : JA ≃ J := ⟨toJ, fromJ, fun _ => rfl, fun _ => rfl⟩
    simpa only [Fintype.card_coe] using Fintype.card_congr eqv
  let ell (j : JA) : Fin j.val.val := leaf (toJ j)
  let z (j : JA) : Fin j.val.val := root (toJ j)
  let kJ (k : S) (hk : k.val ∈ J) : J := ⟨k, hk⟩
  let kK (k : S) (hk : k.val ∉ J) : K := ⟨k, mem_sdiff.mpr ⟨k.2, hk⟩⟩
  let f (k : S) : Fin k.val → Fin n :=
    if hk : k.val ∈ J then g (kJ k hk) else p (kK k hk)
  have hfJ (k : S) (hk : k.val ∈ J) : f k = g (kJ k hk) := dif_pos hk
  have hfK (k : S) (hk : k.val ∉ J) : f k = p (kK k hk) := dif_neg hk
  have hfij (j : JA) : f j.val = g (toJ j) := hfJ _ _
  have hfi (k : S) : Function.Injective (f k) := by
    by_cases hk : k.val ∈ J
    · rw [hfJ k hk]; exact hgi _
    · rw [hfK k hk]; exact hpi _
  have hcross (j : J) (k : K) :
      Disjoint ((T j).map (g j)).edgeSet ((T k).map (p k)).edgeSet := by
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro hj hk
      have hq : Q.Adj u v := iSup_adj.mpr ⟨j, hj⟩
      have hr : R.Adj u v := hpR ▸ iSup_adj.mpr ⟨k, hk⟩
      exact hr.2 hq
  have hfd (k l : S) (hne : k ≠ l) :
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
    by_cases hk : k.val ∈ J <;> by_cases hl : l.val ∈ J
    · rw [hfJ k hk, hfJ l hl]
      exact hgd _ _ (fun hh => hne (Subtype.ext (congrArg (fun j : J => j.val) hh)))
    · rw [hfJ k hk, hfK l hl]
      exact hcross _ _
    · rw [hfK k hk, hfJ l hl]
      exact (hcross _ _).symm
    · rw [hfK k hk, hfK l hl]
      exact hpd _ _ (fun hh => hne (Subtype.ext (congrArg (fun j : K => j.val) hh)))
  have hfG : (⨆ k : S, (T k).map (f k)) = G := by
    ext u v
    constructor
    · intro h
      obtain ⟨k, hk⟩ := iSup_adj.mp h
      by_cases hj : k.val ∈ J
      · rw [hfJ k hj] at hk
        exact hgG (iSup_adj.mpr ⟨kJ k hj, hk⟩)
      · rw [hfK k hj] at hk
        have hr : R.Adj u v := hpR ▸ iSup_adj.mpr ⟨kK k hj, hk⟩
        exact hr.1
    · intro h
      by_cases hq : Q.Adj u v
      · obtain ⟨j, hj⟩ := iSup_adj.mp hq
        exact iSup_adj.mpr ⟨(fromJ j).val, by simpa only [hfij (fromJ j)] using hj⟩
      · have hr : R.Adj u v := ⟨h, hq⟩
        rw [← hpR] at hr
        obtain ⟨k, hk⟩ := iSup_adj.mp hr
        let ks : S := ⟨k, hKS k.2⟩
        have hkj : ks.val ∉ J := (mem_sdiff.mp k.2).2
        exact iSup_adj.mpr ⟨ks, by simpa only [hfK ks hkj] using hk⟩
  obtain ⟨htd, hrest⟩ := trim_complete G T A JA ell z f hfi
    (fun j => ((hleaf (toJ j)).1 _).mpr rfl)
    (fun j => by rw [hfij j]; exact ⟨(hleaf (toJ j)).2.1, (hleaf (toJ j)).2.2.1⟩)
    hfd hfG
  refine ⟨A, JA, ell, z, f, hA, by rwa [hcardJA], ?_, hfi, ?_, htd, hrest⟩
  · exact fun j => (mem_inter.mp (hJ (toJ j).2)).2
  · intro j
    refine ⟨(hleaf (toJ j)).1, ?_⟩
    intro v hv hz
    rw [hfij j]
    exact (hleaf (toJ j)).2.2.2 v hv hz

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
