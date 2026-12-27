import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374706
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# Twelve or thirteen exterior edges

Use the support of each exterior vertex on the independent seven-set.
A singleton support permits a one-vertex exchange. Minimality and a
cut estimate show that such a vertex has exterior degree at least three.

H1 through H3 ask for a cyclic numbering of the exterior. The proposed
lists have 22, 34 and 18 graphs. The first class has twelve edges.
At thirteen edges distinguish whether precisely one exterior vertex
has exterior degree at least four. Bit 3i+j gives the edge from i to
i+j+1 for j below three. Displacements four and five must be nonedges.
These five forward displacements cover all unordered pairs exactly once.

H4 is a separate incidence question on the labelled list. It uses
multisets of three-bit columns, dropping both the prescribed ordering
of the seven-set and the hypothesis of degree-sum minimality.
The proof matches equal fibres to produce the required permutation.
-/

open Finset SimpleGraph

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ T : Finset V, G.IsIndepSet (T : Set V) → T.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  let X := G.comap Z
  Nat.card X.edgeSet = 12 →
  (∀ j, (S j).Nonempty) →
  (∀ j, X.degree j + (S j).card ≤ 7) →
  (∀ j, (S j).card = 1 → 3 ≤ X.degree j) →
  ∃ (e : Equiv.Perm (Fin 11)) (c : ℕ), c ∈ [469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035] ∧
    ∀ (i : Fin 11) (j : Fin 5),
    G.Adj (Z (e i)) (Z (e (i + Fin.ofNat 11 (j.val+1)))) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true

def H2 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ T : Finset V, G.IsIndepSet (T : Set V) → T.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  let X := G.comap Z
  Nat.card X.edgeSet = 13 →
  (univ.filter (fun j => 4 ≤ X.degree j)).card = 1 →
  (∀ j, (S j).Nonempty) →
  (∀ j, X.degree j + (S j).card ≤ 7) →
  (∀ j, (S j).card = 1 → 3 ≤ X.degree j) →
  ∃ (e : Equiv.Perm (Fin 11)) (c : ℕ), c ∈ [371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535] ∧
    ∀ (i : Fin 11) (j : Fin 5),
    G.Adj (Z (e i)) (Z (e (i + Fin.ofNat 11 (j.val+1)))) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true

def H3 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ T : Finset V, G.IsIndepSet (T : Set V) → T.card ≤ 7) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  let X := G.comap Z
  Nat.card X.edgeSet = 13 →
  (univ.filter (fun j => 4 ≤ X.degree j)).card ≠ 1 →
  (∀ j, (S j).Nonempty) →
  (∀ j, X.degree j + (S j).card ≤ 7) →
  (∀ j, (S j).card = 1 → 3 ≤ X.degree j) →
  ∃ (e : Equiv.Perm (Fin 11)) (c : ℕ), c ∈ [614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657] ∧
    ∀ (i : Fin 11) (j : Fin 5),
    G.Adj (Z (e i)) (Z (e (i + Fin.ofNat 11 (j.val+1)))) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true

def H4 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ j, (S j).Nonempty) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b (f : Fin 10 ↪ V), (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  ∀ c ∈ [469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035,371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535,614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657],
  (∀ i (j : Fin 5),
    G.Adj (Z i) (Z (i + Fin.ofNat 11 (j.val+1))) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true) →
  let U := (univ : Finset (Fin 7)).val
  ∃ t : Fin 3 ↪ Fin 11, ∃ k ∈ [13471746,14004224,14029312,14033409,14372864,16388608],
    (∀ i j, i < j → (G.Adj (Z (t i)) (Z (t j)) ↔ k.testBit (i.val+j.val-1) = true)) ∧
    U.map (fun a =>
      Nat.ofBits (fun i => decide (G.Adj (Z (t i)) (L a)))) =
    U.map (fun a => (k >>> (3*(a.val+1))) % 8)

lemma degSplit23 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] (j : Fin 11) :
    (G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)).degree j +
      (univ.filter (fun a : Fin 7 => G.Adj (.inl a) (.inr j))).card =
    G.degree (.inr j) := by
  let X := G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
  have h := G.degree_eq_sum_if_adj (R := ℕ) (.inr j)
  have k := X.degree_eq_sum_if_adj (R := ℕ) j
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  rw [Nat.cast_id] at k
  rw [h, add_comm]
  refine congrArg₂ (· + ·) ?_ k
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp only [mem_filter, G.adj_comm (Sum.inl i) (Sum.inr j)]

lemma extCap23 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (ha : ∀ S : Finset (Fin 7 ⊕ Fin 11), G.IsIndepSet (S : Set _) → S.card ≤ 7)
    (j : Fin 11) :
    (G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)).degree j +
      (univ.filter (fun a : Fin 7 => G.Adj (.inl a) (.inr j))).card ≤ 7 := by
  rw [degSplit23, ← G.card_neighborFinset_eq_degree]
  apply ha
  rw [G.coe_neighborFinset]
  exact G.isIndepSet_neighborSet_of_triangleFree tri _

/-- A singleton support lets us exchange that exterior vertex for its
unique neighbor in the independent seven-set without losing independence. -/
private lemma swap23 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (ind : ∀ i j, ¬G.Adj (.inl i) (.inl j))
    (mini : ∀ a : Fin 7 ↪ (Fin 7 ⊕ Fin 11), (∀ i j, ¬G.Adj (a i) (a j)) →
      (∑ i, G.degree (.inl i)) ≤ ∑ i, G.degree (a i))
    (j : Fin 11) (i : Fin 7) (only : ∀ a, G.Adj (.inl a) (.inr j) → a = i) :
    G.degree (.inl i) ≤ G.degree (.inr j) := by
  let f : Fin 7 ↪ (Fin 7 ⊕ Fin 11) :=
    ⟨fun a => if a = i then Sum.inr j else Sum.inl a, by
      intro a b h
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all only
        [ite_false, if_pos, Sum.inl.injEq, reduceCtorEq]⟩
  have eq (a) : f a = if a = i then Sum.inr j else Sum.inl a := rfl
  have safe (a b) : ¬G.Adj (f a) (f b) := by
    rw [eq, eq]
    split <;> split
    · exact fun h => h.ne rfl
    · next _ hb => exact fun h => hb (only b h.symm)
    · next ha _ => exact fun h => ha (only a h)
    · exact ind _ _
  have le := mini f safe
  have common : (∑ a ∈ univ.erase i, G.degree (f a)) =
      ∑ a ∈ univ.erase i, G.degree (.inl a) := by
    apply sum_congr rfl
    intro a ha
    rw [eq, if_neg (mem_erase.mp ha).1]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun a => G.degree (f a))
    (mem_univ i), common, eq, if_pos rfl] at le
  exact Nat.le_of_add_le_add_left le

/-- A cut counts each of its edges once. -/
private lemma cut23 (X : SimpleGraph (Fin 11)) [DecidableRel X.Adj]
    (B : Finset (Fin 11)) :
    (∑ y ∈ univ \ B, (B.filter (X.Adj y)).card) ≤ Nat.card X.edgeSet := by
  let A := univ \ B
  have bound (S T : Finset (Fin 11)) :
      (∑ y ∈ S, (T.filter (X.Adj y)).card) ≤ ∑ y ∈ S, X.degree y := by
    apply sum_le_sum
    intro y _
    rw [← X.card_neighborFinset_eq_degree]
    exact card_le_card (fun z hz => (X.mem_neighborFinset y z).mpr (mem_filter.mp hz).2)
  have rev : (∑ y ∈ A, (B.filter (X.Adj y)).card) =
      ∑ z ∈ B, (A.filter (X.Adj z)).card := by
    calc
      _ = ∑ y ∈ A, ∑ z ∈ B, if X.Adj y z then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp only [mem_filter, X.adj_comm y z]
  have tot := sum_sdiff (subset_univ B) (f := fun y => X.degree y)
  rw [X.sum_degrees_eq_twice_card_edges, edgeFinset_card, ← Nat.card_eq_fintype_card] at tot
  have lo := bound A B
  have hi := rev.le.trans (bound B A)
  unfold A at lo hi
  omega

set_option maxHeartbeats 600000 in
/-- For a singleton column, let B consist of its exterior neighbors and
the rest of its unique row. Every other vertex outside B has two different
neighbors in B, one from each part. The thirteen-edge bound rules out
exterior degrees zero, one and two. -/
lemma single23 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (ind : ∀ i j, ¬G.Adj (.inl i) (.inl j))
    (tri : G.CliqueFree 3)
    (cm : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t)
    (mini : ∀ a : Fin 7 ↪ (Fin 7 ⊕ Fin 11), (∀ i j, ¬G.Adj (a i) (a j)) →
      (∑ i, G.degree (.inl i)) ≤ ∑ i, G.degree (a i))
    (hm : Nat.card (G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)).edgeSet ≤ 13)
    (j : Fin 11) (hs : (univ.filter (fun a : Fin 7 => G.Adj (.inl a) (.inr j))).card = 1) :
    3 ≤ (G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)).degree j := by
  let X := G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
  obtain ⟨i, hi⟩ := card_eq_one.mp hs
  have sup (a) : G.Adj (.inl a) (.inr j) ↔ a = i := by
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
      (show a ∈ univ.filter (fun a : Fin 7 => G.Adj (.inl a) (.inr j)) ↔
        a ∈ ({i} : Finset (Fin 7)) by rw [hi])
  let F := univ.filter (fun t : Fin 11 => G.Adj (.inl i) (.inr t))
  let N := X.neighborFinset j
  let B := F.erase j ∪ N
  have row (t) : t ∈ F ↔ G.Adj (.inl i) (.inr t) := by simp [F]
  have nbr (t) : t ∈ N ↔ G.Adj (.inr j) (.inr t) := X.mem_neighborFinset j t
  have ji := (sup i).mpr rfl
  have jf := (row j).mpr ji
  have jfcard : F.card = G.degree (.inl i) := by
    have h := G.degree_eq_sum_if_adj (R := ℕ) (.inl i)
    rw [Nat.cast_id, Fintype.sum_sum_type] at h
    simp only [ind, if_false, sum_const_zero, zero_add, sum_boole, Nat.cast_id] at h
    exact h.symm
  have small : B.card ≤ 2 * X.degree j := by
    have h := swap23 ind mini j i (fun a => (sup a).mp)
    rw [← degSplit23, hs] at h
    have b := card_union_le (F.erase j) N
    rw [card_erase_of_mem jf, jfcard, show N.card = X.degree j from X.card_neighborFinset_eq_degree j] at b
    change G.degree (.inl i) ≤ X.degree j + 1 at h
    change (F.erase j ∪ N).card ≤ 2 * X.degree j
    omega
  have jq : j ∈ univ \ B := by
    simp [B, N]
  have two (y) (hy : y ∈ (univ \ B).erase j) : 2 ≤ (B.filter (X.Adj y)).card := by
    obtain ⟨ne, hy'⟩ := mem_erase.mp hy
    have out := (mem_sdiff.mp hy').2
    have hf : ¬G.Adj (.inl i) (.inr y) := fun h =>
      out (mem_union.mpr (Or.inl (mem_erase.mpr ⟨ne, (row y).mpr h⟩)))
    have hn : ¬G.Adj (.inr j) (.inr y) := fun h =>
      out (mem_union.mpr (Or.inr ((nbr y).mpr h)))
    obtain ⟨u, fu, yu⟩ := cm (.inl i) (.inr y) (by simp) hf
    obtain ⟨v, jv, yv⟩ := cm (.inr j) (.inr y) (by simpa using ne.symm) hn
    rcases u with a | t
    · exact (ind i a fu).elim
    rcases v with a | z
    · exact (hf (((sup a).mp jv.symm) ▸ yv.symm)).elim
    have tj : t ≠ j := by
      rintro rfl
      exact hn yu.symm
    have tz : t ≠ z := by
      rintro rfl
      exact G.isIndepSet_neighborSet_of_triangleFree tri (.inl i) ji fu jv.ne jv
    have sub : ({t,z} : Finset (Fin 11)) ⊆ B.filter (X.Adj y) := by
      intro b hb
      rcases mem_insert.mp hb with rfl | h
      · exact mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_erase.mpr ⟨tj, (row _).mpr fu⟩)), yu⟩
      · rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨mem_union.mpr (Or.inr ((nbr _).mpr jv)), yv⟩
    rw [← card_pair tz]
    exact card_le_card sub
  have own : (B.filter (X.Adj j)).card = X.degree j := by
    rw [← X.card_neighborFinset_eq_degree]
    congr 1
    ext t
    rw [mem_filter, mem_neighborFinset]
    exact and_iff_right_of_imp (fun h => mem_union.mpr (Or.inr ((nbr t).mpr h)))
  have low := sum_le_sum two
  rw [sum_const, smul_eq_mul, card_erase_of_mem jq, card_sdiff_of_subset (subset_univ B),
    card_univ, Fintype.card_fin] at low
  have high := (cut23 X B).trans hm
  rw [← sum_erase_add _ _ jq, own] at high
  change 3 ≤ X.degree j
  omega

lemma reorder23 (r q : Fin 7 → ℕ)
    (h : (univ : Finset (Fin 7)).val.map r = (univ : Finset (Fin 7)).val.map q) :
    ∃ s : Equiv.Perm (Fin 7), ∀ j, r (s j) = q j := by
  have size (x : ℕ) : Fintype.card {j // q j = x} = Fintype.card {j // r j = x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have counts := congrArg (Multiset.count x) h.symm
    simpa only [Multiset.count_map, eq_comm (a := x), Finset.card, Finset.filter_val] using counts
  let e (x : ℕ) := Fintype.equivOfCardEq (size x)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma profile23 (h : H4) (G : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel G.Adj]
    (e : Equiv.Perm (Fin 11)) (c : ℕ) (hc : c ∈ [469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035,371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535,614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657])
    (cyc : ∀ (i : Fin 11) (j : Fin 5),
      G.Adj (.inr (e i)) (.inr (e (i + Fin.ofNat 11 (j.val+1)))) ↔
        j.val < 3 ∧ c.testBit (3*i.val+j.val) = true)
    (ind : ∀ a b, ¬G.Adj (.inl a) (.inl b))
    (tri : G.CliqueFree 3)
    (cm : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t)
    (edges : Nat.card G.edgeSet ≤ 46)
    (pos : ∀ j, (univ.filter (fun a => G.Adj (.inl a) (.inr j))).Nonempty)
    (low : let S := fun j => univ.filter (fun a => G.Adj (.inl a) (.inr j))
           ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
             (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
             (S i).card = 2 ∧ Disjoint (S i) (S j))
    (block : ∀ a b, ∀ f : Fin 10 ↪ Fin 7 ⊕ Fin 11,
      (∀ i, f i = .inl a ∨ f i = .inl b ∨ ∃ j, f i = .inr j) →
      ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) :
    ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
      ∃ k ∈ ([13471746,14004224,14029312,14033409,14372864,16388608] : List ℕ),
      (∀ i j, i < j → (G.Adj (.inr (t i)) (.inr (t j)) ↔ k.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (.inr (t i)) (.inl (s j)) ↔ k.testBit (3*(j.val+1)+i.val) = true) := by
  let E := Equiv.sumCongr (Equiv.refl (Fin 7)) e
  let P := G.comap E
  have cm' : ∀ u v, u ≠ v → ¬P.Adj u v → ∃ t, P.Adj u t ∧ P.Adj v t := by
    intro u v ne nah
    obtain ⟨w, hw⟩ := cm (E u) (E v) (E.injective.ne ne) nah
    obtain ⟨t,rfl⟩ := E.surjective w
    exact ⟨t,hw⟩
  have size : Nat.card P.edgeSet ≤ 46 := by
    have eq := (SimpleGraph.Iso.comap E G).card_edgeFinset_eq
    rw [edgeFinset_card, edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at eq
    exact eq.trans_le edges
  have low' : let S := fun j => univ.filter (fun a => P.Adj (.inl a) (.inr j))
              ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
                (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
                (S i).card = 2 ∧ Disjoint (S i) (S j) := by
    intro S i j k ij ik jk
    exact low (e i) (e j) (e k) (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
  have block' : ∀ a b, ∀ f : Fin 10 ↪ Fin 7 ⊕ Fin 11,
      (∀ i, f i = .inl a ∨ f i = .inl b ∨ ∃ j, f i = .inr j) →
      ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ P.Adj (f i) (f j) := by
    intro a b f image
    apply block a b (f.trans E.toEmbedding)
    intro i
    rcases image i with eq | eq | ⟨j,eq⟩
    · exact .inl (congrArg E eq)
    · exact .inr (.inl (congrArg E eq))
    · exact .inr (.inr ⟨e j, congrArg E eq⟩)
  obtain ⟨t,k,hk,pair,multi⟩ := h P ind (tri.comap (SimpleGraph.Iso.comap E G).toEmbedding.isContained)
    cm' (fun j => pos (e j)) size low' block' c hc cyc
  obtain ⟨s,hs⟩ := reorder23 _ _ multi
  refine ⟨t.trans e.toEmbedding, s, k, hk, pair, ?_⟩
  intro i j
  have bit := congrArg (fun x : ℕ => x.testBit i.val) (hs j)
  rw [Nat.testBit_ofBits, dif_pos i.isLt, show 8 = 2^3 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true i.isLt, Bool.true_and, Nat.testBit_shiftRight] at bit
  change P.Adj (.inr (t i)) (.inl (s j)) ↔ _
  rw [← bit, decide_eq_true_eq]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2
  intro V L Z G _ F ind _ _ _ tri cm ha edges mini S pos low m _ _ block lo hi
  let X := G.comap Z
  have cap : ∀ j, X.degree j + (S j).card ≤ 7 := extCap23 tri ha
  have one : ∀ j, (S j).card = 1 → 3 ≤ X.degree j := single23 ind tri cm mini hi
  let A : List ℕ := [469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035]
  let B : List ℕ := [371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535]
  let C : List ℕ := [614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657]
  have classify : ∃ (e : Equiv.Perm (Fin 11)) (c : ℕ), c ∈ A ++ (B ++ C) ∧
      ∀ (i : Fin 11) (j : Fin 5),
    G.Adj (Z (e i)) (Z (e (i + Fin.ofNat 11 (j.val+1)))) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true := by
    by_cases small : m = 12
    · obtain ⟨e,c,hc,eq⟩ := h1 G ind tri cm ha edges low block small pos cap one
      exact ⟨e,c,List.mem_append.mpr (.inl hc),eq⟩
    have big : m = 13 := by omega
    by_cases unique : (univ.filter (fun j => 4 ≤ X.degree j)).card = 1
    · obtain ⟨e,c,hc,eq⟩ := h2 G ind tri cm ha edges low block big unique pos cap one
      exact ⟨e,c,List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hc))),eq⟩
    · obtain ⟨e,c,hc,eq⟩ := h3 G ind tri cm ha edges low block big unique pos cap one
      exact ⟨e,c,List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hc))),eq⟩
  obtain ⟨e,c,hc,cyc⟩ := classify
  exact profile23 h4 G e c hc cyc ind tri cm edges pos low block

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
