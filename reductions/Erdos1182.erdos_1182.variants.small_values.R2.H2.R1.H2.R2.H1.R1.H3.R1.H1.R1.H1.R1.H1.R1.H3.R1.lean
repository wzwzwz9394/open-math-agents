import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374706
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377133
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# Fourteen or fifteen exterior edges

Let S be the support of each exterior vertex in the independent seven-set.
A, B and T group these vertices by support size one, two and three.
The edge budget forces at least one small support. Three small supports
must all be disjoint pairs. A singleton allows an exchange, and the cut
and grid bounds below force its exterior degree to be at least three.

This leaves three incidence problems. H1 has only pairs among the
small supports, H2 only singletons, H3 one of each. They use local
degree bounds in place of global minimality and independence bounds.
The mixed case asks for a nonadjacent pair z,x.

We recover the four profiles by counting membership patterns on
three supports. For each i in the seven-set give membership in the
supports of z,y,x weights 1,2,4. Equal multiplicities allow us to
match fibres. In the last two profiles we take z,x,y in that order.
-/

open Finset SimpleGraph

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  let X := G.comap Z
  let m := Nat.card X.edgeSet
  let A := univ.filter fun j => (S j).card = 1
  let B := univ.filter fun j => (S j).card = 2
  let T := univ.filter fun j => (S j).card = 3
  14 ≤ m → m ≤ 15 → (∀ j, (S j).Nonempty) →
  (∀ j, X.degree j + (S j).card ≤ 7) →
  A.card = 0 → 1 ≤ B.card → B.card ≤ 3 → m ≤ 2 + 2*B.card + T.card →
  ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
    (S x).card = 2 ∧ S x ⊆ S z ∪ S y ∧ (S x ∩ S z).card = 1 ∧
      (S z ∩ S y).card + (S x ∩ S y).card = 3

def H2 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  let X := G.comap Z
  let m := Nat.card X.edgeSet
  let A := univ.filter fun j => (S j).card = 1
  let B := univ.filter fun j => (S j).card = 2
  let T := univ.filter fun j => (S j).card = 3
  14 ≤ m → m ≤ 15 → (∀ j, (S j).Nonempty) →
  (∀ j, X.degree j + (S j).card ≤ 7) →
  (∀ j, (S j).card = 1 → 3 ≤ X.degree j) →
  1 ≤ A.card → A.card ≤ 2 → B.card = 0 → m ≤ 2 + 3*A.card + T.card →
  ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
    (S x).card = 1 ∧ S x ⊆ S y ∧ Disjoint (S z) (S x) ∧
      (S z ∩ S y).card = 1 + (if G.Adj (Z z) (Z x) then 1 else 0)

def H3 : Prop :=
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  let X := G.comap Z
  let m := Nat.card X.edgeSet
  let A := univ.filter fun j => (S j).card = 1
  let B := univ.filter fun j => (S j).card = 2
  let T := univ.filter fun j => (S j).card = 3
  14 ≤ m → m ≤ 15 → (∀ j, (S j).Nonempty) →
  (∀ j, X.degree j + (S j).card ≤ 7) →
  (∀ j, (S j).card = 1 → 3 ≤ X.degree j) →
  A.card = 1 → B.card = 1 → m ≤ 7 + T.card →
  ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
    (S x).card ≤ 2 ∧ ¬G.Adj (Z z) (Z x) ∧ S x ⊆ S z ∪ S y ∧
    (S x ∩ S z).card + 1 = (S x).card ∧
    (S z ∩ S y).card + (S x ∩ S y).card = (S x).card + 1

lemma degSplit24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] (j : Fin 11) :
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

/-- A singleton support lets us exchange that exterior vertex for its
unique neighbor in the independent seven-set without losing independence. -/
private lemma swap24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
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

/-- Only one column other than j may have size below three. On B the
distinguished row contributes f entries, and each other row contributes
at least two. There is room for at most one other row with a third entry. -/
private lemma quota24 (S : Fin 11 → Finset (Fin 7)) (W : Fin 7 → Finset (Fin 11))
    (B : Finset (Fin 11)) (i : Fin 7) (j : Fin 11) (d : ℕ)
    (hj : j ∈ B) (hs : (S j).card = 1)
    (pos : ∀ y, (S y).Nonempty)
    (triple : ∀ y z t, y ≠ z → y ≠ t → z ≠ t →
      (S y).card ≤ 2 → (S z).card ≤ 2 → (S t).card ≤ 2 →
      (S y).card = 2 ∧ Disjoint (S y) (S z))
    (sum : (∑ y, (S y).card) ≤ 32)
    (inc : ∀ y ∈ B, ∀ a ∈ S y, y ∈ W a)
    (cross : (∑ y ∈ B, (S y).card) = ∑ a, (W a).card)
    (size : B.card = (W i).card + d)
    (hf : (W i).card ≤ 3) (hd : d ≤ 2)
    (lower : ∀ a, a ≠ i → 2 ≤ (W a).card) :
    (W i).card = 3 ∧ d = 2 ∧
      ∀ y ∈ B, y ≠ j → ∃ a, (a ≠ i ∧ (W a).card = 2) ∧ y ∈ W a := by
  let I := (univ : Finset (Fin 7)).erase i
  let H := I.filter fun a => 3 ≤ (W a).card
  let T := univ \ B
  have ti : T.card = 11 - B.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
  have ci : I.card = 6 := by
    unfold I
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have extra : 12 + H.card ≤ ∑ a ∈ I, (W a).card := by
    calc
      _ = ∑ a ∈ I, (2 + if 3 ≤ (W a).card then (1 : ℕ) else 0) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, ci, sum_boole, Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have := lower a (mem_erase.mp ha).1
        split <;> omega
  have budget : (∑ y ∈ T, (S y).card) + (12 + H.card) + (W i).card ≤ 32 := by
    have eq := sum_sdiff (subset_univ B) (f := fun y => (S y).card)
    rw [cross, ← sum_erase_add univ (fun a => (W a).card) (mem_univ i)] at eq
    change (∑ y ∈ T, (S y).card) + ((∑ a ∈ I, (W a).card) + (W i).card) = _ at eq
    omega
  obtain ⟨q, hq, small⟩ : ∃ q ∈ T, (S q).card ≤ 2 := by
    by_contra! high
    have h : T.card * 3 ≤ ∑ y ∈ T, (S y).card := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun y hy => high y hy)
    omega
  have qj : q ≠ j := fun h => (mem_sdiff.mp hq).2 (h.symm ▸ hj)
  have big (y) (yj : y ≠ j) (yq : y ≠ q) : 3 ≤ (S y).card := by
    by_contra! hy
    have := (triple j q y qj.symm yj.symm yq.symm (by omega) small (by omega)).1
    omega
  have rest : (T.card - 1) * 3 ≤ ∑ y ∈ T.erase q, (S y).card := by
    rw [← card_erase_of_mem hq, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨yq, yt⟩ := mem_erase.mp hy
    exact big y (fun h => (mem_sdiff.mp yt).2 (h.symm ▸ hj)) yq
  rw [← sum_erase_add _ _ hq] at budget
  have qp := card_pos.mpr (pos q)
  have smallH : H.card ≤ 1 := by omega
  refine ⟨by omega, by omega, ?_⟩
  intro y hy yj
  have bys := big y yj (fun h => (mem_sdiff.mp hq).2 (h ▸ hy))
  have lt : (insert i H).card < (S y).card := by
    have := card_insert_le i H
    omega
  obtain ⟨a, ha, no⟩ := exists_mem_notMem_of_card_lt_card lt
  have ai : a ≠ i := fun h => no (mem_insert.mpr (Or.inl h))
  have ub : ¬3 ≤ (W a).card := fun h => no (mem_insert.mpr (Or.inr
    (mem_filter.mpr ⟨mem_erase.mpr ⟨ai, mem_univ _⟩, h⟩)))
  have l := lower a ai
  exact ⟨a, ⟨ai, by omega⟩, inc y hy a ha⟩

/-- Pairwise intersecting edges of a two-by-two bipartite graph cannot
cover all four endpoints. -/
private lemma grid24 (R N : Finset (Fin 11)) (F : Fin 7 → Finset (Fin 11))
    (good : Fin 7 → Prop) (cr : R.card = 2) (cn : N.card = 2)
    (cover : ∀ x, x ∈ R ∨ x ∈ N → ∃ a, good a ∧ x ∈ F a)
    (left : ∀ a, good a → ∃ x ∈ R, x ∈ F a)
    (right : ∀ a, good a → ∃ y ∈ N, y ∈ F a)
    (agree : ∀ a b, good a → good b →
      ∀ x ∈ R, x ∈ F a → ∀ y ∈ N, y ∈ F a →
      ∀ z ∈ R, z ∈ F b → ∀ t ∈ N, t ∈ F b → x = z ∨ y = t) : False := by
  obtain ⟨x, z, xz, pair⟩ := card_eq_two.mp cr
  have xr : x ∈ R := by simp [pair]
  have zr : z ∈ R := by simp [pair]
  obtain ⟨a, ha, ax⟩ := cover x (Or.inl xr)
  obtain ⟨b, hb, bz⟩ := cover z (Or.inl zr)
  obtain ⟨y, yn, ay⟩ := right a ha
  obtain ⟨t, tn, bt⟩ := right b hb
  have yt := (agree a b ha hb x xr ax y yn ay z zr bz t tn bt).resolve_left xz
  subst t
  obtain ⟨u, un, nu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset (Fin 11)).card < N.card by rw [card_singleton, cn]; decide)
  have uy : u ≠ y := fun e => nu (mem_singleton.mpr e)
  obtain ⟨c, hc, cu⟩ := cover u (Or.inr un)
  obtain ⟨v, vr, cv⟩ := left c hc
  have vx := (agree c a hc ha v vr cv u un cu x xr ax y yn ay).resolve_right uy
  have vz := (agree c b hc hb v vr cv u un cu z zr bz y yn bt).resolve_right uy
  exact xz (vx.symm.trans vz)

set_option maxHeartbeats 900000 in
/-- Suppose j sees just one member of the independent seven-set. If its
exterior degree were at most two, exchanging j into the seven-set would
leave at most three vertices in its unique row. On that row together
with the neighbors of j the incidence budget then forces a two-by-two
grid, incompatible with the pairwise intersections of the rows. -/
lemma single24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] :
    let L := (Sum.inl : Fin 7 → Fin 7 ⊕ Fin 11)
    let Z := (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
    let F := fun a => univ.filter (fun y => G.Adj (L a) (Z y))
    (∀ i j, ¬G.Adj (L i) (L j)) →
    (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) →
    (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
    G.CliqueFree 3 →
    Nat.card G.edgeSet ≤ 46 →
    (∀ a : Fin 7 ↪ (Fin 7 ⊕ Fin 11), (∀ i j, ¬G.Adj (a i) (a j)) →
      (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
    let S := fun y => univ.filter (fun a => G.Adj (L a) (Z y))
    (∀ y, (S y).Nonempty) →
    (∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
      (S j).card = 2 ∧ Disjoint (S j) (S k)) →
    let m := Nat.card (G.comap Z).edgeSet
    Nat.card G.edgeSet = (∑ y, (S y).card) + m →
    14 ≤ m → ∀ j : Fin 11, (S j).card = 1 → 3 ≤ (G.comap Z).degree j := by
  intro L Z F ind meet dom tri he mini S pos triple m split ml j hs
  by_contra! low
  obtain ⟨i, hi⟩ := card_eq_one.mp hs
  have row (a y) : y ∈ F a ↔ G.Adj (L a) (Z y) := by simp [F]
  have sup (a) : G.Adj (L a) (Z j) ↔ a = i := by
    have h : a ∈ S j ↔ a ∈ ({i} : Finset (Fin 7)) := by rw [hi]
    simpa only [S, mem_filter, mem_univ, true_and, mem_singleton] using h
  let X := G.comap Z
  let R := (F i).erase j
  let N := X.neighborFinset j
  let B := F i ∪ N
  let W := fun a => B.filter (fun y => G.Adj (L a) (Z y))
  have nbr (y) : y ∈ N ↔ G.Adj (Z j) (Z y) := X.mem_neighborFinset j y
  have ji := (sup i).mpr rfl
  have jf := (row i j).mpr ji
  have jb : j ∈ B := mem_union.mpr (Or.inl jf)
  have own : W i = F i := by
    ext y
    rw [show W i = B.filter (fun y => G.Adj (L i) (Z y)) from rfl, mem_filter, row]
    exact and_iff_right_of_imp (fun h => mem_union.mpr (Or.inl ((row _ _).mpr h)))
  have hf : (W i).card ≤ 3 := by
    have val := G.degree_eq_sum_if_adj (R := ℕ) (L i)
    rw [Nat.cast_id, Fintype.sum_sum_type] at val
    have no (a) : ¬G.Adj (L i) (.inl a) := ind i a
    simp only [no, if_false, sum_const_zero, zero_add, sum_boole, Nat.cast_id] at val
    have h := swap24 ind mini j i (fun a => (sup a).mp)
    rw [← degSplit24] at h
    change G.degree (L i) ≤ X.degree j + (S j).card at h
    change G.degree (L i) = (F i).card at val
    change X.degree j < 3 at low
    rw [own]
    omega
  have apart (a y z) (u : y ∈ F a) (v : z ∈ F a) : ¬G.Adj (Z y) (Z z) := fun e =>
    G.isIndepSet_neighborSet_of_triangleFree tri (L a) ((row a y).mp u) ((row a z).mp v) e.ne e
  have dis : Disjoint (F i) N :=
    disjoint_left.mpr (fun {y} fy ny => apart i j y jf fy ((nbr y).mp ny))
  have diff (x y) (xr : x ∈ R) (yn : y ∈ N) : x ≠ y :=
    fun e => disjoint_left.mp dis (mem_erase.mp xr).2 (e.symm ▸ yn)
  have rb (x) (xr : x ∈ R) : x ∈ B := mem_union.mpr (Or.inl (mem_erase.mp xr).2)
  have nb (y) (yn : y ∈ N) : y ∈ B := mem_union.mpr (Or.inr yn)
  have left (a) (ai : a ≠ i) : ∃ x ∈ R, x ∈ F a := by
    obtain ⟨x, u, v⟩ := meet a i ai
    have xj : x ≠ j := fun e => ai ((sup a).mp ((row _ _).mp (e ▸ u)))
    exact ⟨x, mem_erase.mpr ⟨xj, v⟩, u⟩
  have right (a) (ai : a ≠ i) : ∃ y ∈ N, y ∈ F a := by
    obtain ⟨y, u, v⟩ := dom a j (fun h => ai ((sup a).mp ((row _ _).mp h)))
    exact ⟨y, (nbr _).mpr v, u⟩
  have entry (a y) (u : y ∈ B) (v : y ∈ F a) : y ∈ W a :=
    mem_filter.mpr ⟨u, (row a y).mp v⟩
  have sub (a x y) (xr : x ∈ R) (xa : x ∈ F a) (yn : y ∈ N) (ya : y ∈ F a) :
      ({x,y} : Finset (Fin 11)) ⊆ W a := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact entry _ _ (rb _ xr) xa
    · rw [mem_singleton.mp h]
      exact entry _ _ (nb _ yn) ya
  have lower (a) (ai : a ≠ i) : 2 ≤ (W a).card := by
    obtain ⟨x, xr, xa⟩ := left a ai
    obtain ⟨y, yn, ya⟩ := right a ai
    rw [← card_pair (diff _ _ xr yn)]
    exact card_le_card (sub _ _ _ xr xa yn ya)
  have cross : (∑ y ∈ B, (S y).card) = ∑ a, (W a).card := by
    suffices h : (∑ y ∈ B, ∑ a, if G.Adj (L a) (Z y) then (1 : ℕ) else 0) =
        ∑ a, ∑ y ∈ B, if G.Adj (L a) (Z y) then (1 : ℕ) else 0 by
      simpa only [sum_boole, Nat.cast_id, S, W] using h
    exact sum_comm
  have size : B.card = (W i).card + X.degree j := by
    unfold B
    rw [own, card_union_of_disjoint dis, X.card_neighborFinset_eq_degree]
  obtain ⟨ci, dn, full⟩ := quota24 S W B i j (X.degree j) jb hs pos triple
    (by omega) (fun y hy a ha => mem_filter.mpr ⟨hy, (mem_filter.mp ha).2⟩)
    cross size hf (Nat.le_of_lt_succ low) lower
  have cr : R.card = 2 := by
    rw [own] at ci
    unfold R
    rw [card_erase_of_mem jf, ci]
  have cn : N.card = 2 := (X.card_neighborFinset_eq_degree j).trans dn
  let good := fun a => a ≠ i ∧ (W a).card = 2
  have eq (a x y) (ha : good a) (xr : x ∈ R) (xa : x ∈ F a) (yn : y ∈ N) (ya : y ∈ F a) :
      W a = {x,y} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (sub _ _ _ xr xa yn ya)
    rw [ha.2, card_pair (diff _ _ xr yn)]
  refine grid24 R N F good cr cn ?cover (fun a ha => left a ha.1) (fun a ha => right a ha.1) ?agree
  swap
  · intro a b ha hb x xr xa y yn ya z zr zb t tn tb
    by_cases ab : a = b
    · subst b
      have h : z ∈ W a := entry _ _ (rb z zr) zb
      rw [eq a x y ha xr xa yn ya, mem_insert, mem_singleton] at h
      exact Or.inl ((h.resolve_right (diff _ _ zr yn)).symm)
    obtain ⟨u, ua, ub⟩ := meet a b ab
    by_cases hu : u ∈ B
    · have ax := entry _ _ hu ua
      have bz := entry _ _ hu ub
      rw [eq a x y ha xr xa yn ya, mem_insert, mem_singleton] at ax
      rw [eq b z t hb zr zb tn tb, mem_insert, mem_singleton] at bz
      rcases ax with e | e <;> rcases bz with f | f
      · exact Or.inl (e.symm.trans f)
      · exact (diff _ _ xr tn (e.symm.trans f)).elim
      · exact (diff _ _ zr yn (f.symm.trans e)).elim
      · exact Or.inr (e.symm.trans f)
    obtain ⟨q, qi, edge⟩ := dom i u (fun h => hu (mem_union.mpr (Or.inl h)))
    have qj : q ≠ j := by
      intro e
      subst q
      exact hu (nb u ((nbr u).mpr edge.symm))
    have qr : q ∈ R := mem_erase.mpr ⟨qj, qi⟩
    left
    by_contra xz
    have pair : ({x,z} : Finset (Fin 11)) = R := by
      apply eq_of_subset_of_card_le
      · intro v hv
        rcases mem_insert.mp hv with rfl | h
        · exact xr
        · rw [mem_singleton.mp h]
          exact zr
      · rw [cr, card_pair xz]
    rw [← pair, mem_insert, mem_singleton] at qr
    rcases qr with e | e
    · exact apart a u x ua xa (e ▸ edge)
    · exact apart b u z ub zb (e ▸ edge)
  · intro x hx
    have xb : x ∈ B := hx.elim (rb x) (nb x)
    have xj : x ≠ j := by
      intro e
      subst x
      rcases hx with h | h
      · exact (mem_erase.mp h).1 rfl
      · exact disjoint_left.mp dis jf h
    obtain ⟨a, ha, wa⟩ := full x xb xj
    exact ⟨a, ha, (row a x).mpr (mem_filter.mp wa).2⟩

lemma extCap24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (ha : ∀ S : Finset (Fin 7 ⊕ Fin 11), G.IsIndepSet (S : Set _) → S.card ≤ 7)
    (j : Fin 11) :
    (G.comap (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)).degree j +
      (univ.filter (fun a : Fin 7 => G.Adj (.inl a) (.inr j))).card ≤ 7 := by
  rw [degSplit24, ← G.card_neighborFinset_eq_degree]
  apply ha
  rw [G.coe_neighborFinset]
  exact G.isIndepSet_neighborSet_of_triangleFree tri _

lemma count24 (S : Fin 11 → Finset (Fin 7)) (m : ℕ)
    (pos : ∀ j, (S j).Nonempty)
    (low : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
      (S j).card = 2 ∧ Disjoint (S j) (S k))
    (e : (∑ j, (S j).card) + m ≤ 46) (ml : 14 ≤ m) :
    let A := univ.filter fun j => (S j).card = 1
    let B := univ.filter fun j => (S j).card = 2
    let T := univ.filter fun j => (S j).card = 3
    m ≤ 2 + 3*A.card + 2*B.card + T.card ∧
      ((A.card = 0 ∧ 1 ≤ B.card ∧ B.card ≤ 3) ∨
       (A.card = 1 ∧ B.card = 0) ∨ (A.card = 1 ∧ B.card = 1) ∨
       (A.card = 2 ∧ B.card = 0)) := by
  intro A B T
  have p (j) : 4 ≤ (S j).card + (if (S j).card = 1 then 3 else 0) +
      (if (S j).card = 2 then 2 else 0) + (if (S j).card = 3 then 1 else 0) := by
    have h := card_pos.mpr (pos j)
    split_ifs <;> omega
  have t := sum_le_sum (s := univ) (fun j _ => p j)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,← sum_filter,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul] at t
  change 11*4 ≤ (∑ j, (S j).card) + A.card*3 + B.card*2 + T.card*1 at t
  have tb : T.card ≤ 11 := by simpa using card_le_univ T
  have ab : 0 < A.card + B.card := by omega
  refine ⟨by omega,?_⟩
  let C := A ∪ B
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    have h₁ : (S j).card = 1 := (mem_filter.mp ha).2
    have h₂ : (S j).card = 2 := (mem_filter.mp hb).2
    omega
  have cardC : C.card = A.card + B.card := card_union_of_disjoint dis
  by_cases big : 3 ≤ C.card
  · have small (j) (h : j ∈ C) : (S j).card ≤ 2 := by
      rcases mem_union.mp h with ha|hb
      · have h₁ : (S j).card = 1 := (mem_filter.mp ha).2
        omega
      · exact le_of_eq (mem_filter.mp hb).2
    have extra (j k : Fin 11) : ∃ l ∈ C, j ≠ l ∧ k ≠ l := by
      have lt : ({j,k} : Finset (Fin 11)).card < C.card := by
        have q := card_insert_le j ({k} : Finset (Fin 11))
        rw [card_singleton] at q
        omega
      obtain ⟨l,hl,hn⟩ := exists_mem_notMem_of_card_lt_card lt
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact ⟨l,hl,Ne.symm hn.1,Ne.symm hn.2⟩
    have pair (j) (hj : j ∈ C) (k) (hk : k ∈ C) (ne : j ≠ k) :
        (S j).card = 2 ∧ Disjoint (S j) (S k) := by
      obtain ⟨l,hl,hjl,hkl⟩ := extra j k
      exact low j k l ne hjl hkl (small j hj) (small k hk) (small l hl)
    have two (j) (hj : j ∈ C) : (S j).card = 2 := by
      obtain ⟨k,hk,hjk,_⟩ := extra j j
      exact (pair j hj k hk hjk).1
    have empty : A.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j h
      have h₁ : (S j).card = 1 := (mem_filter.mp h).2
      have h₂ := two j (mem_union.mpr (Or.inl h))
      omega
    have cap : (C.biUnion S).card ≤ 7 := by simpa using card_le_univ (C.biUnion S)
    rw [card_biUnion (fun j hj k hk ne => (pair j hj k hk ne).2),
      sum_congr rfl two,sum_const,smul_eq_mul] at cap
    omega
  · omega

namespace Local24

set_option maxHeartbeats 1300000 in
private lemma histogram (S T U : Finset (Fin 7)) (L : List ℕ)
    (h : U ⊆ S ∪ T) (hb : ∀ i ∈ L, i < 8)
    (h0 : L.count 0 + L.count 1 + L.count 2 + L.count 3 + L.count 5 +
      L.count 6 + L.count 7 = 7)
    (h1 : L.count 1 + L.count 3 + L.count 5 + L.count 7 = S.card)
    (h2 : L.count 2 + L.count 3 + L.count 6 + L.count 7 = T.card)
    (h3 : L.count 3 + L.count 7 = (S ∩ T).card)
    (h4 : L.count 4 = 0)
    (h5 : L.count 5 + L.count 7 = (U ∩ S).card)
    (h6 : L.count 6 + L.count 7 = (U ∩ T).card)
    (h7 : L.count 5 + L.count 6 + L.count 7 = U.card) :
    let r : Fin 7 → ℕ := fun j =>
      (if j ∈ S then 1 else 0) + (if j ∈ T then 2 else 0) + (if j ∈ U then 4 else 0)
    univ.val.map r = ↑(L : List ℕ) := by
  intro r
  apply Multiset.ext.mpr
  intro i
  rw [Multiset.count_map,Multiset.coe_count]
  change (univ.filter (fun j => i = r j)).card = L.count i
  by_cases hi : i < 8
  · have a0 := card_inter_add_card_sdiff (univ : Finset (Fin 7)) (S ∪ T)
    rw [univ_inter,card_univ,Fintype.card_fin] at a0
    have a := card_union_add_card_inter S T
    have a1 := card_inter_add_card_sdiff S T
    have a2 := card_inter_add_card_sdiff T S
    rw [inter_comm T S] at a2
    have a3 := card_inter_add_card_sdiff (S ∩ T) U
    rw [inter_comm (S ∩ T) U,← inter_assoc] at a3
    have a4 := card_union_add_card_inter (U ∩ S) (U ∩ T)
    rw [← inter_union_distrib_left,inter_eq_left.mpr h,
      show (U ∩ S) ∩ (U ∩ T) = U ∩ S ∩ T by ext; simp; tauto] at a4
    have a5 := card_inter_add_card_sdiff (U ∩ S) T
    have a6 := card_inter_add_card_sdiff (U ∩ T) S
    rw [show U ∩ T ∩ S = U ∩ S ∩ T by ext; simp; tauto] at a6
    have a7 := card_inter_add_card_sdiff (S \ T) U
    rw [inter_comm (S \ T) U,← inter_sdiff_assoc] at a7
    have a8 := card_inter_add_card_sdiff (T \ S) U
    rw [inter_comm (T \ S) U,← inter_sdiff_assoc] at a8
    interval_cases i
    · have e : univ.filter (fun j => 0 = r j) = univ \ (S ∪ T) := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
    · have e : univ.filter (fun j => 1 = r j) = (S \ T) \ U := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
    · have e : univ.filter (fun j => 2 = r j) = (T \ S) \ U := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
    · have e : univ.filter (fun j => 3 = r j) = (S ∩ T) \ U := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
    · have e : univ.filter (fun j => 4 = r j) = ∅ := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e,card_empty]
      omega
    · have e : univ.filter (fun j => 5 = r j) = (U ∩ S) \ T := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
    · have e : univ.filter (fun j => 6 = r j) = (U ∩ T) \ S := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
    · have e : univ.filter (fun j => 7 = r j) = U ∩ S ∩ T := by
        ext j
        have hu : j ∈ U → j ∈ S ∨ j ∈ T := fun p => mem_union.mp (h p)
        by_cases x : j ∈ S <;> by_cases y : j ∈ T <;> by_cases z : j ∈ U <;>
          simp [r,x,y,z] at hu ⊢
      rw [e]
      omega
  · have hn : i ∉ L := fun ht => hi (hb i ht)
    have e : univ.filter (fun j => i = r j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hz := (mem_filter.mp hj).2
      unfold r at hz
      split_ifs at hz <;> omega
    rw [e,card_empty,List.count_eq_zero.mpr hn]

lemma rowsA (S T U : Finset (Fin 7)) (hS : S.card = 3) (hT : T.card = 3)
    (hU : U.card = 1) (hu : U ⊆ T) (hd : Disjoint S U) (hi : (S ∩ T).card = 2) :
    let r : Fin 7 → ℕ := fun j =>
      (if j ∈ S then 1 else 0) + (if j ∈ T then 2 else 0) + (if j ∈ U then 4 else 0)
    univ.val.map r = ↑([0,0,0,1,3,3,6] : List ℕ) := by
  have h : U ⊆ S ∪ T := fun _ h => mem_union.mpr (Or.inr (hu h))
  have hs : (U ∩ S).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hd.symm,card_empty]
  have ht : (U ∩ T).card = 1 := by rw [inter_eq_left.mpr hu,hU]
  apply histogram S T U [0,0,0,1,3,3,6] h
  · decide
  · decide
  · rw [hS]; decide
  · rw [hT]; decide
  · rw [hi]; decide
  · decide
  · rw [hs]; decide
  · rw [ht]; decide
  · rw [hU]; decide

lemma rowsB (S T U : Finset (Fin 7)) (hS : S.card = 3) (hT : T.card = 3)
    (hU : U.card = 2) (hu : U ⊆ S ∪ T) (hs : (U ∩ S).card = 1)
    (ht : (U ∩ T).card = 1) (hi : (S ∩ T).card = 2) :
    let r : Fin 7 → ℕ := fun j =>
      (if j ∈ S then 1 else 0) + (if j ∈ T then 2 else 0) + (if j ∈ U then 4 else 0)
    univ.val.map r = ↑([0,0,0,3,3,5,6] : List ℕ) := by
  apply histogram S T U [0,0,0,3,3,5,6] hu
  · decide
  · decide
  · rw [hS]; decide
  · rw [hT]; decide
  · rw [hi]; decide
  · decide
  · rw [hs]; decide
  · rw [ht]; decide
  · rw [hU]; decide

lemma rowsC (S T U : Finset (Fin 7)) (hS : S.card = 3) (hT : T.card = 3)
    (hU : U.card = 1) (hu : U ⊆ T) (hd : Disjoint S U) (hi : (S ∩ T).card = 1) :
    let r : Fin 7 → ℕ := fun j =>
      (if j ∈ S then 1 else 0) + (if j ∈ T then 2 else 0) + (if j ∈ U then 4 else 0)
    univ.val.map r = ↑([0,0,1,1,2,3,6] : List ℕ) := by
  have h : U ⊆ S ∪ T := fun _ h => mem_union.mpr (Or.inr (hu h))
  have hs : (U ∩ S).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hd.symm,card_empty]
  have ht : (U ∩ T).card = 1 := by rw [inter_eq_left.mpr hu,hU]
  apply histogram S T U [0,0,1,1,2,3,6] h
  · decide
  · decide
  · rw [hS]; decide
  · rw [hT]; decide
  · rw [hi]; decide
  · decide
  · rw [hs]; decide
  · rw [ht]; decide
  · rw [hU]; decide

lemma rowsD (S T U : Finset (Fin 7)) (hS : S.card = 3) (hT : T.card = 3)
    (hU : U.card = 2) (hu : U ⊆ S ∪ T) (hs : (U ∩ S).card = 1)
    (ht : (U ∩ T).card = 2) (hi : (S ∩ T).card = 1) :
    let r : Fin 7 → ℕ := fun j =>
      (if j ∈ S then 1 else 0) + (if j ∈ T then 2 else 0) + (if j ∈ U then 4 else 0)
    univ.val.map r = ↑([0,0,1,1,2,6,7] : List ℕ) := by
  apply histogram S T U [0,0,1,1,2,6,7] hu
  · decide
  · decide
  · rw [hS]; decide
  · rw [hT]; decide
  · rw [hi]; decide
  · decide
  · rw [hs]; decide
  · rw [ht]; decide
  · rw [hU]; decide

end Local24

lemma reorder23 (r q : Fin 7 → ℕ)
    (h : (univ : Finset (Fin 7)).val.map r = (univ : Finset (Fin 7)).val.map q) :
    ∃ s : Equiv.Perm (Fin 7), ∀ j, r (s j) = q j := by
  have size (x : ℕ) : Fintype.card {j // q j = x} = Fintype.card {j // r j = x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have counts := congrArg (Multiset.count x) h.symm
    simpa only [Multiset.count_map, eq_comm (a := x), Finset.card, Finset.filter_val] using counts
  let e (x : ℕ) := Fintype.equivOfCardEq (size x)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma pack24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} (a b c : Fin 11)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r q : Fin 7 → ℕ)
    (multi : univ.val.map r = univ.val.map q)
    (u v : ℕ)
    (digits : ∀ j,
      (G.Adj (.inr a) (.inl j) ↔ (r j).testBit 0 = true) ∧
      (G.Adj (.inr b) (.inl j) ↔ (r j).testBit u = true) ∧
      (G.Adj (.inr c) (.inl j) ↔ (r j).testBit v = true))
    (k : ℕ) (hk : k ∈ [13471746,14004224,14029312,16388608])
    (p : G.Adj (.inr a) (.inr b) ↔ k.testBit 0 = true)
    (f : G.Adj (.inr a) (.inr c) ↔ k.testBit 1 = true)
    (g : G.Adj (.inr b) (.inr c) ↔ k.testBit 2 = true)
    (table : ∀ j, (q j).testBit 0 = k.testBit (3*(j.val+1)+0) ∧
      (q j).testBit u = k.testBit (3*(j.val+1)+1) ∧
      (q j).testBit v = k.testBit (3*(j.val+1)+2)) :
  ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
    ∃ c ∈ ([13471746,14004224,14029312,16388608] : List ℕ),
      (∀ i j, i < j → (G.Adj (Sum.inr (t i)) (Sum.inr (t j)) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (Sum.inr (t i)) (Sum.inl (s j)) ↔ c.testBit (3*(j.val+1)+i.val) = true) := by
  obtain ⟨s,hs⟩ := reorder23 r q multi
  let t : Fin 3 ↪ Fin 11 := ⟨![a,b,c], by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (ab h).elim
    | exact (ac h).elim
    | exact (bc h).elim
    | exact (ab h.symm).elim
    | exact (ac h.symm).elim
    | exact (bc h.symm).elim⟩
  refine ⟨t, s, k, hk, ?_, ?_⟩
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first | exact p | exact f | exact g | contradiction
  · intro i j
    obtain ⟨d,e,l⟩ := digits (s j)
    obtain ⟨r₀,r₁,r₂⟩ := table j
    rw [hs j, r₀] at d
    rw [hs j, r₁] at e
    rw [hs j, r₂] at l
    fin_cases i
    · exact d
    · exact e
    · exact l

private lemma digits24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (a b c : Fin 11) :
    let S := fun j => univ.filter (fun i => G.Adj (.inl i) (.inr j))
    let r : Fin 7 → ℕ := fun j =>
      (if j ∈ S a then 1 else 0) + (if j ∈ S b then 2 else 0) + (if j ∈ S c then 4 else 0)
    ∀ j, (G.Adj (.inr a) (.inl j) ↔ (r j).testBit 0 = true) ∧
      (G.Adj (.inr b) (.inl j) ↔ (r j).testBit 1 = true) ∧
      (G.Adj (.inr c) (.inl j) ↔ (r j).testBit 2 = true) := by
  intro S r j
  have mem (x : Fin 11) : G.Adj (.inr x) (.inl j) ↔ j ∈ S x := by
    rw [G.adj_comm]; simp [S]
  rw [mem,mem,mem]
  by_cases ha : j ∈ S a <;> by_cases hb : j ∈ S b <;> by_cases hc : j ∈ S c <;>
    simp [r,ha,hb,hc] <;> decide

private lemma witness24 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (x y z : Fin 11) :
    let Z := (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
    let S := fun j => univ.filter (fun i => G.Adj (.inl i) (Z j))
    (S y).card = 3 → (S z).card = 3 →
    (((S x).card = 1 ∧ S x ⊆ S y ∧ Disjoint (S z) (S x) ∧
      (S z ∩ S y).card = 1 + (if G.Adj (Z z) (Z x) then 1 else 0)) ∨
     ((S x).card = 2 ∧ S x ⊆ S z ∪ S y ∧ (S x ∩ S z).card = 1 ∧
      (S z ∩ S y).card + (S x ∩ S y).card = 3)) →
  ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
    ∃ c ∈ ([13471746,14004224,14029312,16388608] : List ℕ),
      (∀ i j, i < j → (G.Adj (Sum.inr (t i)) (Sum.inr (t j)) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (Sum.inr (t i)) (Sum.inl (s j)) ↔ c.testBit (3*(j.val+1)+i.val) = true) := by
  intro Z S hy hz h
  have dis (a b) (p : 0 < (S a ∩ S b).card) : ¬G.Adj (Z a) (Z b) := by
    obtain ⟨i,hi⟩ := card_pos.mp p
    obtain ⟨ia,ib⟩ := mem_inter.mp hi
    intro e
    exact G.isIndepSet_neighborSet_of_triangleFree tri (.inl i)
      (mem_filter.mp ia).2 (mem_filter.mp ib).2 e.ne e
  have bounds : (S x).card ≤ 2 ∧ 0 < (S z ∩ S y).card ∧
      (S z ∩ S y).card < 3 ∧ 0 < (S x ∩ S y).card := by
    rcases h with ⟨hx,sub,_,eq⟩ | ⟨hx,sub,one,eq⟩
    · rw [inter_eq_left.mpr sub]
      split at eq <;> omega
    · have le : (S x ∩ S y).card ≤ (S x).card := card_le_card inter_subset_left
      have union : S x ∩ S z ∪ S x ∩ S y = S x := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
      have b := card_union_le (S x ∩ S z) (S x ∩ S y)
      rw [union] at b
      omega
  obtain ⟨hx,lo,hi,pos⟩ := bounds
  have zx : z ≠ x := by intro eq; rw [eq] at hz; omega
  have yx : y ≠ x := by intro eq; rw [eq] at hy; omega
  have zy : z ≠ y := by intro eq; rw [eq,inter_self] at hi; omega
  have nzy := dis z y lo
  have nxy := dis x y pos
  have nyx : ¬ G.Adj (Z y) (Z x) := fun e => nxy e.symm
  let r : Fin 7 → ℕ := fun j =>
    (if j ∈ S z then 1 else 0) + (if j ∈ S y then 2 else 0) + (if j ∈ S x then 4 else 0)
  have d := digits24 (G := G) z y x
  rcases h with ⟨h₁,sub,sep,eq⟩ | ⟨h₂,sub,one,eq⟩
  · split at eq
    next e =>
      have rows := Local24.rowsA _ _ _ hz hy h₁ sub sep eq
      exact pack24 z y x zy zx yx r ![0,0,0,1,3,3,6] rows 1 2 d 13471746 (by decide)
        (iff_of_false nzy (by decide)) (iff_of_true e (by decide))
        (iff_of_false nyx (by decide)) (by decide +kernel)
    next e =>
      have rows := Local24.rowsC _ _ _ hz hy h₁ sub sep eq
      exact pack24 z x y zx zy yx.symm r ![0,0,1,1,2,3,6] rows 2 1
        (fun j => ⟨(d j).1,(d j).2.2,(d j).2.1⟩) 14029312 (by decide)
        (iff_of_false e (by decide)) (iff_of_false nzy (by decide))
        (iff_of_false nxy (by decide)) (by decide +kernel)
  · have nzx : ¬ G.Adj (Z z) (Z x) := fun e => dis x z (by omega) e.symm
    by_cases ht : (S x ∩ S y).card = 1
    · have rows := Local24.rowsB _ _ _ hz hy h₂ sub one ht (by omega)
      exact pack24 z y x zy zx yx r ![0,0,0,3,3,5,6] rows 1 2 d 14004224 (by decide)
        (iff_of_false nzy (by decide)) (iff_of_false nzx (by decide))
        (iff_of_false nyx (by decide)) (by decide +kernel)
    · have rows := Local24.rowsD _ _ _ hz hy h₂ sub one (by omega) (by omega)
      exact pack24 z x y zx zy yx.symm r ![0,0,1,1,2,6,7] rows 2 1
        (fun j => ⟨(d j).1,(d j).2.2,(d j).2.1⟩) 16388608 (by decide)
        (iff_of_false nzx (by decide)) (iff_of_false nzy (by decide))
        (iff_of_false nxy (by decide)) (by decide +kernel)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3
  intro V L Z G _ F ind _ meet dom tri cm ha edges mini S pos low m splitE _ block lo hi
  let X := G.comap Z
  let A := univ.filter fun j => (S j).card = 1
  let B := univ.filter fun j => (S j).card = 2
  let T := univ.filter fun j => (S j).card = 3
  have cap : ∀ j, X.degree j + (S j).card ≤ 7 := extCap24 tri ha
  have one : ∀ j, (S j).card = 1 → 3 ≤ X.degree j :=
    single24 ind meet dom tri edges mini pos low splitE lo
  have budget : (∑ j, (S j).card) + m ≤ 46 := splitE.symm.trans_le edges
  obtain ⟨bound,cases⟩ := count24 S m pos low budget lo
  change m ≤ 2 + 3*A.card + 2*B.card + T.card at bound
  change (A.card = 0 ∧ 1 ≤ B.card ∧ B.card ≤ 3) ∨
    (A.card = 1 ∧ B.card = 0) ∨ (A.card = 1 ∧ B.card = 1) ∨
    (A.card = 2 ∧ B.card = 0) at cases
  have singles (a : 1 ≤ A.card) (aa : A.card ≤ 2) (b : B.card = 0) :
      ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
        (S x).card = 1 ∧ S x ⊆ S y ∧ Disjoint (S z) (S x) ∧
      (S z ∩ S y).card = 1 + (if G.Adj (Z z) (Z x) then 1 else 0) :=
    h2 G ind tri cm edges low block lo hi pos cap one a aa b
      (show m ≤ 2 + 3*A.card + T.card by omega)
  rcases cases with ⟨a,b,c⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨x,y,z,hy,hz,h⟩ := h1 G ind tri cm edges low block lo hi pos cap a b c
      (show m ≤ 2 + 2*B.card + T.card by omega)
    exact witness24 tri x y z hy hz (.inr h)
  · obtain ⟨x,y,z,hy,hz,h⟩ := singles a.ge (by omega) b
    exact witness24 tri x y z hy hz (.inl h)
  · have mix : ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
        (S x).card ≤ 2 ∧ ¬G.Adj (Z z) (Z x) ∧ S x ⊆ S z ∪ S y ∧
        (S x ∩ S z).card + 1 = (S x).card ∧
        (S z ∩ S y).card + (S x ∩ S y).card = (S x).card + 1 :=
      h3 G ind tri cm edges low block lo hi pos cap one a b (show m ≤ 7 + T.card by omega)
    obtain ⟨x,y,z,hy,hz,small,na,sub,sz,sum⟩ := mix
    suffices h : ((S x).card = 1 ∧ S x ⊆ S y ∧ Disjoint (S z) (S x) ∧
      (S z ∩ S y).card = 1 + (if G.Adj (Z z) (Z x) then 1 else 0)) ∨
      ((S x).card = 2 ∧ S x ⊆ S z ∪ S y ∧ (S x ∩ S z).card = 1 ∧
      (S z ∩ S y).card + (S x ∩ S y).card = 3) from witness24 tri x y z hy hz h
    by_cases hx : (S x).card = 2
    · exact .inr ⟨hx,sub,by omega,by omega⟩
    have se : Disjoint (S x) (S z) := disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (by omega))
    have sy : S x ⊆ S y := by
      intro i hi
      exact (mem_union.mp (sub hi)).resolve_left (disjoint_left.mp se hi)
    rw [inter_eq_left.mpr sy] at sum
    refine .inl ⟨by omega,sy,se.symm,?_⟩
    rw [if_neg na]
    omega
  · obtain ⟨x,y,z,hy,hz,h⟩ := singles (by omega) a.le b
    exact witness24 tri x y z hy hz (.inl h)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
