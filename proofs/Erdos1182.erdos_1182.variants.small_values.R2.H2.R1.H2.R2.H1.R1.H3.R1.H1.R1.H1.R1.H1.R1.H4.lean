import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374706
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376867
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377434
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/-!
# The last exterior edge interval

At most thirty edges meet the independent seven-set. Count supports
of size below three, then relabel the seven colors. There are seven
possible families of supports of size other than three.

Work with the set of distinct supports. Each pair of colors occurs
together. Every support needs a disjoint neighbor for each missing
color. If a singleton and a triple give the desired profile with a
third support, they cannot be used as neighbors in a counterexample.

Each node of the search below requests one such witness. We verify
both the request and all surviving choices by kernel reduction.
The exceptional family has two singleton vertices with identical
remaining incidences. An exchange in the independent set excludes it.
Reordering the seven colors recovers the exact binary code.
-/

open Finset SimpleGraph

def cols25 (u : ℕ) : Finset (Fin 7) := univ.filter fun a => u.testBit a.val

lemma convert25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] :
    let L : Fin 7 → Fin 7 ⊕ Fin 11 := Sum.inl
    let Z : Fin 11 → Fin 7 ⊕ Fin 11 := Sum.inr
    let F := fun i => univ.filter (fun j => G.Adj (L i) (Z j))
    (∀ i l, i ≠ l → ∃ j, j ∈ F i ∧ j ∈ F l) →
    (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
    G.CliqueFree 3 →
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (¬∃ x y z, (S x).card = 1 ∧ (S y).card = 3 ∧ (S z).card = 3 ∧
      S x ⊆ S y ∧ (S z ∩ S y).card = 2 ∧ G.Adj (Z z) (Z x)) →
    ∀ p : Equiv.Perm (Fin 7),
    let c := fun j => Nat.ofBits (fun a : Fin 7 => decide (p a ∈ S j))
    let C := univ.image c
    (∀ j, c j < 128 ∧ (cols25 (c j)).card = (S j).card) ∧
    (∀ i k : Fin 7, i ≠ k → ∃ v ∈ C, i ∈ cols25 v ∧ k ∈ cols25 v) ∧
    (∀ u ∈ C, ∀ i : Fin 7, i ∉ cols25 u →
      ∃ v ∈ C, i ∈ cols25 v ∧ Disjoint (cols25 u) (cols25 v) ∧
      ∀ x ∈ C, ∀ z ∈ C, ((u = x ∧ v = z) ∨ (u = z ∧ v = x)) →
      (cols25 x).card = 1 → (cols25 z).card = 3 →
      ∀ y ∈ C, (cols25 y).card = 3 → cols25 x ⊆ cols25 y →
        (cols25 z ∩ cols25 y).card ≠ 2) := by
  intro L Z F meet dom tri S nohit p c C
  have mem (i : Fin 7) (j : Fin 11) : i ∈ cols25 (c j) ↔ p i ∈ S j := by
    simp only [cols25, mem_filter, mem_univ, true_and, c, Nat.testBit_ofBits,
      dif_pos i.isLt, decide_eq_true_eq]
  have link (i : Fin 7) (j : Fin 11) : i ∈ cols25 (c j) ↔ j ∈ F (p i) := by
    rw [mem]
    simp only [F, S, mem_filter, mem_univ, true_and]
  have reindex (j : Fin 11) : S j = (cols25 (c j)).map p.toEmbedding := by
    ext k
    obtain ⟨i, rfl⟩ := p.surjective k
    change p i ∈ S j ↔ p.toEmbedding i ∈ (cols25 (c j)).map p.toEmbedding
    rw [mem_map', mem]
  have avoid (x z : Fin 11) (adj : G.Adj (Z z) (Z x))
      (hx : (cols25 (c x)).card = 1) (hz : (cols25 (c z)).card = 3)
      (y : Fin 11) (hy : (cols25 (c y)).card = 3)
      (sub : cols25 (c x) ⊆ cols25 (c y))
      (hcap : (cols25 (c z) ∩ cols25 (c y)).card = 2) : False := by
    apply nohit
    refine ⟨x, y, z, ?_, ?_, ?_, ?_, ?_, adj⟩
    · rw [reindex, card_map, hx]
    · rw [reindex, card_map, hy]
    · rw [reindex, card_map, hz]
    · rw [reindex x, reindex y, map_subset_map]
      exact sub
    · rw [reindex z, reindex y, ← map_inter, card_map, hcap]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨Nat.ofBits_lt_two_pow _, ?_⟩
    rw [reindex, card_map]
  · intro i k ne
    obtain ⟨j, ij, kj⟩ := meet (p i) (p k) (p.injective.ne ne)
    exact ⟨c j, mem_image_of_mem c (mem_univ j), (link i j).mpr ij, (link k j).mpr kj⟩
  · intro u hu i miss
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    obtain ⟨t, ht, edge⟩ := dom (p i) j (fun h => miss ((link i j).mpr h))
    refine ⟨c t, mem_image_of_mem c (mem_univ t), (link i t).mpr ht, ?_, ?_⟩
    · refine disjoint_left.mpr ?_
      intro a aj at'
      exact G.isIndepSet_neighborSet_of_triangleFree tri (L (p a))
        (mem_filter.mp ((mem a j).mp aj)).2 (mem_filter.mp ((mem a t).mp at')).2 edge.ne edge
    · intro x _ z _ pair hx hz y hy hsize sub hcap
      obtain ⟨b, _, rfl⟩ := mem_image.mp hy
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact avoid j t edge.symm hx hz b hsize sub hcap
      · exact avoid t j edge hx hz b hsize sub hcap

open Finset SimpleGraph

lemma degSplit25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] (j : Fin 11) :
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
private lemma swap25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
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

/-- Suppose that the rows of two distinct singleton colors coincide
apart from the singleton columns. Domination forces an edge between the
two singleton vertices. Each needs at least as many exterior neighbors
as the number of shared columns, by the two exchanges. These three
sets of exterior vertices are pairwise disjoint by triangle-freeness. -/
lemma twins25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] :
    let L := (Sum.inl : Fin 7 → Fin 7 ⊕ Fin 11)
    let Z := (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
    let F := fun a => univ.filter (fun y => G.Adj (L a) (Z y))
    (∀ i j, ¬G.Adj (L i) (L j)) →
    (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
    G.CliqueFree 3 →
    (∀ a : Fin 7 ↪ (Fin 7 ⊕ Fin 11), (∀ i j, ¬G.Adj (a i) (a j)) →
      (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
    let S := fun y => univ.filter (fun a => G.Adj (L a) (Z y))
    ∀ {x w : Fin 11} {i k : Fin 7}, x ≠ w → i ≠ k → S x = {i} → S w = {k} →
      (∀ y, y ≠ x → y ≠ w → (i ∈ S y ↔ k ∈ S y)) →
      4 ≤ (univ.filter (fun y => i ∈ S y ∧ k ∈ S y)).card → False := by
  intro L Z F ind dom tri mini S x w i k _ ik sx sw same many
  let X := G.comap Z
  let N := fun t => X.neighborFinset t
  let C := univ.filter (fun y => i ∈ S y ∧ k ∈ S y)
  change 4 ≤ C.card at many
  have row (a y) : y ∈ F a ↔ a ∈ S y := by simp [F, S]
  have edge (a y) : a ∈ S y ↔ G.Adj (L a) (Z y) := by simp [S]
  have nbr (u v) : v ∈ N u ↔ G.Adj (Z u) (Z v) := X.mem_neighborFinset u v
  have xi : i ∈ S x := by rw [sx]; exact mem_singleton_self _
  have wk : k ∈ S w := by rw [sw]; exact mem_singleton_self _
  have xk : k ∉ S x := by rw [sx, mem_singleton]; exact ik.symm
  have wi : i ∉ S w := by rw [sw, mem_singleton]; exact ik
  have avoid {u v t} (a : G.Adj u v) (b : G.Adj u t) : ¬G.Adj v t :=
    fun h => G.isIndepSet_neighborSet_of_triangleFree tri u a b h.ne h
  have adj : G.Adj (Z x) (Z w) := by
    obtain ⟨y, hy, h⟩ := dom k x (fun f => xk ((row _ _).mp f))
    by_cases yw : y = w
    · exact yw ▸ h
    have yx : y ≠ x := fun e => h.ne (congrArg Z e.symm)
    have iy := (same y yx yw).mpr ((row k y).mp hy)
    exact (avoid ((edge _ _).mp xi) ((edge _ _).mp iy) h).elim
  have lower (u a) (su : S u = {a}) (ou : u ∉ C) (all : ∀ y ∈ C, a ∈ S y) :
      C.card ≤ (N u).card := by
    have one (b) (h : G.Adj (L b) (Z u)) : b = a := by
      have := (edge b u).mpr h
      rwa [su, mem_singleton] at this
    have h := swap25 ind mini u a one
    rw [← degSplit25] at h
    change G.degree (L a) ≤ X.degree u + (S u).card at h
    rw [su, card_singleton] at h
    have sub : insert u C ⊆ F a := by
      intro y hy
      apply (row a y).mpr
      rcases mem_insert.mp hy with rfl | e
      · rw [su]
        exact mem_singleton_self _
      · exact all y e
    have size := card_le_card sub
    rw [card_insert_of_notMem ou] at size
    have val := G.degree_eq_sum_if_adj (R := ℕ) (L a)
    rw [Nat.cast_id, Fintype.sum_sum_type] at val
    have no (b) : ¬G.Adj (L a) (.inl b) := ind a b
    simp only [no, if_false, sum_const_zero, zero_add, sum_boole, Nat.cast_id] at val
    change G.degree (L a) = (F a).card at val
    unfold N
    rw [X.card_neighborFinset_eq_degree]
    omega
  have a := lower x i sx (fun h => xk (mem_filter.mp h).2.2) (fun _ h => (mem_filter.mp h).2.1)
  have b := lower w k sw (fun h => wi (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have dis : Disjoint (N x) (N w) := by
    apply Finset.disjoint_left.mpr
    intro y hx hw
    exact avoid adj ((nbr _ _).mp hx) ((nbr _ _).mp hw)
  have sep : Disjoint (N x ∪ N w) C := by
    apply Finset.disjoint_left.mpr
    intro y hy hc
    obtain ⟨yi, yk⟩ := (mem_filter.mp hc).2
    rcases mem_union.mp hy with h | h
    · exact avoid ((edge _ _).mp xi) ((edge _ _).mp yi) ((nbr _ _).mp h)
    · exact avoid ((edge _ _).mp wk) ((edge _ _).mp yk) ((nbr _ _).mp h)
  have cap := card_le_univ (N x ∪ N w ∪ C)
  rw [card_union_of_disjoint sep, card_union_of_disjoint dis, Fintype.card_fin] at cap
  omega

/-- Two equal singleton columns would form an independent eight-set
with the six rows other than their unique neighbor. -/
lemma uniq25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] :
    let L := (Sum.inl : Fin 7 → Fin 7 ⊕ Fin 11)
    let Z := (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
    G.CliqueFree 3 →
    (∀ A : Finset (Fin 7 ⊕ Fin 11), G.IsIndepSet (A : Set _) → A.card ≤ 7) →
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (∀ i j, ¬G.Adj (L i) (L j)) →
    ∀ j k, (S j).card = 1 → S j = S k → j = k := by
  intro L Z tri ha S ind j k hcard eq
  by_contra jk
  obtain ⟨i, hi⟩ := card_eq_one.mp hcard
  let a : Fin 7 ↪ (Fin 7 ⊕ Fin 11) := ⟨L, fun _ _ h => Sum.inl.inj h⟩
  let b : Fin 11 ↪ (Fin 7 ⊕ Fin 11) := ⟨Z, fun _ _ h => Sum.inr.inj h⟩
  let A := univ.erase i
  let B := ({j,k} : Finset (Fin 11))
  have edge (u v) : G.Adj (a u) (b v) ↔ u ∈ S v := by
    change G.Adj (L u) (Z v) ↔ u ∈ S v
    simp [S]
  have one (v) (h : v ∈ B) : S v = {i} := by
    rcases mem_insert.mp h with e | e
    · exact e.symm ▸ hi
    · rw [mem_singleton.mp e, ← eq, hi]
  have both (v) (h : v ∈ B) : G.Adj (a i) (b v) :=
    (edge _ _).mpr (by rw [one v h]; exact mem_singleton_self _)
  have miss (u) (hu : u ∈ A) (v) (hv : v ∈ B) : ¬G.Adj (a u) (b v) := by
    intro h
    have e := (edge _ _).mp h
    rw [one v hv, mem_singleton] at e
    exact (mem_erase.mp hu).1 e
  have dis : Disjoint (A.map a) (B.map b) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨u, _, rfl⟩ := mem_map.mp hv
    obtain ⟨y, _, h⟩ := mem_map.mp hw
    cases h
  have bound := ha (A.map a ∪ B.map b) (by
    intro u hu v hv _
    rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with h' | h' <;>
      obtain ⟨s, hs, rfl⟩ := mem_map.mp h <;> obtain ⟨t, ht, rfl⟩ := mem_map.mp h'
    · exact ind s t
    · exact miss s hs t ht
    · exact fun e => miss t ht s hs e.symm
    · exact fun e => G.isIndepSet_neighborSet_of_triangleFree tri (a i)
        (both s hs) (both t ht) e.ne e)
  rw [card_union_of_disjoint dis, card_map, card_map] at bound
  unfold A B at bound
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, card_pair jk] at bound
  omega

/-- The exceptional support image has exactly the two singleton masks
1 and 2. Four of its other masks contain both low bits, and all the
remaining masks contain neither. -/
lemma finish25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj] :
    let L := (Sum.inl : Fin 7 → Fin 7 ⊕ Fin 11)
    let Z := (Sum.inr : Fin 11 → Fin 7 ⊕ Fin 11)
    let F := fun a => univ.filter (fun y => G.Adj (L a) (Z y))
    (∀ i j, ¬G.Adj (L i) (L j)) →
    (∀ i j, j ∉ F i → ∃ t ∈ F i, G.Adj (Z j) (Z t)) →
    G.CliqueFree 3 →
    (∀ a : Fin 7 ↪ (Fin 7 ⊕ Fin 11), (∀ i j, ¬G.Adj (a i) (a j)) →
      (∑ i, G.degree (L i)) ≤ ∑ i, G.degree (a i)) →
    let S := fun y => univ.filter (fun a => G.Adj (L a) (Z y))
    (∀ j k, (S j).card = 1 → S j = S k → j = k) →
    ∀ p : Equiv.Perm (Fin 7), ∀ c : Fin 11 → ℕ,
      (∀ j (a : Fin 7), (c j).testBit a.val = true ↔ p a ∈ S j) →
      univ.image c = {1,2,15,19,28,35,44,67,76,112} → False := by
  intro L Z F ind dom tri mini S unique p c spec image
  have pick (n) (hn : n ∈ ({1,2,15,19,28,35,44,67,76,112} : Finset ℕ)) :
      ∃ j, c j = n := by
    rw [← image] at hn
    obtain ⟨j, _, h⟩ := mem_image.mp hn
    exact ⟨j, h⟩
  obtain ⟨x, hx⟩ := pick 1 (by decide)
  obtain ⟨w, hw⟩ := pick 2 (by decide)
  have xw : x ≠ w := by intro e; subst w; omega
  have ik : p 0 ≠ p 1 := p.injective.ne (by decide)
  have sx : S x = {p 0} := by
    ext i
    obtain ⟨a, rfl⟩ := p.surjective i
    rw [← spec, hx, mem_singleton, p.injective.eq_iff]
    fin_cases a <;> decide
  have sw : S w = {p 1} := by
    ext i
    obtain ⟨a, rfl⟩ := p.surjective i
    rw [← spec, hw, mem_singleton, p.injective.eq_iff]
    fin_cases a <;> decide
  have eq (y z) (h : c y = c z) : S y = S z := by
    ext i
    obtain ⟨a, rfl⟩ := p.surjective i
    rw [← spec, ← spec, h]
  refine twins25 (G := G) ind dom tri mini xw ik sx sw ?_ ?_
  · intro y yx yw
    have v : c y ∈ ({1,2,15,19,28,35,44,67,76,112} : Finset ℕ) := by
      rw [← image]
      exact mem_image_of_mem c (mem_univ y)
    have low (n) (h : n ∈ ({1,2,15,19,28,35,44,67,76,112} : Finset ℕ)) :
        n = 1 ∨ n = 2 ∨ (n.testBit 0 = true ↔ n.testBit 1 = true) := by
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases low _ v with e | e | e
    · exact (yx (unique x y (by rw [sx, card_singleton]) (eq _ _ (hx.trans e.symm))).symm).elim
    · exact (yw (unique w y (by rw [sw, card_singleton]) (eq _ _ (hw.trans e.symm))).symm).elim
    · rw [← spec, ← spec]
      exact e
  · let U := univ.filter (fun y => p 0 ∈ S y ∧ p 1 ∈ S y)
    have sub : ({15,19,35,67} : Finset ℕ) ⊆ U.image c := by
      intro n hn
      have both : n ∈ ({1,2,15,19,28,35,44,67,76,112} : Finset ℕ) ∧
          n.testBit 0 = true ∧ n.testBit 1 = true := by
        simp only [mem_insert, mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> decide
      obtain ⟨y, h⟩ := pick n both.1
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, ?_⟩, h⟩
      rw [← spec, ← spec, h]
      exact both.2
    have size := (card_le_card sub).trans card_image_le
    exact (show 4 ≤ ({15,19,35,67} : Finset ℕ).card by decide).trans size

open Finset SimpleGraph

set_option maxHeartbeats 600000 in
/-- Match the four membership classes with the seven three-bit digits
of the specified profile. The class sizes are three, one, two and one. -/
private lemma order25 (A B C : Finset (Fin 7))
    (a : A.card = 3) (b : B.card = 3) (c : C.card = 1)
    (sub : C ⊆ B) (dis : Disjoint A C) (ab : (A ∩ B).card = 2) :
    ∃ s : Equiv.Perm (Fin 7), ∀ j,
      (s j ∈ A ↔ (13471746 : ℕ).testBit (3*(j.val+1)+0) = true) ∧
      (s j ∈ B ↔ (13471746 : ℕ).testBit (3*(j.val+1)+1) = true) ∧
      (s j ∈ C ↔ (13471746 : ℕ).testBit (3*(j.val+1)+2) = true) := by
  let r : Fin 7 → ℕ := fun j =>
    if j ∈ A then (if j ∈ B then 3 else 1) else if j ∈ C then 6 else 0
  let q : Fin 7 → ℕ := ![0,0,0,1,3,3,6]
  have zero : univ.filter (fun j => r j = 0) = univ \ (A ∪ C) := by
    ext j
    by_cases x : j ∈ A <;> by_cases y : j ∈ B <;> simp [r,x,y]
  have one : univ.filter (fun j => r j = 1) = A \ B := by
    ext j
    by_cases x : j ∈ A <;> by_cases y : j ∈ B <;> by_cases z : j ∈ C <;> simp [r,x,y,z]
  have three : univ.filter (fun j => r j = 3) = A ∩ B := by
    ext j
    by_cases x : j ∈ A <;> by_cases y : j ∈ B <;> by_cases z : j ∈ C <;> simp [r,x,y,z]
  have six : univ.filter (fun j => r j = 6) = C := by
    ext j
    by_cases x : j ∈ A
    · have z := Finset.disjoint_left.mp dis x
      by_cases y : j ∈ B <;> simp [r,x,y,z]
    · simp [r,x]
  have size (n : ℕ) : Fintype.card {j // q j = n} = Fintype.card {j // r j = n} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases h0 : n = 0
    · subst n
      rw [zero, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_union_of_disjoint dis, a, c]
      unfold q
      decide
    by_cases h1 : n = 1
    · subst n
      have count : (A \ B).card = 1 := by
        have := card_inter_add_card_sdiff A B
        omega
      rw [one, count]
      unfold q
      decide
    by_cases h3 : n = 3
    · subst n
      rw [three, ab]
      unfold q
      decide
    by_cases h6 : n = 6
    · subst n
      rw [six, c]
      unfold q
      decide
    have tab : ∀ j, q j = 0 ∨ q j = 1 ∨ q j = 3 ∨ q j = 6 := by unfold q; decide
    have out (j) : q j ≠ n := by
      have := tab j
      omega
    have other (j) : r j ≠ n := by
      unfold r
      split <;> split <;> omega
    simp [out, other]
  let e (n : ℕ) := Fintype.equivOfCardEq (size n)
  let s := Equiv.ofFiberEquiv e
  have eq (j) : r (s j) = q j := Equiv.ofFiberEquiv_map e j
  have table : ∀ j, (q j).testBit 0 = (13471746 : ℕ).testBit (3*(j.val+1)+0) ∧
      (q j).testBit 1 = (13471746 : ℕ).testBit (3*(j.val+1)+1) ∧
      (q j).testBit 2 = (13471746 : ℕ).testBit (3*(j.val+1)+2) := by
    unfold q
    decide +kernel
  have fill : (A ∩ B) ∪ C = B := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right sub)
    rw [card_union_of_disjoint (Disjoint.mono_left inter_subset_left dis), ab, b, c]
  have digits (i) : (i ∈ A ↔ (r i).testBit 0 = true) ∧
      (i ∈ B ↔ (r i).testBit 1 = true) ∧ (i ∈ C ↔ (r i).testBit 2 = true) := by
    by_cases x : i ∈ A
    · have z := Finset.disjoint_left.mp dis x
      by_cases y : i ∈ B <;> simp [r,x,y,z] <;> decide
    · have h : i ∈ B ↔ i ∈ C := by
        exact ⟨fun y => (mem_union.mp (show i ∈ A ∩ B ∪ C by rw [fill]; exact y)).resolve_left
          (fun p => x (mem_inter.mp p).1), fun y => sub y⟩
      by_cases z : i ∈ C <;> simp [r,x,h,z]
      decide
  refine ⟨s, fun j => ?_⟩
  have d := digits (s j)
  obtain ⟨a0, a1, a2⟩ := table j
  rw [eq, a0, a1, a2] at d
  exact d

lemma encode25 {G : SimpleGraph (Fin 7 ⊕ Fin 11)} [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) :
  let L : Fin 7 → Fin 7 ⊕ Fin 11 := Sum.inl
  let Z : Fin 11 → Fin 7 ⊕ Fin 11 := Sum.inr
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∃ x y z, (S x).card = 1 ∧ (S y).card = 3 ∧ (S z).card = 3 ∧ S x ⊆ S y ∧
    (S z ∩ S y).card = 2 ∧ G.Adj (Z z) (Z x)) →
  ∃ (t : Fin 3 ↪ Fin 11) (s : Equiv.Perm (Fin 7)),
    ∃ c ∈ ([13471746] : List ℕ),
      (∀ i j, i < j → (G.Adj (Z (t i)) (Z (t j)) ↔ c.testBit (i.val+j.val-1) = true)) ∧
      (∀ i j, G.Adj (Z (t i)) (L (s j)) ↔ c.testBit (3*(j.val+1)+i.val) = true) := by
  intro L Z S h
  obtain ⟨x,y,z,hx,hy,hz,sub,inter,adj⟩ := h
  have avoid (a b) (p : G.Adj (Z a) (Z b)) : Disjoint (S a) (S b) := by
    apply Finset.disjoint_left.mpr
    intro i ia ib
    exact G.isIndepSet_neighborSet_of_triangleFree tri (L i)
      (mem_filter.mp ia).2 (mem_filter.mp ib).2 p.ne p
  have zy : z ≠ y := by intro e; rw [e, inter_self] at inter; omega
  have zx : z ≠ x := fun e => adj.ne (congrArg Z e)
  have yx : y ≠ x := by intro e; rw [e] at hy; omega
  have nzy : ¬G.Adj (Z z) (Z y) := by
    intro p
    rw [disjoint_iff_inter_eq_empty.mp (avoid z y p), card_empty] at inter
    omega
  have nyx : ¬G.Adj (Z y) (Z x) := by
    intro p
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S x).card by omega)
    exact Finset.disjoint_left.mp (avoid y x p) (sub hi) hi
  obtain ⟨s, hs⟩ := order25 (S z) (S y) (S x) hz hy hx sub (avoid z x adj) inter
  let t : Fin 3 ↪ Fin 11 := ⟨![z,y,x], by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (zy h).elim
    | exact (zx h).elim
    | exact (yx h).elim
    | exact (zy h.symm).elim
    | exact (zx h.symm).elim
    | exact (yx h.symm).elim⟩
  refine ⟨t, s, 13471746, by decide, ?_, ?_⟩
  · have p : G.Adj (Z z) (Z y) ↔ (13471746 : ℕ).testBit 0 = true := iff_of_false nzy (by decide)
    have q : G.Adj (Z z) (Z x) ↔ (13471746 : ℕ).testBit 1 = true := iff_of_true adj (by decide)
    have r : G.Adj (Z y) (Z x) ↔ (13471746 : ℕ).testBit 2 = true := iff_of_false nyx (by decide)
    intro i j lt
    fin_cases i <;> fin_cases j <;> first | exact p | exact q | exact r | contradiction
  · intro i j
    have mem (w) : G.Adj (Z w) (L (s j)) ↔ s j ∈ S w := by
      rw [G.adj_comm]; simp [S]
    rw [mem]
    fin_cases i
    · exact (hs j).1
    · exact (hs j).2.1
    · exact (hs j).2.2

open Finset

private lemma split25 {D E A B : Finset (Fin 7)} (h : D.card = E.card)
    (hi : (D ∩ A).card = (E ∩ B).card) (b : Bool) :
    (D ∩ (if b then A else Aᶜ)).card = (E ∩ (if b then B else Bᶜ)).card := by
  cases b
  · have x := card_inter_add_card_sdiff D A
    have y := card_inter_add_card_sdiff E B
    simp only [Bool.false_eq_true,if_false]
    rw [show D ∩ Aᶜ = D \ A by ext; simp,show E ∩ Bᶜ = E \ B by ext; simp]
    omega
  · exact hi

private lemma splitPair25 {D E A A' B B' : Finset (Fin 7)}
    (h : D.card = E.card) (ha : (D ∩ A).card = (E ∩ A').card)
    (hb : (D ∩ B).card = (E ∩ B').card)
    (hab : (D ∩ A ∩ B).card = (E ∩ A' ∩ B').card) (i j : Bool) :
    (D ∩ (if i then A else Aᶜ) ∩ (if j then B else Bᶜ)).card =
    (E ∩ (if i then A' else A'ᶜ) ∩ (if j then B' else B'ᶜ)).card := by
  apply split25 (split25 h ha i)
  rw [inter_assoc,inter_comm _ B,← inter_assoc,
      inter_assoc E,inter_comm _ B',← inter_assoc]
  apply split25 hb
  simpa only [inter_assoc,inter_comm B A,inter_comm B' A'] using hab

private lemma venn25 (A B C A' B' C' : Finset (Fin 7))
    (ha : A.card = A'.card) (hb : B.card = B'.card) (hc : C.card = C'.card)
    (hab : (A ∩ B).card = (A' ∩ B').card) (hac : (A ∩ C).card = (A' ∩ C').card)
    (hbc : (B ∩ C).card = (B' ∩ C').card)
    (hall : (A ∩ B ∩ C).card = (A' ∩ B' ∩ C').card) :
    ∃ p : Equiv.Perm (Fin 7), ∀ x,
      decide (p x ∈ A) = decide (x ∈ A') ∧ decide (p x ∈ B) = decide (x ∈ B') ∧
        decide (p x ∈ C) = decide (x ∈ C') := by
  let f (P Q R : Finset (Fin 7)) (x : Fin 7) :=
    (decide (x ∈ P),decide (x ∈ Q),decide (x ∈ R))
  have eq (a : Bool × Bool × Bool) :
      Fintype.card {x // f A' B' C' x = a} = Fintype.card {x // f A B C x = a} := by
    obtain ⟨i,j,k⟩ := a
    have cell (P Q R : Finset (Fin 7)) :
        univ.filter (fun x => f P Q R x = (i,j,k)) =
          (if i then P else Pᶜ) ∩ (if j then Q else Qᶜ) ∩ (if k then R else Rᶜ) := by
      ext x
      cases i <;> cases j <;> cases k <;> simp [f]
    rw [Fintype.card_subtype,Fintype.card_subtype,cell,cell]
    symm
    apply splitPair25 (D := if i then A else Aᶜ) (E := if i then A' else A'ᶜ)
    · simpa using split25 (D := univ) (E := univ) (A := A) (B := A') rfl
        (by simpa using ha) i
    · rw [inter_comm,inter_comm _ B']
      exact split25 hb (by simpa only [inter_comm B A,inter_comm B' A'] using hab) i
    · rw [inter_comm,inter_comm _ C']
      exact split25 hc (by simpa only [inter_comm C A,inter_comm C' A'] using hac) i
    · rw [inter_assoc,inter_comm,inter_assoc _ B' C',inter_comm _ (B' ∩ C')]
      exact split25 hbc (by simpa only [inter_comm _ A,inter_comm _ A',← inter_assoc] using hall) i
  let e (a : Bool × Bool × Bool) := Fintype.equivOfCardEq (eq a)
  refine ⟨Equiv.ofFiberEquiv e,?_⟩
  intro x
  simpa only [f,Prod.mk.injEq] using Equiv.ofFiberEquiv_map e x

private lemma norm25 (A B C : Finset (Fin 7)) (a b c : ℕ)
    (ha : a < 128) (hb : b < 128) (hc : c < 128)
    (fit : let K := fun n : ℕ => univ.filter fun x : Fin 7 => n.testBit x.val = true
      (A.card,B.card,C.card,(A ∩ B).card,(A ∩ C).card,(B ∩ C).card,(A ∩ B ∩ C).card) =
      ((K a).card,(K b).card,(K c).card,(K a ∩ K b).card,(K a ∩ K c).card,
        (K b ∩ K c).card,(K a ∩ K b ∩ K c).card)) :
    ∃ p : Equiv.Perm (Fin 7),
      Nat.ofBits (fun j => decide (p j ∈ A)) = a ∧
      Nat.ofBits (fun j => decide (p j ∈ B)) = b ∧
      Nat.ofBits (fun j => decide (p j ∈ C)) = c := by
  let K := fun n : ℕ => univ.filter fun x : Fin 7 => n.testBit x.val = true
  dsimp only at fit
  simp only [Prod.mk.injEq] at fit
  obtain ⟨d,e,f,g,i,j,k⟩ := fit
  obtain ⟨p,hp⟩ := venn25 A B C (K a) (K b) (K c) d e f g i j k
  have code (X : Finset (Fin 7)) (n : ℕ) (hn : n < 128)
      (h : ∀ x, decide (p x ∈ X) = decide (x ∈ K n)) :
      Nat.ofBits (fun x => decide (p x ∈ X)) = n := by
    apply Nat.eq_of_testBit_eq
    intro l
    rw [Nat.testBit_ofBits]
    split
    next hl => simp [h,K]
    next hl =>
      exact (Nat.testBit_lt_two_pow (hn.trans_le
        (show 2^7 ≤ 2^l from Nat.pow_le_pow_right (by decide) (by omega)))).symm
  exact ⟨p,code A a ha (fun x => (hp x).1),code B b hb (fun x => (hp x).2.1),
    code C c hc (fun x => (hp x).2.2)⟩


private lemma shapeCount25 (S : Fin 11 → Finset (Fin 7)) (m : ℕ)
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

set_option maxHeartbeats 500000 in
private lemma cases25 (S : Fin 11 → Finset (Fin 7))
    (pos : ∀ j, (S j).Nonempty)
    (low : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
      (S j).card = 2 ∧ Disjoint (S j) (S k))
    (e : (∑ j, (S j).card) ≤ 30) :
    let R := univ.filter fun j => (S j).card ≠ 3
    (∃ i j k, R = {i,j,k} ∧ (S i).card = 2 ∧ (S j).card = 2 ∧ (S k).card = 2 ∧
      Disjoint (S i) (S j) ∧ Disjoint (S i) (S k) ∧ Disjoint (S j) (S k)) ∨
    (∃ i j, R = {i,j} ∧ (S i).card = 1 ∧ (S j).card = 2) ∨
    (∃ i j, i ≠ j ∧ (S i).card = 1 ∧ (S j).card = 1 ∧
      (R = {i,j} ∨ ∃ k, R = {i,j,k} ∧ (S k).card = 4)) := by
  intro R
  let A := univ.filter fun j => (S j).card = 1
  let B := univ.filter fun j => (S j).card = 2
  let T := univ.filter fun j => (S j).card = 3
  obtain ⟨bound,options⟩ := shapeCount25 S 16 pos low (by omega) (by decide)
  change 16 ≤ 2 + 3*A.card + 2*B.card + T.card at bound
  change (A.card = 0 ∧ 1 ≤ B.card ∧ B.card ≤ 3) ∨
      (A.card = 1 ∧ B.card = 0) ∨ (A.card = 1 ∧ B.card = 1) ∨
      (A.card = 2 ∧ B.card = 0) at options
  have total : T.card + R.card = 11 := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun j => (S j).card = 3))
  have inc : A ∪ B ⊆ R := by
    intro i hi
    simp [A,B] at hi
    simp [R]
    omega
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    simp [A] at ha
    simp [B] at hb
    omega
  have lim := card_le_card inc
  rw [card_union_of_disjoint dis] at lim
  have cases : (B.card = 3 ∧ R.card = 3) ∨
      (A.card = 1 ∧ B.card = 1 ∧ R.card = 2) ∨
      (A.card = 2 ∧ B.card = 0 ∧ R.card ≤ 3) := by omega
  rcases cases with ⟨hb,hr⟩ | ⟨ha,hb,hr⟩ | ⟨ha,hb,hr⟩
  · have beq : B = R := eq_of_subset_of_card_le
      (fun _ h => inc (mem_union.mpr (.inr h))) (by omega)
    obtain ⟨i,j,k,ij,ik,jk,b⟩ := card_eq_three.mp hb
    have bi : (S i).card = 2 := (mem_filter.mp (show i ∈ B by simp [b])).2
    have bj : (S j).card = 2 := (mem_filter.mp (show j ∈ B by simp [b])).2
    have bk : (S k).card = 2 := (mem_filter.mp (show k ∈ B by simp [b])).2
    exact .inl ⟨i,j,k,beq.symm.trans b,bi,bj,bk,
      (low i j k ij ik jk bi.le bj.le bk.le).2,
      (low i k j ik ij jk.symm bi.le bk.le bj.le).2,
      (low j k i jk ij.symm ik.symm bj.le bk.le bi.le).2⟩
  · have beq : A ∪ B = R := eq_of_subset_of_card_le inc
      (by rw [card_union_of_disjoint dis]; omega)
    obtain ⟨i,a⟩ := card_eq_one.mp ha
    obtain ⟨j,b⟩ := card_eq_one.mp hb
    exact .inr (.inl ⟨i,j,by rw [← beq,a,b]; simp,
      (mem_filter.mp (show i ∈ A by simp [a])).2,
      (mem_filter.mp (show j ∈ B by simp [b])).2⟩)
  · obtain ⟨i,j,ij,a⟩ := card_eq_two.mp ha
    have ai : (S i).card = 1 := (mem_filter.mp (show i ∈ A by simp [a])).2
    have aj : (S j).card = 1 := (mem_filter.mp (show j ∈ A by simp [a])).2
    have sub : A ⊆ R := fun _ h => inc (mem_union.mpr (.inl h))
    refine .inr (.inr ⟨i,j,ij,ai,aj,?_⟩)
    by_cases h : R.card ≤ A.card
    · exact .inl ((eq_of_subset_of_card_le sub h).symm.trans a)
    obtain ⟨k,hk,nk⟩ := exists_mem_notMem_of_card_lt_card (not_le.mp h)
    have he : R = insert k A := (eq_of_subset_of_card_le (insert_subset hk sub)
      (by rw [card_insert_of_notMem nk]; omega)).symm
    have neq : (S k).card ≠ 3 := (mem_filter.mp hk).2
    have nn : (S k).card ≠ 2 := by
      intro hh
      have y : k ∈ B := mem_filter.mpr ⟨mem_univ _,hh⟩
      rw [card_eq_zero.mp hb] at y
      exact notMem_empty k y
    have no : (S k).card ≠ 1 := fun hh => nk (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have hp := card_pos.mpr (pos k)
    have count : (∑ t ∈ T, (S t).card) + ∑ t ∈ R, (S t).card ≤ 30 :=
      (sum_filter_add_sum_filter_not univ (fun t => (S t).card = 3)
        (fun t => (S t).card)).trans_le e
    have ht (t) (m : t ∈ T) : (S t).card = 3 := (mem_filter.mp m).2
    rw [sum_congr rfl ht,sum_const,smul_eq_mul,he,sum_insert nk,a] at count
    simp only [sum_insert (show i ∉ ({j} : Finset _) by simpa using ij),
      sum_singleton,ai,aj] at count
    exact .inr ⟨k,by rw [he,a]; ext t; simp only [mem_insert,mem_singleton]; rw [or_comm,or_assoc],by omega⟩

set_option maxHeartbeats 1200000 in
lemma shape25 (S : Fin 11 → Finset (Fin 7))
    (pos : ∀ j, (S j).Nonempty)
    (low : ∀ j k l, j ≠ k → j ≠ l → k ≠ l →
      (S j).card ≤ 2 → (S k).card ≤ 2 → (S l).card ≤ 2 →
      (S j).card = 2 ∧ Disjoint (S j) (S k))
    (e : (∑ j, (S j).card) ≤ 30)
    (uniq : ∀ j k, (S j).card = 1 → S j = S k → j = k) :
    ∃ p : Equiv.Perm (Fin 7),
      let c := fun j => Nat.ofBits (fun a : Fin 7 => decide (p a ∈ S j))
      let E := (univ.filter (fun j => (S j).card ≠ 3)).image c
      E = {3,12,48} ∨ E = {1,3} ∨ E = {4,3} ∨ E = {1,2} ∨
        E = {1,2,15} ∨ E = {1,2,29} ∨ E = {1,2,60} := by
  rcases cases25 S pos low e with
    ⟨i,j,k,hr,hi,hj,hk,dij,dik,djk⟩ | ⟨i,j,hr,hi,hj⟩ | ⟨i,j,ne,hi,hj,hr⟩
  · obtain ⟨p,x,y,z⟩ := norm25 (S i) (S j) (S k) 3 12 48
      (by decide) (by decide) (by decide) (by
        simp only [hi,hj,hk,disjoint_iff_inter_eq_empty.mp dij,
          disjoint_iff_inter_eq_empty.mp dik,disjoint_iff_inter_eq_empty.mp djk,
          empty_inter,card_empty]
        decide)
    refine ⟨p,?_⟩
    dsimp only
    rw [hr,image_insert,image_insert,image_singleton,x,y,z]
    exact .inl rfl
  · have h : (S i ∩ S j).card ≤ 1 := (card_le_card inter_subset_left).trans hi.le
    rcases show (S i ∩ S j).card = 1 ∨ (S i ∩ S j).card = 0 by omega with h|h
    · obtain ⟨p,x,y,_⟩ := norm25 (S i) (S j) ∅ 1 3 0
        (by decide) (by decide) (by decide) (by
          simp only [hi,hj,h,inter_empty,card_empty]
          decide)
      refine ⟨p,?_⟩
      dsimp only
      rw [hr,image_insert,image_singleton,x,y]
      exact .inr (.inl rfl)
    · obtain ⟨p,x,y,_⟩ := norm25 (S i) (S j) ∅ 4 3 0
        (by decide) (by decide) (by decide) (by
          simp only [hi,hj,h,inter_empty,card_empty]
          decide)
      refine ⟨p,?_⟩
      dsimp only
      rw [hr,image_insert,image_singleton,x,y]
      exact .inr (.inr (.inl rfl))
  · have dij : S i ∩ S j = ∅ := by
      obtain ⟨u,hu⟩ := card_eq_one.mp hi
      obtain ⟨v,hv⟩ := card_eq_one.mp hj
      have hu' : u ≠ v := fun hh => ne (uniq i j hi (by rw [hu,hv,hh]))
      rw [hu,hv]
      exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr
        (fun h => hu' (mem_singleton.mp h)))
    rcases hr with hr|⟨k,hr,hk⟩
    · obtain ⟨p,x,y,_⟩ := norm25 (S i) (S j) ∅ 1 2 0
        (by decide) (by decide) (by decide) (by
          simp only [hi,hj,dij,inter_empty,card_empty]
          decide)
      refine ⟨p,?_⟩
      dsimp only
      rw [hr,image_insert,image_singleton,x,y]
      exact .inr (.inr (.inr (.inl rfl)))
    · have u : (S i ∩ S k).card ≤ 1 := (card_le_card inter_subset_left).trans hi.le
      have v : (S j ∩ S k).card ≤ 1 := (card_le_card inter_subset_left).trans hj.le
      rcases show (S i ∩ S k).card = 1 ∨ (S i ∩ S k).card = 0 by omega with u|u <;>
        rcases show (S j ∩ S k).card = 1 ∨ (S j ∩ S k).card = 0 by omega with v|v
      · obtain ⟨p,x,y,z⟩ := norm25 (S i) (S j) (S k) 1 2 15
          (by decide) (by decide) (by decide) (by
            simp only [hi,hj,hk,dij,u,v,empty_inter,card_empty]
            decide)
        refine ⟨p,?_⟩
        dsimp only
        rw [hr,image_insert,image_insert,image_singleton,x,y,z]
        exact .inr (.inr (.inr (.inr (.inl rfl))))
      · obtain ⟨p,x,y,z⟩ := norm25 (S i) (S j) (S k) 1 2 29
          (by decide) (by decide) (by decide) (by
            simp only [hi,hj,hk,dij,u,v,empty_inter,card_empty]
            decide)
        refine ⟨p,?_⟩
        dsimp only
        rw [hr,image_insert,image_insert,image_singleton,x,y,z]
        exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · obtain ⟨p,x,y,z⟩ := norm25 (S i) (S j) (S k) 2 1 29
          (by decide) (by decide) (by decide) (by
            simp only [hi,hj,hk,dij,u,v,empty_inter,card_empty]
            decide)
        refine ⟨p,?_⟩
        dsimp only
        rw [hr,insert_comm i j,image_insert,image_insert,image_singleton,x,y,z]
        exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · obtain ⟨p,x,y,z⟩ := norm25 (S i) (S j) (S k) 1 2 60
          (by decide) (by decide) (by decide) (by
            simp only [hi,hj,hk,dij,u,v,empty_inter,card_empty]
            decide)
        refine ⟨p,?_⟩
        dsimp only
        rw [hr,image_insert,image_insert,image_singleton,x,y,z]
        exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))

namespace Cover25

def row (i : ℕ) := ((0xffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa : ℕ) >>> (128*i)) % (2^128)
def away (i : ℕ) := ((0x100000000000000000000000000000003000000000000000000000000000000050000000000000000000000000000000f000000000000000000000000000000110000000000000000000000000000003300000000000000000000000000000055000000000000000000000000000000ff00000000000000000000000000000101000000000000000000000000000003030000000000000000000000000000050500000000000000000000000000000f0f0000000000000000000000000000111100000000000000000000000000003333000000000000000000000000000055550000000000000000000000000000ffff000000000000000000000000000100010000000000000000000000000003000300000000000000000000000000050005000000000000000000000000000f000f00000000000000000000000000110011000000000000000000000000003300330000000000000000000000000055005500000000000000000000000000ff00ff0000000000000000000000000101010100000000000000000000000003030303000000000000000000000000050505050000000000000000000000000f0f0f0f000000000000000000000000111111110000000000000000000000003333333300000000000000000000000055555555000000000000000000000000ffffffff00000000000000000000000100000001000000000000000000000003000000030000000000000000000000050000000500000000000000000000000f0000000f0000000000000000000000110000001100000000000000000000003300000033000000000000000000000055000000550000000000000000000000ff000000ff000000000000000000000101000001010000000000000000000003030000030300000000000000000000050500000505000000000000000000000f0f00000f0f00000000000000000000111100001111000000000000000000003333000033330000000000000000000055550000555500000000000000000000ffff0000ffff0000000000000000000100010001000100000000000000000003000300030003000000000000000000050005000500050000000000000000000f000f000f000f000000000000000000110011001100110000000000000000003300330033003300000000000000000055005500550055000000000000000000ff00ff00ff00ff00000000000000000101010101010101000000000000000003030303030303030000000000000000050505050505050500000000000000000f0f0f0f0f0f0f0f0000000000000000111111111111111100000000000000003333333333333333000000000000000055555555555555550000000000000000ffffffffffffffff000000000000000100000000000000010000000000000003000000000000000300000000000000050000000000000005000000000000000f000000000000000f00000000000000110000000000000011000000000000003300000000000000330000000000000055000000000000005500000000000000ff00000000000000ff0000000000000101000000000000010100000000000003030000000000000303000000000000050500000000000005050000000000000f0f0000000000000f0f000000000000111100000000000011110000000000003333000000000000333300000000000055550000000000005555000000000000ffff000000000000ffff00000000000100010000000000010001000000000003000300000000000300030000000000050005000000000005000500000000000f000f00000000000f000f0000000000110011000000000011001100000000003300330000000000330033000000000055005500000000005500550000000000ff00ff0000000000ff00ff000000000101010100000000010101010000000003030303000000000303030300000000050505050000000005050505000000000f0f0f0f000000000f0f0f0f00000000111111110000000011111111000000003333333300000000333333330000000055555555000000005555555500000000ffffffff00000000ffffffff0000000100000001000000010000000100000003000000030000000300000003000000050000000500000005000000050000000f0000000f0000000f0000000f000000110000001100000011000000110000003300000033000000330000003300000055000000550000005500000055000000ff000000ff000000ff000000ff00000101000001010000010100000101000003030000030300000303000003030000050500000505000005050000050500000f0f00000f0f00000f0f00000f0f0000111100001111000011110000111100003333000033330000333300003333000055550000555500005555000055550000ffff0000ffff0000ffff0000ffff000100010001000100010001000100010003000300030003000300030003000300050005000500050005000500050005000f000f000f000f000f000f000f000f00110011001100110011001100110011003300330033003300330033003300330055005500550055005500550055005500ff00ff00ff00ff00ff00ff00ff00ff0101010101010101010101010101010103030303030303030303030303030303050505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f111111111111111111111111111111113333333333333333333333333333333355555555555555555555555555555555ffffffffffffffffffffffffffffffff : ℕ) >>> (128*i)) % (2^128)
def triples : ℕ := 0x10116011616680116166816686880
def exception : ℕ := 0x10000000010080000100810088006

def ban (u v y : ℕ) : Bool :=
  let x := min u v
  let z := max u v
  decide ((cols25 x).card = 1 ∧ (cols25 z).card = 3 ∧ (cols25 y).card = 3 ∧
    cols25 x ⊆ cols25 y ∧ (cols25 z ∩ cols25 y).card = 2)

def trim (u A : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k+1, N, z =>
    if N = 0 then some z else
    if A.testBit (z % 128) && ban u N.log2 (z % 128)
    then trim u A k (N ^^^ 2^N.log2) (z >>> 7)
    else none

/-- A query requests a pair of colors, or a neighbor of a support
bearing a missing color. A profile can invalidate a proposed neighbor. -/
def ask (A R z : ℕ) : Option (ℕ × ℕ) :=
  let op := z % 2048
  let i := op % 8
  let j := op / 8
  let t := z >>> 11
  if op = 7 then
    if A = exception then some (R,t) else none
  else if i < 7 then
    if j < 8 then
      let q := row i &&& row j
      if j < 7 && i != j && A &&& q == 0 then some (R &&& q,t) else none
    else
      let u := j - 8
      if A.testBit u && !u.testBit i then
        let q := row i &&& away u
        match trim u A 12 (A &&& q) t with
        | none => none
        | some s => some (R &&& q,s)
      else none
  else none

def branches (run : ℕ → ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | k+1, R, Q, z =>
    if Q = 0 then some z else
    let v := Q.log2
    let B := 2^v
    match run v (R ^^^ B) z with
    | none => none
    | some t => branches run k (R ^^^ B) (Q ^^^ B) t

def walk : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, A, _, z => (ask A 0 z).map Prod.snd
  | n+1, A, R, z =>
    match ask A R z with
    | none => none
    | some (Q,t) => branches (fun v B => walk n (A ||| 2^v) B) 36 R Q t

lemma row_bit (i : Fin 7) (v : ℕ) (hv : v < 128) :
    (row i.val).testBit v = true ↔ i ∈ cols25 v := by
  have tab : ∀ (a : Fin 7) (b : Fin 128),
      (row a.val).testBit b.val = b.val.testBit a.val := by decide +kernel
  rw [tab i ⟨v,hv⟩]
  simp [cols25]

lemma away_bit (u v : ℕ) (hu : u < 128) (hv : v < 128) :
    (away u).testBit v = true ↔ Disjoint (cols25 u) (cols25 v) := by
  have tab : ∀ a : Fin 128, away a.val =
      (List.finRange 7).foldr (fun i t =>
        if a.val.testBit i.val then (row i.val ^^^ (2^128 - 1)) &&& t else t)
          (2^128 - 1 : ℕ) := by decide +kernel
  have fold (xs : List (Fin 7)) :
      (xs.foldr (fun i t => if u.testBit i.val then (row i.val ^^^ (2^128 - 1)) &&& t
        else t) (2^128 - 1 : ℕ)).testBit v = true ↔
      ∀ i ∈ xs, i ∈ cols25 u → i ∈ cols25 v → False := by
    induction xs with
    | nil => simp only [List.foldr_nil, Nat.testBit_two_pow_sub_one, decide_eq_true hv]
             simp
    | cons i xs ih =>
      have mem : i ∈ cols25 u ↔ u.testBit i.val = true := by simp [cols25]
      cases h : u.testBit i.val <;>
        simp only [List.foldr_cons, h, Bool.false_eq_true, if_false, if_true,
          Nat.testBit_land, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          decide_eq_true hv, ih] <;>
        simp [h, mem, ← row_bit i v hv]
  rw [tab ⟨u,hu⟩, fold]
  simp [Finset.disjoint_left]

lemma tri_bit (v : ℕ) (hv : v < 128) :
    triples.testBit v = true ↔ (cols25 v).card = 3 := by
  have tab : ∀ b : Fin 128, triples.testBit b.val = true ↔
      (cols25 b.val).card = 3 := by decide +kernel
  exact tab ⟨v,hv⟩

/-- A counterexample records only its distinct supports C. -/
structure Good (C : Finset ℕ) : Prop where
  bound : ∀ v ∈ C, v < 128
  normal : C ≠ {1,2,15,19,28,35,44,67,76,112}
  pair : ∀ i k : Fin 7, i ≠ k → ∃ v ∈ C, i ∈ cols25 v ∧ k ∈ cols25 v
  near : ∀ u ∈ C, ∀ i : Fin 7, i ∉ cols25 u →
    ∃ v ∈ C, i ∈ cols25 v ∧ Disjoint (cols25 u) (cols25 v) ∧
      ∀ x ∈ C, ∀ z ∈ C, ((u = x ∧ v = z) ∨ (u = z ∧ v = x)) →
        (cols25 x).card = 1 → (cols25 z).card = 3 →
        ∀ y ∈ C, (cols25 y).card = 3 → cols25 x ⊆ cols25 y →
          (cols25 z ∩ cols25 y).card ≠ 2

/-- A encodes the supports already selected in D. There are at most n
further distinct supports and R contains every such possibility. -/
structure Live (C D : Finset ℕ) (n A R : ℕ) : Prop where
  good : Good C
  sub : D ⊆ C
  bits : ∀ v, A.testBit v = true ↔ v ∈ D
  budget : C.card ≤ D.card + n
  pool : ∀ v ∈ C, v ∉ D → R.testBit v = true

def Need (C D : Finset ℕ) (Q : ℕ) :=
  ∃ v ∈ C, v ∉ D ∧ Q.testBit v = true

variable {C D : Finset ℕ} {A R n z Q t u v : ℕ}

private lemma toggle {x y v : ℕ} (h : x.testBit y = true) (ne : y ≠ v) :
    (x ^^^ 2^v).testBit y = true := by
  simp [h, Ne.symm ne]

lemma trim_ok (k N : ℕ) (safe : ∀ y, A.testBit y = true → ban u v y ≠ true)
    (hv : N.testBit v = true) (e : trim u A k N z = some t) : False := by
  induction k generalizing N z with
  | zero => contradiction
  | succ k ih =>
    rw [trim] at e
    split at e
    · next eq => simp [eq] at hv
    · split at e
      · next yes =>
        rw [Bool.and_eq_true] at yes
        obtain ⟨hy,hu⟩ := yes
        have ne : v ≠ N.log2 := by
          intro eq
          rw [← eq] at hu
          exact safe _ hy hu
        exact ih _ (toggle hv ne) e
      · contradiction

lemma exceptional (h : Live C D n A R) (eq : A = exception) : Need C D R := by
  have ex : ∀ v : Fin 128, exception.testBit v.val = true ↔
      v.val ∈ ({1,2,15,19,28,35,44,67,76,112} : Finset ℕ) := by decide +kernel
  have ne : C ≠ D := by
    intro cd
    apply h.good.normal
    ext w
    by_cases small : w < 128
    · rw [cd, ← h.bits, eq]
      exact ex ⟨w,small⟩
    · have hn : w ∉ C := fun hw => small (h.good.bound w hw)
      simp [hn]
      omega
  by_contra! bad
  apply ne
  apply Subset.antisymm _ h.sub
  intro w hw
  by_contra hwd
  exact bad ⟨w,hw,hwd,h.pool w hw hwd⟩

lemma ask_ok (h : Live C D n A R) (e : ask A R z = some (Q,t)) : Need C D Q := by
  unfold ask at e
  dsimp only at e
  split at e
  · split at e
    · next eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact exceptional h eq
    · contradiction
  split at e
  case isFalse => contradiction
  next hi =>
    let i : Fin 7 := ⟨_,hi⟩
    split at e
    · split at e
      · next test =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at test
        obtain ⟨⟨hj,ne⟩,none⟩ := test
        let j : Fin 7 := ⟨_,hj⟩
        obtain ⟨w,wc,wi,wj⟩ := h.good.pair i j (fun hij => ne (congrArg Fin.val hij))
        have wb := h.good.bound w wc
        have q : (row i.val &&& row j.val).testBit w = true := by
          rw [Nat.testBit_land, Bool.and_eq_true, row_bit i w wb, row_bit j w wb]
          exact ⟨wi,wj⟩
        have wd : w ∉ D := by
          intro mem
          have bit := congrArg (fun z : ℕ => z.testBit w) none
          change (A &&& (row i.val &&& row j.val)).testBit w = (0:ℕ).testBit w at bit
          rw [Nat.testBit_land, q, (h.bits w).mpr mem] at bit
          simp at bit
        exact ⟨w,wc,wd,by rw [Nat.testBit_land, Bool.and_eq_true]; exact ⟨h.pool _ wc wd,q⟩⟩
      · contradiction
    · split at e
      case isFalse => contradiction
      next test =>
        let x := z % 2048 / 8 - 8
        have ht : A.testBit x = true ∧ x.testBit i.val = false := by
          simpa only [Bool.and_eq_true, Bool.not_eq_true'] using test
        have xc := h.sub ((h.bits x).mp ht.1)
        have ix : i ∉ cols25 x := by simp [cols25,ht.2]
        obtain ⟨w,wc,wi,dis,safe⟩ := h.good.near x xc i ix
        have wb := h.good.bound w wc
        have q : (row i.val &&& away x).testBit w = true := by
          rw [Nat.testBit_land, Bool.and_eq_true, row_bit i w wb,
            away_bit x w (h.good.bound x xc) wb]
          exact ⟨wi,dis⟩
        split at e
        · contradiction
        · next s trimEq =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
          have wd : w ∉ D := by
            intro mem
            have valid (y) (hy : A.testBit y = true) : ban x w y ≠ true := by
              intro bad
              unfold ban at bad
              dsimp only at bad
              rw [decide_eq_true_eq] at bad
              have yc := h.sub ((h.bits y).mp hy)
              rcases le_total x w with le | le
              · rw [min_eq_left le, max_eq_right le] at bad
                exact safe x xc w wc (.inl ⟨rfl,rfl⟩) bad.1 bad.2.1 y yc bad.2.2.1
                  bad.2.2.2.1 bad.2.2.2.2
              · rw [min_eq_right le, max_eq_left le] at bad
                exact safe w wc x xc (.inr ⟨rfl,rfl⟩) bad.1 bad.2.1 y yc bad.2.2.1
                  bad.2.2.2.1 bad.2.2.2.2
            exact trim_ok 12 (A &&& (row i.val &&& away x)) valid
              (by rw [Nat.testBit_land,Bool.and_eq_true]; exact ⟨(h.bits w).mpr mem,q⟩) trimEq
          exact ⟨w,wc,wd,by rw [Nat.testBit_land, Bool.and_eq_true]; exact ⟨h.pool _ wc wd,q⟩⟩

lemma select_ok (h : Live C D n A R) (hc : v ∈ C) (hd : v ∉ D) :
    Live C (insert v D) (n-1) (A ||| 2^v) (R ^^^ 2^v) := by
  refine ⟨h.good, insert_subset hc h.sub, ?_, ?_, ?_⟩
  · intro y
    by_cases e : y = v
    · subst y
      simp
    · simp [h.bits,e,Ne.symm e]
  · rw [card_insert_of_notMem hd]
    have := h.budget
    omega
  · intro y yc yd
    simp only [mem_insert, not_or] at yd
    exact toggle (h.pool _ yc yd.2) yd.1

lemma omit_ok (h : Live C D n A R) (b : Need C D Q)
    (miss : ¬(v ∈ C ∧ v ∉ D)) :
    Live C D n A (R ^^^ 2^v) ∧ Need C D (Q ^^^ 2^v) := by
  have ne (w) (wc : w ∈ C) (wd : w ∉ D) : w ≠ v := by
    rintro rfl
    exact miss ⟨wc,wd⟩
  obtain ⟨w,wc,wd,bit⟩ := b
  exact ⟨⟨h.good,h.sub,h.bits,h.budget,fun _ a b => toggle (h.pool _ a b) (ne _ a b)⟩,
    w,wc,wd,toggle bit (ne w wc wd)⟩

lemma branches_ok (run : ℕ → ℕ → ℕ → Option ℕ)
    (complete : ∀ v U a b (E : Finset ℕ), Live C E n (A ||| 2^v) U →
      run v U a = some b → False)
    (k : ℕ) (h : Live C D (n+1) A R) (b : Need C D Q)
    (pass : branches run k R Q z = some t) : False := by
  induction k generalizing R Q z with
  | zero => contradiction
  | succ k ih =>
    rw [branches] at pass
    split at pass
    · next eq =>
      obtain ⟨w,_,_,bit⟩ := b
      simp [eq] at bit
    · dsimp only at pass
      split at pass
      · contradiction
      · next a yes =>
        by_cases hv : Q.log2 ∈ C ∧ Q.log2 ∉ D
        · exact complete _ _ _ _ _ (select_ok h hv.1 hv.2) yes
        · obtain ⟨g,c⟩ := omit_ok h b hv
          exact ih g c pass

lemma walk_ok (n : ℕ) (h : Live C D n A R) (pass : walk n A R z = some t) : False := by
  induction n generalizing A R D z t with
  | zero =>
    have eq := eq_of_subset_of_card_le h.sub (by simpa using h.budget)
    have empty : Live C D 0 A 0 :=
      ⟨h.good,h.sub,h.bits,h.budget,fun w wc wd => (wd (eq.symm ▸ wc)).elim⟩
    rw [walk] at pass
    cases test : ask A 0 z with
    | none => simp [test] at pass
    | some value =>
      obtain ⟨w,wc,wd,_⟩ := ask_ok empty test
      exact wd (eq.symm ▸ wc)
  | succ n ih =>
    rw [walk] at pass
    split at pass
    · contradiction
    · next q s e =>
      exact branches_ok _ (fun _ _ _ _ _ a b => ih a b) 36 h (ask_ok h e) pass

/-- Checking subtrees independently bounds the size of a kernel reduction. -/
structure State where
  fuel : ℕ
  chosen : ℕ
  left : ℕ

def Closed (c : State) : Prop := ∀ C D, Live C D c.fuel c.chosen c.left → False

theorem part (c : State) (code : ℕ)
    (pass : walk c.fuel c.chosen c.left code = some 0) : Closed c :=
  fun _ _ h => walk_ok _ h pass

structure Fork where
  c : State
  opts : ℕ

def req (c : State) (z : ℕ) := ask c.chosen c.left z
def fork (c : State) (z : ℕ) : Fork := ⟨c, ((req c z).getD (0,0)).1⟩
def take (f : Fork) : State :=
  let x := 2^f.opts.log2
  ⟨f.c.fuel-1, f.c.chosen ||| x, f.c.left ^^^ x⟩
def drop (f : Fork) : Fork :=
  let x := 2^f.opts.log2
  ⟨{f.c with left := f.c.left ^^^ x}, f.opts ^^^ x⟩
def Clear (f : Fork) : Prop :=
  ∀ C D, Live C D f.c.fuel f.c.chosen f.c.left → Need C D f.opts → False

theorem divide (c : State) (z : ℕ) (test : (req c z).isSome = true)
    (next : Clear (fork c z)) : Closed c := by
  intro C D h
  cases e : req c z with
  | none => simp [e] at test
  | some w =>
    apply next C D h
    unfold fork
    rw [e]
    exact ask_ok h e

theorem endFork (f : Fork) (eq : f.opts = 0) : Clear f := by
  rintro C D _ ⟨v,_,_,hv⟩
  simp [eq] at hv

theorem step (f : Fork) (left : Closed (take f)) (right : Clear (drop f)) : Clear f := by
  intro C D h b
  by_cases yes : f.opts.log2 ∈ C ∧ f.opts.log2 ∉ D
  · exact left _ _ (select_ok h yes.1 yes.2)
  · obtain ⟨h',b'⟩ := omit_ok h b yes
    exact right C D h' b'

def wrap (c : State) (h : Closed c) : {s : State // Closed s} := ⟨c,h⟩

private def root0 : State := ⟨8, 281474976714760, triples⟩
private def f1 := fork root0 2
private def s2 := take f1
private def f3 := fork s2 617
private def s4 := take f3
private def f5 := fork s4 619
private def s6 := take f5
private def f7 := fork s6 3
private def s8 := take f7
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p9 := wrap s8 (part s8 31197853443648804729167388964616461831922017129880679911115506008271997326126876250900408247817377335396527798655896049932576135439261781937711192680433146299333733125518628833113356630335611836355308676205632376242118766394240426609661024773233176067176980135768235000708869663479572638088968883427462274039515576387353916989829482119791565936479983779381794659381314186001637165589408669384944962809995817757794609907265346541684823406656530540972741497122735623172861731466 (by decide +kernel))
private def f10 := drop f7
private def s11 := take f10
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p12 := wrap s11 (part s11 2099519036534640610563405821554853800362295880095034617509988710211529326944420076396566600743383112155447602881418857216999680647873359566320676514039852158122030669132275274182644751430042369003678225715427546575898896948660577039961760259236793422515232237382836646136533385 (by decide +kernel))
private def f13 := drop f10
private def s14 := take f13
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p15 := wrap s14 (part s14 4299838316309390554356246960319419060215962996479212545905080848347318590859981887303619815843709355803879617389881321592625461337912896796489186965848364347684338752543027393132701454402596882127907183474042967870090802557129691106223506960102121740331248238553786388692796461321 (by decide +kernel))
private def f16 := drop f13
private def s17 := take f16
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p18 := wrap s17 (part s17 46088428850423231858636676744047218432695818492040302949452359211686490853901441144802854863109303626128752846152932095018171256987353274859300308182824562991501908354945894951564103847644072937907138108399710770732700984075902161184292249312190421325973660571635540494052496485191768185046156668421232303356576390037554402873921454890519563102855342 (by decide +kernel))
private def f19 := drop f16
private def s20 := take f19
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p21 := wrap s20 (part s20 979135187570093623845367970602941810707403913824389435418981805559280596824040404950681981028732751545428492834189764865749730911782662449592799363250399018677943400732222979578281696877439388764593896231313771496424998147890417446969335929137471642 (by decide +kernel))
private def f22 := drop f19
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p23 := wrap s6 (divide s6 3 (by decide +kernel) (step f7 p9.property (step f10 p12.property (step f13 p15.property (step f16 p18.property (step f19 p21.property (endFork f22 (by decide +kernel))))))))
private def f24 := drop f5
private def s25 := take f24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p26 := wrap s25 (part s25 33998107629615410669134850441228810752043773668742616263722228817878536048996609492342737741295053476552777222147970064752758869549969785977222772465125405969683794115059132349048143782751857540562858115693446388474359812974364424229930483384544761505818229046172563491209406779880334052842753860070430177159664249454901626157380088275875623244217217705265873240867803743745058424323165711242962656876330984952086293013343999436545662178619551351608297652917208202927858374588191653714263349027200271129334178493553712082770746238772603090072791699663517014761800650095438374056646109511759263520120527941699095441672965073216339869559727004707179879607480798591892122360976021214282105093235544044958412186485820645887885016668392465465038298952204486335451144976770455016136519003927425650253608792331976779136762168810956313056087423368704967150613774664438205560198013600249441314821357798387215992779066370598074660441616492304668763420114322200191690377486977201922883658344634232286033825260672503022634352342417877777667469924512058299485469729831652565394355299120710449422742217403572774072558530648665359912094759766539772211124575149919441727042830892579786554227538241113686711840861526595819567611220204961185637004959621355349771754731014946092305095086089923943095490135757790262824519872615606199867070365567318811028 (by decide +kernel))
private def f27 := drop f24
private def s28 := take f27
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p29 := wrap s28 (part s28 100031443171001172510563444975118700468037556625652441668655052935340879290540399005176168843841672873766371287398701356688309183830335145800089860368221630823048350394596488579266743390042541365110853965695431093682135010949607543489407178330614235482458762841724243104676967136462784590073082503153028007837992629631952551460118911904514183943773378642111688963296869754863436761593568841180958940031875921668797599738757685633023785067976827984725485723528227377606717503821156060061774466661827775672886642657319573076862238854612325510424012792501421810986721466192430620924037031735786321437938069069357823140956190393965204101833359554314175190476532423948150904316129924732031402763390254818391982646684888415764317741164721853145541793651979724399711164940817861527452980290111352112953342661595556746064069483326540630730125911644332602215763442429048304712153634472393802049431581 (by decide +kernel))
private def f30 := drop f27
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p31 := wrap s4 (divide s4 619 (by decide +kernel) (step f5 p23.property (step f24 p26.property (step f27 p29.property (endFork f30 (by decide +kernel))))))
private def f32 := drop f3
private def s33 := take f32
private def f34 := fork s33 404
private def s35 := take f34
private def f36 := fork s35 12
private def s37 := take f36
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p38 := wrap s37 (part s37 116089780094028786400913963803900839724245032870159562533217523087710839894542124132325886629632019955333318655394976331416584753288874834873362096014263770604469820585121983081487925270736499673418936099999267630259779085060728322713644852240036009737710711809285265839435011097301540058470560878458385382714213920387632848513840058590325003725171479883958953712200486708876643664752250371533376361334821407266411731935407822425515791071729165008 (by decide +kernel))
private def f39 := drop f36
private def s40 := take f39
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p41 := wrap s40 (part s40 1183813962285806873666875259969858005335152289637231370279227805569272940546269397924531864188943572347277032537196968290861495264101827365803819318632553190070230047279450946614364017905904267580580511425765742016537709722975989197820044818974656565495871677261991098610418872442791642467265709956568579025105382177852650207934773000104389855692458110526211851712438682004926673030656773521109525433361172783808764755222338583527310089945074702452874018346446483777145740559118266645 (by decide +kernel))
private def f42 := drop f39
private def s43 := take f42
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p44 := wrap s43 (part s43 3601434385043871956333102554233641945521224273945762049752316030766991534013727570620162163508398110996206724218860024352905262856169674823263823524761086107651456300520214058001609391499259487309711217342562632511559680979853196082155946517726490087958472468781930569646543204627932624031642151435678582884168826326133852811504883952 (by decide +kernel))
private def f45 := drop f42
private def s46 := take f45
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p47 := wrap s46 (part s46 21916254409030796343437405759500202014567844310428964353063500301975473893737206532816487924236947588390635659052353525156871623750292423159973306415619725087527829143244930776949662815180077310317056557685070967221584197049415432504172351709 (by decide +kernel))
private def f48 := drop f45
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p49 := wrap s35 (divide s35 12 (by decide +kernel) (step f36 p38.property (step f39 p41.property (step f42 p44.property (step f45 p47.property (endFork f48 (by decide +kernel)))))))
private def f50 := drop f34
private def s51 := take f50
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p52 := wrap s51 (part s51 1146824071188891811954331633281740757588696238153357820252683592996610182286340789976332775816936867601153479030393952481855011569280360332692002142800169276491069910145858205829847399141715165203336404209959468458644852562284083092392650370610867548406406844723289635598846661772747560703150371448529107209095267815975573547344064811103316848613062257035182358086593276937606665970791034926866858881011759970453890532039244189273482065561187406883806947558832701406826414757142581808700255362085440928574558073413040479051864454792142674733714574595565883407727397177419561787434533209627355485250573298768755910141846452956776266191342968099671254263090940801790973431481372347016473115915439993123645241620111777973312017543996461770183315809264182851733665058292131934108136899696116715529135569399194121638504139157794840637669264009992924946818133739831510945761369126175406770913301325386117823598163744946403385051560110189669187901304641069208842545352581305358318492926884257345624571106105313903054438370518923273152184596264592137320421112563935650635710103979895051398011813517548296985371506006956285522195291664039244573254944937351176607387302836839925313457868977679182777835662319290921457526883647135483270252665814957097032230387482636 (by decide +kernel))
private def f53 := drop f50
private def s54 := take f53
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p55 := wrap s54 (part s54 163034791167658682118921443605604781157549312044434381832481862968911708945581432737428662867522064547451509490720475914263772001281829769162002128042202253275625167617664130218432236020622965307798796843185242364538517709980441522755790772869503227810337239558319865969318832230634554899159531424780237709601050531507198251191917985261195180954158198169002887647222876762231155895842098248353937758834443581808877570047971656495304463992342725235584061793527944295740325113566555202517950814744775896915807992887181528733299779404231577477113930226600717325210861262060474768551566046183513835870650922670293277452873330646922426145122204649929661429039065697695050050093575388237211027126360109073718631104611963610761968634736414747118657414140934171611095709397726304050859263044487292485064289477192364728636612922611525344917145896149374171834464415757405463296781142407141624754636978181247256124125954969249151412069023575053642094523633474433062 (by decide +kernel))
private def f56 := drop f53
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p57 := wrap s33 (divide s33 404 (by decide +kernel) (step f34 p49.property (step f50 p52.property (step f53 p55.property (endFork f56 (by decide +kernel))))))
private def f58 := drop f32
private def s59 := take f58
private def f60 := fork s59 13
private def s61 := take f60
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p62 := wrap s61 (part s61 4188966657354823417884495111178673663246234623360668745583443846266673354485084178202641580609390061281757052951228233884599064143359316400515740067881455113434401034997882138013799575430286890436566045089313561156869598438350496003374960181122823736700991046863643534939521317030592898539709511916712504260531579079722157875618485409935411336721382050067619512653056993368801284795236437777377386748377266516446635131799286853889166451168352539679307465715687209690056581964865704918070670732831987543099711161385684011008432077963699936472409347702076333178999228230562307008771358637016529908053102188762443806647385921367108112588096027984612853083716755380470847852259166579548312717097164755603207889305325958163411863957871905998131893017572297641773304160255672613752033774624384376219619784715030891202239222743400080453544867168533 (by decide +kernel))
private def f63 := drop f60
private def s64 := take f63
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p65 := wrap s64 (part s64 236957828738576173243469567584710217553632847157889000153895157810009233659302007504582839868300961067664844121814498114920671637460454410451905275096198036063323166737128455762085777012469183097392917418987314507930450092591063715043300755447234013587951083004210756905917824744449795632432733867616770322423964773838728774119836133055040815992876459839160262129450602755881667466904886217174530251607423920746619891807524754364342512405801360516118263226997638173656475881385858655401967981504059067068114898876597391918141757660419880084352518048146407104895308251963629105033757959576527716639534074916433643811708191232643640725310554216426381751796197286367345436580823486070422524441539260703697292870681933402993681857291976981 (by decide +kernel))
private def f66 := drop f63
private def s67 := take f66
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p68 := wrap s67 (part s67 572005153688070300552723766871610309353889280738268108889386105338380011038743640502684506476986008322625078810497188117010569272123251123236261619058268622393003028202943954398201361585616522705806189593653378728928374288080379883108408241974130067048913102666581625736267806186542683852408835910180028628429332528962404939995286019967389119783681337475978783901717142270163087780483388421811051333247328830263243856571189835235502059875654105746506268627965845102503440925426638072602768071102802758719658408951304400199630053916746315936117314468983329644661230446420885806057336104021528609916828755397005596732993548398635362487113648050599584420385133034353455718677 (by decide +kernel))
private def f69 := drop f66
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p70 := wrap s59 (divide s59 13 (by decide +kernel) (step f60 p62.property (step f63 p65.property (step f66 p68.property (endFork f69 (by decide +kernel))))))
private def f71 := drop f58
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p72 := wrap s2 (divide s2 617 (by decide +kernel) (step f3 p31.property (step f32 p57.property (step f58 p70.property (endFork f71 (by decide +kernel))))))
private def f73 := drop f1
private def s74 := take f73
private def f75 := fork s74 361
private def s76 := take f75
private def f77 := fork s76 363
private def s78 := take f77
private def f79 := fork s78 6
private def s80 := take f79
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p81 := wrap s80 (part s80 5065461804470288660016341081193533883036990551396752901321020000311635130645130126360754108921307095894048402532276984036325373369959840942263441244445823149615015687778098072772458880288134348865011042349630667938432052541291644515871582362715114844265232483748861560561598400704615378441730301807315877645118831786953459137633336901623645433842798759202148448835585212787041167067490697758370299085622188560560762998683074463353933560935170688849743553604137801 (by decide +kernel))
private def f82 := drop f79
private def s83 := take f82
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p84 := wrap s83 (part s83 77969410183539140395904386635272447717399549359936774842345899330271200658547448212695672672664647514396549824938832434232681698309485905643769177718002162801267660678649384419114322782967732039454153701194510992351472345956908109560173363126928251611393613886453531475838330285402291061367215189526138118247113 (by decide +kernel))
private def f85 := drop f82
private def s86 := take f85
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p87 := wrap s86 (part s86 268927146649409896870640234684381773030051089812340056383217475700493161162554115381416272023769384177158220689966630717291426940399780641684319115231242828924415455439547595202822771728241094254857554520807417206735774502598780990280273131560415879218755878583044277567511017372641574985982767181393551452489825783643573734022016262167195415835624626825967704948606246945820005001 (by decide +kernel))
private def f88 := drop f85
private def s89 := take f88
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p90 := wrap s89 (part s89 655900285677884705795156209172467334389323169718975363265438648190381331263416735232155534383165821649784808684695820510003446507324372877951113434372518456610327024607719069120544935183502268378770106230840235329252794696577574748756206235095675237795387824966595678078223523205737485451083771784506999611920785727352159598429586639848419885611330192926493876970622212764231363424052166451161240534668904801989638967579263764287491 (by decide +kernel))
private def f91 := drop f88
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p92 := wrap s78 (divide s78 6 (by decide +kernel) (step f79 p81.property (step f82 p84.property (step f85 p87.property (step f88 p90.property (endFork f91 (by decide +kernel)))))))
private def f93 := drop f77
private def s94 := take f93
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p95 := wrap s94 (part s94 96982062234463835902024334716478008550650068486751617831636184338194615042555960200513715822054657999067747577983233366335502689501927307131903721058277766879822257700428003849697960759544219535894193183064387061440494509105588679798336681629179032350473625882716105794259553599635315457430331501519506922713382545017990175153135144678652016822149592475278037144425813137131373357560192391309724565442086009334413364335139546883054735895273846416553145960949495806103977466559483680865810075529484570772660543828781379104563339413297843136471462111815326163531566392323023714268792639643264370397378513054130468413895697423334794212290772997305194151542963559415758663739360018950198657875269079405086229141990034397155091092277973898404166657649968638732874073849327239774907804313790458502125072645383515787368742113481023457623984340650122679477015693861256329734078821944049752329430505545630108735646902846369792210034208909169621587435403359391799049032539815213835825485425802695913752678534285415007500850010930789326353186654901541122511008474875500648441075996620287611090693327035409112793112210597876519725525012393129184356717893773108567217077041418933218465202509403897575578237692720030144693820194943919992540238662782371105635370158086 (by decide +kernel))
private def f96 := drop f93
private def s97 := take f96
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p98 := wrap s97 (part s97 19961512333464231372298847271050183224504328495310451798241036566756030703253016047329088410376622335048300901160027510239362093065323993469196195126589768728905489223666291854520888128786864250488083439944920953930485363455612556513272022833713193048394591031082520118648121235040771773594501632490923098578733833448584996219892391532160213057903144914735175283203918761559208009572369395233584833003535731326173607635697585709677894199869669024065137220329495830855454665587871103750160302308205690446629765235840654446833463469499670045598545316077717749986349313569994211006658126490277193516309068909503425870238511427003489856297714537230552150594492434496134507002014504259365483954339960095258191818139379928911638806 (by decide +kernel))
private def f99 := drop f96
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p100 := wrap s76 (divide s76 363 (by decide +kernel) (step f77 p92.property (step f93 p95.property (step f96 p98.property (endFork f99 (by decide +kernel))))))
private def f101 := drop f75
private def s102 := take f101
private def f103 := fork s102 364
private def s104 := take f103
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p105 := wrap s104 (part s104 39997837906201144705468668678722580172797468724745496380771850445420334590567163003404295704900928146560595315179740045134509333661456921735760891367680670355484705758052864558718968714508931691660897290969991559351302330539486025770987962986539580476595956008247033205122319408785201428816002989661015134137146098890795261256596489026095633422494648838311497778552836272107308315034346232675471140139043317646342458767426860937074592391245445506408594083262853063090316244581829011916481868296852608309761091505159290953695047247315514326137566656776584589825107899131140862753706852719823161171210174199936909456266221142345000839882273650910672714028457687712879177846272591597868183285510535145872805794708179490772520940435488350230170729167822224423982027130300071038731017767069323951833968078085524680069705806769674926801775766562311441083938298224830683553679626728001357800834964033100336082895566921889073760302900321266015693362316622827232535015403599184906218667339307436963774274524569046405959642356177881011830865548354455607695258752926894483750023934936334338876797413711370246296695191353904883163945670492832705178045390061185361250027357560328023602787613948066394553707279534449836534798108678 (by decide +kernel))
private def f106 := drop f103
private def s107 := take f106
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p108 := wrap s107 (part s107 518532291808449053618475010862251148077884193563243844430167138957734775725622206044930508527382149151076513639064454734548994872181884852565813828011074620671672158199866301405699665972547603181340469334915071699226623426950397292337618389373182121286206515474187176202730213400799028772091278798112840971495338780207176504488262544780264825571045034114472835562245010318322322829647333877495898954600284642334382331417587326826450832736564273951990870939537910735064827629449935144194575493471257851741950896213973434598844736774878456454823608827123980877441062049348255016473894166922575122168673464934805782 (by decide +kernel))
private def f109 := drop f106
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p110 := wrap s102 (divide s102 364 (by decide +kernel) (step f103 p105.property (step f106 p108.property (endFork f109 (by decide +kernel)))))
private def f111 := drop f101
private def s112 := take f111
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p113 := wrap s112 (part s112 3065727230563578721993555952194046394005360906146560522211869673961981079248066946489818580132842644982984389833173150746178362958128388596601454343117427911178327573928597446525915491270086106189213954986223888609208042098963010404465284238560655385506908386948475782734494434731340074416404362346579654022460266136727115619241442566124902959540874408923338140409028303511211183098060605943701325812653364900058607348189812547965860630587365118551959163862240438419511553652666830713503513066690331478849109764502439966653711079998670245612398255048948223541000526544820774451486351742790774151432047574156052470373567491204034190645307676137706582722753041406927528290866814341518789429021317799681247305947036285749091152238 (by decide +kernel))
private def f114 := drop f111
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p115 := wrap s74 (divide s74 361 (by decide +kernel) (step f75 p100.property (step f101 p110.property (step f111 p113.property (endFork f114 (by decide +kernel))))))
private def f116 := drop f73
private def s117 := take f116
private def f118 := fork s117 233
private def s119 := take f118
private def f120 := fork s119 235
private def s121 := take f120
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p122 := wrap s121 (part s121 855239824091482164207399137197064280342011131775046903147838615131768358279149278845136057734226079406991720749857187102143674221254997447140272213359504937072496404156525799977898104226807439093051656157057329543954283865276468055062404264377593173637830126250479294692555393024064047829207943490506825741757637602744274349709580983966979128436787245863146799417673065448321497790077391568069848634882807614206380474390862250574545097504726497385134809795574306825760469980100733729559768859309311039573850940300615203327631213933002954850499259168419025730964353511250247412609984896786741510870339048188234153427589502349346278517670766918660055746391756923343079576010112048177672724379572635026061044571812530323233912935032052373357618879182354187095232745537840658400481719207576929032001433696906797952408586800403175044761961463163976793596027176664897613152783047605276767671615131730564855027486694068301974381149838293165711005245401960311441374985822650594120308202802092410446599063043183359093179411092996520941867080275034758374119019791026092634534744166112029287790440117329911126182542758176398901180584399809795536544448142628137061236399266220037 (by decide +kernel))
private def f123 := drop f120
private def s124 := take f123
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p125 := wrap s124 (part s124 934558379952840784389502894811694280127893010992047660458305492083377802146075556000783915769124959467340749189042603695611020905286470159692514362663841656118910358677713352778718622326838384495376640793687372370787706335451710844586640649007533830120916011218674695178907092422181929207846854804904928898584741477418234707453277702876024253268846130276381446686060437352004745007502435212604308723168989666337790379729066599796545637280496333588771986681995102510552972695670260525550964937926918280856525174942928166535553767050915388535950625583438205945287506085127702023015502063782603142072460825626462901646430672609220658597231403291420680424293679225849185354647403005742646377179058395834015342066262719310436600263346464043593913439166916891228968383375055396550766029247720148211905532943007684230876691395482555533394507792002859819815095613715599903431960061676008298954751084533018455135701502680890188679015382097222074991589187982599273515480260801091508554373131879918521300602924970952709 (by decide +kernel))
private def f126 := drop f123
private def s127 := take f126
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p128 := wrap s127 (part s127 68359195863170764151585807320895116520257048260962926319825447175302190738077910859374373338701846310530674682798058469073644487642644376267387053898130287979169124178107809910544980951299216266787813490752041855491556966817984828941142949939230767534926490402900280169295872686203230625991276252641894276781051492799916462716321413368145250461594736944073230549224148416576536680951103103329975800458597284760807374740158938581814912910175623175492217432257082406927966608938575964557630428995300957830204909665167468887461637692273369886429810296189042615094399922338515816004302427342397191025046 (by decide +kernel))
private def f129 := drop f126
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p130 := wrap s119 (divide s119 235 (by decide +kernel) (step f120 p122.property (step f123 p125.property (step f126 p128.property (endFork f129 (by decide +kernel))))))
private def f131 := drop f118
private def s132 := take f131
private def f133 := fork s132 237
private def s134 := take f133
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p135 := wrap s134 (part s134 22226421048322548593344020011272699991749975159707986612328764074743654379671842444423774981617359736013481376903304182411188895337876097874821791866134446098518089249202281148034747325638660435851256089065772782065689785748730415296713999989458059551982266279718208719705173879246205942442064712125459604012972504926551086452570269428832075408240277657494349944682972066924074945060949410692607844420072086685484407094535673141017392534209131343491465042686693231652403398861006546293056103511782888142714902386355861432937536913368654081616138574401430831505179256336080483697589627360565038496255102054645533191850043431738066966813489760060595294341155924912389301308525984306264193856908059812399793467525499800556152177828041718596835009994153221497009544748171892840804665656213629573888145550647292322025123188069603417584309247982488807620339439463118554516500812015242522618786990264860193560772668808263069293640634663923855437880382844294936198125734100126025001425432364592845683301598324506330343007082764248195991414133062729641258515056645 (by decide +kernel))
private def f136 := drop f133
private def s137 := take f136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p138 := wrap s137 (part s137 2350132773811469015439899138090826240706270742415940992230318015928615928050901710722864594871463268059477030500852765578164601564628405205288199419957138163528372522937810903739524676710273672919025455161396465912747905223125786448601592640234525765698774490468929997979414026418679807206974251169723820530067475846677834785904508638953981506216429649144616718237049593385643732925297529718228450365832594126252742494351611037364558867235762100631484243497556993808542934406194628405235550241364661302959459027575932788401575971612785949819881544384568671944817998128311444344762774 (by decide +kernel))
private def f139 := drop f136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p140 := wrap s132 (divide s132 237 (by decide +kernel) (step f133 p135.property (step f136 p138.property (endFork f139 (by decide +kernel)))))
private def f141 := drop f131
private def s142 := take f141
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p143 := wrap s142 (part s142 150712723737673958985620117543759481945293714930916261867286163120931585432597567660674501671186641360036805022903493218982856029286877453304731089633075959219309700858196502393771310753056870306407567924885935678281109523778101756234933460851109798683549852781844500169567241976516524227058585861058788060991933440085452579826774431302825925857746085009573449990636358788535792571203334648262488821238807097236469870692706803973413431186043950964361456361305584497694935760641186645165114203852384345141868096940685898362192072534692431966446 (by decide +kernel))
private def f144 := drop f141
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p145 := wrap s117 (divide s117 233 (by decide +kernel) (step f118 p130.property (step f131 p140.property (step f141 p143.property (endFork f144 (by decide +kernel))))))
private def f146 := drop f116
private def s147 := take f146
private def f148 := fork s147 169
private def s149 := take f148
private def f150 := fork s149 852
private def s151 := take f150
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p152 := wrap s151 (part s151 5428585200274011207096991846422030454485962269918251578617631026272803106777408516489573534339644645748141906466738238343614262142207017729260858551127520202427024734219938896061912794108805012017744129214259065331260688059918087526482545976236868872359882564849913765294164472390554530188431100376459648759787050988395422397847561314734256865182514352383524315686470652087586428816752899050544589385928411381342269034074625146338499278289608815617950138833709960465989404473811754880484356682132430392310655062857609958859418580478717826696314848824704384620945392723746779453237965972363449471513600329499923127276665195026809832129828664340934533740718808230421580888762030795901397346750962379063122219737312300567237477375402035790964700415449200415796565546188956398873433625946052067173107269146101741306457739557278761242211354937836343007911342879099742990902660067002810985296362929971796746669719735829131606722685230172410411166960875504799733999139052475035113372403716 (by decide +kernel))
private def f153 := drop f150
private def s154 := take f153
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p155 := wrap s154 (part s154 7328500090878765933914898836099837571877093023622312862510430647771238453320301711580547708195274957409574717211657810618540646686801456686070774707916133383722691794029004312935110753609553148369183687807447400108224857987604146760940770078906214736062282274587704225212785336752945400761759993168362951277044917466275365858019688305098518701685456511576851838044629627993656286179014109265726791709958943086362651413558150046785062136763432175480209485267014973616276940544571844088775251507242355464725557119789083248878476903332828179468447471698625987828109201258929908518718732328182205797883595113358672736431022186029788171346346467372367734305419258443698849791186723690597233731524008820566403088116373475922063221199405551259402135404092225219808548327145190487949547425812 (by decide +kernel))
private def f156 := drop f153
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p157 := wrap s149 (divide s149 852 (by decide +kernel) (step f150 p152.property (step f153 p155.property (endFork f156 (by decide +kernel)))))
private def f158 := drop f148
private def s159 := take f158
private def f160 := fork s159 725
private def s161 := take f160
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p162 := wrap s161 (part s161 12124783412623157463770629546353461772594795333713922145915409654904995825850676945640206403168685620677528820006361619007869896302880024841614155195738377497195628572554725472906016297331333652110618181755210438929357609474151770484022272277312147476214587487057418533634689594901463320921621915393968295361708742225517107991687448100426701081099175669252381206872566180675155098194515289183072064674681905720468530840106492055541876803421578921421740335039739411310408387066678598989538476446786352910810831030256512546452811640850551754432958069957462829819963245851036344958961887619499378079159715933975136906787300615458241253480148855996342214242432860811771010573566286981677986881661636769995463259723452172183500292843136550719561289209618304779946712689037704162591624737420464826978917837533525618014438486819696660658922690899982868992767934482436 (by decide +kernel))
private def f163 := drop f160
private def s164 := take f163
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p165 := wrap s164 (part s164 55867809299787937717168129241754444430310928648173675493384269239981982185492422383306268213992011800033479633855547457387967427702701852638169594240022457862729421118104957913833909572513136268878142173268687807624938301390972131308695111751700066660093400978483947933432022390582356970702426308190291413538689765949803927841453397296941892883372118696163528311433268780496028924186793145718653857962615347348735194275843291080063847381112145103359122183455732500063757364254613224841615815335446031601121024642549695036980708873895213913900425234938724851014161635068574836470825115665153043197901893740760514259270400313759841297933693746341822564147015284224925676552120594378941302092122349753418489049366689348454319935509 (by decide +kernel))
private def f166 := drop f163
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p167 := wrap s159 (divide s159 725 (by decide +kernel) (step f160 p162.property (step f163 p165.property (endFork f166 (by decide +kernel)))))
private def f168 := drop f158
private def s169 := take f168
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p170 := wrap s169 (part s169 3922002960366221498570644220818001162380460258406403012647828031802587408778787840664288213401132633321698866902362939921970586252159741564055392983700873531321924099931362149213089575580159232998723561625063268992789704111605026484803676106657231067965650702459624042596593118189276774538617464953599593532288572090150204660070625707982555362394092969265520448863010959105353713982818700880963391770288303373594616761320295280814 (by decide +kernel))
private def f171 := drop f168
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p172 := wrap s147 (divide s147 169 (by decide +kernel) (step f148 p157.property (step f158 p167.property (step f168 p170.property (endFork f171 (by decide +kernel))))))
private def f173 := drop f146
private def s174 := take f173
private def f175 := fork s174 123
private def s176 := take f175
private def f177 := fork s176 900
private def s178 := take f177
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p179 := wrap s178 (part s178 5149919332804647339558495464828571945911633788412438968454401364623718005623979838807767733769435252772765406318691601648577078836284940310909552498452686655218781136068160251721272270237972498373491886033190110835496005831479884687307735036548287017279639927856169201872656406542332087478651762923884122213037434652355417968258346962179709571191882755130509076064701282039036712088998492980702248455135646769623284457171176138011818336747770120321860423069820816236294044218091471980660540639979227207930351261782181947870838145562874635082312638827952859313949828424759264900276944080789470227509297789567782111638853608077662425162626570377279023625324986961363937963086386777453917973541227133812057054590497356566752335836458797124292088729466322312580409930489263601088885181859800388130744986982538492598158934504294460361873349036892339524785252043084181263611749959124860749084380563728938795493856431697179600015883504323528098601795588389468653996288580261952609748926770120710743509763704870888008410660819411077626337520 (by decide +kernel))
private def f180 := drop f177
private def s181 := take f180
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p182 := wrap s181 (part s181 18720080315161944603811916984825691772721189497268929810076299496367157116051427102307518169241700390092472735375262468454624771651761608004742790433637498484168197319517424790819348806212070257577007905738749914354003103169717502852378359965021461110088494756580463633496168422363695652986281480059617161514711057057036609251100708627385931789956008837711337354912802228110700464026514575843142064327933057266842893953216714932514590892783485636657944352645888340700145061871690837592375734849117272082479552989869385243162432192917606885326608862264862353247533216520908758617123174097823930388 (by decide +kernel))
private def f183 := drop f180
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p184 := wrap s176 (divide s176 900 (by decide +kernel) (step f177 p179.property (step f180 p182.property (endFork f183 (by decide +kernel)))))
private def f185 := drop f175
private def s186 := take f185
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p187 := wrap s186 (part s186 452732719898882342388902499544818636856653030631071441535308842421851598182091860237728865970977804195126390861958646080894209706631927919173039530532790389446495882640118215459290038267516936931258571245197816078130239610826962894951713239826314603536831868629841775502252480520754884708790393526975331054049825758609218689869866444770900778006344989716975892254954247616509680682983431435734840436327266780517016956568897533560360320007755243504379494979844351281031994187216576392849283473727579140795341943590537088696239106698665615475031231401628139694641468422013414665482727646972657864228746735464429188072154091068390740130340126043121139534255927430648693485020764075566429548042006146691695328599588280426939752717041239792001655366247612584360464235586896072849200180029252358026627161118678982925457701750632935209650128159061829359313518078918241396166580282689452616773740157980635649734584871332077213451002511177464752340078479209407167479545381175094514161375407463734863942146486099762416103434521035281060084202405049838838992190677120140489211109613630336696826734589490309562281443814933156458398994335366517481576418931847425312000384080367745199050842398756513441306182885452801183380633500396985856371178158246584778329993871237283902282705834626161739420257386065788257314677784718835867911470070346606059324971269634019559666648072957406544347385567122770453716536133338804050305539846285078930303756143274474260121269433163853832951479143858280903137170973343321017339839237 (by decide +kernel))
private def f188 := drop f185
private def s189 := take f188
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p190 := wrap s189 (part s189 909115187932553610227683170090347638963193893711068744071333156274066373439125320689131302555400439394378795272522290904858530151495237712913821824439137304296113969194410701880487798351848273311069081103893812281261109292584232232443789832097128723670131387226248289297959338124526828015339947440266435967440492611490138920830936152020316970799999501978034444394306931615940612824439340637339989656285834680339116623407656043590029998892803386168999421784502610445186638514924259270193893483940216651825439187745648766 (by decide +kernel))
private def f191 := drop f188
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p192 := wrap s174 (divide s174 123 (by decide +kernel) (step f175 p184.property (step f185 p187.property (step f188 p190.property (endFork f191 (by decide +kernel))))))
private def f193 := drop f173
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p194 := wrap root0 (divide root0 2 (by decide +kernel) (step f1 p72.property (step f73 p115.property (step f116 p145.property (step f146 p172.property (step f173 p192.property (endFork f193 (by decide +kernel))))))))
private theorem tree0 : Closed root0 := p194.property

private def root1 : State := ⟨9, 10, triples⟩
private def f197 := fork root1 2
private def s198 := take f197
private def f199 := fork s198 617
private def s200 := take f199
private def f201 := fork s200 467
private def s202 := take f201
private def f203 := fork s202 619
private def s204 := take f203
private def f205 := fork s204 3
private def s206 := take f205
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p207 := wrap s206 (part s206 3320875844182628099042858069049263177002554950512734572391586325387583368331499842707229484716730139344775926416232813241805317001774887832996839095379091687591588935105518606111868448914107856036641823024406122515077351479189712666367723139336933051544163430514676646046374481836430438335373030239413852566196847331111420287761468197228850544491155016462177255378603926789571557364757104527592077752254489108722352589380281888013536224171102670813403119886986 (by decide +kernel))
private def f208 := drop f205
private def s209 := take f208
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p210 := wrap s209 (part s209 20365001547484298514607502457411175136430485918391991851836707234896794507313160057686092366056888676955318833156022099855297888375879779478831866250643264711978574480643973997500009492805314855762043604038863005225219117421264976902100484338556591896705711192388845037179273 (by decide +kernel))
private def f211 := drop f208
private def s212 := take f211
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p213 := wrap s212 (part s212 565242313514627861491944628545053443393917561913266182992287031091753429929707881485113906556876461625343800238566757895757944752403849276311520324140714044086950122252933688765283572639445793775916838649701930075245110051432993620367784560308482508201677065 (by decide +kernel))
private def f214 := drop f211
private def s215 := take f214
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p216 := wrap s215 (part s215 3540896503790671802379397178568753563554439343251714550634585602810474749551501448875665081524520567763727119721664887821420690671296896066434587328142403035407051934932510692086178866450646083103538343970131021754582283340174892086217220116689438551549630314169415059227449207879747999654224827658603175744357613319233456869954142112597763312345537543694983342 (by decide +kernel))
private def f217 := drop f214
private def s218 := take f217
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p219 := wrap s218 (part s218 199900917887376230154147856825231174634178393023348590316616730133140100345969859810321752402236326819096817688113481281285675602460614967584039066 (by decide +kernel))
private def f220 := drop f217
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p221 := wrap s204 (divide s204 3 (by decide +kernel) (step f205 p207.property (step f208 p210.property (step f211 p213.property (step f214 p216.property (step f217 p219.property (endFork f220 (by decide +kernel))))))))
private def f222 := drop f203
private def s223 := take f222
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p224 := wrap s223 (part s223 13474795017450242677195619916230232749155045849941277806859140292321263732837562565929372036009644393093406805247602427840826681311858956866142478496578897424460962493884787943019902361117917686298369038279587162641667451297020434137918335411100966556701375402935363996668813040872428310903699159581731742547534681537699636912740399684848904652199168446391421647582448267289423518079725006491537477612527501437055554341982281075660416391075924232151706276100608436486386858018789093102337878180673941026115149701737657893496771757041903223430786423194824796051895350727039297301893945604448193764139177678151251919626905762270929058688355973427444735060926781116957047580269269264418125545417169860980750492720168472486618986280395764660341632253951615415087423751038844070607009272934317132678890023241002382205339056715735075163746440948233966618810186941842342744798236476400971421314158586456254155786961539273452925615188204432642082721682991940422508138851875094694427731873880714205033131468032458307135235176517949390949452903057980219198743151344839504954748386768438394948817371535334417878616806069574176418918114588007274632676809948588483680441318541952890731465354169252146227631250517678865143157547412 (by decide +kernel))
private def f225 := drop f222
private def s226 := take f225
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p227 := wrap s226 (part s226 10808662716860831164792645359274949755584484917526195577731986436610713230803978354562983128202433368538162725260123897579219847989602877263875438428210329106478555228894601614154931602107092030453668879826304348178512930911287902861865802428647404397270122828221941641914138619340603369238833662535974691740940240290476950599740706419920004821764290462060858389039635816101687252214169321065274743845075749734149957644330609094550057144766540364336141891156873895079322757074666657898550518651818235480651125511221789178020898727464695619365416959246065862620902809449272103468167846351195010362906269161159499306481763964985168281687142249469567007639879664718851040119459817256925576598563048941299070261817674849033432297699989190386900092968733011868526335694072739617175493229898229643446949763346307717560930782369987116098626318607896269168217721528482480400991581215945624411060727616544889096245787530499707104512226928669 (by decide +kernel))
private def f228 := drop f225
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p229 := wrap s202 (divide s202 619 (by decide +kernel) (step f203 p221.property (step f222 p224.property (step f225 p227.property (endFork f228 (by decide +kernel))))))
private def f230 := drop f201
private def s231 := take f230
private def f232 := fork s231 619
private def s233 := take f232
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p234 := wrap s233 (part s233 1308499616950757955815521796624672377324364891977017958888360611517181147314865473399103099700761758776002364428312765544556679472305194265440805106975068298396253281987395846590729399309271691315742439382456060942269376715310065362488082120180270339610948596799713504312774751911018330075755305049575205328546436454848220610499797369424356489627132196338963530770840692586733043810863902440413470487874280174062253796146551955503996255524864119311322131976344416934061300152231260151220228815911637377323188613228691169049144806340630821164322305043668463844998863676678682144011520406964123549866758211565072673829306079511224603672232490975129247285659378286669479979401154708947936399573433325057501023361563060615656315651970788683112497478390407809610573024149707855393479024974561936025372295620375051612953831001271693827389402668873214006206275380075565475811305757026146993612244878774471447500860976918159825524601349515911852726643959254935990459126722469497185358733107080334436475427136734297863698516103605279909246196347408247472095462075272243571369346081603019748286984511943046468285986727658869370130554376077328362281648242101749564892056683194941704198955241873895115993605243109621998820264024714 (by decide +kernel))
private def f235 := drop f232
private def s236 := take f235
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p237 := wrap s236 (part s236 9961938644536516295029293025630437358429273226143948223070426799191585518090680469927909577571397602532768366726026584297571914801196968875138681109917443086963347117015221557818922670978875737000606140880869808640425379407687508265692928521838070837061301490423562775842516690802403439730066843428708082779186666591065075303490154529718064150967256534323935035224186401019158169722386651799360042607438789393220739350013359729855757754749428992862025512396698823475429312210967767816300380143140019225327725402462374768859462139071899233955903695525104551039415816841768077980569822454278115212517560378067375296847544606211225439181789507742596311269570362544723379575615121877217655194407554483820240057724497573786625537745496497510972118528672124205043373871798139472715935729993021227274647120563916560380901044501005118812807644829384371976280468200717124626070936603047355239352171262528939716122964430429679429382994433535773761583853346580583286798257486045646180756 (by decide +kernel))
private def f238 := drop f235
private def s239 := take f238
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p240 := wrap s239 (part s239 547469627937272307383413482473263400438167376465294933035101860894761046707407923408880524020540014117569512546851604076276916844245282306909090169213427942662827502558869980174880941182275285843792466905222924628670642366465183356796171135806620239864762010830252731946392605508162084159252290644073080113273694709255529950460747258333921626714684196083659654561268656335175234923303643019170454633053187162904189600202386696141654079539529259621021064801106634673802140571151213640655852865279445441076622859821325156512257846373215728999634595382159576483775990667683685038629059571872575153835241331422869523058523070877911017288453654095469278283939295973459871113603480330107697138228001073986294725030847039324044915236560941870479718202595361878511815572256900598100318938249352196443603866398129267651322081486293402953230365 (by decide +kernel))
private def f241 := drop f238
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p242 := wrap s231 (divide s231 619 (by decide +kernel) (step f232 p234.property (step f235 p237.property (step f238 p240.property (endFork f241 (by decide +kernel))))))
private def f243 := drop f230
private def s244 := take f243
private def f245 := fork s244 30
private def s246 := take f245
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p247 := wrap s246 (part s246 967754447538690240654488764586855653405472097860393693239094172889431579643552692478387583869440718974703855594219530315723858859642510009811412657102534529298081254351577330529794936976976425247761436215065608098080419274900656008109524152893003560149670376151084736386443911202857520619921474610922761066938739675766022603780645025281869443318810189222896480462080586160691391731429138627595681126924227148750349644162964742370758067128099687176672512533178898330470462563384391361235025063057881262097643237284262681871846391039800314789555135394435222473264251461335574959073563296689600211345047285794913626844040156226855802416784630993680435313051430853356281520865043770991401935992085357671271738255674707632411618331373896179003830439625439722220475879559372713418378233569067058787595951500869231905390226430937091917444619684167830398822799472906899253104668042493650358478905940750215759737247141911768026226184428557556936057376907436272293384572279522776115248016617116749855076666377133476738633765961517094432598668782781563800767792562277468245799901967378915894622071723133100033591892891732025461242000674665562547245721476117256366 (by decide +kernel))
private def f248 := drop f245
private def s249 := take f248
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p250 := wrap s249 (part s249 357671854757764886259213787556818427309702367094624814010132293481617861952333813335805908800006459872383272993114302920206646334735983646968279715940503423701942424859014461234605593896038908341297926745899756210036838655616091730966329221753034265152427104798273325526907047629778615163038307620010136458080275197859139617051176705574582741564673137176956942897396035576208241286570183172691283685514818448321077141097927008524846637534358685829412643755844823709804877221126192265207099653533929742093965501338539369217083850109174462180517675891209721074907287751501623851878061325942064137976293150425449001343023814358283217610656412989025392889676860349590678629330944255388933246485885489823747573135960361360389109936333320327260741379445264551841772896855194331508846003103632398170542185394210999146735879906639098150049241262 (by decide +kernel))
private def f251 := drop f248
private def s252 := take f251
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p253 := wrap s252 (part s252 66727269596469186742045100482172467653057883093433907646396333721953479330716953542517007503832537753424117907357849740718425165015786280027995541940383579965265406119416325141910341451765802757116022295534979647435861264395927905583295197974132394344357907120086914825050116123369235194593498910054140266887790467309545813920096001129709304497066929930323071922699217763200467627136893924067885117853739777553768310520136749339559980907965954846688993397139535481743099436799529155746123954098207311211177825063227526327317428708955197423529367907510724078304333916088234075 (by decide +kernel))
private def f254 := drop f251
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p255 := wrap s244 (divide s244 30 (by decide +kernel) (step f245 p247.property (step f248 p250.property (step f251 p253.property (endFork f254 (by decide +kernel))))))
private def f256 := drop f243
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p257 := wrap s200 (divide s200 467 (by decide +kernel) (step f201 p229.property (step f230 p242.property (step f243 p255.property (endFork f256 (by decide +kernel))))))
private def f258 := drop f199
private def s259 := take f258
private def f260 := fork s259 620
private def s261 := take f260
private def f262 := fork s261 404
private def s263 := take f262
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p264 := wrap s263 (part s263 10440284020402815733799098456402381202582419201533171185702019004401295880064131116369547532072702068678948393605655210722736625624024880679377392625965782823884717309609279430838030911503977796649403402610807561901893801230925666842915820716086584604164586664997340521127859457503499105372589115736803193365774140402020878503439560015727792869208113348397700298519801573916994447984647398707554379752120911317140810349220939820495174039719161158175397154564831086652975943063503232687141372253086306012491137851983558525077641396984287850866863814185119310992610100645468347920740102773008467425269953276247994878558178073190093842896092603822711523905854085039459030595860447249207571129782972485923402754302018489373180800645061322071473760539157181990573808485885885904558175843785841338800943678341788610609517278243456668835018811368562444052777955590891382771032924351408838911795995577879618500792832728201324877459162499674619143819095678088190200500994119033551824402996497218231783226507849124521890618251105828840425329593562391851004754658734118819182918077538180308076777805285557043138209855547408975830355980 (by decide +kernel))
private def f265 := drop f262
private def s266 := take f265
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p267 := wrap s266 (part s266 90395562782866920774963140838175520568870673169304698058736716292085056774831857033969094746146319017219870822956998714792600738192446386084537857992506460264732570221154105000914068069706257480391325102219289824083197420799481292976358314175276587680239587794901371023616766564085602480551950099364142975483388229237701416338274113661222809986365490306060466417909285857996147420320438718358761597165858485675721775920255636435138857942125181869825357716412629124459121767898483448955983482139554127587769551640809115264989280127294048942280060106875913410423791322116295112129974731037807847297614190864869420824403392205757346694612479826152418058110282893979745610231982365106004606041010254534801028106391428586339232284212369322975580733260213425591167034887372994237810431941098325093914790419052952980980983571907343916987816303536278096540577893787720167377253698460591949329813586954830380369936993662001584075163864029860133800006157425462835117285775164612853190488594464991215820941325626172325849048131328559094652438299971157096741841027327554375637019330593841019340891080830580118994273046989234431543141835780237759858369226 (by decide +kernel))
private def f268 := drop f265
private def s269 := take f268
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p270 := wrap s269 (part s269 37426710318797987911871458053817021055710536334923365961143417130861330810670596162790973013923568430512369984731209581013183637942796794219506595290260780494918180665040973982874574556907088109067915772108939808634179937831840225377732185169509237786920293782122000115367061947066272957556714029753292276856919936569163880342519177677182388863002043448248021061396658453142477786101248700630227474390008449029492842144270414938667428437683400861364727444630408310902492293451053816902573421290611027441323210047906599988843328027097536793457094786322768528191382768866878367062386756933848646834750017116151009170223097634722787920492798954552095213488358312823933351816597159172915210214308562086176750535965980548469009259367237957801839230523533776692652516871358722759666577449291558776443650492191240798600536968681803066297587336380192780825273648385929554541571221439615648136023663157444598703936401610076198 (by decide +kernel))
private def f271 := drop f268
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p272 := wrap s261 (divide s261 404 (by decide +kernel) (step f262 p264.property (step f265 p267.property (step f268 p270.property (endFork f271 (by decide +kernel))))))
private def f273 := drop f260
private def s274 := take f273
private def f275 := fork s274 37
private def s276 := take f275
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p277 := wrap s276 (part s276 58860915523145300334813659697128878811725664695186818031091073772575527871139788223675936573501239212016736075552091348448415216717512840518455920261588835295235992329227189054789518099734771161887027923601684278705760366094808197293056717913062901123047879802447365198203005709657740002235073716113730505756894999221384078370115954052437012541667337242506705534115392292568758283064108841012700169892229703399933379045479019999306640399147303352745956601615988391824922425529293064207884396748702489710598412146334630539099601771090050655546487720149027841951344562523415898856202564016770478481278331006799948407171876232355998816469613795530098790358363348599745178532971175798610266796450668344165937472532065607380801639833602489596192379772770945277836956789840654257700596530783175340726250169709913744378258367709119538939090344161790531594870952782257551006012568359354024185824161291485091539200750232131366370853982447143496734657878886326620092134958880941123092488697482654552781946649610919969166313512463608615947752788343576240984218078830280618913463648357507890972388664869269785413106071893554843286210943047010423185685 (by decide +kernel))
private def f278 := drop f275
private def s279 := take f278
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p280 := wrap s279 (part s279 2343907580017340675996226553261721266640193034695683814140042199493884701119987378455351827515926589428942119553079486707102714370039840343529668655173571923656271739822600633514177490468698885239800877996697275509291093296838327866886414690179150713023639914127074066746571494454410706221479137485671547168992725394967118766461343301093395428362034978411766290063823609499860420839094393775896749221595036953072279353741393107428984504592690077114659137610098386429515971551340339777366891586753469039297632058066146600307167310426378393775735741878461540969184000009294781826780718198338340787063736162526526554113099035040100382979593619216689866629580425963715680335762031540345457385413385573239236366475620987674636303280242817855507846547058672838336512262665315066133 (by decide +kernel))
private def f281 := drop f278
private def s282 := take f281
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p283 := wrap s282 (part s282 1023136543861048837614406130915864038838132380535674098389628513159451730297489054202566149233996787867051452516103883882574307091492334909458264774802433690664985748452922271858924629630844868148673337456827879686636034206832695547637709607358959257681201513878171758938919802235095166896264595394560492390030708243579587110744053818122407622774350612704285340775793892300607263346247960894385007277718946843094872800537941174750541732789876659703603089723461060315021248745055808401182986471405865716560799432675125930591612240757308876088186818410370512602016182641936360382467254405996845370568096462019123525345023012444329012653783208404354352777508569790521180306958556513529029875888399813327223806197419930216540 (by decide +kernel))
private def f284 := drop f281
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p285 := wrap s274 (divide s274 37 (by decide +kernel) (step f275 p277.property (step f278 p280.property (step f281 p283.property (endFork f284 (by decide +kernel))))))
private def f286 := drop f273
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p287 := wrap s259 (divide s259 620 (by decide +kernel) (step f260 p272.property (step f273 p285.property (endFork f286 (by decide +kernel)))))
private def f288 := drop f258
private def s289 := take f288
private def f290 := fork s289 621
private def s291 := take f290
private def f292 := fork s291 13
private def s293 := take f292
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p294 := wrap s293 (part s293 694103140197862314532017530400441476946506992253802109211893475449123606283562771613187980535586075726842038052139431025891651248672495347064746758832064104386876508298726450738285626515659650157244670375768593061877220493050816440742024408832195359237834914066491270030686339294440774127060424363960812886459092975073120593446814260062446075743828151699342922932133957564828593204485264177014015576413322708775428902211091628037698986461584896877594603508516206241187517488013630412516169999198277475270094923561041964945419022613936091918788205501354627982075383214977113440469667196438722075846244237611276513147035414420124797125550549424583903894875301182863960734618717928311993654777819431373135332991403205195565874371051726405974174930163369838155412902977125605933819501312932350861282978322299658787706444417087542222723070004536264003861 (by decide +kernel))
private def f295 := drop f292
private def s296 := take f295
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p297 := wrap s296 (part s296 88592377823294856174417898587402584974962738364504057001861706745964083720202602892497859759758709280641047674277573335933073429568945729222640120482342603417517467949002055187414007205489623122396023850277647979657807202346124885773991674443622590432114340579749334977108039678852336889440651363708258974308040296118006316538457703302483680468672485740563040676415598112425580116987669622774594609737071145961465975199281484474379243140757832484651155747555295781674638806000961611558063902079494238796740657330004726007172312952345349594729468093509598531748266276854507314343587395426825895532978614870785360017472979127859864472825519596293036309 (by decide +kernel))
private def f298 := drop f295
private def s299 := take f298
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p300 := wrap s299 (part s299 609357477885851271272557898097520719194601736552424940751089475122401395034782471921033838551714902330490683756862161874148678027431677791464849554652571946098848224321238582545164870732602940217834284754632456808063439970878952469050066223509368346023477402524252405903842139699470726472397276499284340461003581583990085129084834337474848285961186681223540329163633759117921764463634160492610246569674292679584980350470399662795999515407943217581310309135540033510494371555496213 (by decide +kernel))
private def f301 := drop f298
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p302 := wrap s291 (divide s291 13 (by decide +kernel) (step f292 p294.property (step f295 p297.property (step f298 p300.property (endFork f301 (by decide +kernel))))))
private def f303 := drop f290
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p304 := wrap s289 (divide s289 621 (by decide +kernel) (step f290 p302.property (endFork f303 (by decide +kernel))))
private def f305 := drop f288
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p306 := wrap s198 (divide s198 617 (by decide +kernel) (step f199 p257.property (step f258 p287.property (step f288 p304.property (endFork f305 (by decide +kernel))))))
private def f307 := drop f197
private def s308 := take f307
private def f309 := fork s308 361
private def s310 := take f309
private def f311 := fork s310 363
private def s312 := take f311
private def f313 := fork s312 723
private def s314 := take f313
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p315 := wrap s314 (part s314 3253209260486337157855076620894834921816535557577991663040843165982682038203719136098749439539176780788803520938339702019872112959486206939181713074881967594075149131865438552838428862436661334975358506926654682043401587542363674912749644955306401097016663672387894951332963998025490694231755786361012145046095014388671464096580199225730589261229140759536053416038429206846036503304916771040171849280861296400961820969706094953864764924505866777377974348146960919304338001320059633029561632331798347055987871856896136052764056076582080422700883006879307592061039797591920201197613667258430941538439325245727448197765845567409335345993238846086284887465591947684989419742691559551581813918584914640556383300240878424137295285541539653129083140371585520589614028493557406788096525974193639186952014746291968848708128241140278156327282742073127592120690190402007419786523115812146032681491380728700489885472461645691914797369872932779893560859985966051296958538846512014695253784981242292862404146995823936644400901653104023397868043772584751402967210404647381725769672593377728796739375075797468121880762968767622868048267164928006 (by decide +kernel))
private def f316 := drop f313
private def s317 := take f316
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p318 := wrap s317 (part s317 1193783341287604137304775561124222384150715801121821491806600210610209137182505327266706616845144403823730622556149895216664718843616618097640621924165196131237340921173456714614681169523746802651425216615262476109882555600193070753188363322760949275155077899565734102136192028606832433723772710601005141466485746969038164298716046599033222082926147301812676493270479793010672138965721230246270398325767815132567956248017182655985532304754325378971699451510929258428656952183568072877363473466911769023106404561779511362709161488562802330185376426947606711947642568154692286159103411058596578972620980650049405045903469351293967754202560203014892906259824206949025210371905956692628208276560620708524436837428835934740960689893805672828855889063396582139251050266444395404083097757950436367904503168106153107532419712684109791287765515162940397367510992011218923914 (by decide +kernel))
private def f319 := drop f316
private def s320 := take f319
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p321 := wrap s320 (part s320 3141219922302895973212515052762952069371399790389470316603249930217044551765980406551614169410521597097400401303794541155268669568297236087297061532367628527377856809754681419484920550911403641340672504793666308416308626013921675080737313650124491639625048423497998465700420623716874112551863262332359951095432762198549947835510860131691015115517195402012762724269384519265632365934477214677795579697729572039680394544403695485231529333164355537233396671966653555892625818446177626201269440803412774938176185713675283671579139617501340574583243767004506295597886010569514404060634838567921069831956521979655536905247860811805 (by decide +kernel))
private def f322 := drop f319
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p323 := wrap s312 (divide s312 723 (by decide +kernel) (step f313 p315.property (step f316 p318.property (step f319 p321.property (endFork f322 (by decide +kernel))))))
private def f324 := drop f311
private def s325 := take f324
private def f326 := fork s325 660
private def s327 := take f326
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p328 := wrap s327 (part s327 8209490001847697205769441804528864710159202284434555553705365230633012260123928440116446637722266178376392764270731305552963444548295541174344182449532210086653141322812530370253506716076269846784394752416284047572206796978330378590035822321076206410626045428188998051532985473536486368581252308317539849176108241827214847792719075538506367509965833288313499003329559632486888849981394896487459372666309429139646531117382304419368505761246667502437596500501109241127451719534936261672774305007516602352831500431022819581421423923367112456527037152393484158482188919415819039656904331427006211798694025232813537626664516075707395640828169216084165651169968098069817101373448899458575378571321289837565793005777336427281776493237768963031317403733126729234167754986404180009331797023424530326981142488160888565069007422485086426742120446510555354981758582892980014846371352020163791642217772714175064269086307503624939998527672771004102346234643185023799974047658772998359669367280477051429185746311354055538189021907 (by decide +kernel))
private def f329 := drop f326
private def s330 := take f329
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p331 := wrap s330 (part s330 80571562695236839668591690666461453009482388391171202763212862506643335173566891275788902505687360336841810766179372342341741576957164243632281269291570671578345399026702868895868728605975259666573502381821809026681066321938455091532379411080771648888657879188366945170155472881617355660312667557169073638336445829323197811092919362811951687949595824665963095433764031070258740887545549499624157579957468161363374033986528086525474896327548809100901020403158031099344680876485881993568289917055039920645704263434115704803867393731700346105921505553132175443361136401034741094810027745195163584760570841135063615610675529740612865825294033462382705507111475271840132382327174148921883022708540230188690642304996010276476975117917331291556198343056393221601356381783080720002546354734449710358594084356268683221548748229451395449784539594 (by decide +kernel))
private def f332 := drop f329
private def s333 := take f332
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p334 := wrap s333 (part s333 3884666182262627686762716425369736513651057415315710660255009491478456577210122820515073767579531761977833515430585694053564116958138244492853716185380847939068464363537212307347600420224034806179172543119210919676646648471568321440204782259642691255759519404406042487754549200193319685791050055761670743644974386906466843573723532736601425356299234602046592818500417500935379139304311375617626576679684973369687778837597724849516624702198965603958762985725278929920974885661297871676770683368882204903727040447957389280372019027527365707637086020960253664258085 (by decide +kernel))
private def f335 := drop f332
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p336 := wrap s325 (divide s325 660 (by decide +kernel) (step f326 p328.property (step f329 p331.property (step f332 p334.property (endFork f335 (by decide +kernel))))))
private def f337 := drop f324
private def s338 := take f337
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p339 := wrap s338 (part s338 19181563369745847337968515817981019201558696620947783305274129857869163061824904311874804423459276022501504542733186691200035495349775945930141960295111966004454163710914801214591291223699005914886716943181627635548384059118632150591381470304311816396361145976764611891896211821224786401638909477189973004812810607136963644416136550135453131721784364855580053968796112401100181165168527414807351152460642044325655914631867887566119710995004500492229831968629974314061662754662355140256043597739450989406428011042975323821136370785516789960550925126635809289995244644854134014290183375591728067749016072529366085526086413549026643976233027036383109477641800139434126965560689938734359666311900958239810686106240069782110555760540685243789804519725106339945264824042187336405269084631369290321559874459892777696347826146871143510161043208717277043128028557532513353138870892294740257216213674906260441008241809139308683857168322198362289045181656553511809044010324697910795764127785979600782707328733302433566992361818285571709199353205816662476485474488029895823768739440342156076007276954745096488322824957778731071600023512041784133759832323942888471654627682584903229254818018992663492429356823772378372709351171385265333352138459348840657706353553698714189182791957739292268739877127624637679236846417853413798413260396767695406240447725009682438267825538784119122542209138959917396349360861462 (by decide +kernel))
private def f340 := drop f337
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p341 := wrap s310 (divide s310 363 (by decide +kernel) (step f311 p323.property (step f324 p336.property (step f337 p339.property (endFork f340 (by decide +kernel))))))
private def f342 := drop f309
private def s343 := take f342
private def f344 := fork s343 364
private def s345 := take f344
private def f346 := fork s345 660
private def s347 := take f346
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p348 := wrap s347 (part s347 180980103433627184271526741952189837841500829857882049286989089398747975434433644102477222311985209865867306431405608057497658946546551624694378995653039847787361076627346815121365154159231145100902362893689678000444058215368909410508306423460308986794574123350669045808058645527973195587006996098693557931129821154615509296592719345350263384129774455485265208787675192309692557963323363728261234716599520778075168596423125888318842393264521834929862113899171320989455146028121793109056958916988229262668807922755510893287142082651088190078964368605484937334731750065320661963682998830011416847191310827968036289078589987411905498254722921755789286517283407242372826170517144423431067514514713130651845422539851702543282738206850003667165768475910104985942420500984230990608411986213635598697104318999164102938658894951254445815607978740915831175988341547531688925545564919325520438892298800098598077611704035933492020020857310155363491116583080962169653254 (by decide +kernel))
private def f349 := drop f346
private def s350 := take f349
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p351 := wrap s350 (part s350 21496151143413009703827057229134159657550100289169764313983806110203544324305624750426392100305161955961949240749735689963113746784896291500383816303176505177691316691585956726419326845139510262835371763500511477500029695251972955590019901918127325191355937271115993048920089457825449483728880575183399571709295676843955903225478966078208800591878481203694474944315193669029515307158083363378100704999686483742624682349668674894402803050192406170076669961881950962219425411635580535324443715094002475182539174639650724181944858861251137883826151603844550459189714104698193652280540094203875798679764992462376776625065495747153887120810954090896602805454244244557121226521339977031302692022654302563604338894097116980182454659177565653383410994535609155115383252906504946387571978698 (by decide +kernel))
private def f352 := drop f349
private def s353 := take f352
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p354 := wrap s353 (part s353 273992923860022967953905593028516188341289376777065808124493395850507911786611331871132379940547984439144412839806303691768037265662677328268975203209605590791621293706318601957225294648752385560324425081583870845363575961248412844288592897686052219837035662237355863260406707853709343394150513887039376497021897304986431177468259287535243702398954627273348563816787940712649584453255697421408135893482404923825436739901668690924292820059399754425271938906369204656526411588522801381635878125311478336406367228526998463719587221058075130167765658072383453093620031216827447260672911397 (by decide +kernel))
private def f355 := drop f352
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p356 := wrap s345 (divide s345 660 (by decide +kernel) (step f346 p348.property (step f349 p351.property (step f352 p354.property (endFork f355 (by decide +kernel))))))
private def f357 := drop f344
private def s358 := take f357
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p359 := wrap s358 (part s358 2915787986956513047576330085916768391409601277010996729804173267887917258706942198254177728258925418217179036236110931244175863078714639599988215320064344231558952952681228496195617141780042205005372109546789873372227339845696500829186434731115849385980443865000312118663695021819188035639574530005962354910721673669558182216364510131641749182518009824758790381677766268297336573679702224227347255766816818337432448730960875180004731913516839450080810971535158256130878065682178415387233911061890022984540584937902292093460276559309415000605491833828094489164661533858738729577769293935193770465588750511271925249702297255596908955680407450905050289994164029454347713055461644470457657137173518299660608114541862137229737025321597657706968328308439473355301680622533573515541880821598918828912148819860202985871445510471266038905946051591341322055155463391144502698310459874357282821583306475274212210160736442430478028980945946752356895394360731509670790897354118912495427879964232936217333201022172534458930532007734446942721969155776790352533823526842792432759471944715068223679096294675218903189368824590070779045283357901377229389717106177601197335188814823053155823547116586278090525491033954969829735075701151656446050873775467977175023783000463519358332870140972104342252605022885234114252447429018552178296678216680066219446872051006300204685536627896949790927514507948710941672293819245733923748916938297161114552799146262 (by decide +kernel))
private def f360 := drop f357
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p361 := wrap s343 (divide s343 364 (by decide +kernel) (step f344 p356.property (step f357 p359.property (endFork f360 (by decide +kernel)))))
private def f362 := drop f342
private def s363 := take f362
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p364 := wrap s363 (part s363 1553102289085263456025191161068691895627954570745373204212700313872507471173928600175053438931651838020253255095448636232450306737683614047069900087897765499372817013745751078486693719501321698498195541999080793948859047406314251996577687825999232946707662011363435414523693073229548898957636526463415106642337518939760816922214429954678051995673351172543243412010856481696151093182010778495480429404849480495497296971677587564510488735887113284824642402636700477330965439275048961541749003603194053483587708167412439363148832361543756044425955768581743124623918239622541648783360142172050766199952726345866813364703222019749097766501809636858760318270952256342933530931296859121961701464885318311149719869981164251517320082687135957607913926518022061774438159946683108841212690659694800808028286094447122003480973037843326981326005615535323025352688284817363514336470694056776024779982691665138846798156889770478338948527952379477631056098455794646071512860579861062388458606088664119644889344807360822755245535091363800717942170767951713793127140631763149104678429677337685754995432698771474545473165480972895441022121805181737834012250572465763852458917065617687652965106226833756173090942241634856129775143401851771328095462449166773850307342702 (by decide +kernel))
private def f365 := drop f362
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p366 := wrap s308 (divide s308 361 (by decide +kernel) (step f309 p341.property (step f342 p361.property (step f362 p364.property (endFork f365 (by decide +kernel))))))
private def f367 := drop f307
private def s368 := take f367
private def f369 := fork s368 233
private def s370 := take f369
private def f371 := fork s370 235
private def s372 := take f371
private def f373 := fork s372 851
private def s374 := take f373
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p375 := wrap s374 (part s374 71817162304765752292856343806055647532276959118627423832699644804840977587398904155858340544276849794677864865522714185886105733008656261011991261895756237950218331514939067122396865651910947503451348022161877608867177660412506177531630293182825255904992834378914347776253782927719202469419383884674906875034124512451904169174863878264256658640279657926821357337579144213077290833780383439759136533606257630712373765331196362172342496530845513578990027300044240158014474889653837472090668643443323981112499183484734600551832800618115794655095782032335330645882909492610292014751774611919408780113017847022040165977522976435919583643267865681352599424909060650852631771063984785368662264921575562052461497807297961450547964957093097220009649469912267008655545439697635585772577957386388849473033596172335589443222512146060922704890253192292912815710213161585928744870589350990444777808015406690908975385134521401435963672978040089380527659225624962472670262333465782085168522358494360011134523194171778164858532253475300280256517 (by decide +kernel))
private def f376 := drop f373
private def s377 := take f376
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p378 := wrap s377 (part s377 11822973755855932222706638505000116594145611878309518386755866856969803296311505177526568384065962507122308475006835745135631259003216518320746390397080462956762920438112842394035209009407952211137110634080521927566709113536382074349582132787301403470842077453685361275168404889617307447749466257888362380374840271353068467245997997557371462736971709190964071823189124091121479402198899541114347368709282172552204090540106260182253439139076664578148491597517507788294198516193501908000171555535176309029517416318473871578929942518300839103970987763867682032956234375774207761885216317447934086975016635987142451669314724897868256502998627958055744492739409745572946351251007654403824400371668004620904345733849884092037548725828949108428062809617128699649633991104201174129197570074861072665291018 (by decide +kernel))
private def f379 := drop f376
private def s380 := take f379
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p381 := wrap s380 (part s380 378546838391430339289720482017230292006118906426014077427079841146150908429418996582983075715000833972994891161535621800089524415167751598033700983997687541553477301575677135260093126792551580944760634719649375288920967760367555048313301538185039075268135921664546248675299303401193996417900736282217477622325624710030343527344009536800918729646277458366658744265977684330086856343827342484585775267339361484017692 (by decide +kernel))
private def f382 := drop f379
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p383 := wrap s372 (divide s372 851 (by decide +kernel) (step f373 p375.property (step f376 p378.property (step f379 p381.property (endFork f382 (by decide +kernel))))))
private def f384 := drop f371
private def s385 := take f384
private def f386 := fork s385 661
private def s387 := take f386
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p388 := wrap s387 (part s387 38803159203812005461548449901301467865423584652500125379996779344049411337624548696200062478518509814246995292811492001073242702084009296132415640887134024859559554260931509394893893018354219325865473866538073603346034715888612572574657146924454545975358154052963390060431783437084553531228515819222099443305249934046997293846928303151474588129517170639549778249730783366138367909119965215086619371683746322467547233531025238115623676643545664426900255578882694117807251382584937199712143743107879172921417489054444571258699870192607499897416929449490268198178009598562656220766883928170785019502137437110292257535594642494699973693728897695478652851528232702300043357037788097178122200270277054607925459941120814415566817017734800232686942863984524235524918797598677715105338048744961214428327329504616757077601178594108779631408108256570430926879530251919205225573591203214949270081208220532032457434015016692563 (by decide +kernel))
private def f389 := drop f386
private def s390 := take f389
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p391 := wrap s390 (part s390 28292942434341664461942472120704597716330589679586825717185782158736778262377308269767820344046203940269090274670693866069918671079753225619433812748900294558977928879992511749186346511729432581475519370281860203102579649668013549072749543035905130500467362285010930969541115792247451123846638565752610695125825295701535583098189627313049037392303356050007731760454700860873200590782909290903482923751347467094426847271423634418101010442393412522404499335989756732803643979514210460573653813605260530061083862487541823738440338902757407015935728708446559633723578025795711063508699171042281580757085516207198478640994652990813906900398752419757979625241257367781975900469514248341701483040597487873649061021876049737172875183259728647345277313678605963285 (by decide +kernel))
private def f392 := drop f389
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p393 := wrap s385 (divide s385 661 (by decide +kernel) (step f386 p388.property (step f389 p391.property (endFork f392 (by decide +kernel)))))
private def f394 := drop f384
private def s395 := take f394
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p396 := wrap s395 (part s395 15634708745630307741827564988727365333598626705622236895468483853969009331180885123360244666017291180712350421878269543338859856578895835903083215256237690042459411226138711542903489836696957933701888862046177721097590871489333181239730531812380373285396093573143538248903274112429871223961961066973812291771022889193187968538304817758041746310935921708857844166627594889299387067685292744353379730125405146413266841681749960387089359406997024182510948257675181679077518555525007210786313522255057979078208235698129138122988213782115068832834072253512618433408125597392793095400897610993876068402750259802174014518502178109512432092563682070838147917708485007130169424465309883280154131361161970243115237697527505242150943656677113631910511284595331251698861486067589332804061910711963467506036859136074923043657637919861143838365521477392267838767439091000403127799339506454096796802012841439786291622797823693764788201507527796057242097112548339032246171028110301424736633152609155892465097805857422717194865793711624380481798446310806216927316259188854272535122194613368828168501800425519220333776289160577717518550069700195481486225375134141628862844545475196802617595653050642398509011104150 (by decide +kernel))
private def f397 := drop f394
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p398 := wrap s370 (divide s370 235 (by decide +kernel) (step f371 p383.property (step f384 p393.property (step f394 p396.property (endFork f397 (by decide +kernel))))))
private def f399 := drop f369
private def s400 := take f399
private def f401 := fork s400 237
private def s402 := take f401
private def f403 := fork s402 661
private def s404 := take f403
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p405 := wrap s404 (part s404 1377871099151563297512081302955581171767595989814489415695042393914912577567945104684095254305313511849746445989028482213760656857232961119298661557101790951130790243719085645256722515721336645963571406226915525119772332227273622983093363139203970786965481823881382501225901315253104276000533065737757703011665152875816030492870697823001188636588306524482373429739242410419977455321267666977110961586159331130064033107715821948205699856826211352522630247470961728303766348219191611015086234727365311656681160092052773971392193484334938648925508676575316455844778365229995260505347915278357774022110430230177289422414288709738042145749780341659542693077840839947329271272806210939141079158526874109975134642817026853172823933276322929771074153317127116624470767192789315480156693848115497630337027861667133349734568578288631779051137944261789250301268961372008604621138044424671609899013 (by decide +kernel))
private def f406 := drop f403
private def s407 := take f406
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p408 := wrap s407 (part s407 147368253672820218463199565585820249144121646556679428943428545817604698308166904372019760952798156926084258887018133844362479524568239836464324642816158754570927456642068409674548432820557205190487219608713035789664952706034401221127554935312879402587158951237932145708198504619190311154729411580111189800705331768040427749186534019218760843681659341994583879764051759181200288738749308371844866387693196818865990913936086046582464723832709039908924891274019656872256497856764505451354142050661351226451456969681828533274910227376087576912889055814412714875687694696353790436106228863399007650071756545221857252897273456206994695251885729889941128049097557333771332927275535317909947312866349581316729645556069825379300648630571465353129299520714516910350208425586346809162588246713648509024013718591000738206880724388262148189987914222748904953269248217109 (by decide +kernel))
private def f409 := drop f406
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p410 := wrap s402 (divide s402 661 (by decide +kernel) (step f403 p405.property (step f406 p408.property (endFork f409 (by decide +kernel)))))
private def f411 := drop f401
private def s412 := take f411
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p413 := wrap s412 (part s412 956084377261248546554312299594759954268214078906242514497801082712736557653066837167923663375715705327026542580847013683046435018359207149783530356995864673947573338640849111117914124360310732512918505643149105728666341916107867702544895733624203817240393999143042068289473166742872965008324854489278482953688271716548804507546853143402576468559203583918209384918586971650514781291337765823508588191359060357974271101246628537017996138045980920088691515964653656494269068081068774302345829690539860354247892755566744502489629627781501247408686133860227944148467460959973581955030620580547440028455821065723044772889754290051297048497027659762365447759270181518879798736067772991850938850857408408404970190616712299389699198189453361506937302263925510248429337785828613467092118358563968574909434856177622173557786753824619012655897576729197899815115103131787731446642709558592951962056291071803092841331802271208067822497999420557723549158620145443703934128458211751152615157470660281358878091028886 (by decide +kernel))
private def f414 := drop f411
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p415 := wrap s400 (divide s400 237 (by decide +kernel) (step f401 p410.property (step f411 p413.property (endFork f414 (by decide +kernel)))))
private def f416 := drop f399
private def s417 := take f416
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p418 := wrap s417 (part s417 45346969171940821383386109958517389078147660004322924340336044476306556605188590288921434675128959052267333337771528111340290657537882021718392847833469267046220730716118792550322611133802365380699790525701972637259737200664570831454327736306377536783409740378643681027389828978829280880696625960918885278092070378481022066105484511034344845701915778613294824562130881480026981789636993863032555391955694063283045057708491071845126947919626647909344687762761334998660984300047361544621839837876486820088910367459198487962151986340267105255269981462271291727928857459569313188216413793829613474042943753683346591036080258518755608793433003993894294461801353831093555980206015651993224560852936787960836676219778189106997245904411461865499715588154359421529944516181228190102484599454827724592996512571097826113786890279446812798630869943014367154940026161218056115431229862913789941844863697566742768577426118370715771478923577441051870092844731697821662342456167506397553183224832500996828051068921108692250862 (by decide +kernel))
private def f419 := drop f416
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p420 := wrap s368 (divide s368 233 (by decide +kernel) (step f369 p398.property (step f399 p415.property (step f416 p418.property (endFork f419 (by decide +kernel))))))
private def f421 := drop f367
private def s422 := take f421
private def f423 := fork s422 169
private def s424 := take f423
private def f425 := fork s424 852
private def s426 := take f425
private def f427 := fork s426 172
private def s428 := take f427
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p429 := wrap s428 (part s428 2271721424167819966846776575139303543860027490929739507094225962274020987963443192905801054972166357589251510157189804778788927980585218414985864322328944353045269086821851805157729842781552595233168334858943358941838983357843917230189296587687518732924061551138144311263937839119587853071290905381144606420849206177935888895320576847103996003404793044813400672887418168370240776557684751138873058957622068002811036765720679055372064200378538945377303805985479547688628475922597536163071960203799494676680539084353454594113578658968632224112023963749574162532827486934413066527948889331007373779308923249664080817179338919192814338817264314195913745623084487898435961545399642446845448110647852876768469028311978979996850002544551562364068863463926293183659726873214403832074883724287889082251238369253531610987195397478441747592796194622277873361635332 (by decide +kernel))
private def f430 := drop f427
private def s431 := take f430
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p432 := wrap s431 (part s431 3362959817434759778984435663989107314727802431962587472684550081837040412679869497552714839426854422118469930368362912675507255337864731334002180919247742265775397952653369770456174997124317806972588888162541922798402896668672273874515753492480146727172375860226865083675381044159701618118772544810907715589848260736918753467224655836876931515451357435002575186077987677124383538271748258080141994370890223997499004966406667015303088733395449239812175966044694025699295966414109504637756253689961080008390505164097079981126782368258383555060169834739548900442214477371489741940075519767039197885713146019148263028415481153659387573742351792304191591168152173437462506752658383573 (by decide +kernel))
private def f433 := drop f430
private def s434 := take f433
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p435 := wrap s434 (part s434 40118212029444735781980277011771142658890038350298147613469086134895527684869292059329030901426211153065731665007974842534894362258022325450653858571290828257983763361211417089985674871077875758076366281755028440522142305259066391025523968321436052450662237240849035831982148034465880983268750625563619825900730546711585766474202541757742839811330943758061005847032576376952969801245026091477767543157123575992872899140297969038049270769591686862689358467524360497174491606 (by decide +kernel))
private def f436 := drop f433
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p437 := wrap s426 (divide s426 172 (by decide +kernel) (step f427 p429.property (step f430 p432.property (step f433 p435.property (endFork f436 (by decide +kernel))))))
private def f438 := drop f425
private def s439 := take f438
private def f440 := fork s439 20
private def s441 := take f440
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p442 := wrap s441 (part s441 246048805390258898836015706914944660364459730513980229748027753860874111500899423421249312111439503843597165292984923347404458224074320576537094716174488315819826692737529482422491450614037240299237652728552309431718311599841294562999972903735699941379277356708876176228274815080034451926928679056357079070928456925932661825970441309958495033259930567673987973458570704320121735603978630234730512481699896614828288158002395639790289071404129748126399539056919293167401264032329191827076167256492629517275484711893012625116341704486636861776501851043718282205420155542189841295718674687370375976527845806515923493427835304829826059516314663521010879263660147594792358713575194015834714679006201147244092624516588236488530655067572416011898953992899584380166575225149043859872988567690464810212609062761321362594133615511232598188 (by decide +kernel))
private def f443 := drop f440
private def s444 := take f443
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p445 := wrap s444 (part s444 1012389295060197110856393749890791119986214763696294483268579101958591198847204476327685655491263425943408799982610748790544436157777441341675804394321542619572191902642649025389570372203699117139593189670775777302004060113906565119278583311661728588900118856361648757189714685332804993690048028879155317023082318353484686773439111149662787405881381743035857719393297334199035119162099064858963488490328832316445408866568395536326642801631185475677081710754861283277805110444946704036470570876827592567452166996443011023123305584831077098746926164035229469334287548723712815662277775835999465424554894147415450933616662 (by decide +kernel))
private def f446 := drop f443
private def s447 := take f446
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p448 := wrap s447 (part s447 847828835423391603257576217368681975357532370301494203861526407162626935316847005683695397421548243339412966491853244480970286130394653452385304657843310046402299723455108587144947177303524116681625115597202657782150591387643822142813534487404521571478524536321770682497682780207224768354220956231981170219813503622749917880492153044497191717440106346753604733281748447137233735266743844811029828582641324587185528853 (by decide +kernel))
private def f449 := drop f446
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p450 := wrap s439 (divide s439 20 (by decide +kernel) (step f440 p442.property (step f443 p445.property (step f446 p448.property (endFork f449 (by decide +kernel))))))
private def f451 := drop f438
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p452 := wrap s424 (divide s424 852 (by decide +kernel) (step f425 p437.property (step f438 p450.property (endFork f451 (by decide +kernel)))))
private def f453 := drop f423
private def s454 := take f453
private def f455 := fork s454 173
private def s456 := take f455
private def f457 := fork s456 725
private def s458 := take f457
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p459 := wrap s458 (part s458 5427392250976438294018654243321675541956798553189279301251657512676664211742969929593024598624263399337437916738050852532770773540363604258859036524736685603528285966287696670761654846952326239498790388160857428696332312473520862147448040103203800119348660732084353867534543613910423173576961346590128132778698725343891565703599956415430669740430384954170359619913236100850874718593670124271617360079816159776019912117549824911762535955556373361046487762703417782055735354414560379379471065323509252345465795696340630607386744857738569280689762631480034816722004359710641060217130529292988711472340414045799931472511348114100720465840247096667074560041537837119039221434442191333392913467652610971051613038189546161622214779013729725556395275492303401602533011542664790409595160225123155448317956 (by decide +kernel))
private def f460 := drop f457
private def s461 := take f460
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p462 := wrap s461 (part s461 1874278413947832894924845577008968615280402552924987502703692054489186542909277484649047851154783114280439173863027775844552155291285509493463174022897205374852485795759362241340600545259881295696023807476141685146799760045035261860572495191879294575354871023567310927226295228002698915569581617990170058714449394336338603647468283162144214125347976462030542256207933261033178550738853707425999369128167988691178527852598613054117442858265839274356919620174713437958902307458153424565468506335116398980668020946447629238297363882302097147726035824519265725043817638754372455550824473526207797494877367145549529266605283943934329000894583369483947581212258545789676947036712692076111405755783300194540435513977863052823436301477758851734497493117605835736738278746927628308501 (by decide +kernel))
private def f463 := drop f460
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p464 := wrap s456 (divide s456 725 (by decide +kernel) (step f457 p459.property (step f460 p462.property (endFork f463 (by decide +kernel)))))
private def f465 := drop f455
private def s466 := take f465
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p467 := wrap s466 (part s466 3754806054949153235337100478885365259479532622409072243456792298117912376898408687340171633086283129101335878750436808461939071952383481691734981092270463379417126681995484773269671318479753001272052493447028859221273908874150222348821856456148624051489244823520326020277698407672474162432087330495835323842917941626731016685517820331586089411023512725392303759337287776269910713698267590684695703021708329330770079126966225596987965165938408207406799915421639861781813139177934489782078238847650745576765484425763837622558744135808312411290115254552169750912429690605202099516084346586072780098345417225453773633370882741656629328115469779087076951606035977908159995470557498536345257657171359031958933308084523037190665437661602274370387110548401542480217245588898833048969799252042963907074472969250827709793090853065567165529477551851310766784269952568407102368125393541336257491781846934858130661389543894 (by decide +kernel))
private def f468 := drop f465
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p469 := wrap s454 (divide s454 173 (by decide +kernel) (step f455 p464.property (step f465 p467.property (endFork f468 (by decide +kernel)))))
private def f470 := drop f453
private def s471 := take f470
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p472 := wrap s471 (part s471 26912201118269933052465757142678295453277410344773802608619855105693612691565890375308732773376334765761097558808370588230572486565676770391285129386192982622837672194890669952679023859041857026084731821248828666570137422049908382346631470132712348428089783634836276848899009339374275774748343297740779540313189949858482225365267621944250013222416312830919980892358465291469461730348146910938472747555071681652423982529040758213022337956648382434465380490736504202239221466083977034787609199033146052963464136314346911178934013535648860784415940513086906473462232236947424921733770328727981996872701429634105205138047134718907111522610997240252668610324802757478072729913920068899261699985244533624521306698585332066632730298291628595880228162902715842479141721652679866965393560333668472178627322275894972224292674761664547220396284234314185368132730116530612049165560705258061374526241689433121704945796144991345211436825664433623401732419758 (by decide +kernel))
private def f473 := drop f470
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p474 := wrap s422 (divide s422 169 (by decide +kernel) (step f423 p452.property (step f453 p469.property (step f470 p472.property (endFork f473 (by decide +kernel))))))
private def f475 := drop f421
private def s476 := take f475
private def f477 := fork s476 123
private def s478 := take f477
private def f479 := fork s478 900
private def s480 := take f479
private def f481 := fork s480 124
private def s482 := take f481
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p483 := wrap s482 (part s482 785587092473294105325964768325849096080295569997159950770125162844099568710804675109504336875674099191264885838139093242414560131936837356083884632546208988190230877532069744881456142749181561806160870809079868107310091441482793679510808573691957471407247615721264683111073237816089531240831576917276269076267181641117731099219554478427604912556423071941192584600622976972355365335048051216607714723478883205456667853481171396702990541013641029208551926168357510003738868067202258562390428823844579529332015140792782327271632084648996729876448293779731792014153561089196669749812010408681135680170413351959440137952891659081722852796157157315885849507221217687262498382785271163142214646000716252425967232466247964875818977537273465466264515 (by decide +kernel))
private def f484 := drop f481
private def s485 := take f484
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p486 := wrap s485 (part s485 69708790082764172348970914227584343127698020245256276923321969911438722116279397250758076308246578325157504957612220129632804133659370506555392535923559586324025520896497498603488173059980904859360054609512016178338912110167272986639047072486878852796493575045004705986235902719567003954092787952367725479861394548566239561849572206531456634118810213159020248333579569532047481715786754711134130872190806307964702371634268698220535261776660675709627713792192982140963813374622239538663915651300210415220060416270693153415753853158772671920787808788610350996054038634517576540997710677574368552929293414703374663917582851224069036011179009695952491303077498954012033507314037030552371842964582554197606694756057600708941059201797 (by decide +kernel))
private def f487 := drop f484
private def s488 := take f487
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p489 := wrap s488 (part s488 2163819572222496460864441131296121034613756018300966702461845900091402252733629137264582974069505478797149164715085627419467094391933447289489824352880077166429699559573116731148781411044838973261769579128483091512792538112098134672067953337469982426359945450012609524554733846168358196591631589148932068592312347486792179446576208751398724461276775739650237714222872202095992650864089177815182447603794912506476774146995774454671757228692115161680276126961190792813026308831950340079301126 (by decide +kernel))
private def f490 := drop f487
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p491 := wrap s480 (divide s480 124 (by decide +kernel) (step f481 p483.property (step f484 p486.property (step f487 p489.property (endFork f490 (by decide +kernel))))))
private def f492 := drop f479
private def s493 := take f492
private def f494 := fork s493 20
private def s495 := take f494
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p496 := wrap s495 (part s495 744411417509871938563506951110034233928271106048389725763235041021655621289829160756334740063368789196383138715955737972968389982988057847461143852263792166328796973756413607033304348370108400779292954803617144559340121927053722581501857532335419375191373269971042589330345797141524967196261844941380384007851183960481221868823612186267771965444896621042032934186586309036792125881547760264186968006097122787288321385570010304817561862653026097125466086628864073435438344533679417029061201615260212270363738874012864495116066253644546846763389037134756263907130234214726292909717699735900504137383453924340075188767051067030522702179024677536653158819468054225929072413448365875249755324245546488538470524 (by decide +kernel))
private def f497 := drop f494
private def s498 := take f497
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p499 := wrap s498 (part s498 219973726899501300808809912139694343107700968858032426103528841764228232951574102639299761947378983438600146310278791502771974529412804162708338602692618103504163320513688961788338872729509693317896167366307704771816182988135831854794500294630358130784945633646716542379483937074348100775899417569793911572475985941522789184570107352497924171409299730291376496085229395123262796327125361006744556385772880597719622272623487824718278681170664224923701496420181294766331188419781451798 (by decide +kernel))
private def f500 := drop f497
private def s501 := take f500
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p502 := wrap s501 (part s501 33684444470134630114470130839598649257576387994537864566470235419157096484753658091227057099081110409067145294313121674272487780114116988873879728713213670186253307644624083408592155223152620396627404102422150393204740563243120394314620671712902542265469035938317485283111981415613256559307283635437257109418174339891472062085360897821658250576425222160783187084489232336687637917227920933331070930145285993634270614782673303953566377173013 (by decide +kernel))
private def f503 := drop f500
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p504 := wrap s493 (divide s493 20 (by decide +kernel) (step f494 p496.property (step f497 p499.property (step f500 p502.property (endFork f503 (by decide +kernel))))))
private def f505 := drop f492
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p506 := wrap s478 (divide s478 900 (by decide +kernel) (step f479 p491.property (step f492 p504.property (endFork f505 (by decide +kernel)))))
private def f507 := drop f477
private def s508 := take f507
private def f509 := fork s508 125
private def s510 := take f509
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p511 := wrap s510 (part s510 25861442022754589468606206194423008578450705449942592707175358638981321929379086023691561765914640090879702404907550320933510640384966707009424941162367340017394967276936470359061473635121069103355493561593513258682262502077727201859348007955135528811715593528915889850121902235703584756480168688220644855594336555257403858647258869182171601764713660693383316813416115282899804011114136383080299000911565945858985164906296280125994333726943273027166240224276072370629671565896384370424714337440184361883369877487094300344161069488020490401206436865287621963612556808057714866239269735704083762392935802507809274691387129962232681381560656887167338590346874776096569465401557014822785606979633979844110176279453511619363866812459873069638759276458994188369145207396179530317001178137970183984442514389603789033305955411015434113328579700234386779643503764915815501798524166606488336294495845756689091472925304208024814625729742132796469191687963400243861661584325994505246993434765234817927998737003773191824230788846600517513984136892914215605044869545904703008131056205570983048907036432272423101311316244113217541806669540879391836786544684986946151275610861830021536860523354945612134795772424645002108067789696678461125059860634373 (by decide +kernel))
private def f512 := drop f509
private def s513 := take f512
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p514 := wrap s513 (part s513 54707105571468881287097730573975891917316226593546303409080696811707798795290912337260616142366484363610343640579701388660251256315099904970695871872914352769088612066016569429344986215457538819625452636150334956130128903639360525359891623839130941628322852414800995779510843207553762234470823600492253933568848611789400800787052330788988998235867966296458429824433893020791079226537046892258527986275484725890525055441965644312004848971813838880005350669344041050863806038095869181697325962540425641997010780982162927195402423425708158732975745637832324232577889435331299561278154018076506162988982582301633143653857441068662752243887531004486775651519438136116826847594628846634305481164114780357717901315200620607892833054092589613880702621302693796468511595189273200953396190149190490077711579653988890763171834813442340988780917380717469916290244252333257317475759201674965546623487428075751320856770733808109851306884488667923439843096181490592262 (by decide +kernel))
private def f515 := drop f512
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p516 := wrap s508 (divide s508 125 (by decide +kernel) (step f509 p511.property (step f512 p514.property (endFork f515 (by decide +kernel)))))
private def f517 := drop f507
private def s518 := take f517
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p519 := wrap s518 (part s518 108620978853910372251792248568745617426290311835559695889566223151711837988155194266555334388058154194593004727719357654562132078677841074898288806056845425148664527390650948201624146021019897530862245328831949347242730261402461901908542453326528079434158106939388021373039983336384108491090476874839658347399335176817884680617501997438014655275833936761745661186067994846604070095720930589982861511666731161674179582637960491933831994223045600406388355264542760923054553900495377128902717838345233470281529103150910423928138399448243593104840936545094758041142060729193903821991763188056569708000958965351553990343126175562625740083106506131123397607889725561548861225863417679571643852029410443780667337759641944878771989929466845598361335595202430777200005977366472808166899686751346971107746453218899385602006278203245131242624706196417787227433393204507579619336756459758299209257485321307506541731048536603755709162261236824646492813031515539664512646684419404935395331644972871806 (by decide +kernel))
private def f520 := drop f517
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p521 := wrap s476 (divide s476 123 (by decide +kernel) (step f477 p506.property (step f507 p516.property (step f517 p519.property (endFork f520 (by decide +kernel))))))
private def f522 := drop f475
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p523 := wrap root1 (divide root1 2 (by decide +kernel) (step f197 p306.property (step f307 p366.property (step f367 p420.property (step f421 p474.property (step f475 p521.property (endFork f522 (by decide +kernel))))))))
private theorem tree1 : Closed root1 := p523.property

private def root2 : State := ⟨9, 24, triples⟩
private def f526 := fork root2 2
private def s527 := take f526
private def f528 := fork s527 617
private def s529 := take f528
private def f530 := fork s529 467
private def s531 := take f530
private def f532 := fork s531 619
private def s533 := take f532
private def f534 := fork s533 3
private def s535 := take f534
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p536 := wrap s535 (part s535 7950489134228077055166400739826406121608639229869326122784543309060969680253653665195891248181222590305831864362044772727451147096899707574910260200838205814555404672763403820877954221929291316594260902698317156246458097866294834018682400439331174770735823626201719924788993560911050460969217223277295279800761432786228886850187478008255991334907520874550771993786767811174257073206126362059342407850145928502889042537558506169289572188066133577216692627724004268349553525265186402949533915468725491227496127021666622372910333653235857730207044720962715863678717413380 (by decide +kernel))
private def f537 := drop f534
private def s538 := take f537
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p539 := wrap s538 (part s538 412703029060432209980192514591783032979244689350034837394353170407651921215135613378934684426592548146345928467266344809921532700402279410736900291542697137490285907125571531781455111653923317555627096524241999902381463959726093369885043730891763882366142774992451331417079034994885188314043332235968873067774241784825769181367807735203959854581424521 (by decide +kernel))
private def f540 := drop f537
private def s541 := take f540
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p542 := wrap s541 (part s541 1784581820660527089566845233187955213099161292015755453880116926362512969974922380741889018616783211586936607244507513930772529645496059746626648560410163461156492072691170346780212832963228592043298321583770860620551133389710032582092996989466530852591030021422584850669726339347429880743602441 (by decide +kernel))
private def f543 := drop f540
private def s544 := take f543
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p545 := wrap s544 (part s544 156083253569824090185895377916895767210762845072018818692927849195023801768346536119460509389751035780679425965044445722981256754448158717135308135716018920550110574563419603585580832035663614406003657253429467968969128267032538018528814146884920779959653128669039572648531392542209977677339311796884509552370885293550476632867887453874868744672236110211216671875539118 (by decide +kernel))
private def f546 := drop f543
private def s547 := take f546
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p548 := wrap s547 (part s547 35678311602125458160207559572423280699162615329025189687510159373799361848212123960311906376561591138445505678010070270810414495563015542137860008654294895299776232272351020865095972866534742318727507783957223254040810132349638334608994415754499178501251228 (by decide +kernel))
private def f549 := drop f546
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p550 := wrap s533 (divide s533 3 (by decide +kernel) (step f534 p536.property (step f537 p539.property (step f540 p542.property (step f543 p545.property (step f546 p548.property (endFork f549 (by decide +kernel))))))))
private def f551 := drop f532
private def s552 := take f551
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p553 := wrap s552 (part s552 560544430512608060972619232127127875873603538455281418901470690004303333624632251656318856739000143143706821044237438731490267488580055817029573893593924097594469081560941956781986392876637559014085679531531510996254970605623188323444601584477407381099154577425879026967460112640966866189899928829966740918766375366842287580015139866346002062208635300387482160910355050534833510411499735779087459221323876041903621493285685012543966578926353851298206243357546648031332504481430293411679345977185491503153996914529047572085920651450529279428086723740727747222847421474558230396816797166029729698923128155777211174336877539109875309208162330312186971465195467053703752082020174877869676804634721159274221198570126815830954210205553829653968632161597348969993497988276086781388272367309756490548051269090011699766391065536410094569986296347600655283607526758808895061355036623839246193700248081604962186673958575671585105430195721520651974628909976998419618662185926880068288042264230014953394973300039868982009511479866837452505989815900846172798289354672732709106132268077226808706802045610265201322510979727218957777599533821432057985181061113947284238033542103690886429050834854279898688238175065327585640063805931534665331407289193287434845351371156 (by decide +kernel))
private def f554 := drop f551
private def s555 := take f554
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p556 := wrap s555 (part s555 56121785469718982809042787588346480492822144008595681588862934790475384806422255446497379883074105066754982935597669330783106945925899969573265438381407717511912033338600108541799162066980772581133098970079858052648858421600573948734313824841932432365950655740968691937791482852913991897376857372647530571007518653743682330061222298077412792536162427220927395295023641721846316474310027672107648691935579054830978421246444987685121987829037686421096645344854870246552955469531280644711538376200260651401522832183475827498079736695157394085450884113719634872332808434927006674696175493435718908711394077743823770677574033925888311645599280483364279497678181820934482585096903178816340692183567828982092613269624092961695568066935142611535100872969255991554525240797398414343043063198405193388814000554554952925807570637903522119878022698831082800329212614368493800437512924106993152888144068404933110903669905812563151982523574146510594521307258129345833165134538781 (by decide +kernel))
private def f557 := drop f554
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p558 := wrap s531 (divide s531 619 (by decide +kernel) (step f532 p550.property (step f551 p553.property (step f554 p556.property (endFork f557 (by decide +kernel))))))
private def f559 := drop f530
private def s560 := take f559
private def f561 := fork s560 619
private def s562 := take f561
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p563 := wrap s562 (part s562 1862547618464042699015975507909955550859972184927390483947441232214977064506447583053990933105320242965818931818060385908229276538477486428539170776199370293392882921250314128162778260908487118028210626794541569475327139014037228564299459543290948189881960862550579682337793902971152199927242677256190070256325156897762610473473469239421874247556390449786267166306270099047753187651733854717644773974883472381153387874487088511862597493539831864490792453069367318522115165050269408061023543651448787575506690478904818646190329495100622493539329758703793350982943526741488170717308894748850084544317475419052870255904365664021083415005602924090748076307062615236857851215598545683135857838207650935634660471200553612876848721985757366432106755784632842385000395877251408460482644994396489687025042060632131199230060239649467780345929521028355228309196469279235113245201467362579447002494182532104471973693120212200613375175107878338102256612680855995216549210324419623770074509094542555578442099805648646327323104787037885696554667143119110354331894547700442246392120527914693607303191057438287677858002888461748914839958728597754816186452548923255202615127770686398656344622915919089343915162159420681102405261200527683742332911072517632172159033763368345619 (by decide +kernel))
private def f564 := drop f561
private def s565 := take f564
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p566 := wrap s565 (part s565 497636662252130673051671085008962853925394921725660203412134834465672404777916685388908069988615523461053827860699953212957803347904096927225110132638669392213271465193301194729137381094403550523254988409491848113921469598890416544330754495048779127351477198197777665475932551774026626515714523033723128512381207304271103521758372555713786113897729814510299815977905583458698179799407911137697193796625393999547125223742140324216894472417019604294439836482608188959289965700247645266124559992193919990475330621042063690496261438423597614729336557537757340523294232587699922043091831370136505545314295947011184031555637698007866783889388359506156756881855790301646640698206270301780533783866505320139033938581854819994242070632317672797522993256917118835363980611423648202515326337155294167880700239367071701844694829074780841225503723109727192347478030151445364693943918937728010384440375018344610281014561516763430453955331190734943382783519988452609275479001173756292269791240430282303107138264204102050048053131211554281946227763475590739596680812812766348600352338970781050759915301160765598515147553950604814886934932 (by decide +kernel))
private def f567 := drop f564
private def s568 := take f567
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p569 := wrap s568 (part s568 2980708172989128932571730736071417489749353460616664666973138168221085783331332246756612914348155260237015852874479434466947036805514703572279398909837260135185849580084952426941952359318524375777334657944112923683436125097465654421435175238992676288941867114823248777839488025437038730953896732814866016756459849778710326092672311413190247895007721612206708551179625166226512972417083841221105323594210745579138859973101642694493028726013154211090852759279934110683212868838202986910600916074509076006885320828157304044786549153284543341681728934875302930713959672042076779341886515933465133632889100581726745486716245831119610822149934346564739968768010950781283254397671615079201321498803311143556959113267206164884442664103311933904943791364322689657936785572162019251053912211277380223320135490638118390662162407560362926927402687585858738858700094319948183485593200669 (by decide +kernel))
private def f570 := drop f567
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p571 := wrap s560 (divide s560 619 (by decide +kernel) (step f561 p563.property (step f564 p566.property (step f567 p569.property (endFork f570 (by decide +kernel))))))
private def f572 := drop f559
private def s573 := take f572
private def f574 := fork s573 30
private def s575 := take f574
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p576 := wrap s575 (part s575 315290408988310046360606941393294183836698627005450215287596294676708334228172871018214267296455588367549328068063815726630184929692234652307643647763610189523972382378765400214341361365960933551029941428986877121621370700218395502266021660126326311322556859778268816569302384788841403583808316727774934361267867518753878188127496936529788343097303029175451497524555790347269121653527936436936765812783854749738136915188688045232611950250602138178389195232069271272317289423630519013159850146830220314555894267294852743145510239985651188457276470079811461278511060027581062947076286498967473867513656476228178942215572417121406658515184941284091224674753358395116929766589583364437383174887654005069319365706744810927367850044757864439599807461688708560445685421810481420072756143871977465848777454405573393955693743218738471575323305749813189993116667362309299142010012000143280356104365900831546354642799438541578790789971837993250779800085602693706781662005145206201474926008829351023926286993092305980263012573543496082013823224990133243253369009690717078401697208362938665681782109770617679837564271853687276271697345619491652578129300827676039342 (by decide +kernel))
private def f577 := drop f574
private def s578 := take f577
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p579 := wrap s578 (part s578 1028048397896961604228916452237853919727610117604150049410427375939958415393163893929560725349317154578218870025830674511550705919712430958807928895865090996895539910963735621269386591537099587556192272472262962305411540395111556660798514180504424519120287298131586575983940276691974663492277910513161125154919096983412360939313313726880963451550314399347733761850653834227212582539881307774820218209576945794120687959641366458649463260501726856963545288620131323911033206912886146205582859076544967445578016441191874917918506445756230949332722217577900176386156905580670976576442978455908433141957395756910533410628694397951880647863511048773066964567692292516776063172083203809381983518318159898616676828895184614028091771422062831766545402632914483536101906926108286222892422054152556307608464090415607226877870144428750771750612532234754411736553646 (by decide +kernel))
private def f580 := drop f577
private def s581 := take f580
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p582 := wrap s581 (part s581 559748907555098191657813466265555819535638342682895303149162904243738060271561557801471749878124391367330787393496106049230442457411508066165556591583846556459961391077904382668717803952307268903742802155854672009086671601624957716669784384391365616143403511312367992472223514833959421525819203169666179530004422592525534324109435962216535744696187886605773938394997856492950158141244611002192074097628358948703896612085366693940021842582231114705069354033448204474968694719423814861546742400325724246605788457479085807443390937225357915691136776277100215801783140140197776673927259 (by decide +kernel))
private def f583 := drop f580
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p584 := wrap s573 (divide s573 30 (by decide +kernel) (step f574 p576.property (step f577 p579.property (step f580 p582.property (endFork f583 (by decide +kernel))))))
private def f585 := drop f572
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p586 := wrap s529 (divide s529 467 (by decide +kernel) (step f530 p558.property (step f559 p571.property (step f572 p584.property (endFork f585 (by decide +kernel))))))
private def f587 := drop f528
private def s588 := take f587
private def f589 := fork s588 620
private def s590 := take f589
private def f591 := fork s590 404
private def s592 := take f591
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p593 := wrap s592 (part s592 1611935287116739221225718675611619346055862774340726225496622181908136006579668172701982801892836430962261718102545298973208984812240463091631297629681668925998249854793435162633303098502820338448999476452066118509242760257288762972981748629566154283524667713777918960149332942358019234392918764351845231931667318900619341942692290965859483165020018231609204708843820070289481595050444125826900050282349288637645548513753510163241869883295651347754716331187138104711351242603963630198527061030459300610582057574707661014331975892081700997412884272685987726298485601433875438221582375529051830629912462086390430859595775919639683393482587676367767937869999146685042401588382698106171908950038092011829056339041872683705981374243102070996573696531145794460607397437660080639847055371881854073637346400803949083606311459517304420799159340356382976975230709594438396951766261242858712692901261835610298999451624179562584072582849918074705525399729842253709411516720548218820108141137494239227066190223700726324272735552172875082307104663266278159903681221897859050031740540053057652326548084871963392416693596301787418878429017510457790417645726890883635005633318707685162896786734607524943325444656894422083568822390932079159904347269048122851424544271248772755779485904422793302350859598424077402124 (by decide +kernel))
private def f594 := drop f591
private def s595 := take f594
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p596 := wrap s595 (part s595 3540452132680880326944243104368961373448655966252251662094841701981312385024865507241835440807527285018270755308815358228750405262571622276648658057937567160158432745465704331421382184718860494985915476542222160172138086374692266250452696131960429208025922760684066418363191080120039454584148902044146312189610757646755015614893019830698181253116372779773611213228327207861510757717600178833397247018869076599256557364116295953216622614022146338915291031610743066954296011922416285912123686137686814857551489078764939143184687345124680487701432632357606008717662005406495231090449270732961006599754364295474302947830687704575506627839406323328827553933943508597416418765971697251003144841864774326955700402448415580827687707043426586413620124873922083530380203577966732471283000725073289824917383609657182780232737941566896861273455421355897781411966663239846014323775590072656019593431106156222806792326906842620221899743720574840015694263780445702934814364656259568090808242960095361184892984026851024703266034383115032438823349430029258823213668740870581457912343301042512776228071758266380 (by decide +kernel))
private def f597 := drop f594
private def s598 := take f597
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p599 := wrap s598 (part s598 1316829492311521160624188520259438380139221179133054245896411546883538431384656599437906317863436793194717255451048021386978888350598394504921109462147284044189508571669207694853469134065499904058819032909501315199824139180052888376958079206469114723177223424105534549883835792582862528918323501127851087899850139640853095640206934406165243189232768462318443977946894513794901684297257961222225551837435641788415816963992400152172799855283531294723862177470346155995972153265330207974403374961571208705474914834210640549257480748222572190456437121402310329944817383695499215919382787957491635000803487846936880108135489657046169811479976422142946015745151211375484481740731372157781471107081334253159704132437850600767965228904851403809174512589818940099559318394921367396430394986305078562712115599494432965946514215864768190411127539209649592935585750447955976755711211143878643373027290671890226609826693487790414229530598666278 (by decide +kernel))
private def f600 := drop f597
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p601 := wrap s590 (divide s590 404 (by decide +kernel) (step f591 p593.property (step f594 p596.property (step f597 p599.property (endFork f600 (by decide +kernel))))))
private def f602 := drop f589
private def s603 := take f602
private def f604 := fork s603 37
private def s605 := take f604
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p606 := wrap s605 (part s605 11358341901625783205816504117510687097179705833994302183432401325962602672128816677701466131962083441027016296371180216844373613601920484008283244620207060810401159641588878800025259902735638152908955108712575574520422059953294562761699287293931585784005403899346624722043278603943144864436289447118536418448737847197545044527229351585321703528817411124301172316659481362442067985090198747373789181364166836271015087209881591350265217649561497035632194371434354200266880725584793441008909114054307570105609935163864141807903221266867057175706279763387655765624351300699219491304741915866053999088586638539164632257551436967725050269289989588830882689158196951287899532450642726009632986124609734372215720214136985275487801437450880004955345377100238469378624863309843005976106855244360118010185776590883124624618963519562778765215554162632652019686672760387739926408032571879057259726208337234952526463765057257087676381639236549647022216490678449972036528334322535986109109866230539697247403104546384285951624058713409173827799043481070786758286482628949855218239731606367586299345908893102254369618159633011666951273648619910526764774951315972225673355061771109179669 (by decide +kernel))
private def f607 := drop f604
private def s608 := take f607
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p609 := wrap s608 (part s608 84448170431655812039147336487863587521408371589641357831473639269764692994305117739614833955251888871052317926597454087384272078123019200601196772168074812787608394210593583866877729243484197961916354320604398064692181088141691021229175692774963430288784706354720699098888718186623652232188876641627716069562327406273808766816685500336815176127710384445469083720971398833326479023161797363033779883506418086158974008641679071691217412007748750062737097965963099348068361106290062136888535863188126791055885352581954840457446138388883987515653577447940029332243570451090674854161520567746976676400284702396437576225540174881019712009355539127585300136877869050625395180645538669056966700543592372082051827532715105925114231160513780596946037860389755359031094334995640678832016469228727869717 (by decide +kernel))
private def f610 := drop f607
private def s611 := take f610
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p612 := wrap s611 (part s611 8999604214222181016604153651065632071369113622809866185063418340881016364171479393904126948631489485685098225032021480912276151664635369195321886675072387873109331194439837867417628641905271919982277258951563686303172695612524631950533085531417302290725259758641927111908548223259696116334613417377455728661353307994875466066124903002975781425087973445555277812156348950268817779732640735989005537876082746327098302861202714814646115947153471675398074166540673143656017578300206279949335703779513623749150768486045386481182919442354707619595681535016699697059488550134096611701948825699043309996073548142493375636143429583946907966219730320296798452348026419334112206231091405381797378025452904128654272057236901409738611956421683292 (by decide +kernel))
private def f613 := drop f610
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p614 := wrap s603 (divide s603 37 (by decide +kernel) (step f604 p606.property (step f607 p609.property (step f610 p612.property (endFork f613 (by decide +kernel))))))
private def f615 := drop f602
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p616 := wrap s588 (divide s588 620 (by decide +kernel) (step f589 p601.property (step f602 p614.property (endFork f615 (by decide +kernel)))))
private def f617 := drop f587
private def s618 := take f617
private def f619 := fork s618 621
private def s620 := take f619
private def f621 := fork s620 13
private def s622 := take f621
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p623 := wrap s622 (part s622 11046195842732696373654441716723552441544603714944493788356086756131876526306860662947587093455587586208587864066993309197682108805541055746817651063645634969765821388693288659295660702973144185077477694227901045228389989123479947094783204379754729288791011217015752647725160293829310796807178340674793283748777809935489246526919465654743537290987113906641476275534950138270511776940369288111621060389379315771969896154987185834202943182199797007610933119140767679059106307461253153034631671201079034511428000858195671229049421078637398247650268680932246086731746169493344087714401884621898211962949392111801122885818868610330771625146158661103584176674582352959477742339906812890800970061938789933177863419412967841870413468984123668674335034540277361002806271453366113251462057037582568071618587641659699734691622423262212264616671613527246483301944092341279976840965701916276542891435260143515069893048664969303920874414783136936919317 (by decide +kernel))
private def f624 := drop f621
private def s625 := take f624
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p626 := wrap s625 (part s625 82952168092255402849929369351751458825487924893121154041563468898985140500241787014312270624751636811372873862305403813536919530240826938174133809908952700015298637880010027478533297280148644641393469656536871268664512895756685959558892769834300728699455812460980619938482635216111671930275196154219791221595819812784316660038869011539292897044853025772674982754040000462460239581910694598066041113572762366745603167307173647345677070792369201002801907834529511137451235785419890831665894782243203663886486966146518842055771917942188691651791404223136021 (by decide +kernel))
private def f627 := drop f624
private def s628 := take f627
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p629 := wrap s628 (part s628 447058856983816464338291094784922629576147560511648011456539977060982150674618570391043143111895287199694509334499342953310081873608502845746275676506461854461001784356136434744914656630813424635864093107988253287938697185362652650500065595669217670778635556810535299722889977417623857999210695393540890424603931163871443708371729192071507516212965237743507904406685449379269027458220436867795837183142616329589859932730044385498828191288661845180271682131004176956343680008064775744636274341214896169315359801730445054738711768050883127820488513323065461358809697767365066657039934356114167200446850831490298842998524960657699821267219831061 (by decide +kernel))
private def f630 := drop f627
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p631 := wrap s620 (divide s620 13 (by decide +kernel) (step f621 p623.property (step f624 p626.property (step f627 p629.property (endFork f630 (by decide +kernel))))))
private def f632 := drop f619
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p633 := wrap s618 (divide s618 621 (by decide +kernel) (step f619 p631.property (endFork f632 (by decide +kernel))))
private def f634 := drop f617
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p635 := wrap s527 (divide s527 617 (by decide +kernel) (step f528 p586.property (step f587 p616.property (step f617 p633.property (endFork f634 (by decide +kernel))))))
private def f636 := drop f526
private def s637 := take f636
private def f638 := fork s637 361
private def s639 := take f638
private def f640 := fork s639 363
private def s641 := take f640
private def f642 := fork s641 723
private def s643 := take f642
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p644 := wrap s643 (part s643 173539570435544890020056080038168784750704401059189596272390719388573739804670401734138695431274654129893070844034359572896007565584056653842313186484215023617796024445139034323863549565728427305690555196414482310469925601428524053655257411897451424734716919771829794239521978415702532064985151913506787653689417753562136198823530824811156915297897346960574069869263838823908854749347477314953299148516239101872649202368047320147144495411582185700982872654621850364646598627537865341331243412247133130905513430657059605188444527828860696128226709730214366476288963966531698156785950801791103778222073270303685074029181333311834839018420671814457393091524950364100599819117703071456485133202790734200162196692784765978476484891597756272316007384674708743102313009875512465861993075321963089150891764053727847442352031230124936185458055329681831424750692875359235040601276687006620939063870888548314320456183390621853783102978082507363298610472997866262484563987590785112471074958020650316535314817440587673722402068680618443316631939644865215733925675039053644890676682982511624353541773490803466153580087464948513736113200334719310808880237422890097708724499649260791328037903613351882431004366220183886813037843820221300933048721227140160500836366768326265013718368950785653864559478808325868038794601825128015176554765396781272749888329463335449065357200671048315062278 (by decide +kernel))
private def f645 := drop f642
private def s646 := take f645
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p647 := wrap s646 (part s646 2408282193513231810791739740843289313701407495206779981768893999177584088645085834753862772667906405024229631249320020596692914724022085342874403625164267679620860610341581336638563103023581728896424290893623146760920123285843935283688259970855941526774344966999365143773201617895655268728343029539877056499140547420311945960491875629326479764925234924764259941033463159299919545242001627935211152397195342205366041752178742195263630565021486486963939234724348247199015273220591522394796625034436750566227939834987525768129967887461793447573299521011035175802378000809701730069491793696093696171769008850516398826100799203722464899254045464221618533367124432210317227640605903432774851163813021114569832985017144925746521008969542009799758860157205897865960832647422749213340078823658276166813086382135878175589054612891044555725627950518037721076007191882675702725220631624261741031927377418500621527094568826943327163550326613458927547467782 (by decide +kernel))
private def f648 := drop f645
private def s649 := take f648
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p650 := wrap s649 (part s649 291625965451519140030196632226597411851642611840244174480307596074462855080665756860613607381385632340500800914038176671691275384646519810575687201610426602015049121825231612675283708478917283415626773493434690382157853426823827007242578304211803191907274421189608040300163361623755039274045732495637671404570408617629903098898777542520535790063029532844166834189960072077049855788888874426411835655461867645464475824193322860977830506911591794269045979622774095908581410224043170577626873006496687903688938364802407773445615638185929062528974447363116334005193631775214265892039380978840528014506217962052134616191214235161717213382787740915986473258321452408689381567981597 (by decide +kernel))
private def f651 := drop f648
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p652 := wrap s641 (divide s641 723 (by decide +kernel) (step f642 p644.property (step f645 p647.property (step f648 p650.property (endFork f651 (by decide +kernel))))))
private def f653 := drop f640
private def s654 := take f653
private def f655 := fork s654 660
private def s656 := take f655
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p657 := wrap s656 (part s656 44101554277457686726480111600354456890182334861381641480140455097460391479292897722688203442447463620548720043854202515178321826666690879322758487461426959716890918825528083677887578363020530785280479862917071791171448271988080342813453673170677902454229959605277501511465206778723970622819918937784016715014548103696412702088884547236440409852963783846428661463118775858710726903734192880293348737352207904092968721683422517618476122174566469070423191626654377343042262323659012223206053245546127762391185818784179797922095700699535572471772763473208968376036970473954134085179915941993752268018165320468698267230752001114440764322834524316070508360258593568434512493909889715446357855390300650160836058613434995764665000872703070888010523809841754757048239334896328702261895609739053866634866308001633181296289272301063786867009199318367584976400464329655275630521128301603253675448022177486570300310126255482225185356259866474789342094849760823689238721996230079917156484000761095134679920503881189904699977851299811568459225866433236499988086407063710951114170962299838807742048258889385445170467243976304315714085528285907 (by decide +kernel))
private def f658 := drop f655
private def s659 := take f658
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p660 := wrap s659 (part s659 2259567710503224875600300471399972129259323598422536129307747829081404289702689586815696150202869642748967790911312384812211293234362363824852192558286684618485941279622080767258182256108617902555316967579782331686731243678842588698036785487421016322621785452058327476476036678913672736205054657751130510201001926912488033783004594525310976835505975916789090191660738102448294831551093937192864501839253945259064962432103113446191433181613767850349481421588937787561188989292515411453289396802803788531712325038174610103058151475777480204068495888541068365006139848634609044824267953802628956304940266339406846789136091499234451876243443638706297852637371880350745162930957542529837588805834625828340380467921091162652759391299339028292947196305855197277167245655929479923671352599548291965079583935712923724948410332100162376247583961193805447688210253899663473313005778865245522695572356216499443086035 (by decide +kernel))
private def f661 := drop f658
private def s662 := take f661
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p663 := wrap s662 (part s662 2387257430132888500373107978267116178630297590527716644522680840690418491033692014865049442693797566288621733514245878467153918959575902753530964937290734177688048399733974558395092198598089527203334494532848049868051443575775280978194568725818921124977827118440501421088412604184139775798398189350697032777558703921079219385340015831994951226427485046518436560202297282780808378405271203908880487434103480636309874075059251994876809864997426594496598517378017733718522740000684005342743273421380086992800019965498687259320359285182628362370710742957405457817520949012446541543627454735248900038434106863946148833317 (by decide +kernel))
private def f664 := drop f661
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p665 := wrap s654 (divide s654 660 (by decide +kernel) (step f655 p657.property (step f658 p660.property (step f661 p663.property (endFork f664 (by decide +kernel))))))
private def f666 := drop f653
private def s667 := take f666
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p668 := wrap s667 (part s667 1298154702143211225068636467803314186994120130399769282598995532528699893272460976475560842090346231600381840248203358160599137963061830907933523793836514928618347385524985026010295970100293172918703900129978544371077329305849700872433062241008795784504265007679265671979953007003006389506918761263580959579811244166046068293265740908606479426871630764458237390107712298726083275456023794848425231354516970517547271208653838355690628526947086611527441795351415875887717740696298237853708270914992867931612759891010212762682324455507426493905631955189004885978680633062139708851542628117248137945235683539871919326691962226847988950170448772334003038603879420254326488762937934459626298748305990682528920574013165654505373560521254221585706623800602426901076416346600648993079804208678886660164537950034493660530647752025468134024639226001838984198779848548842117873185739195248667176892585094111492081129179513543327470021645048317559985367250970352948628069521715014609652303997841081081845394323750458291062202651785187986079667474018383525774187498948598580297727194570586126674793039235512025407615671976038587020099503881096151695791646640016853039249824995470733925607384064422580674742717418362838452762813842443947759273313104617880205043861697509755286017691040120638327272516383986857694460736180525858234825140285219999979421749688394514181415828855940616625133278559220233239320775942691055466508566 (by decide +kernel))
private def f669 := drop f666
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p670 := wrap s639 (divide s639 363 (by decide +kernel) (step f640 p652.property (step f653 p665.property (step f666 p668.property (endFork f669 (by decide +kernel))))))
private def f671 := drop f638
private def s672 := take f671
private def f673 := fork s672 364
private def s674 := take f673
private def f675 := fork s674 660
private def s676 := take f675
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p677 := wrap s676 (part s676 1052346780132843033145851482578804852334123593142818157469620257083030138739487265865862170450595268117798096881481065719629322976173232609876416553460260441664814317660768906432072655027031199174774295136041129177252461351612411664511205788886930193242329459404687756313235128230931514901014958187744420431729790615285025186600870374940494950526001130359124515672522971674045242145911116935832446448722581411146652341367344605669727824195330483529143263359451875584393545587501800011495477386957377533859824856985130171533053208877440214152279528939892683389321666131160695288149178490624181565945395343430327353471975686635881291199505549446790546690545435992225867706472195307556793231942286146639587587186001747719480831295671761943734176542784972414468147976581262552427718871364525284320132740551932276403568452969848828671270494121156933132667658441063372679044874412730791425496849972881353622025519444447244978108319120875167351107511605266885780210818972357854182621516977093284876315355016880084294820830568320935859185395894514766187842234021647596722068417737524847167679491622918 (by decide +kernel))
private def f678 := drop f675
private def s679 := take f678
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p680 := wrap s679 (part s679 14949919798828060776448597741899695111206469882847141937717223160327900780644672536590003220668705739664288759370529116055701012608817769080178549630193275458187134521520256184978340130708706351038098679683909757899002462685921807075495790886114131701776116272373213425019972501389517117295918130433610182494348115344585048035531324639137414465407155370723351347258633825083368088184791552253109905729392825120335275978834858670803267254339746301478365265072006779358386897250673334776558875732986253771508893715154019779857644015336543980039331613881327337371485592852769316526637371050643407646743653173478951072681926783062570902544566386620999202870054109781554936726638536552381492365291722218099122712860259705498543738735711007469391220525200039071434273040120558715891870891432724453798385794402980753071516392507398 (by decide +kernel))
private def f681 := drop f678
private def s682 := take f681
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p683 := wrap s682 (part s682 167683596949320404184508439663653159212982893897493509206454527656569143512485060680365197532053569629318036547637748531185303736719343307536362303837398111919799462297938211419490755955284633563291881833948558320109211465771758762123569896145752158486234991193717917957611811018833767959976435304893796299906021857786720262711299041480795030001840514578626071091252219647414168640448671081868584889128919065888915899492450717566405784971908451961402941514601543884958405889315796128072646595004635262642833717565786879284269804012881891445051678563290250309051815671460400420678313816316815320945811441728890902826071095763232805 (by decide +kernel))
private def f684 := drop f681
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p685 := wrap s674 (divide s674 660 (by decide +kernel) (step f675 p677.property (step f678 p680.property (step f681 p683.property (endFork f684 (by decide +kernel))))))
private def f686 := drop f673
private def s687 := take f686
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p688 := wrap s687 (part s687 2654520955687588180532716667914070570051454511407963491312330991400886835768259708643566105661218061641018023995463490570688844450448246523850338252131489093907139629653735614745606331830491349821268043425968031128834301642464396682612650341198789148058394981793633562641352380575375266235286834357243482359449516066574784495045340984630707658952245232021733473847726305401899794842166972466891317742855511573842747527807991083470222474393199617985927199872994161138764162143814134929663235059946298302152407062659367221415145704056633401943280780271849236031579827553772073481279698799954348758869786687466727164690914351706434408107299011045769657593526462480476523645822310833518575765866920170246738719878353651530259948778676829089676965182843486442672878192971673862484330784200172870282476842214183499514253882716824347388110553910194384557609820254936211715150395382626130690111380202545401518303693683633715772315991938193714214703794411381735663919116621073089929963586842036529499605764657722630592430944790028371075451366951950611107147550200611356765909320752457224774768821090157722873421270196075810469796041342100116567502599622846868473704563789942391584160990205525009133793404681281254095747642558476185928215325972969147376018958537084074742968311887177250585985912135450242954166033298792435201272335306346205238454368092028028777959682460160388170986536620180175137694561604667262092481474838 (by decide +kernel))
private def f689 := drop f686
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p690 := wrap s672 (divide s672 364 (by decide +kernel) (step f673 p685.property (step f686 p688.property (endFork f689 (by decide +kernel)))))
private def f691 := drop f671
private def s692 := take f691
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p693 := wrap s692 (part s692 4046483424612499469978661825329798336071667473006155989479741642980165417427347344869747669797887125987866557486534890246671162387828722899047680571529387708287095711342777358679735412059177839799329950306393238545269223379752903205789985994814255703074586183929435624270374440495121447599105770100956727030741153569158511448527835453066855909252403607814639690089969782144339655091965787124313509720325974118443516233295972553514068552483942366459289025141310963601945604417377507223349288016673546827024344938832307053551449431495921469858527303441846351168834173553867667848140311767682295400052694726267305254447242205832882729472590391371645170367054493418213724286997385754317403752543244081184889678313384826282023184490149351819796563104093539185340667163643881025781134278442757514523570466877767292223414483113810472232658499500250675893253201839372232965880978510880316889784032325467067885312640461132824322222002549272117957565477661437712840514414813157244079644214026345140005970086928675392672954103035261083821815799455162876632441317518320349873209819594207762412992993043579733461370860825557093021974567210590740838603106074345010582873414942794764217839595010833569242756886121643760773856201845659489171627629677958189664500871358605225344587452990821025547895785959790 (by decide +kernel))
private def f694 := drop f691
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p695 := wrap s637 (divide s637 361 (by decide +kernel) (step f638 p670.property (step f671 p690.property (step f691 p693.property (endFork f694 (by decide +kernel))))))
private def f696 := drop f636
private def s697 := take f696
private def f698 := fork s697 233
private def s699 := take f698
private def f700 := fork s699 235
private def s701 := take f700
private def f702 := fork s701 851
private def s703 := take f702
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p704 := wrap s703 (part s703 2485459566225224593007338130809316112772304989072531312371869788241051776109894565233923231599656473044428467187901963946635791095339988813007060626562647364614502052309303432252019259315632624524985584754088417374121950327199072213777486285284390549778742702455144592305405652926114694925970654614356192174042885252828903436252280367707592648220324298526076498719676969435274650438913748486003190923722269954209464850029865859690557858043177750823845794786158945095245466112616800790100312901744556513767913754942793726659623089206267863038630045968174320953601318689682546391419344646321180518525639194877968225128692701223100501899835808598287256331219539889057298911658177617858633134696496543917189258665894839317298919782346812630746289227494171431853935552834479044177947874327092575093145525776142272548747597848286385602650964233404997950244380008852382291324694516473129910487535971989994404339726767108727902897433619581625996969830773423183335576076431723517111458087883645669619571178595345970247692033834492692311380082028567577585211800847325435235342925614953707707971946272960490762543047759147868822585643155073669000494296523653321430016427681515961796814631936524506649542148905258340183658223372419653382633572357 (by decide +kernel))
private def f705 := drop f702
private def s706 := take f705
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p707 := wrap s706 (part s706 6289187634348194132111340166180835617702362754481692183021017464765077296772841487728605076176753809342805296068063137781753990704992330093718478255559741410119294006232654550550553057196727512617172932290433676374693100435205583574768322780175840101097132931374588403264140227532299285229157619722675782427302018243303906270259844061966693745759148891911314188465392493280268029545264067378833820804867586915407161057969192788885171808638779870742859428387790721046234956801573214551917153165765944036060962783747314217618580712758989437216109347576286601221100207241629917118150183676452898207126561358255003503658002821899095432058436221198964127615847258786431411158562624117615747786654704818775211201722528880275212014447177494920956734913891999249729287547533897459931035932992935447648261 (by decide +kernel))
private def f708 := drop f705
private def s709 := take f708
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p710 := wrap s709 (part s709 2612633765727922710867445524751015549967600195262026399781734443665141213389045115504400183942454292562531269564776212827209691676924232686447022555098484737619801881292168172967768730784932739750780252249059861837108810361255397424955127175455893354632622491815661793567636832330460832421739609782202113551809500967029426378559129091891440959326122422241488470924356920722138327115553511336615550289499230077041642806698218042358002583245814655985199406380940606509816766115979208732 (by decide +kernel))
private def f711 := drop f708
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p712 := wrap s701 (divide s701 851 (by decide +kernel) (step f702 p704.property (step f705 p707.property (step f708 p710.property (endFork f711 (by decide +kernel))))))
private def f713 := drop f700
private def s714 := take f713
private def f715 := fork s714 661
private def s716 := take f715
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p717 := wrap s716 (part s716 482871456190644986107734680433477707287614409929951465923818955015957959438207274639651152103011746957806628251332825308982836546318609973522472176328452864900527851777109860519417580850015218704610487490737097582106246348223259340665693840359430776257794706527918347231734638629229354472888862630151115544097479817798712763945237917890831459850356884791151912483101518493281320376784773327024189448183352443365489751055294541730573926527537462299056539572347572562219199775025604860172219071993757123071480441277053446356177396620483503307024176728245072983499427956389516604850417289548006609914556299883832502200900638098235834480713786474196130911610821226053498610095661710642179618942735461831723769831370278290200640589952137761802813837592483220832655392177963869988477179120107241629415542179486058111724407471148592599564336235970572474230747504854157796178845704450003308766291259259176546701948509621082122542386259865836379536086971213587849205269963219202184380100724512794863892179795 (by decide +kernel))
private def f718 := drop f715
private def s719 := take f718
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p720 := wrap s719 (part s719 3894564178396355288621329579161948287145571121328804369440400671266744239473556607937539786242342802594158273634775159481016919677271723562224679995783149345215354269144137081633308056745592817802192520544801662432048901978256328091438374193168116159912985526009174224375279982649602391483445903347771640829949982843152415107996180237412595740244216862041515862270177166636765008341729272205692950677784446546382864021192882633259924831913035186269503877388738970109423227933151604468000368333335968621137346136593816516833229817169803375877119369836098886017070135646374473987665550002814593608015852435649576623391797624696932183091847104505734404117 (by decide +kernel))
private def f721 := drop f718
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p722 := wrap s714 (divide s714 661 (by decide +kernel) (step f715 p717.property (step f718 p720.property (endFork f721 (by decide +kernel)))))
private def f723 := drop f713
private def s724 := take f723
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p725 := wrap s724 (part s724 108857848215803495021906230126793669929237863669476429068901580121003863346009243760214197060628293125390823840349846178775517658558750784537069119155364716538369754801315961236025905892673135508868105879056820450864464575188037451882170489519344535230995384880097750756265700684207975314793454589150702837808783174893304976668473731074788866593233787299297061312836104969387280656938640595867639384755216075664100891852064534424739120776009107522305056748323963782885528422114721584560354254864261250543590627792567139367093504843465760406849986638447661953953835863844886702385952770847120160429068499573035863930095125296556481445055780739134355608974659520120065115802436562502131684523696421414376403869850647536232214798747946199421040410683774295387187231789915441341021822189587407689215714242119509641743982611041706559908661604009403434730938962126680041531666558517696499254934055773462557935949795307890782362965758217596422323266565515069125866033195524879821538576725301364446281492213559752932823203254827627671361892675563086897098814635731779158629770127232051262891554323715883666864714058344357042201608760968492836974370857209475001555519410302244747868798822926345481882906982663163836948138799398032190153192223740469734204030117401500375585172550038 (by decide +kernel))
private def f726 := drop f723
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p727 := wrap s699 (divide s699 235 (by decide +kernel) (step f700 p712.property (step f713 p722.property (step f723 p725.property (endFork f726 (by decide +kernel))))))
private def f728 := drop f698
private def s729 := take f728
private def f730 := fork s729 237
private def s731 := take f730
private def f732 := fork s731 661
private def s733 := take f732
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p734 := wrap s733 (part s733 3218652589439163324543921150092222271328818589180944305000670446010628312865066206740410101952002181143186819590195610660225264055712142949195113901066161244630085568433056097376367324963822680094813107068372863903781067835874243749073332787203767701424751334203660398673799911220680336104389770312360282550291657607545437416624626073676753092701950691586261295669787932167758107897090572905415313735854327058084438886420158504340954412552721464925669479543207830577016258409854491639176447625523933125752487798401739741453599028382900020854801123863803725128666117040755778661229645210488097610079385929207476438133670882087788069983103302265332164834047034044346998868715892598821521484396072165215143873220471062943193214715566941385667890885597864250479291226768407332502364699359717465343584889446119674410334051060232008450851252826192603335945723164312504017150756712886848188180225606624043476989470894267105285885774519837510750563958614325026575395001869556920069936346324500079100357908975436785717333214525781994780268379893540189826422324530200939192393232945449158661 (by decide +kernel))
private def f735 := drop f732
private def s736 := take f735
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p737 := wrap s736 (part s736 84696780003840322725318168552447338458884440248831065248698987061612604660897203781684425813718340423199525351143488271378861405688137721668612936157719359413615731107053206638474504772464703170431802124975187683766333988193390986861389446762198578576737230154771148198065574646559863096928912104622691582386832370379263732311495050420372594276040142948525966687895561373578487256740032028631152513103893105016097603402745694841085281300148191225123311815321213555187064944171243237738468756472039395410490994074559514055508708506421179640827249483618065940239763686314955041161394349891527203570689647311550226813536187020726840574287388162406254270981588326421 (by decide +kernel))
private def f738 := drop f735
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p739 := wrap s731 (divide s731 661 (by decide +kernel) (step f732 p734.property (step f735 p737.property (endFork f738 (by decide +kernel)))))
private def f740 := drop f730
private def s741 := take f740
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p742 := wrap s741 (part s741 19790893396213710259723203893073766747707278431826113307553291877537544349481329479598237291128554351944277768626954045653841970844201030491194281651390353507638485910645218932857153793429646541724792883785139542916350466765040124356348678887125020023675070615746466854358792826570886669097047835897107435750355398340509343286634708200210101008173263665257179128533428253241503026058956788499453044660211137627682302854065978849151334184431724792967145240413406128752514076678116691637882029949084341499088640787069948008841659161471225876637713530553777794087118615141307838242538902142871590608558687691298430342047801481902779647031783414725418573567317692269913353759049495714185268773926859016682731374985506670888025273885123581912449817325518865177031311696593172566797749243653748542263340822704824130176870014145730584164803182687853212643362122134 (by decide +kernel))
private def f743 := drop f740
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p744 := wrap s729 (divide s729 237 (by decide +kernel) (step f730 p739.property (step f740 p742.property (endFork f743 (by decide +kernel)))))
private def f745 := drop f728
private def s746 := take f745
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p747 := wrap s746 (part s746 2282919169353276178528652952577087225491702624401627455380522859392864598228428644510185245391448847251880968534221038185381116234986628793544771491352940430636956665657335779176030651757623575031401360601829646314955646456030722545263338496588192963131622679543471081915512969543104779986017439593639599968529907347020854424240214482745345465956260652830434704253384112040724871375723681549945446360606416821890021285345812377456053805203041700153318055615529283433418345661268131059612474466725592452754324481147626322138453258126087229458153391312675078338436797554063126737433261986943794036470968958426452265912223022452411052935363531640997672130689230648896169665804593025105617893661777165250887031495049298823789038745901588388741356231703091179503907618577545644841066728877699524123997592767914386012042291727241752938428980290475506179761735052834984453964480253688032474378423471242734113005855614921461493994291902581539922780073825574544513450280097441059691154531292542268873514469615649125257340900470507374260776843658227526604047100874075189486 (by decide +kernel))
private def f748 := drop f745
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p749 := wrap s697 (divide s697 233 (by decide +kernel) (step f698 p727.property (step f728 p744.property (step f745 p747.property (endFork f748 (by decide +kernel))))))
private def f750 := drop f696
private def s751 := take f750
private def f752 := fork s751 169
private def s753 := take f752
private def f754 := fork s753 852
private def s755 := take f754
private def f756 := fork s755 172
private def s757 := take f756
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p758 := wrap s757 (part s757 438734135755653725882593473747018151565419602624368689387244458057478309746134956438818492487660346224982430394066275961569909914673099000657628356554731341447577161456238396983990201167687959284625208846099121734772091865574057554230341401602132553934507873617581087755096741496501266939081117936045846463612484145786952692864867949840210839084472679340657227730783645255360461555698655612016377320799531671291503372985769460685086542119284826986693945060173578537875156723875835663406327619388220918887911481100494469966603692403798973533349114652225022065989605227142522009294159988491521930863253296657791521722815457752506176012665879728360761574223708166763551466342935780893093281102887365735693348056649930180632374142883287028733975314929222840495692078777117507181853990203675003967401704678971929012178948856266847063906118391517364756487872743362832036043796373072403797513606723528511876983793936904970377609965810495599440742256245608077626141355570758607726010244809169756385058811465433584676429206203477223250336947799071105037490211823407713656705542785168830788425943908204779019269467880923211102478389831157764 (by decide +kernel))
private def f759 := drop f756
private def s760 := take f759
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p761 := wrap s760 (part s760 284911642474150607037105954309935495064745161427285095263840695119533025878359349070528976630650146830397351114509917703015734392223334588580564416070759941016616369593239235697958455253877140208114510062204693879711755755900344463353430096906327397811115856323868818747380068071469328112306018479835248715341414481744861492119430537824359709241165287279060937101143007780355475017185915984580147239864699890596079410708513997339067931421254998475310073543898621985926483663534939852641025963644361271582300299096677938874318053758690846174468803758585980914583656303453806292345444025851285677663017723998932119590636807201251614659651786422919831025345027927111756686037 (by decide +kernel))
private def f762 := drop f759
private def s763 := take f762
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p764 := wrap s763 (part s763 395639010206030392510030878499446517133612638273527498856321746651168035805483176306471363705015744186411475299290316189385326387901862803341798790015979476726770988239243806981615446519322964040148612330367887792999214208046051587472847021216731141771095271186622136203407832143408851552534599938107743995531829325977947601440471865313672021037504242175393093697338750058278166083936283723259405946488423156413732465441865967890090601443201022208920213633708502 (by decide +kernel))
private def f765 := drop f762
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p766 := wrap s755 (divide s755 172 (by decide +kernel) (step f756 p758.property (step f759 p761.property (step f762 p764.property (endFork f765 (by decide +kernel))))))
private def f767 := drop f754
private def s768 := take f767
private def f769 := fork s768 20
private def s770 := take f769
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p771 := wrap s770 (part s770 3160825812667319299293465087909790325812683609741526778772706504337278207262143025275768908927978155963681127056561702948556745519996937555303093688358195202536233262717855886667229872588335722840438748056175693797470375141863662200135051246433410826514018585659236107270923222515260623875748423322382146372048257168765559061470073711389335538551145306450032428836596906681368411275324136795786758718194005186006654669967354343031262937676245938793925034102905318894089636487279270183650757084352918414463621179864003135824387078095650262207142654838268434604 (by decide +kernel))
private def f772 := drop f769
private def s773 := take f772
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p774 := wrap s773 (part s773 12655950449337516389739411124524498917302932820087092134504965327609504749680282024275617277486247134070022378230234571749830703700338464002894849414644209569768300890484937033322910419672696941907269924832484646005039031674522806007617083939921855815366412922874013938979670393820202220225820775888640177602379490036564371336954483553273715009895612477175596515730004927395005278296208252232101257615444160705193990920917128685876421316407940694711543570384540216868068964848497117277560490642603200296475823889099882226230255975683201668347162915434767147030 (by decide +kernel))
private def f775 := drop f772
private def s776 := take f775
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p777 := wrap s776 (part s776 332871527806811148034970658883117974083552058919169693041570699292913654536045916340052992028993943179411990376780808585312385899749162151854447953064333327151285102887785058247909867666143794804278158162798612523103400653767583667998153227187110384167880217707627917427444033073983741652192714107686553744849592604297613104408783171205658820394463792100418158739841716612393758310991758344930640762796582972916568501821308668262932861777218280002197381518147097035217995965849621 (by decide +kernel))
private def f778 := drop f775
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p779 := wrap s768 (divide s768 20 (by decide +kernel) (step f769 p771.property (step f772 p774.property (step f775 p777.property (endFork f778 (by decide +kernel))))))
private def f780 := drop f767
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p781 := wrap s753 (divide s753 852 (by decide +kernel) (step f754 p766.property (step f767 p779.property (endFork f780 (by decide +kernel)))))
private def f782 := drop f752
private def s783 := take f782
private def f784 := fork s783 173
private def s785 := take f784
private def f786 := fork s785 725
private def s787 := take f786
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p788 := wrap s787 (part s787 223036810774453048049358318905502207198455001015131355523597074254883225223934219653737993980980562285595502181797639116110649417360414254731526616467535338783126232883091608169958131990229442181847840064866864157318683391473982585681355327616157081446095723264246432517844573190439534754832637172438729105183050825299160187510760822816648797128055115189163919980806767033883458941090129637919092513345068059465638223659052893776855674614253495610797360262627813305189188976439472775473369565428312040123322292715978495655152519186983819121579450566273625154435619967735337962429786500682105495127246765636262580175525823848225260064979947489712528694786287144014269947460279452210207226865422770708414370359840375285699982826034787758113223032166871724951134194632712266818380859275042715186661526885647104999164013083727412375621512887453961426202543535871539420225527667872302271362850707693534228633479267966044839243326727001859751321428346271098818311978036912354716848673332630321445999319136487428 (by decide +kernel))
private def f789 := drop f786
private def s790 := take f789
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p791 := wrap s790 (part s790 6016139016524179320229323670867982651406430619270373180809481695450040532650940173964798299171055497831503170571507428629257439046005903785772802012476274069456648569068061041917029550800981533221298668836162505857759586103055230398046400825283541463283969162827945002844681432139055120962086119224186907302856848520798271562575445223801743560532182405900752552398397027961421487747813578886155471986646714135826977895931102861924344777883100874425463608683540412890752505582689357794095330022520952450003810635269565641637251710772065143836225460547540609797955850587768533166713491544466174548405091791083462406641685 (by decide +kernel))
private def f792 := drop f789
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p793 := wrap s785 (divide s785 725 (by decide +kernel) (step f786 p788.property (step f789 p791.property (endFork f792 (by decide +kernel)))))
private def f794 := drop f784
private def s795 := take f794
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p796 := wrap s795 (part s795 1352793532188265746430408411241188608548393324672058453561837659723604030166141240059513816210222292317176225519378752981616636340310866648599743892595914022960812040174693061506554173367606662066211032867076431349449522041111095062516356258958845838345569922926733504264699381840273310095205418390968157164665573975700261712123824288864145469669330308157042250190264998198786915641901824717426896286769419545971508656417547835866407426116225005455655528751833986345711627521460555867777175517350268257150855119340433432766919723285877593905765208720765058179559801180100595639921678265098830276811210276631445399098531822965166361381733865276198051898079720539484284147247452393096375190015733393871380099027685177618126971349852494239863563190575353253695099013971834386915961302 (by decide +kernel))
private def f797 := drop f794
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p798 := wrap s783 (divide s783 173 (by decide +kernel) (step f784 p793.property (step f794 p796.property (endFork f797 (by decide +kernel)))))
private def f799 := drop f782
private def s800 := take f799
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p801 := wrap s800 (part s800 18363743503504459719024294927202669171093669595866479115436139044297325018887148804078222087672406234675200489432563600953487154162989012267551438611006233043913414400277532744203402308145713211047251382948058918123010976532973096230187815303729813677505200987681822372906588769624581891566665281429592179911751567642145052571494745953061682539691503172539334696410825546385191029308554717576269079704865201352800966205306229174637476774919727271100368158302287707306612554820544111529140691126264477217682005958289100532847309344869992213060213408000701891722675762889365511652976659177092445821091442431972592988428103800616572765585024890312585116850290938516933971248317258258547478707292847379319097756164372950612509186721414049201702202214591288203225811162015810570195747591302205322200903748005251961495118935450485347599932806247939006318618146708132472849717903097191040720699521076535923021819256773346900234333517554846268482799928752733314714957801517041138446510 (by decide +kernel))
private def f802 := drop f799
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p803 := wrap s751 (divide s751 169 (by decide +kernel) (step f752 p781.property (step f782 p798.property (step f799 p801.property (endFork f802 (by decide +kernel))))))
private def f804 := drop f750
private def s805 := take f804
private def f806 := fork s805 123
private def s807 := take f806
private def f808 := fork s807 900
private def s809 := take f808
private def f810 := fork s809 124
private def s811 := take f810
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p812 := wrap s811 (part s811 1966129553929043200367801516611302878767917436860500879290279176671391504594082735756317086879892244654930053355246451147056613701470748856649815627092821705473446721955652717675589450122375900339707178122466186770714503868169673464746143324412249368342007289951085817846752461062624688791129699488537111821225196222007990757686555626685060192287270520039561454887235004047974187728257032223977946983735830423096186119605382105138353708856078149215555048943260370245678515500276644022471815721457760191872677330609753701013899904461330802302632720413980449851830086112690477421609132395303313034936793316668024693234078561340415857526800751363011 (by decide +kernel))
private def f813 := drop f810
private def s814 := take f813
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p815 := wrap s814 (part s814 1026460193289567907299420119682638294716059127691065251523719293236646429309818701396228843179793123252285324455993637812965301696602854667740600234202741542005754267528764191679668205475492957995501647169434552033488454423207531536521638088119729155496716406375092772168909196029326059485767397280633752494262160012370711553524479566451328000993297366208326166473093147929941587341803634474141260609700739705678627466599139375369994919644319195041932891170682441543536038588461462534299674196296578417003959946083795291809182407928490720821028283562928778660907706342503807677204640483839733791066205706499222276235193523732381585823222249569154856884357268229 (by decide +kernel))
private def f816 := drop f813
private def s817 := take f816
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p818 := wrap s817 (part s817 165923215787602415481363948094221696519337786274977939843959518332870616761364571535653710852546655282828301344897810142811867640755827866147649228144244377338661133287434318411256833983108008695247521665625150063868414332387128827228398264314637072427796497714613903394041259502894596784937580799695478854176401600918304714062711934462086564787625540688709178978578628686854907521123885908366247565081355971995927132596683467893356363238539960310694021657274332718510579071918867715673796155930168138431730832590736588369075423051864833352288714004443654 (by decide +kernel))
private def f819 := drop f816
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p820 := wrap s809 (divide s809 124 (by decide +kernel) (step f810 p812.property (step f813 p815.property (step f816 p818.property (endFork f819 (by decide +kernel))))))
private def f821 := drop f808
private def s822 := take f821
private def f823 := fork s822 20
private def s824 := take f823
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p825 := wrap s824 (part s824 18561069213110805016120937038117755438663690146597801947517197745762632533392734513446473252358078268400459586122286296495236701890701705796038775638518984349131946475645676105451712495971610096103503846772262994452255423286353852498064218713591116654487313835316215869412594686065258492441583000036003539692581002560075568193776527712349758633550270335494451373224070426257346166449407605530130701861170817172374677077069728457841591105204241922484783246277724779155711209639193763819947364336182171064081426197097480000793345480416397395757304869746048785862911020381369018142809245618897033340 (by decide +kernel))
private def f826 := drop f823
private def s827 := take f826
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p828 := wrap s827 (part s827 101967005830326655518517116643608776795854974594283933382632092573913748447369213592269487414643781459551834765258360182937010423513072582844028062297883527335636583415613731167310565747577698481771234388453738950320708667463980039975950412958342547185895735027857490918808977484284025191103227415484029406477723723673055114475527017099021191609695539560339840317192048734768716829309388971272121427171817006693327975045078371204771997096120085954824797052475026807472062578632929819131779013163675438084963520364826404777275211549830441153091051251903981751719667630451075981305645810790136025241211038373252000887856453226315636758 (by decide +kernel))
private def f829 := drop f826
private def s830 := take f829
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p831 := wrap s830 (part s830 46482747899872495946901436956100994545992556660459070439824883414233586412610613286253161032860199332198052822355559010631825956568987699246064034422763242988379944975944535162088663402617609910633172943059387389117922200181424192338659893013328059032169390079154103902668001097585937097973691697559728953648879518623843336849718623310884425714016679947045331555544387267740283070650466402293258342661781552506980343099731232645972672239179468894526429000828765528959551758648554325449132739553831045785430280462914233720057849176085 (by decide +kernel))
private def f832 := drop f829
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p833 := wrap s822 (divide s822 20 (by decide +kernel) (step f823 p825.property (step f826 p828.property (step f829 p831.property (endFork f832 (by decide +kernel))))))
private def f834 := drop f821
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p835 := wrap s807 (divide s807 900 (by decide +kernel) (step f808 p820.property (step f821 p833.property (endFork f834 (by decide +kernel)))))
private def f836 := drop f806
private def s837 := take f836
private def f838 := fork s837 125
private def s839 := take f838
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p840 := wrap s839 (part s839 789226632028687342717440848132335601638100988177443157732698932394670798060190941538858408915218424350496650757165217069253348895949797740816895818097031567843749087959511237593876275161090462202835135583020439302918107851506224159387094262605504895353964512566835285706756935218062703950689077999048517739848336865506718004893162622307254178690246616515416028817643389845516789574085843477752176773703007312808744636364160400638224742582139696129002844875644620608713916207652427068628671939265594504803557170854397141213606795473186373952236436470969746428717430341306861768778883165744914480097005824369454740272068627378670516053671296912288380614276131384676844409099061458445926712134718030600193883104866605515076534551306072976967397402981326522032397716691779111882939507593326267534318053905418507805313060998488624907890121219651893254268543408355427522205260142440158186847677270300092494477241024912678282336577276137370749711253618262932192612651699409510219388862282607293995954785059756953872423492860313431864032033835714744257643743356724202368915763968917095654036510801404120545561191602934116157687805412369516764426534636045527232544205019122126059303310758443246310756041423308507766120028453099839617374981 (by decide +kernel))
private def f841 := drop f838
private def s842 := take f841
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p843 := wrap s842 (part s842 1669521670250405867747535835806251276265385875797871394486302675425798895461640550876590734990395055698476596025777055960211553730577154685003924622726034412098889815368844734764887565379715135657388202569364932799941023007462439431101901182196417771153250791319745958619769440924370930206641714083979021810169129973430538509022580205857697819940246825233809495611935745043109037115065094481885427159768290017205739813403445186858067832726978542679404063110659754127987578918551574922164813125825498863775813278132573957781967477039950662071671942017577738037389379640603910942774412380295954343681909860604545651128518165721980914832212660367951180996266460515905522331758286701342862956050423657395127346567691953298935117644875953838275089060800816815241568160122842259301306760252327627534355406319264120732476904086624301471621198830146233072611645500580284563238619984787933157936495128424808918868237559201234991040756740729503462025256774150 (by decide +kernel))
private def f844 := drop f841
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p845 := wrap s837 (divide s837 125 (by decide +kernel) (step f838 p840.property (step f841 p843.property (endFork f844 (by decide +kernel)))))
private def f846 := drop f836
private def s847 := take f846
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p848 := wrap s847 (part s847 2553660242451632010184075965969697537173224005916651533842102814117874301619789419336998808228270902603161433800584029677636454819321176842376126989808602087244446500919865162340399469836776393850881969637751123900860012596657162598328471466590488810977786554691541380646727054556754563370076550878982883001785184433520182160744716203340295352593142274264898096867052545900393315532027615075069448323524317343341086525162998754152002882472459193127508876041607433885802818221864191885159317393525141801499307004608505884939264111427779380810765715575588783048236969510274956729954715810457524195576317676148320975204645398251997476638807605923473590499864213558132293401509917778969493226852336786705402619797699515803973371445301973894575401305582376261696842260344322666451225191189069092392611649230905410855801517840435082092216409831973235361800828668552579827900502898071486881567083432431294411083888680777275672395671924514378115788231946366 (by decide +kernel))
private def f849 := drop f846
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p850 := wrap s805 (divide s805 123 (by decide +kernel) (step f806 p835.property (step f836 p845.property (step f846 p848.property (endFork f849 (by decide +kernel))))))
private def f851 := drop f804
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p852 := wrap root2 (divide root2 2 (by decide +kernel) (step f526 p635.property (step f636 p695.property (step f696 p749.property (step f750 p803.property (step f804 p850.property (endFork f851 (by decide +kernel))))))))
private theorem tree2 : Closed root2 := p852.property

private def root3 : State := ⟨9, 6, triples⟩
private def f855 := fork root3 1
private def s856 := take f855
private def f857 := fork s856 602
private def s858 := take f857
private def f859 := fork s858 483
private def s860 := take f859
private def f861 := fork s860 603
private def s862 := take f861
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p863 := wrap s862 (part s862 238162567431184319117844623348830841427653837872025078635060379837048651195644038520861158905807101121743411168706692661150911505091610306392065928776606748850496883149026928683656591367667941580170322217887003662840661763804062074866439721425995636235205096748996416405460159979186807000337763193439211966042513076377220502078028516974767103116790937236367279459508989397615682201012144347851069575296197739424660930532377543845894065118822760893256828003821725910411241644777946197138596341023256036191310133930595236760033802768778261096479649580807053785550928997747511026642593072201581825518671051284772299871524782561317757821798179339283807850895588226511751614333996762472242315737093858099782013584153051493384969401840507404868334268698513520997113363695342582192517174237968348235782619593135896785616886595684693928180584792243365548857935954957427398457959858744885689829776741678266845314760923017894823414440388569653317384167808828017701120347246305269197486816976181229053539391465471590280513959395979172352782161160708794399507904828812132898814931956359719960593444053434484985334824057676324046033618573236187390432246284367332529633267292728805031177382524628983572784983443824470012791847461534968762661909258583277475365223786144483912666148912348565566472012461974988502464904858077099844410013199555941750673983331983821921370824014340662132739710480610591673478319789496393778386986830453463774605903646249839613698494967241187078252884098471880335371572481651943905509249538 (by decide +kernel))
private def f864 := drop f861
private def s865 := take f864
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p866 := wrap s865 (part s865 2654690301912764619979206471453110655298351100156364006710524749340293477913668367316188427825191332209801177199379861360516360980410269033880654808744198774124172540403252751450139755932593155165218770352253413470647879597793313625690300228475578240560517241992522172321743334957912475435647193371247679655043129355919898463700642805213767471904445749167383796050288995433357461720085854672024696629679419549850454526799280187830682526426673260486970570976205124684574297778010144593505511876266592272458113429492639969678969798914456732180248284323878922235460523189739561123123594796500556867777753408286275737491910598226566455666902796511043826957409294714271452237085534621027174554121329671416325842814651660216249475605916655149721764716501924606870935829866134156739077889344049323917954242579949715718328830637440971856512240726472987764039749886651031964662218411295163356952345537749421810455246950289750833335915735863587682204288798235340274880102418370675730738700271419760604764402843237689278987256270324684301087880238986456953653257314908557701321919804228952417901500451668451978140808327265532534545030900075084930589124256946286314162408741881394476754895989496180084556597562759226904485351698849552332752097637854329947968811074380196 (by decide +kernel))
private def f867 := drop f864
private def s868 := take f867
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p869 := wrap s868 (part s868 13455880107951689326654838521488183163675752263616306923899558893062092955688244556341640690950598268304931255466393899274595429902117811557102174794554313843541861076088555696975765421794352002858904230534496555131982639424039340677966718248550834359823322312893802642323112399291600142043526479182768495111977231681798945138711341636956162845596601883850993415367463125768038070985976104881735861162537775495165951898480487482000746317134934844198916544058086087548288207521429868529380740608637924904930124288255645807808732498022575020017893593552610869434353741472000005501189209076967594401066314782784887776211353888806310531916832681399444621675736325487578711011183506494243134103488117095190098423161865998082227383553592421462889005957574414969375633581581046153730149653665005799369293125014171089432553074519774220527745037668319579588939733619255130275359382483871683346461832313649723897282371870591339339409512642436475333086397807705511159691371750730043566109 (by decide +kernel))
private def f870 := drop f867
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p871 := wrap s860 (divide s860 603 (by decide +kernel) (step f861 p863.property (step f864 p866.property (step f867 p869.property (endFork f870 (by decide +kernel))))))
private def f872 := drop f859
private def s873 := take f872
private def f874 := fork s873 603
private def s875 := take f874
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p876 := wrap s875 (part s875 519753147914526180636050110709197927733235733777860754868853994939063502693394256351278712009379707625019729042506974541513866046109358772563779462978699037398854933700359374828469736643318518063222296958460786409010610872334399781348597917894178680871842416242336508598974182719938164896113339994731571622549380574095013753825483733718907415682939492131703845947864931444391490927656901546014929315888900695916870382304415605178072049082900299695577016207657405353491569313431082140602697088357451688408996242384941188220689948776380299999107391811447185453615428917452614322182438677343362494229709041586887732179218741524654041024136530386097056397889683250398491043077103386056780616900125681127011633674528972546743888409300676950919252332737523899918470588097033498628189255579861538376432222950601381047985151432933012840480253627297624629040722340613714860459060629895676681368196919227076279953714024443729320957507067720702292308452018929159133105764878781473857949614254485849839089816941145017377007157970075021212075508698653438240584563716424648375968334896930613389731482022310845251149273083514401753740246844139013926011963193786134043582991704440007117926181702391848248613496987866305960076490726926333071793011478638991988450417154 (by decide +kernel))
private def f877 := drop f874
private def s878 := take f877
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p879 := wrap s878 (part s878 5401914365673954507322579509831513998367315678477018751533264140646886914330232408829624067464598673904588191160325082915279971898236626914605569792328888426789713489417216193219573221114706246832943848369009566416664101656910020487962796363567220432649148417538437251599944368678462905832707279928514525451425522323590765490263498144617543544527687722489500974119638361579824807994231713172881332353407164578083516041279002020209696056299487470484057095792744195864170844328840083898934561319660788172958792669898108940476135607484700700843115704795963944913655887507323380183256516877037991258374122436386883260426888822000877479429870166161953471942179308352470851571176071103865861091558753007777870699235624882875011222669982922415250975215771984928217378609462420860377195900177771970876900466294148506749857514335510159500915333461895016268393238458035447371205073459503484835270806821503048029895201497903601920886748467998789168422152642143779760881719183295439287829541800280625608344058616724300039734575656838871416592589459964964819817212564781707617717847734791146401496224066476411808326895955270204282284505756768275789914782276533023208400126518622909166084832071846634653075749845281092980209295835890202991012 (by decide +kernel))
private def f880 := drop f877
private def s881 := take f880
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p882 := wrap s881 (part s881 4312378418647446780617197988928942653869957931829546854591567712417964168651995423514847766014682260692543788874801714969131168616431619170421836639017150559889963588490469507658524722372925794362579385720462420624433969508109669626854513715651279135944772840694650650670408849842605933073302944640964763084824666891404460467411824344083474143701559351009391197752034753460166524262868501267300419338866389411477982643318992172790206892063879250706123683844768231351812371719265137221622617216351318705588585707117257808249159920557620600006343066364030379795048553875263310411209581066634760906315040271871602271491930566833599301326214969849569051597199483051425210075979400055533379293949107198634272306984409935191324571967412747479233216147451011329220306801446948346280586673208397085627909575463782059757454084219817387966898909319632555484248988526621 (by decide +kernel))
private def f883 := drop f880
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p884 := wrap s873 (divide s873 603 (by decide +kernel) (step f874 p876.property (step f877 p879.property (step f880 p882.property (endFork f883 (by decide +kernel))))))
private def f885 := drop f872
private def s886 := take f885
private def f887 := fork s886 30
private def s888 := take f887
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p889 := wrap s888 (part s888 123872573024780946145624707258168587644790224246929493365987569631895757240511021574679607436624678089634763848859196352734848549617616858525273767782411086810265915191010696479582769177646992503812932370302912207828576205033295869360303296748284883754968728498139989604093052548216517246922937443086519465990563869114010130849808658329053378958737477489816096941163556408264233824661922476804662060830204260748234504584674583938120219961022097204954286770501614256665045745459360423659607304092994605397498257500886293646605644936069431531968648321401590017562265436904402208408664277484520966651994321965624467542655071935072441492241109230675105515031314269833430722540801849496331127169229223952660833034189478160789915408865603076039107062330646507118708556365804215448548441026505797496669413806805045698963424030806116174227053030703635271943358568160685528198836670793158990408918933499680150640765820521712745976199714366526828481511247584366896768377049343631831881407123818083524875713456257583421023880414091137617087846488903479598659953964289439734721600572577081355180964723823753011753834345399930809414877737944806061170667737589042305182 (by decide +kernel))
private def f890 := drop f887
private def s891 := take f890
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p892 := wrap s891 (part s891 747276832639362728172934943375198587872744071883876192091178383431352557781040122454663315835716424796184655550769116309541174958154898892997585882192560216767365284550294004484895884976221882385886782965266054827822402610530028750087198773424305567803978198004173262658294385432459809996884983727243943078545091537592992414633833709153126893208369771506981746279378642086307709402926261868432051199279384893730891402633729423351436991888156419283566061816640562238522097850798166798058979018759606244631331040384177773495804851785102514736522878974727734172025218723684232522854446439004973008356589099156216125885040619977583887867409359583917264324977991049661111412408066684907222551521544977880311513214891182736664393123733666666848252964115027198566551246263432103286164570098926526583942944786098186775500407895861990435061125417754824636444054631692740103417009199262 (by decide +kernel))
private def f893 := drop f890
private def s894 := take f893
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p895 := wrap s894 (part s894 4342509937199305518666763710282947408977683520578874856560063026625628242762421908664346394843577323107517768698923743729709266451307504596677889937023099214934501346482423934707033033333600509112097661346834244397651579305582766616933636826201119035082798824897373255375082932744301538076286212859826893238443664459304825869184186152043270727927769181954171134768701580827426390504305147009419714803330058492384670955993260690659566256016551808228253607604705437741992265537971503897134738891054782854280651852778262811225310805853127192750719807777137037940613117870449338343631688818974119189739828097403321856360879426373096840358530503372026985637298732993919916333173585625207065358631047523076644190206725479501672157564361868829843455982069066714117800849831483060634023744935912736120922440576927078670853619323944141265749522448374139033147550 (by decide +kernel))
private def f896 := drop f893
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p897 := wrap s886 (divide s886 30 (by decide +kernel) (step f887 p889.property (step f890 p892.property (step f893 p895.property (endFork f896 (by decide +kernel))))))
private def f898 := drop f885
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p899 := wrap s858 (divide s858 483 (by decide +kernel) (step f859 p871.property (step f872 p884.property (step f885 p897.property (endFork f898 (by decide +kernel))))))
private def f900 := drop f857
private def s901 := take f900
private def f902 := fork s901 604
private def s903 := take f902
private def f904 := fork s903 420
private def s905 := take f904
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p906 := wrap s905 (part s905 723852577634584057585804668961749368832314137452756532534756564271456848546726847420012684971105794979154026447861381416978562628605424656191115698929802853087756554743798697619549832259554401585837705518681740919219344017537261931254189401305998610143288988142090525255537173390142220611427533341598127816746993621772347634161397912108923940169876430906358701790926600392923106392688593237822437154233248016642561313524749772737279065202316713994174383244308230458616943668633340900788025012160065824961414401852791262868202235689994790906700492006345261070605232026159849452934212522759072586291524995380108946495625588694209200251111566191247506476820964493364160627488343226017544222446368936660710277520059636961469493404052359196659117696014946391090156623691574233032073430972398679609959561779282988901953229087639069823088109944708616605724689970860983550382807429632397715311046387419925790215307826693561904641356752301307430755408775734174643961597452217047142589491553209993863111723283088036357871603871368854525638344848402926839613427272166313385797515483357637904477784378649296374325703895088251999602863560114177281145998921275844903553878396889562617022408607136127837086813218460582425751655841481536499532793533825127781446966235808791433554639973307879100817922 (by decide +kernel))
private def f907 := drop f904
private def s908 := take f907
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p909 := wrap s908 (part s908 35845026388617787904833081592656495462916107444335212540572152625299019562848927262923732085237721625621331849841635241337702408492696878593148711254877269523694830593182983661555819601569039273198119892174605588644102091646165683785293450656602963977990695509860163618133691400949651700571739267069212738136312463198070363659380782461638683805547614325213004470501852049999177391713189422415381929172120596144150245356038168932462341832385862764236584894926969794509752442764253015251557514195573647099187596902273377009133504422103963452918042501379943058178941572318268378716463729624395168625539984986006579994463115933924340462692082388315544444740754213240123635531272778129035824205292186696435079045076015100226765409399170280974680074580537918901802695581137446874806658609314754668561914013308876847364920804421480079790366668207720555510128446417935699896263221186338777473460198512860415219905979224986863142732350678063530681829474955213867832756854923107600678404151763114676033564240626728741168274028670437169681375086400170387466973518366767429080686747151497016810522869761427468833850239570575016482870815679046978814686906082715670223354642477946417331516932067189652585467333127987714 (by decide +kernel))
private def f910 := drop f907
private def s911 := take f910
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p912 := wrap s911 (part s911 40532946499795254723939012596765463454541866650382334521513750603460545973539541708829110774551495583442895283590631052947654432971231588322642554907733976917199710055881209095297975647409503710353619627255382200442167379359029358395387527602300908776080533845731271247199035456628522077925255810862725838735731672126584410693608316302225480027799799174310448699206783635002860648501887243660978384039877391272932397364561737303176749909696013257583961882292166305249869699313334273167327047250949060960004618798699904092243689820670859343145261383514687689217714821520809465251032791279924287824331038280788631458052142851916214965914684404857061030706964326486337842495078016938349831686637205820048641665189206176570854693137943184515822685330913378763790153867146701107094874141713179213486451124183119454347041637729476028706116703329445093901155424684875328847704406395819718109345432627504861707301516158947659592959854028574325996736332897299034194598710715441219835943244634283953025904678 (by decide +kernel))
private def f913 := drop f910
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p914 := wrap s903 (divide s903 420 (by decide +kernel) (step f904 p906.property (step f907 p909.property (step f910 p912.property (endFork f913 (by decide +kernel))))))
private def f915 := drop f902
private def s916 := take f915
private def f917 := fork s916 37
private def s918 := take f917
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p919 := wrap s918 (part s918 86025326819194664440603001725101658904243684893688396891986204962898270536928959795635932004472971857280438717820058925573236290524637672952615236531837164486910081842054033383800392596789701609797748287484637889367672740559773649121792361302817172512686669872094037749330200260983446575169495133523089860320952512887117926138804804322521252205899428376341346712667961446681799366235297642493431786963408961263440776431335426513868281831505050499827968003886315418463313659481887265383178070285622635947967007421399331162684945061922353777262097985407719985622655818206672156175094674301760738429044705468831310915456046793228330634328304941536787126466309712370456721183952118254057930632369040231302952875550671438061850813173684683395881526046316309744929215469575265834394509952581981779239929496043331880418293925712231646419888338091004717540116840644430502709276268738250512368861866455213807673319886290446123952267781745240975810971979233585526415430217876595449356984500425506742259387728038460289372466405874704738220879464288400448961207963946781697737215455003743284846538914509162889583520814568541481509628511774588410853917914330893208543247054514289872079627742320861477 (by decide +kernel))
private def f920 := drop f917
private def s921 := take f920
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p922 := wrap s921 (part s921 19483554954263787232630021109302841744576185501855395295437185982502124684100762721668050636769956081841932263864463546572230700777439722816595258533815647971671213253902547647478998932990882713174899296714705020765756737692595092944448099837682330612592541425274768087897568070649596378287941760708043132810119679744275530533734824574698057749207592675931493381358843166652786695213042770291355504977326775176426828724447063420331170656395835853434389715988566432480960894649797964283494289986725174891085412284261614714999856672032187791831298506387849129419343236078700817809288201397528057324341667296346253243598305172523897832728432403275269322505205537270069734590575165393537925304677913916359099589251997231618146712200534792383302949726253209181015666009380525038954215428544340261 (by decide +kernel))
private def f923 := drop f920
private def s924 := take f923
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p925 := wrap s924 (part s924 349919421361589244499534506776190673853785623235575426871238962259283592238990805941522235127918318156870758770026177071692878570707951717847972227309631623440454506708979890799543825496450414707729845343991009727801216833658242082240390712965070661959130405519826064629695989413626321860499556079100527269645507233493777583982359779423901198820391415568264403869189477363710430562977633944548955652045669894083222174815486565373944949155399206890729912354968247977800375983647934945276969536893870230376527666738678797626698847904842549883598554271211930267468469389576116888211671446338055039367533853320653365229094996445719101758393576680233605559698345435977627639981110102249434991716074017448476939223163318323408084433588063059565240976174051569990999286053 (by decide +kernel))
private def f926 := drop f923
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p927 := wrap s916 (divide s916 37 (by decide +kernel) (step f917 p919.property (step f920 p922.property (step f923 p925.property (endFork f926 (by decide +kernel))))))
private def f928 := drop f915
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p929 := wrap s901 (divide s901 604 (by decide +kernel) (step f902 p914.property (step f915 p927.property (endFork f928 (by decide +kernel)))))
private def f930 := drop f900
private def s931 := take f930
private def f932 := fork s931 605
private def s933 := take f932
private def f934 := fork s933 21
private def s935 := take f934
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p936 := wrap s935 (part s935 37123313371826428566546103743711429259888310040398824586318811166569769377385908871630898287180857706958435202841723321378481841655345465180528805456805924834800508299594537125281556740540089878421572895444135343857998912960152187501142045479827076081833644133331209909111485424489774208883176477217152985494495897586315762255952500187457410098719851987373140648823577973022436215236108165669474535610835460824738064896270761965884145239139169977453083589481466260161683044231727202607161363457474794365093391145831212971772169144829981915449169326264443630821855987753790190117635433523198276715914044528960547738757845288925042950641959324286134562702750132005012770393782342011448011363641886508931893631696158055516782346061652915713012022902493638654182087030793651831694726478961070432067492071439429154438138518053916671224022130415435936206676576509413059485047100342829008180843242519999740561699795436285167051245007240978518999507723896944014255051377840733360153507492657276109612764487257658813933428923612611322300368971770876788046124192818975021001467959033921476312363333401193163508070783908156805413 (by decide +kernel))
private def f937 := drop f934
private def s938 := take f937
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p939 := wrap s938 (part s938 24352087387259332750985506961276076803412863865687660852222743074586386541730388321182022223909273347181328260149409740124031211530589956204984618785970239540346629004914321698929248786594833513249785571364481661228247839229107389558548726367975761911155865147733331528937065901013325058947868944925632057499868422793451940530286018855772899078348711612732638794429337394231662822723898505647984022915518099494034362472105565249049005013286475733589788013524191733860069915989661244785767508029602478391305019742251551965868641204660534896944611825093410105050373027777054240531093989406245137177862271815677028832844347564925117950001827006886901826087618844965 (by decide +kernel))
private def f940 := drop f937
private def s941 := take f940
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p942 := wrap s941 (part s941 19305606715006986953124371943543769040103584843272882900963904493570619755934865638508707325397358859735629106787104156815660302187522189975714696194195738897746835991614726616450894216202691546986726008150356958623820045934005615048102796830854015470036253333739324348998588564321897168632627911307663144171952431656679901629601256429962161672642753106720984522444161381446166046679968306889731800642403383258468695717002383150053856795470578853580962743500372334102128509341101730727808877037401405410253888978140751097705924325344849704198959999089648667201769157776205825262389811000894127367011401531393158219145583761512741 (by decide +kernel))
private def f943 := drop f940
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p944 := wrap s933 (divide s933 21 (by decide +kernel) (step f934 p936.property (step f937 p939.property (step f940 p942.property (endFork f943 (by decide +kernel))))))
private def f945 := drop f932
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p946 := wrap s931 (divide s931 605 (by decide +kernel) (step f932 p944.property (endFork f945 (by decide +kernel))))
private def f947 := drop f930
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p948 := wrap s856 (divide s856 602 (by decide +kernel) (step f857 p899.property (step f900 p929.property (step f930 p946.property (endFork f947 (by decide +kernel))))))
private def f949 := drop f855
private def s950 := take f949
private def f951 := fork s950 346
private def s952 := take f951
private def f953 := fork s952 347
private def s954 := take f953
private def f955 := fork s954 739
private def s956 := take f955
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p957 := wrap s956 (part s956 463869421665794110633580979377009989877428207286091748122897639957750919728571193036981820651409021857295153531577576345615116668117446845133494978352900071542453958178864517711324241418933163950421410989895515418557791971588115967302396060221315104101858968269398519389377079823820642593768101080784046252727247855458116575155394812851322264152951555970769841055518872102553828372969593010314455504954000402696308349321853286342355799794451459532305531807208084557721117624655839660499075228342163584961183821278380503949202705378869668425529620743121925190087720724819021177977968419521044731869066115224380301730846403121572435041037208360785361552321676447951493225789358425283712699675111234932617329601768946390067313624221189940047981288737182590354076770118675352873579061700760976439132897427383776211973282302122247053548910825729229108265582472876998437774369600424093313071845353269826713084004348020509288407798822900487129074629362646057484173755874037073320341325638109200380080153535978622177195979637587136486540103136911771249355886491792262498106858446730735208744187794948623030112781082626599953713564776144833536766931728776627525182191898640975122099986707354710797158300077659259388177149560107778 (by decide +kernel))
private def f958 := drop f955
private def s959 := take f958
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p960 := wrap s959 (part s959 5332391388229888924429849591484464813190322025259475604458847162543133196133754923696382408449831187939054174170199810461060343064267372539288046528395747812316985551054717320481276181904235941997241331120443897938387659959368307640884894303413336483712061637818160401924716260365137782305359866496325796387581852003191606371914154136801158181882928129806794657912797266337737248766750216088758256185284927839459482596793953279076888973955178315271841637279977034674511501879885989378805255428699224435326110205731174490280477548795515912422212658966964350900541397127914078569274192019088267690226566376788230003724242331182997210921575295027224895272982121183635948889569293990585147030182038560715302517514419568060594703209849269067785123280908121596640560949290092709849346974560907893005086497732964256682244719283339568582018016138323034939327295342067978357578165150218001798531822203648420407361764886526883583001719154094181708099499824680316180838950358586350383874 (by decide +kernel))
private def f961 := drop f958
private def s962 := take f961
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p963 := wrap s962 (part s962 6792304361928032145205495118016157073743677125571195700542683554282735643031610195227818537282937021371713974911745461000423384958725547444418963075164337766723490370536374750322824662721855338638902333172280095325290398953621557561545681404801046554089794675654350670554495583568771999978135689659993945122675254454800715370262105168954690627097644824601806770291285584580372252778979119948796316476667249755512664080084344147326007708579200807148580223669682169044476883575113247723599627125926399205341217553700758615832292586839811926073133347533122094215698505623590547207279382813552130760240339582087845311819358242993790729345971812850376008523096096749600766280808484740837645110037281449564722877790423982366030187239282390916157356276480507675352033309 (by decide +kernel))
private def f964 := drop f961
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p965 := wrap s954 (divide s954 739 (by decide +kernel) (step f955 p957.property (step f958 p960.property (step f961 p963.property (endFork f964 (by decide +kernel))))))
private def f966 := drop f953
private def s967 := take f966
private def f968 := fork s967 676
private def s969 := take f968
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p970 := wrap s969 (part s969 102250428672072629934212746222947111860475004068496549559729411134285771177218446713900730930058653985422254728615197422257443889494422045592583406141498383813907269532862772573305860553926986850550712045999503962013524211486520068316845054956513297264286281023749581437794453291661134629035220427904055525900074778672699257025819755648643170401049916028386516741656783220610222976380364194393124821543825162201134145373424852183101935210299802189099397481284210045503255922484306987915283691193873606388274861157703402159598591400776025580910761312530190273204807064552731167825347109773513094596278684201139757824786391705814561775658717284429391579423415863633696320863893660365483886198694305088364769236411355929383873954904355475306235741572353707945966913273559540880293261773158393892213959978462014543806978636972683313315277212615596407702411013858529041232922885009164025108602673672046395608943633482365884534827639262206191090651585378549582049844523787752782698609009558328065378830679879695011452407095182783066688787285393871936771806279850516520583068759433021704862676365370768570289973953435109649088474687122732838624412522982205667801097483184022931649251 (by decide +kernel))
private def f971 := drop f968
private def s972 := take f971
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p973 := wrap s972 (part s972 180690484281550903666712719755623348957328084346639951817005425489874974886833968822522498546444700516575524882265658678787282191777893971749154544956277000456601872343614993547099445786429696630359016113360006222487177697730575167424461341828017097065562522267339283414835425395728139400245100057026232864845865048583465313520394369784285240018124954977719893069435549953673000110600765239190871338823730508338174278896367892501274973280001719235033528504560243196160092012487205270984822314156899362417141061894527064862894178082972001212961633429062188041192001545742116153534927381533137505374345827953940843453222660022524576465145000753537082522914634547930794531272041679510400915681495601864377422810603583787310889443987376433367853785973327965070104718176884301927247942272736998235855240399511135684904019653959683505284785504292041311869213165087809129797250846002031687630134402551914069044259989585984142502517191736245105379 (by decide +kernel))
private def f974 := drop f971
private def s975 := take f974
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p976 := wrap s975 (part s975 809705777939914788670504173081514219583688181991995861392432197244826096890728503405490799148314325941888986353569510653408809370319804116991840078064891943683009975988549766098284679967450207418918983541880269934304290978366993686483435107182054990564968872944971717597186988646762493977260369724721729695347762829660754062948576317038424461659612874441552363207259799228454843063820421505560079809700179679248430390980866979039835766862133462272457330111408363986993751333450757923801221730331085561135180748889934021504997034768515250346193890645563984884466090782116416167152577912111350377781520007102676161944206112279565532526477381576616873224905092558263006679308229207813411391225501691195490971575869890308780495002047082012674216571393364387877 (by decide +kernel))
private def f977 := drop f974
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p978 := wrap s967 (divide s967 676 (by decide +kernel) (step f968 p970.property (step f971 p973.property (step f974 p976.property (endFork f977 (by decide +kernel))))))
private def f979 := drop f966
private def s980 := take f979
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p981 := wrap s980 (part s980 29487874140618574052981633068026992134386463100087146165282180772712371290668529088857867458807250447978421088347319915812344990834955842792231025010213498636728174601249433940934041333894058540205774820723039279689175714750644829807133524863125479726888034226046710129328923626429294303557265586161888160687590650547718984246603298528297221494759080545539959349572821200841904258396772760361938003175667493512008163931888749058716173538887631369036757227346129173425079765099627517078375701811280698050662789306375689264184162807119162785783949848942167793114550281513594068684087758313545383997883011338752236062211906225132619736703728011449269918698952714873153781524743671029012044292368634045819431190868065236899061378654088398354128635390404436222945111719494672206596388845019687509754493035096864647946278800634427016572769341581968401849596727658581689994013400460138682187832029234612720681236278797861773628678338517300376561519421647583718078869399430446573549571268578902245881876019572099315386001558405871479923148511307983313444419441686489564500971459220813588123594679599907527044946224662335200745600187815664786392781861791114547175382698204782982268056530782559047522651579645882804708650877306092994020922532343076851073692454720593730880082588826463569698288086145177804440662417776187936489185504543684286474508503093424520688363614537281964312608807372986284581398752562872643878 (by decide +kernel))
private def f982 := drop f979
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p983 := wrap s952 (divide s952 347 (by decide +kernel) (step f953 p965.property (step f966 p978.property (step f979 p981.property (endFork f982 (by decide +kernel))))))
private def f984 := drop f951
private def s985 := take f984
private def f986 := fork s985 348
private def s987 := take f986
private def f988 := fork s987 676
private def s989 := take f988
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p990 := wrap s989 (part s989 29793509358482145851230879920689293407664768837562483037521099447997108944948262529672065655025268951097361665463624809622869185110639117741434742165685129665090584047344369571501991705902924033130591435132246990268580852963479622664511811773806530856066259933161561989547969368961908499803912679471802721068440864911860175332960210508477662669092672477661577867321435790335553019759483628348431315496576025866218106771573766183890830668355396186694892964993645332420507254503902152899906198710814601781151395917225539634601963491842499258167827448391819080880542674340408468163526381763590511158890602666047889537513315663678393656088299616045996640486875723237363868989873927601099884288227713718597078064606389028994017065113223301057122584100891107598718137270898077841726625878731562906384219654586549394557666975018127377663785348679590940292649617760998995485456543435796685447962737236573244840970435075350803486884524638555782412359659666940558112022265649483207227867812917283847865728895042004272635621778070030116277977863420762537285868006270312879429163252683419652682552680859995656528058122525346377085905323756461371368157954 (by decide +kernel))
private def f991 := drop f988
private def s992 := take f991
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p993 := wrap s992 (part s992 2448812360118625167574533533473198346258349280190481736730601434567067677466578224109770761371014285607412031732419172215893322509293099827229128835333603877916257634713251512867298038446589911510777498880209694477246928419792327470180635832059032670230798864086516595993745471597582018842948753667398768527165808506140699024605841917754730404859506706722027903760185382998268796375163116334695265343934448843023197323306322583947485003358047286355674741736881216533516789292857380713822285725853056282361069772275930741469996244002303036186379217917967976131498692444255609970307491228612684360240229288347402025030522051611560067983698611880605353897037053538524275017130492927562011550414312191573638362033867953312349367736150371996688136323671382215331014339848924527976357506166072505853653725181037867385681291942422638353015291167137031873442121676950171600987701405801738106312552045488102873390676283744072450 (by decide +kernel))
private def f994 := drop f991
private def s995 := take f994
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p996 := wrap s995 (part s995 9995421115545339234352237819532633511676076140620217754026206122808176999768920242226127613931688311578761729154647825431868672595309689144282094020926639974548000137071916490430863590900910020524368081857770114503482263957805706526838484362082157762036451368428408618665383454634771250267585279018274853275817645049643827018561064241982383270221468356093481805871700970618147726946408408279562733435848274651403742467280499734019011758998099314193758476321012299578996910911506714607571094537652640639578020017116443017824366916368420594410714613749283709473504201646995403734832115733200616074101860879104867208331818786235567057350054894749961641694363824296684055454879754589577277047922109146202372496960847005553926931007022255711979984210523377485966927909 (by decide +kernel))
private def f997 := drop f994
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p998 := wrap s987 (divide s987 676 (by decide +kernel) (step f988 p990.property (step f991 p993.property (step f994 p996.property (endFork f997 (by decide +kernel))))))
private def f999 := drop f986
private def s1000 := take f999
private def f1001 := fork s1000 294
private def s1002 := take f1001
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1003 := wrap s1002 (part s1002 68707579678136870376367026515865824002822491424660644540343938549671094772147417918072319109933263720774630994673835343985140694562427496576201063912012033945123298525649946179427752781594946206807843081035692877387494624651789895621144136020297803243343731838543550648295575225542919239058453097877895691064227759860962114699802119765784613066124237024873260836981873519744586220778098549563437291057608676290234790771738445352156470569868835901283644488370987474315269817986985646872040986362929439162846984988228818443355653944295799635544390477230065766123992255552478051415371765093930646897988102110268549606479141892478658835949149759619307283485684731797097359790628121458542178299416437625743491158540284749896205304036188974602152148446645017126778710749672006282562248945091069715412492259937255195666932452473966105973570714263365502192059712807439625918193714126673180439331084519984884407885052635498061651750430556102694 (by decide +kernel))
private def f1004 := drop f1001
private def s1005 := take f1004
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1006 := wrap s1005 (part s1005 3176891478726273004616957134044213070896569536506214743260673444885484625692658621380977725016235159795167894498116964351582490356014028047883397586035342750176389266910054295462339493857746572572221096565461934072408281674333567656918400650295435708240594507174598711138582013754663819873282269013672356848388107597707183511072543365684774317328227903087000590595582256609898688659709354341640642748181861949959703785225451409353669270824636252162567137303129782274919165103433045290893481409184797342040715175315383998035601683226199979108003256150817441140369515376541805788131225558038263177230 (by decide +kernel))
private def f1007 := drop f1004
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1008 := wrap s1000 (divide s1000 294 (by decide +kernel) (step f1001 p1003.property (step f1004 p1006.property (endFork f1007 (by decide +kernel)))))
private def f1009 := drop f999
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1010 := wrap s985 (divide s985 348 (by decide +kernel) (step f986 p998.property (step f999 p1008.property (endFork f1009 (by decide +kernel)))))
private def f1011 := drop f984
private def s1012 := take f1011
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1013 := wrap s1012 (part s1012 5742750268069910970942781722177907018696865024736860018553364961028897430752812458520845345826666635443060599172965466657125590443150658794546958344960567139280314583147555248949898647891022600229235384540352018899039716295703823962348764762668271454695686617363534449313098865853883533272619547587169063691101052092735770070332989430743732211236129403002900871971508622760590771040698421593531423132503420876776156293997650340941565305967949447649762406730065587838725794040634804740229468777498939280275583362116531656216114478898430242571254101816882323694717172136617625960876231019935848151686475068920919268960351016425767898471522057012813872615956544023251507299434578864194179954827122562606427922087428659563727669662947391883298008879736243248017880355027489764574222222253829424320025795892866178094906175149016358772446706402478365039805343678974134370521081109139939187542493099140610680065843265050517018568381666736063468815157833826154034412971960574584771486923694121875433691190750295961256803934455728469693230662193788075679713856072781142688340422900675685904291797549210606650956552910442424735679835563197476260035497436765983544340567674222970863259999644402033896190724745069010109126728356241562465852063832745292614426188505779769297575024104490920125318243667341548350698337897288890612258851511294543766958408811836539683537030908605604985272679841707032505181329580312658560826807050306473041110168152606974027682242400789581082974 (by decide +kernel))
private def f1014 := drop f1011
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1015 := wrap s950 (divide s950 346 (by decide +kernel) (step f951 p983.property (step f984 p1010.property (step f1011 p1013.property (endFork f1014 (by decide +kernel))))))
private def f1016 := drop f949
private def s1017 := take f1016
private def f1018 := fork s1017 218
private def s1019 := take f1018
private def f1020 := fork s1019 219
private def s1021 := take f1020
private def f1022 := fork s1021 867
private def s1023 := take f1022
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1024 := wrap s1023 (part s1023 265546463326269280929690092129234106562578577525072211882766588267645759028633021962710582413460922610934135416458117502970550708784748484086630050100855046473518237164797137477875922608464977561813564033513295466918461705371623732994806955462369681122798504550797535335025572398275616700088351787175882775284957715637785542215989757123906301537157686358250129120403695742195477428516981431631158718773928780043077531083259960755531650140150491482400050214641420223557395599695524399674405848177002668083249382853186789129998397889352194726053507449328191270826568809820433943674951538884018753967831504196304576316144850829559485431688037480817555052866632588427265527319718494680558415620163139005835773748111156315509714321026942934077016963364870331777099356755082599066371070129870987464940428534839466184161108108598581866398043284599957390005037692186595093059257527535017129172065298633762073253286097503206847791428118082465575372570619627578533408980348003281333416267663983752799521821207026305034395775542125216614024905252863495910689513606227606533469665337442821674675029558910378703850146331266005500269781068674 (by decide +kernel))
private def f1025 := drop f1022
private def s1026 := take f1025
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1027 := wrap s1026 (part s1026 67235975796699050553635412058076055755740179294828304740298611341448187124339807613018628648011188761013568494136061261141014002389932420147420377170509377813181464326506433090639539129533718765101073536913573355664025342881937347964268193328346551435700723629379759686760515361239738718517731596459280062773697387984951019827796028833239489232061258721887199834552536063942000992144085431629434907659549764407256430005937362436483785238989373607713449743016318891561296665280666602468750914338618551354490633636706391783262471592959944988347251456659360979742892941859268555070948395544234250502454146537959251702002473157957092806327143762629256226371070368699388922179187259107078116020075340495405520214388418312414592891765080426007784855626344147841013432381020092954874545472027728724533652229291213733549276864278692243658432086177882613456978250312578 (by decide +kernel))
private def f1028 := drop f1025
private def s1029 := take f1028
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1030 := wrap s1029 (part s1029 160801398472481617982228759853377174280796746232318932271896198268906267888788324369497207368644420974062935994408699828549371947500622060465425047660882863182674454248806598750748417200802173056923815753290952338636709982362351148990613342340703248386672515509865320388633028496235566945655919286670038995648983112737464975681760918739410369252984605243623176258843276899488253393255919576680710846088637840283699159999704728065103071120181629647720048507636609203219015957325577280099869755744585598460246210433388791575367748648392302921328073005222034695745352102272256424110989336044395532699901098372919470108 (by decide +kernel))
private def f1031 := drop f1028
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1032 := wrap s1021 (divide s1021 867 (by decide +kernel) (step f1022 p1024.property (step f1025 p1027.property (step f1028 p1030.property (endFork f1031 (by decide +kernel))))))
private def f1033 := drop f1020
private def s1034 := take f1033
private def f1035 := fork s1034 677
private def s1036 := take f1035
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1037 := wrap s1036 (part s1036 2653115243141556242160699152579317739362110081081491683041453781594220312458554016821792139778047685590688402233308989078753456358178524791086139934239000448656448764616552398815300794063529128349070917843500282252661345020497152407688551513057412197479748566368561251848755423797437410684162392110783991982602546728534428099069471989907668336068227331085974028458344879679362100337076715867921477340506394714163043941157705908395039998338485647499347095200900919852704333928866323761035510109665034192346298538120297505306789625073102708641562531127746618428841626482376101198358646808373700213321104524609623759739811793165813959020568022467864452463522555546634060261052253626636886879100782512962028641036857727062353948371638149296357011267835432275520800242488074341961350156996586652493285184783883437674868598783634895029473313127446612503193704622642062671488134896905775014794378192796744328165912685807312397586421892917454573341209427939221583905898718115027277289552799321203532166355721617199665987765428227759336985656739615325375847023975885450083 (by decide +kernel))
private def f1038 := drop f1035
private def s1039 := take f1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1040 := wrap s1039 (part s1039 11563585705897187360687034126273501140990207117932583887347735169511281358823532108917343868844900716739110071130584898413294520143818983305001747855836779217517207785600115847676249524836213744610571382116386608868057018352214449042666557621445069716677454477016039217890911023253184783841054009570198600916695294682493704271635111026806452342852937231767019714157015756501464527675041207578555847008923577375416142271332043282933000065185636853425914467282055452768541920572714924398452171985347211795052251453764358318216878967432896075543239587544068777636807938753475857501675493378483556067535020804541788751379138679368330700453223200856950401782492864244123829589554392067295725608593149495309861465953490586065080333 (by decide +kernel))
private def f1041 := drop f1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1042 := wrap s1034 (divide s1034 677 (by decide +kernel) (step f1035 p1037.property (step f1038 p1040.property (endFork f1041 (by decide +kernel)))))
private def f1043 := drop f1033
private def s1044 := take f1043
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1045 := wrap s1044 (part s1044 12637729711462799115347283170515185521010086300402643063187686713506576320562087923512850835590363207607725593796008813507862133852523248845541036184116021829883456885212710001446930533029575996157452899451483905443038082750735112667583437774018848968548305990506259741358971117018592905632860241235627870136636262315383340751146600383473459871619759152128437899274155838727976109053932549243222347785075291393489569756960925171841571552156723118583552098411558578693029777105175289389099547504259307727152801574345690963980214241978679852085312493008519983523817252436153997395507819798025314089388501844620380535384369484892221706795187819991311407012021510046995339281421674939674291996160512954024294507515268728369832494490705198453657579898379663736127233113563386669187247978505548032358364074407532548095562978531937593098468936744236736948175051649659925713601067151883464123444922556441130944188534436190057488265819000929524007311219999648429735411988035978455585442286468303763970124299569032326995024976887135007738904880699906671635854520021485968709514390803226711828677390315750605248148464233721303869599606729677714434370011175119399847196676462333590665105193641788968527176133939045387936274050348244713385687025955823981490598 (by decide +kernel))
private def f1046 := drop f1043
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1047 := wrap s1019 (divide s1019 219 (by decide +kernel) (step f1020 p1032.property (step f1033 p1042.property (step f1043 p1045.property (endFork f1046 (by decide +kernel))))))
private def f1048 := drop f1018
private def s1049 := take f1048
private def f1050 := fork s1049 221
private def s1051 := take f1050
private def f1052 := fork s1051 677
private def s1053 := take f1052
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1054 := wrap s1053 (part s1053 233559547134853163011437966611034936203253139614540099708640332239518137203022245317314017488193062141473846536828325882887383486300815365875061492526803793493017451174572954232878001600490098331630848226108179848306341793590227062959353885130184350490846383929770888772867969357405402930183624088951442581427424873795530193286962734988241311430021437711980725764539081275912190886754132631248947925261570187903868701883054581482163731896907065253519290116209500569977023787041464968926731562809914608263272756182530452706888767209697836508480156215606667611761977545111721525707590933522385168369353684510163978689126989959092339766536907839849840421733798593644049470948387862663889200178262441476044708780330276328506802751361811679292198798913922296627264969542329799633288020737338880519474556092371390426809139229415807608864662338327218639121632598106533942991305725643783341722148585083545456537640283277425774623192030977487129414610625913325269056035508035557027336048862333398317459351355429758700134098920573592876832144345707181175029647934989849767881552501868168566811522 (by decide +kernel))
private def f1055 := drop f1052
private def s1056 := take f1055
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1057 := wrap s1056 (part s1056 488264474065579927606839205648338662063827721953808814561545662419743022672081822988799813027504735780159411716027749304913358898983589728915454221461935891232072478062692119601827119259742219452991632844227136945117279570293870023160857625572416431877883479943207139297705257048033514826950449094964765689597704250836352019516060008962988211204839177846820240339669461375420876763849705673643811263171155429297776889515143138937088620535166266604989801625337890770434780308137174913838674051577957247519143014958519761751338288625727909190287887796098252009381994679416407814167069006023539565267891950089314733910547466577407799505649287737368767866860660151433255973672885959942976194015956767705042957 (by decide +kernel))
private def f1058 := drop f1055
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1059 := wrap s1051 (divide s1051 677 (by decide +kernel) (step f1052 p1054.property (step f1055 p1057.property (endFork f1058 (by decide +kernel)))))
private def f1060 := drop f1050
private def s1061 := take f1060
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1062 := wrap s1061 (part s1061 37783592343599219630526643765868600901521188066625021304605760403586448574282225637362905132869948611555465250204968543628186101156780564892231867299116403695542546777000202374562162589144171971308947740528597128220622826948462182330121166511816492046996598460885368019751799260147123522746018566594481755230162746718742134567936864308157571791735326478176526982947424092829166553302062801710203610452355490044790656880381715577055082040535858338639400033110478454948176050350997524166521013639885403175665838091508767599490600413377977289646857658198482004298418654552932550404293369264986354399952057085200796048479471807181889578791626702890847669947978151105531662087305841081900784260616250878861908998023147948887001789882010627847086696198242237869499957760637697016561036953371371368277994556379872292774120189364196535291982160288466025201345136877100369217544281172886326195530673004438837138521452838338509543705715816737479310435950605343997155779073721443000450271777160184713987169295584212795323966318377511612268491829442850260855206 (by decide +kernel))
private def f1063 := drop f1060
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1064 := wrap s1049 (divide s1049 221 (by decide +kernel) (step f1050 p1059.property (step f1060 p1062.property (endFork f1063 (by decide +kernel)))))
private def f1065 := drop f1048
private def s1066 := take f1065
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1067 := wrap s1066 (part s1066 26104572698782780156281782886109752450955868787491256066672062200541407502704447263137187955015008791047364626835514968563073078711722051707268593978762592077645460804422071623695251502054431625193370563311806924575914897977083648751729298017016417286971212908744645333133565816935730715490623250076146455782390448523508984943857660264259544319280975186764872101184500209662891099249084510429133129857293716834356923885358302998997164020896567941781073537618865567175135387793927586960706408258064565667794913101868322414994555975770910110785602812530446347942075376612267488825295491422770097646006291952013368485241730006857963733391062302450304198150842492146095070958562493041929023058731405424486343494095286134145148167474609150370736523699047950598014768773990404192269258587455805939265092873615181094816992383784601023406218139129218104769421358718415288370459566409040368758657483560840133326585130806157907750529341240920415622404469944369409616261372501352562417741608923583732774496799887052044522287104651571542879057786274004906938540578033076213358217122684862286348001074390382871920881729484914253697881026980290778080242388674193844081760724258920463697148925817233873520899922745257230820890627438393247306336824792701383204243931063997193672059745155338907050976196477915574494 (by decide +kernel))
private def f1068 := drop f1065
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1069 := wrap s1017 (divide s1017 218 (by decide +kernel) (step f1018 p1047.property (step f1048 p1064.property (step f1065 p1067.property (endFork f1068 (by decide +kernel))))))
private def f1070 := drop f1016
private def s1071 := take f1070
private def f1072 := fork s1071 154
private def s1073 := take f1072
private def f1074 := fork s1073 868
private def s1075 := take f1074
private def f1076 := fork s1075 156
private def s1077 := take f1076
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1078 := wrap s1077 (part s1077 6964300605502332360409824526665827594110678323459456471127978517943163436813144714113073156296717003355816463057528740972574734291109209643155152505897793442847262222774853686919538823080152283853267304340282349776921854748332364587594066027731701189649096729730289108625460704110772232897713059225071377349594943143233760494376271253271068501235452732410538219250417372506031537293825107490242202613494411111575677771679366705654109627624863364927423264868161394594292304642880442401211665648280308579700314358799556723561672665727738826940615044525547455472770085923028065384096403694719391589680508077875488920125168251242535981875673491208091759940235843319867150354966838183686620949394043837893427821142706878091083458970536227991596398256465821528552448271649221926048221784392297338117411029507368632089729625246774142265477302834820570058873992941330258497904604188303322825292179217245525885797031692120248519520349551733747692788935370728229020457680842760286160196705804388097537941290546531374783749236773959189618140370554846934213570 (by decide +kernel))
private def f1079 := drop f1076
private def s1080 := take f1079
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1081 := wrap s1080 (part s1080 486500252008911142229172502555600201792119663495540064516397826555838422360107105423401059171689413053664835717348129356386203872595389110421288309787186423914261998194348750631449418939648734521923207932541469367231565076152337199710172300403831448238458769577290019234418797359053702059665908777770479409326759715319807736025743694698834726399120734652672730028647226316075924668157506133485383052408962874599956435133850662106942622976135878156230807260482136079518480835426959538735692982927321108356405212291907984247581336335501275808931692557961896630831784988456251186708472349104323412646526955247560701625412421611804929539800676779395919731862594756137130031032498989956327716841251228682071501921843266277098844343571461783429861 (by decide +kernel))
private def f1082 := drop f1079
private def s1083 := take f1082
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1084 := wrap s1083 (part s1083 64145286041149559128403658950528226772226492859873107635481465345680981830965310528657813007918921647568850148313760770467164125798253821949990468875896141976660422631409329316153116583530354716060141961507445392941824111816316500494712876854735159886733702667504624285914264027920309331895656406337729158544076498882488699308939071185958987969003697725492992849438076094374618587156032021925286296072146886247105727652585999048076107487843847507406515980940788182679439355346133649370969336334293142162663614144625085263748668314274134085415521122431928989744107152814566 (by decide +kernel))
private def f1085 := drop f1082
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1086 := wrap s1075 (divide s1075 156 (by decide +kernel) (step f1076 p1078.property (step f1079 p1081.property (step f1082 p1084.property (endFork f1085 (by decide +kernel))))))
private def f1087 := drop f1074
private def s1088 := take f1087
private def f1089 := fork s1088 12
private def s1090 := take f1089
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1091 := wrap s1090 (part s1090 3184779741076160543161732030542683722997114726253120605275387124189200018249641387194272814896099407956449860469739667814419889624137928268640012326849436841122911232145462628202604866663533193121811578791651566918209484390876885771295227011834863430459429857816779410378166772698917001054514089687346597190460990583136701408026686753383076621478711905623054866095815652373606256715141039947665831899660593962631990435507881339773688558345063921376678651373342879743847664258394523012207648204561486802312983768937957101707024654192979052494508633939173245745985961689584322230047449364446169959045575508796218551996572 (by decide +kernel))
private def f1092 := drop f1089
private def s1093 := take f1092
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1094 := wrap s1093 (part s1093 4550245904227853471465708105254763181815432279927392297467416251377233594240523752723011513220660120938511007127580768740371602635744128633839966464456947399912274513974885844029461513154098255072228992683123871334301449676830215549820511718520825660188379883145264002404997683267542400497479688262290598969566505448884438215808005462698314781601158080560169836988478767121125825783089241810267145077329904333443738677100733209268423369823226100403950280638096903954770046006877544372987820161938439276052986742953617088522997160255679213017489230969887651070694574066238385037332506632052750 (by decide +kernel))
private def f1095 := drop f1092
private def s1096 := take f1095
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1097 := wrap s1096 (part s1096 7022321992628805245930754151567501382374461932639233592532367839594048152238636800244619280391382852210825629645460050676486754755746205405200275964321880145958860791350513308607983486855230355939781506161871866108316736723162540641937035316729383381631834810059695240413446010228419221067873800484941627185442515423567212876528461611200398882772592176558756657272499129537652938389764499930841826880390781029082578469114581947036171528309016607108933486636162810090417858704413508528305687016556532446719914379115515395397613547206208754317593675183742989 (by decide +kernel))
private def f1098 := drop f1095
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1099 := wrap s1088 (divide s1088 12 (by decide +kernel) (step f1089 p1091.property (step f1092 p1094.property (step f1095 p1097.property (endFork f1098 (by decide +kernel))))))
private def f1100 := drop f1087
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1101 := wrap s1073 (divide s1073 868 (by decide +kernel) (step f1074 p1086.property (step f1087 p1099.property (endFork f1100 (by decide +kernel)))))
private def f1102 := drop f1072
private def s1103 := take f1102
private def f1104 := fork s1103 157
private def s1105 := take f1104
private def f1106 := fork s1105 741
private def s1107 := take f1106
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1108 := wrap s1107 (part s1107 40800531412330175041722540167259415886067977841542039686490946000924337812006942600869778097378958600820671617136351463779892536867033797644833535691574707260664271487296434296367315904225439368880422289678426211786669433250931912089935055852575549204060134170227989181787505369080259966426041589966526933034916108419565383651025644391449928798053252248457378632521538337752130694217098906352996388604899632654618969034672830356657859879926159407640330253857277741764878672768537346021164965581461617750972303721490536152306823935306183594509805116794690562293030319710018368206007217498261550824956670744921444058352166047811585754547831458828412240633682634353530980064621961127833763164591534919655247128557139601517125368236363889769953506384052686092533889616133869761402507164397725610294907365354525517030522941283673593202815886422286101861986138317599246623933108482572205504186052555741233401944774137888656692033238808469638923874236746772675578307522 (by decide +kernel))
private def f1109 := drop f1106
private def s1110 := take f1109
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1111 := wrap s1110 (part s1110 177551024402020665578543607748144724119148330055895385475317525264848750172060533679431479090695897337019690686684443500247366362982131724680268741266451923206925510323244707895234084892376663195050714960074678793281850041075885001077775852402782386932629108457470909852352329894504182455009572466977046688376693314198363597073653277777414978273705912335794845698856256840691648938356990331562837340803140015620407557160752600597322550363614389073818022050934242241680255682929296158442510679383883279900091803926945064958351337974023555856706233690658244351576181156593683819414398413568769983287359754344022508159351633074661183499034609910919209911888671737024525 (by decide +kernel))
private def f1112 := drop f1109
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1113 := wrap s1105 (divide s1105 741 (by decide +kernel) (step f1106 p1108.property (step f1109 p1111.property (endFork f1112 (by decide +kernel)))))
private def f1114 := drop f1104
private def s1115 := take f1114
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1116 := wrap s1115 (part s1115 612319147307713728374924749748630585039287301826723289764590335833543173974847376684016137275106931276316152148113148607958177249727063031332993927129208014203306300395968650334702259359978610948367878833302541577429647796328999797369743677855767333366890027935276982758354243664827146589685221948021525310593682352713263083412568770310368057318163452289135467833547319749481114676175929543161602421943548165958604405698013311030721858714381170189564681668293255284624067811760931524180670135254917515325565758369494023978798575897603714669253985049285766356765315673857259995873243738292757058371012224962830426330874440800887927073535620208332862325480495185064599510368584857723423797242803103244742392100494821887837718461418063731176706736780606080997245814912865317386572319956734304267905324921931258139262364041451010599082905443021913619956740772104504098614378906975203746219406038775992274705344674314555087526504934 (by decide +kernel))
private def f1117 := drop f1114
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1118 := wrap s1103 (divide s1103 157 (by decide +kernel) (step f1104 p1113.property (step f1114 p1116.property (endFork f1117 (by decide +kernel)))))
private def f1119 := drop f1102
private def s1120 := take f1119
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1121 := wrap s1120 (part s1120 15994979610784015377642443219766563345417609307145768458512914578286053799988907039917656630145110062723899910412510985402619142266276743747200656717622225155391228192188410048743879322180178680284085013778421728862822364178949313820436680114540036011506709429864945448789539584398678830313121021732710663154519615130145521784966192449558771945959206949648983059687061876452037461872663131651097358219955467577354705253395747459727859855857249781994870436654073883560773262175498516768173653688052516672107647940946558329687814170183828608064303467785708447191484318067343425440128486633615170866575295490717151969546295226696677959143501430995996458931976532541731839988928183282633187529637628318263226399608996937017355717060736907731336506371885330915377374139940167900220623860002721972858379776594524595902111023754037905630108720495408812482833256541460065028010644001874395265847168845438636617742294363834374057531065749917930758782679333358677100266616136197622231690996983831524552487916625018891440551570525152496346776700598060424792817679813377783732869551787180789321329369085369071518990701421822650123827378533580218519846370018117288985492911294169002954258755744125858031517889225507663792995035062589856040150198256671078527180296134478035892689512802983111086134017768938047951564728921459236678398849182 (by decide +kernel))
private def f1122 := drop f1119
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1123 := wrap s1071 (divide s1071 154 (by decide +kernel) (step f1072 p1101.property (step f1102 p1118.property (step f1119 p1121.property (endFork f1122 (by decide +kernel))))))
private def f1124 := drop f1070
private def s1125 := take f1124
private def f1126 := fork s1125 123
private def s1127 := take f1126
private def f1128 := fork s1127 900
private def s1129 := take f1128
private def f1130 := fork s1129 124
private def s1131 := take f1130
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1132 := wrap s1131 (part s1131 71183112551109348696033591180879977108126326554153249236125483154929443374242695420081626149763555234626880165814320338660516248140347375077933767979616532638146415572379384546039247749444124981417769306828245848461108204175104347523417855414688495817005970002705925793059899347022220605516556102910665014857775368472323680828071853821557497571932421621515891520097377739418248448688681196699501407265379630903759420427250514617207828553780448810738386226180810377108653324192288422691012600523415321688399676255142845938501715592733220802654960582040670814394939504525006807546804769704602884360304262870758783646606335172841817941684105225667448506070416615146444174411242765536097853639676487490834474787390536262718148014284479915637246643830095215491781008100162237524499566698376714001347 (by decide +kernel))
private def f1133 := drop f1130
private def s1134 := take f1133
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1135 := wrap s1134 (part s1134 17540045326043213714544957901253629054197340526642191462019111033902744561121374790947036386530879298386050609403162955969380446200352121974283738498755826405190823505016766543214779587371170318587105749444990684403678318783733526520673914203688623440542868183289180698490348754620403708005041304277680436488212908031080293550392756345276032455716405924334955458950090452285896815376903538869097960048198488568943812328328434970170160492432085742304576510803900459715612279829287101099758585867479076898146684107786734884362121086712608404009471285702396376186820622781613903259073394306181729986787347629848068282906665495626832305884329622181936933957961861027250719353525067680826827115571982758523395680146166330880681751268115538180406756562579843193605 (by decide +kernel))
private def f1136 := drop f1133
private def s1137 := take f1136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1138 := wrap s1137 (part s1137 46703233304858874651050814642125894764381510899248788845113145918256135677356688195403266425691815431864015395276451821241022234105844998834157916388776059668828434469780070856077848396567029331564468169839646932011232630516017164180652637988938902797959089036242929687164864249032772306965863058317699547446797028596797470745854116498559351538695175681500296322640660902304239043529104033478635721475346921368902515719213810061564011004750752954344590147875857962625449973676158875198806726208064451160595011086584007131298445259014034296041625829402916022596399084038 (by decide +kernel))
private def f1139 := drop f1136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1140 := wrap s1129 (divide s1129 124 (by decide +kernel) (step f1130 p1132.property (step f1133 p1135.property (step f1136 p1138.property (endFork f1139 (by decide +kernel))))))
private def f1141 := drop f1128
private def s1142 := take f1141
private def f1143 := fork s1142 12
private def s1144 := take f1143
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1145 := wrap s1144 (part s1144 38837439331297638633636445588933344416835798831364632643386093108662006193493057483285033565714742970588077118867425904710839516639237354643494797361594223789061653925055121648969763901078452856672670989188349057867121669592224614687643262779797799245740258424677355164428946091865415593096024259413570377402980115017469031750241332983826925106678231136892226147851899077538351488775843376213464807534150517788017362963974862703279800644052626531920269802716949273068356783561867473509887921740442495118559764919996033376827933556445432492529018794180718293155099556506324316439935808340426545952594044 (by decide +kernel))
private def f1146 := drop f1143
private def s1147 := take f1146
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1148 := wrap s1147 (part s1147 132360741011752085881651728691056002849402254839715759117401190541986600410450962487243582654747128329728318249428563805865673257500644498098530079898198495820140660659415022355870242493187017698343493985579855754253594715826033047031559288121808916920832431365177559165967965786369477093485253875393862621515475944977245799753946668846634845745324820940603076568391709646034053471430227785395010551363998885644504492769493137719975177433077782177260967022145284676098318991988129091850723076289090276125572215690537657938716190297244869813364397427701368297379839211079873395605001429100131123709068751122913482834542175492387567414739964953588091240577560989655054 (by decide +kernel))
private def f1149 := drop f1146
private def s1150 := take f1149
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1151 := wrap s1150 (part s1150 518299958521296267815196575148418525768796960428059108670135920132772815869303162639386259137024423913384222922428526933036142035120962813368452865917256613682482515873429228619506404558447637416503053632601046580345651422684801157633684726262543062965823586827897172353813362896009080634133643569360207187446032098770701601490698204879666843284665284357088445307405836159580438707246802004554299156113678580256244979670817786981324283394095301697656061802676558600213831457937103610291221581849923148477420303696963325510641928414055697720646080594867889168635731105206755341 (by decide +kernel))
private def f1152 := drop f1149
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1153 := wrap s1142 (divide s1142 12 (by decide +kernel) (step f1143 p1145.property (step f1146 p1148.property (step f1149 p1151.property (endFork f1152 (by decide +kernel))))))
private def f1154 := drop f1141
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1155 := wrap s1127 (divide s1127 900 (by decide +kernel) (step f1128 p1140.property (step f1141 p1153.property (endFork f1154 (by decide +kernel)))))
private def f1156 := drop f1126
private def s1157 := take f1156
private def f1158 := fork s1157 125
private def s1159 := take f1158
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1160 := wrap s1159 (part s1159 8548119846917537853945375491653477153118517449140943572856661010638739496666855795042676136446442197421324459763879320409889935598882536140801245695757872742325908257004736484351843684022391488077317655699155843549950643927228201911861065695884871735655395519442983617613350052543518408431935492016574661193617565967463578871891062617227891542674720622739770696328245183959220184556277232619545166234475637091411157352208796386363738879630700535983196642008868134659969504043563289077279610240168679056721449212228708024886860922729264292281865679600073538067811607837352472029403650220617358608843004970836121939566918361336958902229812163135271609285875453332583687440249383086372180239780263136985116931343192520272017866824776944175849095740155568389098881400758324981727629090517692199819781999738975768870848389144406500654505040220732314764046198797018108647141987287974744361224731334291688485903568972872428645352127885187514174083863953962908744140698531482556437595017593525783268470642611801145592267118726333729008025908876992584348392390093859563798882994626432583894249904048269709326751622243316933476085951450391231075247500626868268553159889818798785190913136122368320203154090169331072947446786517205429096305771629998148289020034225633927776335294559232199892478547055092128714588037579358315268987004574362587749151083446648904399854341 (by decide +kernel))
private def f1161 := drop f1158
private def s1162 := take f1161
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1163 := wrap s1162 (part s1162 3109844962925590901730675365491062535864719079151229781431726698453496467008605244386068649932197888149925369843479818313724675090570705063777413493920413140975309847132745191997707261025899910705377303812189502477235216598637593194631725181380728397528753072087905808017863797197275564421137472952527456744862713889624434370235709779737106942368139343137269772330197645661796612091898980255609102189293476086976698214999644898883723249358245205790770940807865483979704331306864486067448277064884776397537407846768744782220455240352308981423713983423803461375151520307009649771654085042429475996824155893769037444019415430350654280487238590015912226394062969571632777505137490113001862858390756137042735779479776744439265139913983616476983493709090341889326417035385942882842393933100275055401812017988507230016058977219515969471267990050910023076355474706980286349625877819659764723362525385620437808161540782441330866024983649071979309574 (by decide +kernel))
private def f1164 := drop f1161
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1165 := wrap s1157 (divide s1157 125 (by decide +kernel) (step f1158 p1160.property (step f1161 p1163.property (endFork f1164 (by decide +kernel)))))
private def f1166 := drop f1156
private def s1167 := take f1166
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1168 := wrap s1167 (part s1167 141001420236196840934783768439634003403871838606418327614124131994860438104087462394817491152104136920862237675290137637714240510979170457136257428745099051923620429197732196658681308593905871782790548640988868059910222523645569402415175295794332325037110973271937558858479790882539730820883986195377568382924613242551576062526597856484340264194792347793930328470556336636886674242063484228668410096603741271725110501884335206961680130578812780173717732485721592499607394600846874322333658135559709585877933899093644172820520918604147768012470126505294082627429834830100937782688209870415925031804576499295572000558401692399565771536217375938748696156960836610565952574555154821249669796757525023821856859639135115055461782251367628275314347355594340749388922668110750846559220991828205762750345702601532425625634701620783600432865291537582650016358224466085990874566106408311909098512418246669451824460771322113465192340467272889787824717904931863972978911128428794201960400275139399339394648946405242558791475071561854 (by decide +kernel))
private def f1169 := drop f1166
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1170 := wrap s1125 (divide s1125 123 (by decide +kernel) (step f1126 p1155.property (step f1156 p1165.property (step f1166 p1168.property (endFork f1169 (by decide +kernel))))))
private def f1171 := drop f1124
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1172 := wrap root3 (divide root3 1 (by decide +kernel) (step f855 p948.property (step f949 p1015.property (step f1016 p1069.property (step f1070 p1123.property (step f1124 p1170.property (endFork f1171 (by decide +kernel))))))))
private theorem tree3 : Closed root3 := p1172.property

private def root4 : State := ⟨8, 32774, triples⟩
private def f1175 := fork root4 188
private def s1176 := take f1175
private def f1177 := fork s1176 4
private def s1178 := take f1177
private def f1179 := fork s1178 714
private def s1180 := take f1179
private def f1181 := fork s1180 5
private def s1182 := take f1181
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1183 := wrap s1182 (part s1182 8804665356231139414349635726323159493748909810448529956191984330153673916042737302442790112103526588644628106076547365906551898289177363867329340566582219495674000820097513029020904590757895653467044248122146466211731535282427450772862081986269417619455973439537461210080990755876993024443458857210653187383623225014220744309830032045160048096652590015777420360118607831882 (by decide +kernel))
private def f1184 := drop f1181
private def s1185 := take f1184
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1186 := wrap s1185 (part s1185 369427160359756607377929898941939593087969429017859708983133409220381965901550665061581923872524118414095864728105684443964055370303307757235532894969512610949871599313133510681783084330014718881564273934987985482802669802393020942576137464611251811485113145225200025603119421757725972268804137089851680745984894677253291860139374893887258965612755296218255894216976291073505966123303068106 (by decide +kernel))
private def f1187 := drop f1184
private def s1188 := take f1187
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1189 := wrap s1188 (part s1188 405040085585558661612789395314835703907537662606965849322453616758299737618124969166791740687307133746358817159002554523989012293807420412394880851327518964627668094770466885123882897519505137618151876137857406693461232987851162384043526710133787167202710484405376902314343966887734091477292293317002 (by decide +kernel))
private def f1190 := drop f1187
private def s1191 := take f1190
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1192 := wrap s1191 (part s1191 96880930543380927161180580655262349106111618785957331428976408167274251409364378690180196081127292735429096013584473446882167218028136080134871435875233089381241441005344341844067592612123697347059809954448852774559548130782176829909696441778024335659086205360403403924515200172054900820173163 (by decide +kernel))
private def f1193 := drop f1190
private def s1194 := take f1193
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1195 := wrap s1194 (part s1194 295118265116137807446419731520564129618915361185799584488235939294783395704157552163635836989164089875326557379586053906125393194991319542375947692485843290 (by decide +kernel))
private def f1196 := drop f1193
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1197 := wrap s1180 (divide s1180 5 (by decide +kernel) (step f1181 p1183.property (step f1184 p1186.property (step f1187 p1189.property (step f1190 p1192.property (step f1193 p1195.property (endFork f1196 (by decide +kernel))))))))
private def f1198 := drop f1179
private def s1199 := take f1198
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1200 := wrap s1199 (part s1199 131481664510071208216587752676411468433531419240824843019357890279603484911327080913786028695722406987913372747411376076843141755301912970410775598997194110526973081794538977788939429028881931313167077944453608440706112539082315598307503331333524772640331211239558743775577062650407244326815304064206820210728745426849545271604279576851630282323171126014620701824707011879665703512858589511765119997161988643600521325142913262864117298188033158364629165604876312278074774905960622378310889898123077395894377333515518436621988655493547490646079740078331354704854788431618941167910271127557577470531648705883351892021315869083485068341117037960657681018045395459296045995723123916400713984351954290490296964770277713326134821997964561613022203307647305857396145277105199742314146622367827339733441418743400371544370970196592794315 (by decide +kernel))
private def f1201 := drop f1198
private def s1202 := take f1201
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1203 := wrap s1202 (part s1202 172848407573231081104218967811388554143182030811519181675838900489199549783453254712520493902639389178073288556243732637519074080832378508211347013316951001950153184376099569555669794781015159255017290496726524141778519051693940880246026727772058786196846161381163265812505719068086887155784561446783851346230662332167283230949274871556479433878221 (by decide +kernel))
private def f1204 := drop f1201
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1205 := wrap s1178 (divide s1178 714 (by decide +kernel) (step f1179 p1197.property (step f1198 p1200.property (step f1201 p1203.property (endFork f1204 (by decide +kernel))))))
private def f1206 := drop f1177
private def s1207 := take f1206
private def f1208 := fork s1207 458
private def s1209 := take f1208
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1210 := wrap s1209 (part s1209 14395544860953214473363640586101906350429705902868863029358973313738389658643444866717738986364027868196718327023216272791165302434335970992473229314990256216942144939165024549524571832524405447873130204285629089239507537598070936512999438993587195284274162458275420157399827889236267221221578091777150007852754171773989497823973235075337472390806383980805013677085644084055464056801092589215741192057471980679723984205807795159001885270268109669062657527338748842754916977628675753577860559832798030040230896807701602954226413937172378486612449110087655058839805092089203816932495924342537207839321606828425609752427657837703929401616519610939578675793723921690037278460990984486649719860331638695814102615427680216755191431605391927925682077396881978611964293740451978902395560370960674710971090760590218123183760448149245684136349494552207750503512654569923819478909826199827757400142928786054115070496454768482578345749846737884334700922330447690408904462082859132452768421297357311539290515424950250297243186479726888028997500275197607946954421386364517072809874216804329109205137915269126 (by decide +kernel))
private def f1211 := drop f1208
private def s1212 := take f1211
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1213 := wrap s1212 (part s1212 635910665793674494662008000219392263563181455161559801580586823377275228007657594966424103197551737138659363411998729115554424545920697090509138275976529485599463867042443171711827112070697696063290799542800571494077534828902836358575820758747335784795487113720924130550253696199321123800362278169600282877495612995822689392971756031830259804911961652684766662409981362281125578813149487175925129347930108213776538417204326795526891353389210207207137679934377856176350334225366332203155886779625320292986448277872571515978715795742548909370276497773478925357353551466308860611001605146027571376563922094812171343864957689525474464652181544585858300952211038656703446452686953247879651577073067385862729665419669116460176866583264640487365067 (by decide +kernel))
private def f1214 := drop f1211
private def s1215 := take f1214
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1216 := wrap s1215 (part s1215 738812647846712083749011737615323382801317113530694303520666660338394638664108770856998893302492476627791472066610662489653972440718054718066128504482651063467606379875844267872880385396147079686396341259809051970465822012470231741207044128069336933736462768526695020150354928259804464768414974520457660186086415866880111054 (by decide +kernel))
private def f1217 := drop f1214
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1218 := wrap s1207 (divide s1207 458 (by decide +kernel) (step f1208 p1210.property (step f1211 p1213.property (step f1214 p1216.property (endFork f1217 (by decide +kernel))))))
private def f1219 := drop f1206
private def s1220 := take f1219
private def f1221 := fork s1220 266
private def s1222 := take f1221
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1223 := wrap s1222 (part s1222 123064486534584933252331778035276261241702025514663888207571344620771181414440264147769963613797107173812865734151232973519793297924987090112360860659217473243827832537975949987565956948595847127906280666420367335059078726066298867919252548987437827691981148863503416114587307935410075593694216815561142501834813044344346917108853532717393620039628375378251693254235591025156732602041413615055706539655704757388783580576112950798807962045035871678019280530930385493828960247875313059344224896612498667049282893988163906836773262046860917547073493097117666795343679357730214344645593475342630801161354107123249153931902737804726037823289815810431306888032693063097493123735062008752089931416036612707890371861050344083431724197661360864378995981996472930299957580244101346251445251501001021426214845992329426959545268284097400456003026014942554053013259672203885470612994173274875942486056396811496172624415439654233490950371025491931388105502818443589400779444846077793355023201649158974460732287146001578280664431636299480977413 (by decide +kernel))
private def f1224 := drop f1221
private def s1225 := take f1224
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1226 := wrap s1225 (part s1225 17245467752175542017658560017179618782312227472402105399965186202048230406528348206899054301090891782468214836631047285797611873667563436945946016765941911132600013966400183147306911758301796281009242558227166598296261666909954424950448290188945323679465697185769689881134441963590860502404785631951963390251875701634733473096875058959202201087808242170774209103185670556914911766923141903430182341932986685204305883523860955032596013877082926220106555648828972719721267228689570542183589748315497243584781 (by decide +kernel))
private def f1227 := drop f1224
private def s1228 := take f1227
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1229 := wrap s1228 (part s1228 647772242471335638177439388686913955218578181830177834919866440504655391607862601934247766768045205981181839741010617397486232841565909775022251651549839788739597870136504978974471073432465511788814 (by decide +kernel))
private def f1230 := drop f1227
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1231 := wrap s1220 (divide s1220 266 (by decide +kernel) (step f1221 p1223.property (step f1224 p1226.property (step f1227 p1229.property (endFork f1230 (by decide +kernel))))))
private def f1232 := drop f1219
private def s1233 := take f1232
private def f1234 := fork s1233 235
private def s1235 := take f1234
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1236 := wrap s1235 (part s1235 2727368594575889231241361979798637103159752458388025036504698871496259898681915782170033016502669145694402813924872159807647012957180680790607824744260147936116388421599113123448748003722955011559935645722643882814190282044015327872880100231736945558642989018887624914122102550490825864193784475519964965924719307438701107362096321603867854269721936380869533423558871874108928083116963081259722027387309800068040229801990028783129578575742902895533019808521881890246246535387231310349156736655513680449623362486394338242035473164007109266335775197974158592358594367195943656072346652207412217568660619660285949390762116919541045640208674723470695476579056371589894663082354740721662077321564794238798859760546792937998393318573550773001134415009851542306782272714600059563865483344707607841184375753945611729590791720148000703676858091715615703058231276713097106240152760856435000816792090102136398215266050896934741803414155191406966956730268933490361999667251236118133128974341 (by decide +kernel))
private def f1237 := drop f1234
private def s1238 := take f1237
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1239 := wrap s1238 (part s1238 125211750508919263876486620372655414396057841174866651762517196306819711492398859415789508306001736149638927929261939007645307617635959770315856796906691243565863411271862460747454648261157387454369462539495630807724106347980795595997338550953522843519909420099855003096110716801618994633137083181668794582942843685275719525925298058841938829755143972574429994371351279969282522091385489154087405059694419833335307348205 (by decide +kernel))
private def f1240 := drop f1237
private def s1241 := take f1240
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1242 := wrap s1241 (part s1241 499073658655059754527994281112255111111665323905999430280597671643532414232737843670859243889869270956615001328304444153490080557733439509279014713037619601156649198 (by decide +kernel))
private def f1243 := drop f1240
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1244 := wrap s1233 (divide s1233 235 (by decide +kernel) (step f1234 p1236.property (step f1237 p1239.property (step f1240 p1242.property (endFork f1243 (by decide +kernel))))))
private def f1245 := drop f1232
private def s1246 := take f1245
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1247 := wrap s1246 (part s1246 1599097376437977424546975524087451509970948014558405529609590990242319827994221630495195477565176043486895494369146174320542425508651298907266340345680703431658272226620159940967365454966136797066482192586582509244507693478053918168107310719042931116759676116550547670256138009355431402831651654177590583591255953088210114806477452057880919202265910942460808797099569581278102199531580951133536880413539900658344696088377923063913190859944924505145126359691214888229108623991289342634634575728579375634392651760652843731058642374369394114708337339903163835262290408857479044346504744981684034605171740473870985404141742155711246671394588458022159912346707071539831244891765321386010369017453736336690292981620573794572854377001327404771744983209366396198867318594561501903965542867091137128878470363859259021744740603563312779763261104509250623816058271982837958530242208895307989000253093403970621577187214438243685268961053926375117549557812316901764159050118714822377541508994120211436628548528204823165429046058875697969414639863874186093550169887873356840554631467748278784559422373142518236011487694902456710906932785528518238103235083281288503143623483315841809558090435729626 (by decide +kernel))
private def f1248 := drop f1245
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1249 := wrap s1176 (divide s1176 4 (by decide +kernel) (step f1177 p1205.property (step f1206 p1218.property (step f1219 p1231.property (step f1232 p1244.property (step f1245 p1247.property (endFork f1248 (by decide +kernel))))))))
private def f1250 := drop f1175
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1251 := wrap root4 (divide root4 188 (by decide +kernel) (step f1175 p1249.property (endFork f1250 (by decide +kernel))))
private theorem tree4 : Closed root4 := p1251.property

private def root5 : State := ⟨8, 536870918, triples⟩
private def f1254 := fork root5 301
private def s1255 := take f1254
private def f1256 := fork s1255 1
private def s1257 := take f1256
private def f1258 := fork s1257 602
private def s1259 := take f1258
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1260 := wrap s1259 (part s1259 23021818624741998052729972470909618097102940238798116736507559257257222189628608484580614879203413718515584826564189760980759334528294184400279416821199913031946468796423649436845100629492461879451998287002902571993697736640266574003049079513687586015393189106639057799847309085551401444525350361563254679635991241995215906409768946440420143901627027548745735224707162001407671002803365423217994935712253587345893491088714845326736434035448164658033556292929916346634155854579192021227395541441047521191384158127258698041468497369872870653822353807792458087271245404038388872007744635457856408085081327826085705196519630941667166403711172250821860002781139593945441285930613046301358357065492984456999642296867087739572390645488649655768889042468911933848599181797072355778962572513349307500415955297610466282087086101858599290417529407855126061884460336899693209346488641379352878361480738043829027407700309285611070316043605880411107329133347463552123178044162796056163753785413455382367936539508246246134387280690107461793982557391210782747504195930583573583417954930651860425041682036519844996065331336352858237496782184678129618125797655513275187101917130594028242944664132754441640996343757578452157636818578583355986622612747993224865906759833429342829186592880173515704920925996534805095587818854503756504444100492319203 (by decide +kernel))
private def f1261 := drop f1258
private def s1262 := take f1261
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1263 := wrap s1262 (part s1262 8840177724458659879164835321842688334689045471677115173194709966362459868469594977424357887996486987778942169919163290784542018656838592100067498494335600478591619657899329192230755858402464024738257353697478932676509458087844288172951677672186472217899401266136267399917383454112496264970850277600100934484015007851056006368156936738206018190692273519527155041077635517582063389547979151020854612688365644652232711563004201418848207239588556514370288815656909588250853240843487163443311632714522197122680597079273385459085135976468183560796938098940478661232598626694441479801241581266456692061462344161585353557794122329415167954300323026952301183742695988334217954791939404048610439490576660914817974218207095931828967194965294907530560843086960854020503275567647137207755788840662464165376737463799140020775992518019111395194904848416711260 (by decide +kernel))
private def f1264 := drop f1261
private def s1265 := take f1264
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1266 := wrap s1265 (part s1265 558503326778283880588511936693630510159580199144916344132570154333986683481004193411524346044627889075447224689975646006808089658504664680159611600233511656220747224250952876020566066749869566712907916213715198901139932552452899214891189091529902927280239392315242590509202731260010804394547503948501409698248933374995037 (by decide +kernel))
private def f1267 := drop f1264
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1268 := wrap s1257 (divide s1257 602 (by decide +kernel) (step f1258 p1260.property (step f1261 p1263.property (step f1264 p1266.property (endFork f1267 (by decide +kernel))))))
private def f1269 := drop f1256
private def s1270 := take f1269
private def f1271 := fork s1270 346
private def s1272 := take f1271
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1273 := wrap s1272 (part s1272 609287590604960465351990816223445197612518257769844238960045599805712896630761726597575078209452339895451454880516568383674018049426581764944341533672284612729427969826226536562883408662202981753737999526796318576919836445182314641087522848720060551787757624067247329782470005329686370396751022013172051087336067538008831396902748492842358676506188754549894503451391434649981730849200551609303336981079079635062361965755711456092166791379458778610304771612480000500093385460541645240125323506911951717676570644017098072031161896296862975422972280349341071028405672965718705611437257586039371203585784911254918229050977641183583225480077550867560757688686980088253147699041700007920606524907135515686473785393595558677855456427369326115398126366839826204180398148847406218520058741656812459097464362432857792205164013826108655328658006866247566250542811904617722309674240968627051496772656559740184986370450857864094946877061543074226741048258950296449034734936037243512207314982963451455193210391501773029613636339299627196459607516487860226992192688191430900861275492743741538098807773531 (by decide +kernel))
private def f1274 := drop f1271
private def s1275 := take f1274
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1276 := wrap s1275 (part s1275 140774491269305890774358582133995730154464897529531164922015265408855751990177497132929236735464355511851755258484279651893142900391999078881868979146393406202611250904564567321403902560039712849387587709011434722753620813021419322348519215142927938453365150818813933917916301051590630528109576351076758573803769313254322881023356563109404236142067297084329893440791086797767689776385283406847819102503449976131849103770742321363020610597894258546522353362621283423881885207273392317338489482719660920888957279520866026034737065430500400793290054358088624143311486951383550567047378827648172965965985902838232352790960589729170574844778850299658736884799178181985082901375758042149059982783122040084246067761092908184352579829112316252 (by decide +kernel))
private def f1277 := drop f1274
private def s1278 := take f1277
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1279 := wrap s1278 (part s1278 20506170313092433425656025113831366414424244191383488141258509786825251866417695761723196322665147338140707846004882901820574142160072661709930086447692319785177325633260178799319411474804764432452173003825858487730246402089451186751134264868590402090137406729706604860963289527472752589499851568791420973406 (by decide +kernel))
private def f1280 := drop f1277
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1281 := wrap s1270 (divide s1270 346 (by decide +kernel) (step f1271 p1273.property (step f1274 p1276.property (step f1277 p1279.property (endFork f1280 (by decide +kernel))))))
private def f1282 := drop f1269
private def s1283 := take f1282
private def f1284 := fork s1283 218
private def s1285 := take f1284
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1286 := wrap s1285 (part s1285 7801325165221745703938873160591730540691232446097721298733271153433843016976748939716682096364760688418852150231220583878224000513174641239527051911361164379701554411269052759861979283091951997108198979675422453069815998481456153687521558025675021545510232898377483818190052050226252057974009466764717969947429856738077494195564342841934840152245506153258132387087439513858944621849646408353075524572564611862835110190974466889809469384848628038920300544112438300682196141427342890190604773914607143442873115475430619324271508720264738007155255026647137790452714762933567207731918566573594398230856957611588392032516178853615760736030240744093900376853665015752873867946618750917845501775089112757256738670137561317561169980279912683089282430638983319858239790823286566675144254388164488772996333680339853436136308913079055349370097773253683185577675613002703947203760553293715675 (by decide +kernel))
private def f1287 := drop f1284
private def s1288 := take f1287
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1289 := wrap s1288 (part s1288 1183509588655014250339392458960806853612309706054824882219938315514282659204638445384745169885899770115604731709837765704143772797945524984968553415570142414001626707759275931337694829210140128333308319720867808759642384322255818769605739238418991501522942250369808956589383659028894804044581784886565453809585224687393926259140866985967169971560669013266276281458117121701570446697134625815968059593491397048204001959337229650430230075825070107962294993952919768388517150289852938352216267730343762120206321646364812040787463447902225078233423227101 (by decide +kernel))
private def f1290 := drop f1287
private def s1291 := take f1290
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1292 := wrap s1291 (part s1291 1326637161387201531105743911097542123634635899076272691927954877026977622507825367545048796927170847928733527822663811940822256855876086182425702138995019838908920591785118852265315578823472008915661022 (by decide +kernel))
private def f1293 := drop f1290
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1294 := wrap s1283 (divide s1283 218 (by decide +kernel) (step f1284 p1286.property (step f1287 p1289.property (step f1290 p1292.property (endFork f1293 (by decide +kernel))))))
private def f1295 := drop f1282
private def s1296 := take f1295
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1297 := wrap s1296 (part s1296 49011228013406599256311283316489627725231677252870650411195205112601460058349991175056782257627785140550101005862475762498405760637411939943801652271210462867772728027572191487475209297598658857700386442984488094468372884360822457252142678467935311454704707581553825108803175257673252418390408181474456107526442771272566623318462298282907745935150628659387975252071895075510239194395492305679356297047295494839922977642457918013868237353037807365124452510828427918603393500168914671279199992644359588557375667707247151835736883298053631441842212210518192668751781762748829346274316099372113354467908919479329401051028726104999981365838148451782793105713198219714958800649867219531216442882551563528167001665774574181200978820144912797384535212766319315524803989239315454146400556455324659436038641627131377238374031815491294314127977348849242039998610071732449256764748394794512800575294787852074156013453656199261610455730631899831527623358085297654815641961413106874724785223117777749948455678711848675809646658263580688295101308086898438119294896552292826316336584330031531847704761265011836944573848056587056987008969611090327898394626308154510003791663807301208357723192820024590759231318846276210869159617172654799476216338110779230584989777419373752668044836010859549594753818593875235375046631550022748936079199639558136441089439587847679750540449489050 (by decide +kernel))
private def f1298 := drop f1295
private def s1299 := take f1298
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1300 := wrap s1299 (part s1299 913944134266192024091757421933039126902865557300939275047041489323467756509654984590023776347459889248699821787823591366845795606221189338905401009977499870561479433346022344095654068125128645497695932762389815143037961685368981017396721059792108001833790069522598675118467859417519580110393539665898720767337360193604254526836847014020379707707771480327753793162940343554336713491632065242873175556258297008070991750347207911897376623494229217673001194477871778260313537346408679139042256461373851734963169531127087294962863072486390193294696914449030442819017098013240088666746840832439900671421147368045152866500350866371938169138604451078601779038921599311009233126096041597902173102858828036288413961895399057129328340228507544073358467102800938675540137359348462506693379309674340316509022729729741202661335669400622549165878958786252761018659960037415655010130478497322568215416218899994103890720834276415436759853014815043578205801864808848919605146933592542615451547123103023130946058106963662325117107058773270253776102075329806191099734907309401951433419349496445955338302141848547518875326275791634215247716522803617829313222902189742705462444945173225177232336157323894373496230766231525531771 (by decide +kernel))
private def f1301 := drop f1298
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1302 := wrap s1255 (divide s1255 1 (by decide +kernel) (step f1256 p1268.property (step f1269 p1281.property (step f1282 p1294.property (step f1295 p1297.property (step f1298 p1300.property (endFork f1301 (by decide +kernel))))))))
private def f1303 := drop f1254
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1304 := wrap root5 (divide root5 301 (by decide +kernel) (step f1254 p1302.property (endFork f1303 (by decide +kernel))))
private theorem tree5 : Closed root5 := p1304.property

private def root6 : State := ⟨8, 1152921504606846982, triples⟩
private def f1307 := fork root6 550
private def s1308 := take f1307
private def f1309 := fork s1308 2
private def s1310 := take f1309
private def f1311 := fork s1310 619
private def s1312 := take f1311
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1313 := wrap s1312 (part s1312 863878448426990176247228476796124850666282160344574801638287635258070378154629450529322233849737461973280871595924463779155731350449041607336246311963285612778067161497564527070085620585816729657492035669639006472259332048587376991555180201847301631376550420744734474325094125609700713323424789469454885681780960248664435579289238365531761641351742740085401329291326018245434902519440623027957815020639035727663617318560844092891569252061142795123546071929877778387738744213408517824364150851811240765469632763233213233252001372396479368964283318413428217660991882064562499339520808994703971367773374445079479830214861812082374960547579395934407850695023501842934690126938095243388052536368223896079142412087941032726735139261446537511286230712145539182485330206765806251145270100266441710065373064026294139680104457085871915656796285187703281889761118676855474379861485455061672441275676486997279032921503198605328937486001415768190259120660008618600982293635132077478973834515053150438234507653035654627299684690157271483726221233307242808802718232595806159739376009775109745642771543648081341140746118433859317209930998710120240968845039525857406811651600729077620893006466560460080353748655997800946770897791821572668683935416743233972542650848375519584707307279484675479328344288399126124775861589724604044431363 (by decide +kernel))
private def f1314 := drop f1311
private def s1315 := take f1314
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1316 := wrap s1315 (part s1315 180377832964499924719916193320295493341076902689680310745339038250439609512801774304616751153706164161352519799980058682928637548399329432438259248439981044404619108404727375794111303032017283785632000421836725886906117224213987590401842407265641507273050131300155248643146985145327603124169525538722247169195278315582880814749148678474131258952551452534339500928421632107851127366859175418877284300370831924348976883591494348707402308508789232218859063308599088422821600810124217931750677059577640644080472219886067199994756687303144252776138378241245187987127863904795110190444521392503598384974987214945443227121152697802313197673114638728599160283832459570951816619141116745943562226733791251198107668353849326456645788023045799310177904366959478338272542752383913271820121529510110913549540240102840300990430630600805539519250643765682732276782746698888704349606684522898769361402372716 (by decide +kernel))
private def f1317 := drop f1314
private def s1318 := take f1317
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1319 := wrap s1318 (part s1318 373885632529616694421796335218427151623998108480871422757668324563808525232075452089061800047260169688340067538908879815882405926450802055071337160430822285632453249307182122935160830678141845584062005660278934231929896475301771971828071469287414025687306058906000836658932244141348104088530065699617957703801519660027377715745962567497061631813502253784963049980572642946566678067178179387711534667759227409357179024871462421462931250689142729325 (by decide +kernel))
private def f1320 := drop f1317
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1321 := wrap s1310 (divide s1310 619 (by decide +kernel) (step f1311 p1313.property (step f1314 p1316.property (step f1317 p1319.property (endFork f1320 (by decide +kernel))))))
private def f1322 := drop f1309
private def s1323 := take f1322
private def f1324 := fork s1323 363
private def s1325 := take f1324
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1326 := wrap s1325 (part s1325 16268267398484501373974292720615443183860530728538924336604841244477381534166833203131151212702832551560113897292629185184237246915265827988640027795865595852729178595436017305304608205576829655977940354962297978548482565713038378830269116834909904783755662173856068411909571273141398574634529689153920849833246197839179022593084208050571143907818394531703277830610307652664437103370051900842154064544009148907405829518779721342928532002658743345545487340642506256806019763184143490126892031413405999233257692455532374848657635234747070677651302282822651082174287104164626243268366905909861153047973119645684199911766223823214702739055202998424265516503534208434703094894528096582591088101999621155337682056470793254219005368195317907522898501254730734500518468301093632521650269893726181786001287383107727063859364042007450427084089851186871412211001376490305428290993177180944149244128630419810562985433410544321727950312919101845433715142933611280762057767976008900285079223682666589796722858511394320819915483084017594707837758224077888335076549806796525465321112454313401644016742516198742890400729430999930169356639759560489540608415278013812407847803567090879484630209186528289547403762995642423413244761708349243337995154326150802980167502859508729106667209022034504762905518344906922376496147797934100078172534907968770398727984568357440320220853639190 (by decide +kernel))
private def f1327 := drop f1324
private def s1328 := take f1327
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1329 := wrap s1328 (part s1328 6598646916601384767332299519035085497934036578987365515269828821314298896942666284950316527002934531906241255449765976088546096577885944850588416918723272314832471728430217404397390506750382750748036239016853024643684642778601580820476628258901166170210997741309539195888978788162438421372175644832238260486388155190790220748713652007897904119935187796540066269192317176053201924783051254991418348191363023514793373033723632618910519664369695695093338185370004700906029319150254704068886857614331241577649433174176990270098043066620663924933361625706875022186895995371506417273256102704713944763719850591259278598002921007425348843496075070112120742252 (by decide +kernel))
private def f1330 := drop f1327
private def s1331 := take f1330
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1332 := wrap s1331 (part s1331 3908040743542491293170386362429766735995154013737345848518234538134504487598948908130261645121552772847635476313326031245826090555729116381324964385230797148189594322176525448196684125807085467857329422323843333571258429890881447833966 (by decide +kernel))
private def f1333 := drop f1330
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1334 := wrap s1323 (divide s1323 363 (by decide +kernel) (step f1324 p1326.property (step f1327 p1329.property (step f1330 p1332.property (endFork f1333 (by decide +kernel))))))
private def f1335 := drop f1322
private def s1336 := take f1335
private def f1337 := fork s1336 235
private def s1338 := take f1337
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1339 := wrap s1338 (part s1338 41055295956057856563520188827080958417124332508264065230526591479756520647684320114892410522852736736453300372500966480993803561179255851784110098710774053246766029686852162785641164642156279440016657788325605793692583135360678553216310627244005584828894679651176973529984419917904808838247236774406059157274267775352730263126418346684382980467973493713969062528121698416293682994519369168060406866750319783076517917910675913452192005373393289854273423132507695691326062711280486621322515903936880469774020553853512732218156152446313522059740475083536740890456472398285878558485842869551707273898623826373860226414633593074980663430504995785231899445007365540407109664198880738603894834910861843188779839742621439643979033334211279612952344754332686547047429196115382885245911534440795181592963090722990818848081137738423883591541409438767318237414103513715876520634925439096689513565275040994034019799695366015260743342472882168693485781304167478345066626411810870362736799834735856515042877276718837218206712849191148475360917213189 (by decide +kernel))
private def f1340 := drop f1337
private def s1341 := take f1340
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1342 := wrap s1341 (part s1341 1375159482552693135463742980108879707970678169347540426205821313032953760538505487904661500289243326392777760454378852388835528679716945245342696629397416191754365003055673049412952728429573743472978890465396204318574828742692642546872108511864237148082190450216293902145414632096253213611903661559207899886862111660570117936903920541274005517330921097414585034858465301603909896286833577545774163014631791121496325725555333748754013398921191332892682477 (by decide +kernel))
private def f1343 := drop f1340
private def s1344 := take f1343
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1345 := wrap s1344 (part s1344 12625287606134908621651421167435377237253447413236326467310390299936589378016724183649071366024972429287584617067243525235829934964380090786720275688722916283924595057341108827755608307488559500733543848128750 (by decide +kernel))
private def f1346 := drop f1343
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1347 := wrap s1336 (divide s1336 235 (by decide +kernel) (step f1337 p1339.property (step f1340 p1342.property (step f1343 p1345.property (endFork f1346 (by decide +kernel))))))
private def f1348 := drop f1335
private def s1349 := take f1348
private def f1350 := fork s1349 172
private def s1351 := take f1350
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1352 := wrap s1351 (part s1351 22424604066368346267435907898110914883224517049769432123721644702696819346397377097958149848548103992686199302678257283187235414258873342649827857491908107062085888255652211340310759948968584800517285028393355087701144511173108937411245793587474990386306581252645337839571227314975178722116335078982989182924893904715906979562974987456845212882002694789500986491529412108377229223143870921324063318616988679567175596563329305981485263283679359100662989736483654062259527191049159024321098220812955045404896447091652432239036259690423218278768422407408652621417695923142017093338849663417953764895348842704046665448805551013273392549836325862439306441602863336339730109444942465537842873723346349874602792088650210417313733009248961976378187368281048092374145590475484723866274678199218660025733507813617266019929194401541190282145685130818498507721197798126212653179724330509065313743874212509154820530294044772040285984280928110535240032198803478017038367212804108603396 (by decide +kernel))
private def f1353 := drop f1350
private def s1354 := take f1353
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1355 := wrap s1354 (part s1354 11080453312959501878883915621363253977696082406889662053267626225041747700365410182039579455880638342935240379752755184934999108952273371358154643770574032328900875027815074022707285085740848304588276584285164912091608315693128610412934648671891335512832928413662249873232783798128550227860334335204062729766961095689948096098012912530750184419864340668251205914765485 (by decide +kernel))
private def f1356 := drop f1353
private def s1357 := take f1356
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1358 := wrap s1357 (part s1357 2319571602684370460049516066206495167078166777126124601884980571382391395815827920303402242228210244738049758264539122989977732010674087926172177843483050692649556029614 (by decide +kernel))
private def f1359 := drop f1356
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1360 := wrap s1349 (divide s1349 172 (by decide +kernel) (step f1350 p1352.property (step f1353 p1355.property (step f1356 p1358.property (endFork f1359 (by decide +kernel))))))
private def f1361 := drop f1348
private def s1362 := take f1361
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1363 := wrap s1362 (part s1362 100063987584579442615872754306857355856997737160050529187576243347170795643449555377005613293354092661812960590166677923502513049671706219865063813429279688945702443650952994758981588669054814053686906036893099850017321940319379001384630250255472257542142890073395804040561630103250866762681587160357440905653397480382609770451791473957461240753245856317745214012613642093539306395329440646917636109324096139124264581206878774178539908119895184451531048099480326017356207600119091641064151281108181080517306662028037702237055351384611355965665700547058993245128795666578653185714071859359474741143879247569952662100697440203710561404925547657684448183903479778567740578689825383169997819623965757968706601437859006202335025950967405853608800395042947300248696218785854951286666095883063863971000499805040124663377489995011510805230587306032087223241429880640825431192764298390564470915363552487649112068529116324200127695002894828343131191557325502313602464121424873806978725471170916061261766671360229843212877548634685156023876444889712552866066534582896625477237291531991162064443729466574233120885547385528932253250999792991257224168867897935217407989037957429435290642002794258633429622726779 (by decide +kernel))
private def f1364 := drop f1361
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1365 := wrap s1308 (divide s1308 2 (by decide +kernel) (step f1309 p1321.property (step f1322 p1334.property (step f1335 p1347.property (step f1348 p1360.property (step f1361 p1363.property (endFork f1364 (by decide +kernel))))))))
private def f1366 := drop f1307
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private def p1367 := wrap root6 (divide root6 550 (by decide +kernel) (step f1307 p1365.property (endFork f1366 (by decide +kernel))))
private theorem tree6 : Closed root6 := p1367.property


lemma start (h : Good C) (sub : D ⊆ C) (size : C.card ≤ 11)
    (pool : ∀ v ∈ C, v ∉ D → triples.testBit v = true)
    (done : Closed ⟨n,A,triples⟩) (budget : 11 ≤ D.card + n) (lim : A < 2^128)
    (rep : ∀ v : Fin 128, A.testBit v.val = true ↔ v.val ∈ D) : False := by
  refine done C D ⟨h,sub,?_,size.trans budget,pool⟩
  intro v
  by_cases small : v < 128
  · exact rep ⟨v,small⟩
  · have nv : v ∉ D := fun hv => small (h.bound _ (sub hv))
    have hl : A < 2^v := lim.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt hl,nv]

end Cover25

open Cover25

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4
  intro V L Z G _ F ind _ meet dom tri _ ha edges mini S pos low m sumEq _ _ lo _
  apply encode25 tri
  by_contra miss
  have uq := uniq25 (G := G) tri ha ind
  have size : (∑ j, (S j).card) ≤ 30 := by omega
  obtain ⟨p,shape⟩ := shape25 S pos low size uq
  let c := fun j => Nat.ofBits (fun a : Fin 7 => decide (p a ∈ S j))
  let C := univ.image c
  let E := (univ.filter (fun j => (S j).card ≠ 3)).image c
  obtain ⟨spec,pair,near⟩ := convert25 (G := G) meet dom tri miss p
  have sub : E ⊆ C := image_subset_image (filter_subset _ _)
  have bound : ∀ v ∈ C, v < 128 := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (spec j).1
  have no : C ≠ {1,2,15,19,28,35,44,67,76,112} := by
    refine finish25 (G := G) ind dom tri mini uq p c ?_
    intro j a
    unfold c
    rw [Nat.testBit_ofBits, dif_pos a.isLt, decide_eq_true_eq]
  have good : Good C := ⟨bound,no,pair,near⟩
  have pool : ∀ v ∈ C, v ∉ E → triples.testBit v = true := by
    intro v hv ne
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    rw [tri_bit _ (spec j).1, (spec j).2]
    by_contra hn
    exact ne (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hn⟩,rfl⟩)
  have cap : C.card ≤ 11 := card_image_le.trans (by simp)
  have finish {k u : ℕ} := @start C E u k good sub cap pool
  change E = {3,12,48} ∨ E = {1,3} ∨ E = {4,3} ∨ E = {1,2} ∨ E = {1,2,15} ∨
    E = {1,2,29} ∨ E = {1,2,60} at shape
  rcases shape with h | h | h | h | h | h | h
  · rw [h] at finish
    exact finish tree0 (by decide) (by decide) (by decide +kernel)
  · rw [h] at finish
    exact finish tree1 (by decide) (by decide) (by decide +kernel)
  · rw [h] at finish
    exact finish tree2 (by decide) (by decide) (by decide +kernel)
  · rw [h] at finish
    exact finish tree3 (by decide) (by decide) (by decide +kernel)
  · rw [h] at finish
    exact finish tree4 (by decide) (by decide) (by decide +kernel)
  · rw [h] at finish
    exact finish tree5 (by decide) (by decide) (by decide +kernel)
  · rw [h] at finish
    exact finish tree6 (by decide) (by decide) (by decide +kernel)
