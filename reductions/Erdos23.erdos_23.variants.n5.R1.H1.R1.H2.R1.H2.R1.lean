import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/219799
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

/- Transport the bad induced graph to Fin 23, then extend it up to
   saturation or the edge cap. From this point on the edge counts are
   unordered. A cut with two prescribed independent sets, a one-vertex
   flip and an endpoint-weight sum exclude large independent sets.
   When the endpoint degrees add to 19 the four remaining vertices
   force two incompatible cuts. Thus every edge has degree sum at
   most 18. Repeating the weight sum for an independent set of size
   eleven gives a stronger edge cap and hence saturation in that case.
   The four cases are alpha = 11, alpha = 10, and alpha at most 9
   split according to whether the largest degree is 8 or 9. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj],
    F.CliqueFree 3 →
    88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 94 →
    ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y)) →
    (∀ x, F.degree x ≤ 11) →
    (∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) →
      I.card ≤ 11 ∧ (∑ x ∈ I, F.degree x) + 20 ≤ F.edgeFinset.card) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, (F.neighborFinset x ∩ X).card) / 2 +
        (∑ x ∈ Y, (F.neighborFinset x ∩ Y).card) / 2 +
        ∑ x ∈ (X ∪ Y)ᶜ, F.degree x / 2) →
    ∀ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) → A.card = 11 →
      ((∀ z, F.degree z < 11) ∨ ∃ v, A = F.neighborFinset v) →
      (∀ z ∈ Aᶜ, 1 ≤ (F.neighborFinset z ∩ A).card) →
      False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj],
    F.CliqueFree 3 →
    88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 99 →
    (F.edgeFinset.card = 99 ∨ ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y))) →
    (∀ x, F.degree x ≤ 10) →
    (∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, F.degree x) + 20 ≤ F.edgeFinset.card) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, (F.neighborFinset x ∩ X).card) / 2 +
        (∑ x ∈ Y, (F.neighborFinset x ∩ Y).card) / 2 +
        ∑ x ∈ (X ∪ Y)ᶜ, F.degree x / 2) →
    ∀ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) → A.card = 10 →
      ((∀ z, F.degree z < 10) ∨ ∃ v, A = F.neighborFinset v) →
      (∀ z ∈ Aᶜ, 1 ≤ (F.neighborFinset z ∩ A).card) →
      False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj],
    F.CliqueFree 3 →
    88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 92 →
    ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y)) →
    (∀ x, F.degree x ≤ 8) →
    (∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) →
      I.card ≤ 9 ∧ (∑ x ∈ I, F.degree x) + 20 ≤ F.edgeFinset.card) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, (F.neighborFinset x ∩ X).card) / 2 +
        (∑ x ∈ Y, (F.neighborFinset x ∩ Y).card) / 2 +
        ∑ x ∈ (X ∪ Y)ᶜ, F.degree x / 2) →
    ∀ v, F.degree v = 8 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj],
    F.CliqueFree 3 →
    88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 99 →
    (F.edgeFinset.card = 99 ∨ ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y))) →
    (∀ x, F.degree x ≤ 9) →
    (∀ x y, F.Adj x y → F.degree x + F.degree y ≤ 18) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) →
      I.card ≤ 9 ∧ (∑ x ∈ I, F.degree x) + 20 ≤ F.edgeFinset.card) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, (F.neighborFinset x ∩ X).card) / 2 +
        (∑ x ∈ Y, (F.neighborFinset x ∩ Y).card) / 2 +
        ∑ x ∈ (X ∪ Y)ᶜ, F.degree x / 2) →
    ∀ v, F.degree v = 9 → False

lemma total_twice (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] :
    (∑ x, ∑ y, if F.Adj x y then (1 : ℕ) else 0) = 2 * F.edgeFinset.card := by
  rw [← F.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← F.card_neighborFinset_eq_degree, ← card_filter]
  congr 1
  ext y
  simp

lemma high_degree (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (h : 88 ≤ F.edgeFinset.card) : ∃ v, 8 ≤ F.degree v := by
  by_contra! hsmall
  have b : ∑ v, F.degree v ≤ ∑ _v : Fin 23, 7 :=
    sum_le_sum fun v _ => Nat.le_of_lt_succ (hsmall v)
  rw [F.sum_degrees_eq_twice_card_edges] at b
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at b
  omega

lemma reindex (U : Finset (Fin 25)) (e : Fin 23 ≃ ↥U) (w : Fin 25 → Fin 25 → ℕ) :
    (∑ u ∈ U, ∑ v ∈ U, w u v) = ∑ i, ∑ j, w (e i) (e j) := by
  have one (f : Fin 25 → ℕ) : ∑ u ∈ U, f u = ∑ i, f (e i) := by
    exact (sum_attach U f).symm.trans (e.sum_comp fun u : ↥U => f u).symm
  rw [one]
  exact sum_congr rfl fun i _ => one _

/- Pull a failed instance back along the equivalence with its 23 vertices.
   The color on the two omitted vertices can be arbitrary. -/
lemma on_order (G : SimpleGraph (Fin 25)) [dg : DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (U : Finset (Fin 25)) (size : U.card = 23)
    (lo : 174 < ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0)
    (hi : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0) ≤ 198)
    (bad : ∀ c : Fin 25 → Bool,
      38 < ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then (1 : ℕ) else 0) :
    ∃ (F : SimpleGraph (Fin 23)) (_ : DecidableRel F.Adj),
      F.CliqueFree 3 ∧ 88 ≤ F.edgeFinset.card ∧ F.edgeFinset.card ≤ 99 ∧
      ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if F.Adj u v ∧ c u = c v then (1 : ℕ) else 0 := by
  let e := (equivFinOfCardEq size).symm
  let f : Fin 23 → Fin 25 := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let F := SimpleGraph.comap f G
  let decF : DecidableRel F.Adj := fun i j => dg (f i) (f j)
  have count : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0)
      = 2 * F.edgeFinset.card :=
    (reindex U e (fun u v => if G.Adj u v then (1 : ℕ) else 0)).trans (total_twice F)
  refine ⟨F, inferInstance, ?_, by omega, by omega, ?_⟩
  · intro s hs
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp hs
    exact tf {f i,f j,f k} (is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩)
  · intro c
    let d (u : Fin 25) := c (Function.invFun f u)
    have h := bad d
    rw [reindex U e] at h
    change 38 < ∑ i, ∑ j, if G.Adj (f i) (f j) ∧ d (f i) = d (f j) then (1 : ℕ) else 0 at h
    have ids (i) : d (f i) = c i := congrArg c (Function.leftInverse_invFun inj i)
    simp only [ids] at h
    exact h

lemma can_extend (F : SimpleGraph (Fin 23))
    (tf : F.CliqueFree 3) (x y : Fin 23)
    (miss : ¬ ∃ z, F.Adj x z ∧ F.Adj y z) :
    (F ⊔ edge x y).CliqueFree 3 := by
  intro t ht
  have hx := tf.mem_of_sup_edge_isNClique ht
  have hy : y ∈ t := tf.mem_of_sup_edge_isNClique
    (show (F ⊔ edge y x).IsNClique 3 t by rw [edge_comm y x]; exact ht)
  have ex : ¬ t ⊆ {x,y} := by
    intro h
    have le := card_le_card h
    rw [ht.2] at le
    have cp : ({x,y} : Finset (Fin 23)).card ≤ 2 := by
      exact (card_insert_le x {y}).trans (by simp)
    omega
  obtain ⟨z,hz,hout⟩ := not_subset.mp ex
  simp only [mem_insert, mem_singleton, not_or] at hout
  have get (a : Fin 23) (ha : a ∈ t) (az : z ≠ a) : F.Adj a z := by
    rcases (sup_adj _ _ _ _).mp (ht.1 ha hz az.symm) with h | h
    · exact h
    rcases ((edge_adj x y a z).mp h).1 with h | h
    · exact (hout.2 h.2).elim
    · exact (hout.1 h.2).elim
  exact miss ⟨z,get x hx hout.1,get y hy hout.2⟩

/- Adding an edge never decreases the number of uncut edges of a fixed
   coloring. Stop at 99 even if the resulting graph is still not maximal. -/
lemma saturate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (lo : 88 ≤ F.edgeFinset.card) (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if F.Adj u v ∧ c u = c v then (1 : ℕ) else 0)
    (n : ℕ) (fuel : 99 ≤ F.edgeFinset.card + n) :
    ∃ (H : SimpleGraph (Fin 23)) (_ : DecidableRel H.Adj),
      H.CliqueFree 3 ∧ 88 ≤ H.edgeFinset.card ∧ H.edgeFinset.card ≤ 99 ∧
      (H.edgeFinset.card = 99 ∨ (∀ x y, x ≠ y → ¬ H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z)) ∧
      ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0 := by
  induction n generalizing F with
  | zero => exact ⟨F, inferInstance, tf, lo, hi, Or.inl (by omega), bad⟩
  | succ n ih =>
    by_cases h : F.edgeFinset.card = 99 ∨ (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    · exact ⟨F, inferInstance, tf, lo, hi, h, bad⟩
    obtain ⟨lt,miss⟩ := not_or.mp h
    obtain ⟨x,miss⟩ := not_forall.mp miss
    obtain ⟨y,miss⟩ := not_forall.mp miss
    obtain ⟨ne,miss⟩ := Classical.not_imp.mp miss
    obtain ⟨notA,none⟩ := Classical.not_imp.mp miss
    have count (H : SimpleGraph (Fin 23)) [DecidableRel H.Adj] (he : H = F ⊔ edge x y) :
        H.edgeFinset.card = F.edgeFinset.card + 1 := by
      subst H
      have fixed (i j : Fintype ↥(F ⊔ edge x y).edgeSet) :
          @edgeFinset _ (F ⊔ edge x y) i = @edgeFinset _ (F ⊔ edge x y) j :=
        congrArg (@edgeFinset _ (F ⊔ edge x y)) (Subsingleton.elim i j)
      exact (congrArg card (fixed _ _)).trans (F.card_edgeFinset_sup_edge notA ne)
    have grow := count (F ⊔ edge x y) rfl
    refine ih (F ⊔ edge x y) (can_extend F tf x y none)
      (by omega) (by omega) ?_ (by omega)
    intro c
    refine lt_of_lt_of_le (bad c) (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_)
    split_ifs with a b b
    · exact le_rfl
    · exact (b ⟨(sup_adj _ _ _ _).mpr (Or.inl a.1),a.2⟩).elim
    · exact Nat.zero_le _
    · exact le_rfl

lemma sum_flip (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 23)) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]

lemma independent_neighbors (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
  intro x hx y hy xy
  rw [mem_neighborFinset] at hx hy
  exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)

lemma all_outside (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (B : Finset (Fin 23)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (x) (hx : x ∈ B) :
    G.neighborFinset x ⊆ Bᶜ := by
  intro y hy
  rw [mem_neighborFinset] at hy
  exact mem_compl.mpr fun h => bi x hx y h hy

lemma failed_cuts (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if F.Adj u v ∧ c u = c v then (1 : ℕ) else 0) :
    ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card := by
  intro S
  let c : Fin 23 → Bool := fun x => decide (x ∈ S)
  let a (x) := ∑ y, if F.Adj x y ∧ c x = c y then (1 : ℕ) else 0
  have side (U : Finset (Fin 23)) (agree : ∀ x ∈ U, ∀ y, (c x = c y ↔ y ∈ U)) :
      (∑ x ∈ U, a x) + (∑ x ∈ U, (F.neighborFinset x ∩ Uᶜ).card) = ∑ x ∈ U, F.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have ax : a x = (F.neighborFinset x ∩ U).card := by
      dsimp only [a]
      rw [← card_filter]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_inter, mem_neighborFinset, agree x hx]
    rw [ax, ← card_neighborFinset_eq_degree]
    have cc := card_inter_add_card_sdiff (F.neighborFinset x) U
    rwa [sdiff_eq_inter_compl] at cc
  have left := side S (fun x hx y => by simp [c,hx])
  have right := side Sᶜ (fun x hx y => by simp [c,mem_compl.mp hx])
  have both := congrArg₂ (· + ·) left right
  rw [compl_compl, sum_flip F Sᶜ S, add_add_add_comm,
    sum_add_sum_compl, sum_add_sum_compl, F.sum_degrees_eq_twice_card_edges] at both
  have b : 38 < ∑ x, a x := bad c
  omega

lemma move_bound (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (U T : Finset (Fin 23)) (ua : U ⊆ A) (at' : Disjoint A T) :
    (∑ x ∈ A, G.degree x) + 20 +
      (∑ x ∈ T, (G.degree x + 2 * (G.neighborFinset x ∩ U).card)) ≤
    G.edgeFinset.card + (∑ a ∈ U, G.degree a) +
      (∑ x ∈ T, (2 * (G.neighborFinset x ∩ A).card +
        (G.neighborFinset x ∩ T).card)) := by
  let B := A \ U
  have bu : Disjoint B U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have bt : Disjoint B T := at'.mono_left sdiff_subset
  have ba : B ⊆ A := sdiff_subset
  have h := bad (B ∪ T)
  rw [sum_union bt] at h
  have old : (∑ x ∈ B, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) = ∑ x ∈ B, G.degree x := by
    rw [sum_flip G T B, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ T := by
      ext y
      have n : y ∈ G.neighborFinset x → y ∉ B := fun hy hB =>
        ai x (ba hx) y (ba hB) (by simpa only [mem_neighborFinset] using hy)
      simp only [mem_inter, mem_compl, mem_union, mem_sdiff]
      tauto
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have split : (∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ U).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_union_of_disjoint
      (show Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset x ∩ U) from
        bu.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, show B ∪ U = A from sdiff_union_of_subset ua]
  have new : (∑ x ∈ T, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      ((∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
       (∑ x ∈ T, (G.neighborFinset x ∩ T).card)) = ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ (B ∪ T) := by
      ext; simp
    rw [← card_union_of_disjoint (bt.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have weight : (∑ x ∈ B, G.degree x) + (∑ x ∈ U, G.degree x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_union bu,
      show B ∪ U = A from sdiff_union_of_subset ua]
  simp only [sum_add_distrib, ← mul_sum]
  omega

lemma pinned_best (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y) :
    ∃ S : Finset (Fin 23), X ⊆ S ∧ Y ⊆ Sᶜ ∧ ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2 := by
  let cut := fun U : Finset (Fin 23) => ∑ x ∈ U, (G.neighborFinset x ∩ Uᶜ).card
  have inv (U : Finset (Fin 23)) : cut Uᶜ = cut U := by
    dsimp only [cut]
    rw [compl_compl, sum_flip G Uᶜ U]
  have stable (U : Finset (Fin 23)) (z : Fin 23) (hz : z ∈ U)
      (opt : cut (U.erase z) ≤ cut U) :
      (G.neighborFinset z ∩ U).card ≤ G.degree z / 2 := by
    have co : (U.erase z)ᶜ = insert z Uᶜ := by
      ext w
      by_cases hw : w = z <;> simp [hw]
    have out : z ∉ Uᶜ := fun h => mem_compl.mp h hz
    have same : G.neighborFinset z ∩ U.erase z = G.neighborFinset z ∩ U := by
      ext w
      by_cases hw : w = z
      · subst w
        simp [G.notMem_neighborFinset_self z]
      · simp [hw]
    dsimp only [cut] at opt
    rw [sum_flip G (U.erase z) (U.erase z)ᶜ, co, sum_insert out, same,
      sum_flip G Uᶜ (U.erase z)] at opt
    have old := sum_erase_add U (fun x => (G.neighborFinset x ∩ Uᶜ).card) hz
    have split := card_sdiff_add_card_inter (G.neighborFinset z) U
    have eq : G.neighborFinset z \ U = G.neighborFinset z ∩ Uᶜ := by
      ext w
      simp
    rw [eq, card_neighborFinset_eq_degree] at split
    omega
  let A := univ.filter fun U : Finset (Fin 23) => X ⊆ U ∧ Y ⊆ Uᶜ
  have hx : X ∈ A := mem_filter.mpr ⟨mem_univ _, fun _ h => h,
    fun _ hy => mem_compl.mpr fun h => disjoint_left.mp dis h hy⟩
  obtain ⟨S, hS, best⟩ := exists_max_image A cut ⟨X, hx⟩
  obtain ⟨xs, ys⟩ := (mem_filter.mp hS).2
  refine ⟨S, xs, ys, ?_⟩
  intro z hz
  have nx : z ∉ X := fun h => mem_compl.mp hz (mem_union_left _ h)
  have ny : z ∉ Y := fun h => mem_compl.mp hz (mem_union_right _ h)
  by_cases h : z ∈ S
  · rw [if_pos h]
    apply stable S z h
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_erase.mpr ⟨fun e => nx (e ▸ hw), xs hw⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (ys hw) (mem_erase.mp hw').2
  · rw [if_neg h]
    apply stable Sᶜ z (mem_compl.mpr h)
    rw [← inv (Sᶜ.erase z), inv S]
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (mem_erase.mp hw').2 (xs hw)
    · rw [compl_compl]
      exact fun w hw => mem_erase.mpr ⟨fun e => ny (e ▸ hw), ys hw⟩

lemma pinned (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤
      G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y) :
    20 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
      (∑ x ∈ Y, (G.neighborFinset x ∩ Y).card) / 2 +
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x / 2 := by
  have twice (U : Finset (Fin 23)) :
      ∃ k : ℕ, (∑ z ∈ U, (G.neighborFinset z ∩ U).card) = 2 * k := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert z U hz ih =>
      obtain ⟨k, hk⟩ := ih
      have same : G.neighborFinset z ∩ insert z U = G.neighborFinset z ∩ U := by
        ext w
        by_cases hw : w = z
        · subst w
          simp [G.notMem_neighborFinset_self z]
        · simp
      refine ⟨(G.neighborFinset z ∩ U).card + k, ?_⟩
      rw [sum_insert hz, same, sum_flip G U (insert z U), sum_insert hz, hk]
      omega
  have side (T U : Finset (Fin 23)) (sub : U ⊆ T)
      (pay : ∀ z ∈ T \ U, (G.neighborFinset z ∩ T).card ≤ G.degree z / 2) :
      (∑ z ∈ T, G.degree z) ≤ (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) +
        (∑ z ∈ U, (G.neighborFinset z ∩ U).card) + 2 * ∑ z ∈ T \ U, G.degree z / 2 := by
    have split : (∑ z ∈ T, G.degree z) =
        (∑ z ∈ T, (G.neighborFinset z ∩ T).card) +
        (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← Finset.sdiff_eq_inter_compl (G.neighborFinset z) T, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have outside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := sum_le_sum pay
    have inside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ U).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := by
      refine le_trans ?_ outside
      refine sum_le_sum fun z _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, sub (mem_inter.mp h).2⟩
    rw [← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ T).card),
      sum_flip G U T, ← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ U).card)] at split
    omega
  obtain ⟨S, xs, ys, opt⟩ := pinned_best G X Y dis
  have cover : (S \ X) ∪ (Sᶜ \ Y) ⊆ (X ∪ Y)ᶜ := by
    intro z hz
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp hz with h₁ | h₂
    · obtain ⟨hzS, hzX⟩ := mem_sdiff.mp h₁
      exact (mem_union.mp h).elim hzX (fun hy => mem_compl.mp (ys hy) hzS)
    · obtain ⟨hzS, hzY⟩ := mem_sdiff.mp h₂
      exact (mem_union.mp h).elim (fun hx => mem_compl.mp hzS (xs hx)) hzY
  have left := side S X xs (by
    intro z hz
    have h := opt z (cover (mem_union.mpr (Or.inl hz)))
    rwa [if_pos (mem_sdiff.mp hz).1] at h)
  have right := side Sᶜ Y ys (by
    intro z hz
    have h := opt z (cover (mem_union.mpr (Or.inr hz)))
    rwa [if_neg (mem_compl.mp (mem_sdiff.mp hz).1)] at h)
  rw [compl_compl, sum_flip G Sᶜ S] at right
  have separate : Disjoint (S \ X) (Sᶜ \ Y) :=
    disjoint_left.mpr fun _ h k => mem_compl.mp (mem_sdiff.mp k).1 (mem_sdiff.mp h).1
  have bound : (∑ z ∈ S \ X, G.degree z / 2) + (∑ z ∈ Sᶜ \ Y, G.degree z / 2) ≤
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
    rw [← sum_union separate]
    exact sum_le_sum_of_subset cover
  have whole := sum_add_sum_compl S (fun z => G.degree z)
  rw [sum_degrees_eq_twice_card_edges] at whole
  obtain ⟨a, ha⟩ := twice X
  obtain ⟨b, hb⟩ := twice Y
  have fail := bad S
  omega

lemma inside_zero (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (X : Finset (Fin 23)) (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (∑ x ∈ X, (G.neighborFinset x ∩ X).card) = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact h x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma independent_cap (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X : Finset (Fin 23)) (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (∑ x ∈ X, G.degree x) + 20 ≤ G.edgeFinset.card := by
  have eq : (∑ x ∈ X, G.degree x) = ∑ x ∈ X, (G.neighborFinset x ∩ Xᶜ).card := by
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside G X h x hx), card_neighborFinset_eq_degree]
  rw [eq]
  exact bad X

lemma two_sides (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 13)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y)
    (hx : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) (hy : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) :
    X.card + Y.card ≤ 19 := by
  have h := pinned G bad X Y dis
  rw [inside_zero G X hx, inside_zero G Y hy] at h
  have high : (∑ x ∈ (X ∪ Y)ᶜ, G.degree x / 2) ≤ ∑ _x ∈ (X ∪ Y)ᶜ, 6 := by
    refine sum_le_sum fun x _ => ?_
    have := deg x
    omega
  rw [sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    card_union_of_disjoint dis] at high
  omega

lemma degree_pair (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 13)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3) (x y) (xy : G.Adj x y) :
    G.degree x + G.degree y ≤ 19 := by
  have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    refine disjoint_left.mpr fun z hx hy => ?_
    exact independent_neighbors G tf x y ((G.mem_neighborFinset x y).mpr xy) z hx
      ((G.mem_neighborFinset y z).mp hy)
  simpa only [card_neighborFinset_eq_degree] using two_sides G deg bad _ _ dis
    (independent_neighbors G tf x) (independent_neighbors G tf y)

/- The induced form of Mantel needed here. If x maximizes the internal
   degree t, its t neighbors have internal degrees at most |R| - t. -/
lemma double_mantel (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (R : Finset (Fin 23)) :
    2 * (∑ x ∈ R, (F.neighborFinset x ∩ R).card) ≤ R.card * R.card := by
  by_cases er : R = ∅
  · simp [er]
  let d (x : Fin 23) := (F.neighborFinset x ∩ R).card
  obtain ⟨x, _, mx⟩ := R.exists_max_image d (nonempty_iff_ne_empty.mpr er)
  let Y := F.neighborFinset x ∩ R
  have yr : Y ⊆ R := inter_subset_right
  have bd : (∑ y ∈ Y, d y) ≤ ∑ _y ∈ Y, (R \ Y).card := by
    refine sum_le_sum fun y hy => card_le_card fun z hz => ?_
    refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun h => ?_⟩
    exact independent_neighbors F tf x y (mem_inter.mp hy).1 z (mem_inter.mp h).1
      ((F.mem_neighborFinset y z).mp (mem_inter.mp hz).1)
  have bd' : (∑ y ∈ R \ Y, d y) ≤ ∑ _y ∈ R \ Y, Y.card :=
    sum_le_sum fun y hy => mx y (mem_sdiff.mp hy).1
  have lt := add_le_add bd bd'
  rw [add_comm, sum_sdiff yr, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at lt
  have eq : Y.card + (R \ Y).card = R.card := by
    have le := card_le_card yr
    rw [card_sdiff_of_subset yr]
    omega
  change 2 * (∑ x ∈ R, d x) ≤ _
  rw [← eq]
  rcases le_total Y.card (R \ Y).card with h | h
  · have eq' := Nat.sub_add_cancel h
    generalize (R \ Y).card - Y.card = w at eq'
    rw [← eq'] at lt ⊢
    nlinarith
  · have eq' := Nat.sub_add_cancel h
    generalize Y.card - (R \ Y).card = w at eq'
    rw [← eq'] at lt ⊢
    nlinarith

lemma inside_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) :
    (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) + 2 * (∑ x ∈ A, F.degree x) =
      2 * F.edgeFinset.card := by
  have cross := sum_flip F Aᶜ A
  have out : (∑ x ∈ A, (F.neighborFinset x ∩ Aᶜ).card) = ∑ x ∈ A, F.degree x := by
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside F A ai x hx), card_neighborFinset_eq_degree]
  have split : (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ A).card) +
      (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) = ∑ x ∈ Aᶜ, F.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.sdiff_eq_inter_compl, card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
  have h := sum_add_sum_compl A (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at h
  omega

lemma remove_center (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (v : Fin 23) :
    let A := F.neighborFinset v
    let C := (Aᶜ).erase v
    C.card + F.degree v = 22 ∧
    (∑ x ∈ C, (F.neighborFinset x ∩ C).card) =
      ∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card := by
  intro A C
  have va : v ∈ Aᶜ := mem_compl.mpr (F.notMem_neighborFinset_self v)
  constructor
  · have eq := Finset.card_compl A
    have eq' : C.card = (Aᶜ).card - 1 := card_erase_of_mem va
    have nz := card_pos.mpr (show (Aᶜ).Nonempty from ⟨v,va⟩)
    have id : A.card = F.degree v := F.card_neighborFinset_eq_degree _
    rw [Fintype.card_fin] at eq
    omega
  · have cut (x) (hx : x ∈ C) : F.neighborFinset x ∩ C = F.neighborFinset x ∩ Aᶜ := by
      have nv : v ∉ F.neighborFinset x := by
        intro h
        exact (mem_compl.mp (mem_erase.mp hx).2)
          ((F.mem_neighborFinset v x).mpr ((F.mem_neighborFinset x v).mp h).symm)
      ext z
      by_cases hz : z = v
      · subst z
        simp [nv]
      · simp [C,hz]
    have zero : F.neighborFinset v ∩ Aᶜ = ∅ := by simp [A]
    have h := add_sum_erase (Aᶜ) (fun x => (F.neighborFinset x ∩ Aᶜ).card) va
    rw [zero, card_empty, zero_add] at h
    exact (sum_congr rfl fun x hx => congrArg card (cut x hx)).trans h

lemma degree_at_most (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) (v : Fin 23) :
    F.degree v ≤ 13 := by
  let A := F.neighborFinset v
  let C := (Aᶜ).erase v
  have ai := independent_neighbors F tf v
  have w := independent_cap F bad A ai
  have count := inside_count F A ai
  have size : C.card + F.degree v = 22 := (remove_center F v).1
  have same : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) =
      ∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card := (remove_center F v).2
  have upper := double_mantel F tf C
  by_contra! h
  have ct : C.card ≤ 8 := by omega
  have sq := Nat.mul_le_mul ct ct
  omega

lemma inside_one (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (x : Fin 23) (hx : x ∈ Aᶜ) :
    2 * (F.neighborFinset x ∩ Aᶜ).card + (∑ y ∈ A, F.degree y) + 20 ≤
      F.degree x + F.edgeFinset.card := by
  have dis : Disjoint A {x} := by simpa using mem_compl.mp hx
  have h := move_bound F A ai bad ∅ {x} (empty_subset _) dis
  have zero : F.neighborFinset x ∩ {x} = ∅ := by
    ext z
    by_cases hz : z = x
    · simp [hz]
    · simp
  simp only [sum_singleton, sum_empty, zero, inter_empty, card_empty, Nat.mul_zero,
    Nat.add_zero] at h
  have cc := card_inter_add_card_sdiff (F.neighborFinset x) A
  rw [sdiff_eq_inter_compl, card_neighborFinset_eq_degree] at cc
  omega

lemma fee_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C : Finset (Fin 23))
    (p : Fin 23 → ℕ) (k : ℕ)
    (rate : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y → k ≤ p x + p y) :
    k * (∑ x ∈ C, (F.neighborFinset x ∩ C).card) ≤
      2 * (∑ x ∈ C, (F.neighborFinset x ∩ C).card * p x) := by
  have swap : (∑ x ∈ C, ∑ y ∈ F.neighborFinset x ∩ C, p y) =
      ∑ x ∈ C, ∑ _y ∈ F.neighborFinset x ∩ C, p x := by
    simp_rw [inter_comm (F.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
      mem_neighborFinset]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj_comm]
  have h : (∑ x ∈ C, ∑ _y ∈ F.neighborFinset x ∩ C, k) ≤
      ∑ x ∈ C, ∑ y ∈ F.neighborFinset x ∩ C, (p x + p y) := by
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    exact rate x hx y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
  simp_rw [sum_add_distrib] at h
  rw [swap, ← two_mul] at h
  simp only [sum_const, smul_eq_mul, ← sum_mul] at h
  rwa [mul_comm k]

lemma disj_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    {x y : Fin 23} (e : F.Adj x y) :
    Disjoint (F.neighborFinset x) (F.neighborFinset y) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  exact tf {x,y,z} (is3Clique_triple_iff.mpr ⟨e,(F.mem_neighborFinset x z).mp hx,
    (F.mem_neighborFinset y z).mp hy⟩)

/- The two neighborhoods of an edge are disjoint independent sets.
   Together they must leave degree sum at least forty outside them. -/
lemma remaining_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    {x y : Fin 23} (e : F.Adj x y) :
    40 ≤ ∑ z ∈ (F.neighborFinset x ∪ F.neighborFinset y)ᶜ, F.degree z := by
  have hx := independent_cap F bad _ (independent_neighbors F tf x)
  have hy := independent_cap F bad _ (independent_neighbors F tf y)
  have both := sum_add_sum_compl (F.neighborFinset x ∪ F.neighborFinset y) (fun z => F.degree z)
  rw [sum_union (disj_edge F tf e), F.sum_degrees_eq_twice_card_edges] at both
  omega

lemma limited_low (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A R : Finset (Fin 23)) (D : ℕ) (lo : 12 ≤ D) (hi : D ≤ 13)
    (top : ∀ z, F.degree z ≤ D)
    (small : ∀ z ∈ A, F.degree z + D ≤ 19)
    (four : R.card = 4) (large : 40 ≤ ∑ z ∈ R, F.degree z) :
    (R ∩ A).card ≤ 1 := by
  have a : (∑ z ∈ R ∩ A, F.degree z) ≤ ∑ _z ∈ R ∩ A, (19-D) :=
    sum_le_sum fun z hz => Nat.le_sub_of_add_le (small z (mem_inter.mp hz).2)
  have b : (∑ z ∈ R \ A, F.degree z) ≤ ∑ _z ∈ R \ A, D :=
    sum_le_sum fun z _ => top z
  have both := add_le_add a b
  rw [sum_inter_add_sum_sdiff, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at both
  have eq := card_sdiff_add_card_inter R A
  rcases show D = 12 ∨ D = 13 by omega with h | h <;> rw [h] at both <;> omega

lemma edge_marks (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (v : Fin 23) (lo : F.degree v = 12) (top : ∀ z, F.degree z ≤ 12)
    (x y : Fin 23) (e : F.Adj x y) (heavy : F.degree x + F.degree y = 19) :
    let t := fun z => (F.neighborFinset z ∩ (F.neighborFinset v)ᶜ).card
    t x + t y ≤ 8 := by
  intro t
  let A := F.neighborFinset v
  let B := F.neighborFinset x ∪ F.neighborFinset y
  have dis := disj_edge F tf e
  have bc : B.card = F.degree x + F.degree y := by
    dsimp only [B]
    rw [card_union_of_disjoint dis, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have sum : (B ∩ Aᶜ).card = t x + t y := by
    dsimp only [B,t,A]
    rw [union_inter_distrib_right, card_union_of_disjoint (dis.mono
      inter_subset_left inter_subset_left)]
  have four : (Bᶜ).card = 4 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have cap := degree_at_most F tf bad
  have small (z) (hz : z ∈ A) : F.degree z + 12 ≤ 19 := by
    rw [← lo]
    exact degree_pair F cap bad tf z v ((F.mem_neighborFinset v z).mp hz).symm
  have left := limited_low F A (Bᶜ) 12 le_rfl (by decide) top small four
    (remaining_weight F tf bad e)
  have h₁ := card_inter_add_card_sdiff A B
  have h₂ := card_inter_add_card_sdiff B A
  rw [inter_comm, sdiff_eq_inter_compl, inter_comm A Bᶜ] at h₁
  rw [sdiff_eq_inter_compl] at h₂
  have asz : A.card = F.degree v := F.card_neighborFinset_eq_degree _
  omega

/- The bound deteriorates monotonically as the second endpoint's degree
   increases. We therefore check only its largest allowed value. -/
lemma fee_mono (D d e e' t u g : ℕ) (h : e ≤ e')
    (flip₁ : 2*t ≤ d+g) (flip₂ : 2*u ≤ e+g) :
    (20+max (2*t-d) (2*u-e')) * (30+30*(D-d)/t+30*(D-e')/u) ≤
    (20+g) * (30+30*(D-d)/t+30*(D-e)/u) := by
  apply Nat.mul_le_mul (by omega)
  apply Nat.add_le_add_left
  exact Nat.div_le_div_right (by omega)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3500 in
lemma local_compare :
    ([11,12,13].all fun D : ℕ =>
      (List.range (D+1)).all fun d =>
        (List.range 10).all fun i =>
          (List.range (10-i)).all fun j =>
            let t := i+1
            let u := j+1
            let e := min D ((if D = 12 ∧ 8 < t+u then 18 else 19) - d)
            let n := if D = 13 then 10 else 11
            decide (t+u ≤ n →
              (D*n - 88)*30 + 1 ≤ (20+max (2*t-d) (2*u-e)) *
                (30+30*(D-d)/t+30*(D-e)/u))) = true := by
  decide +kernel

lemma pair_fees (D n d e t u g : ℕ) (which : D = 11 ∨ D = 12 ∨ D = 13)
    (nc : n = if D = 13 then 10 else 11) (hd : d ≤ D) (he : e ≤ D)
    (tpos : 0 < t) (upos : 0 < u) (deg : d+e ≤ 19) (cap : t+u ≤ n)
    (tight : D = 12 → d+e = 19 → t+u ≤ 8)
    (flip₁ : 2*t ≤ d+g) (flip₂ : 2*u ≤ e+g) :
    (D*n - 88)*30 + 1 ≤
      (20+g) * (30+30*(D-d)/t+30*(D-e)/u) := by
  let e' := min D ((if D = 12 ∧ 8 < t+u then 18 else 19) - d)
  have he' : e ≤ e' := by
    dsimp only [e']
    split
    · by_contra! h
      have := tight (by omega) (by omega)
      omega
    · omega
  refine le_trans ?_ (fee_mono D d e e' t u g he' flip₁ flip₂)
  have small : n ≤ 11 := by rw [nc]; split <;> decide
  have book := local_compare
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at book
  have p := book D (by simpa using which) d (by omega)
    (t-1) (by omega) (u-1) (by omega)
  rw [Nat.sub_add_cancel tpos, Nat.sub_add_cancel upos, ← nc] at p
  exact p cap

lemma total_fees (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (q D : ℕ) {b : ℕ} (qpos : 20 ≤ q)
    (top : ∀ x, F.degree x ≤ D)
    (inside : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*q)
    (weight : (∑ x ∈ C, F.degree x) = F.edgeFinset.card+q)
    (lo : b ≤ F.edgeFinset.card)
    (test : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
       (D*C.card-b)*30+1 ≤ q * (30 + 30*(D-F.degree x)/(F.neighborFinset x ∩ C).card +
         30*(D-F.degree y)/(F.neighborFinset y ∩ C).card)) :
    False := by
  let t (x : Fin 23) := (F.neighborFinset x ∩ C).card
  let p (x : Fin 23) := q * (15 + 30*(D-F.degree x)/t x)
  let k := (D*C.card-b)*30+1
  have rate : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y → k ≤ p x + p y := by
    intro x hx y hy e
    dsimp only [p, t]
    rw [← Nat.mul_add]
    refine le_trans (test x hx y hy e) (Nat.mul_le_mul_left q ?_)
    omega
  have lower := fee_sum F C p k rate
  rw [inside] at lower
  have upper : (∑ x ∈ C, t x * p x) ≤
      ∑ x ∈ C, q * (15 * t x + 30 * (D-F.degree x)) := by
    refine sum_le_sum fun x _ => ?_
    dsimp only [p]
    rw [Nat.mul_left_comm, Nat.mul_add (t x), Nat.mul_comm (t x) 15,
      Nat.mul_comm (t x) (_ / _)]
    exact Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
  have both := le_trans lower (Nat.mul_le_mul_left 2 upper)
  have eq : (∑ x ∈ C, t x) = 2*q := inside
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, eq] at both
  have slack : (∑ x ∈ C, (D-F.degree x)) + (∑ x ∈ C, F.degree x) = D*C.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ C, D := sum_congr rfl fun x _ => Nat.sub_add_cancel (top x)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [weight] at slack
  rw [mul_comm k, ← mul_assoc] at both
  have c := Nat.le_of_mul_le_mul_left both (by omega : 0 < 2*q)
  dsimp only [k] at c
  omega

lemma reject_large (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (D : ℕ) (which : D = 11 ∨ D = 12 ∨ D = 13)
    (asz : A.card = if D = 13 then 13 else 12)
    (top : ∀ x, F.degree x ≤ D)
    (center : D = 12 → ∃ v, A = F.neighborFinset v) : False := by
  let C := Aᶜ
  let w := ∑ x ∈ A, F.degree x
  let g := F.edgeFinset.card - (w+20)
  have pay : w+20 ≤ F.edgeFinset.card := independent_cap F bad A ai
  have bal : w + 20 + g = F.edgeFinset.card := Nat.add_sub_of_le pay
  have nc : C.card = if D = 13 then 10 else 11 := by
    dsimp only [C]
    rw [Finset.card_compl, Fintype.card_fin, asz]
    split <;> decide
  have ins := inside_count F A ai
  have tot := sum_add_sum_compl A (fun z => F.degree z)
  rw [F.sum_degrees_eq_twice_card_edges] at tot
  refine total_fees F C (20+g) D (by omega) top (by dsimp only [C]; omega) (by dsimp only [C]; omega) lo ?_
  intro x hx y hy e
  have cap : (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ C.card := by
    rw [← card_union_of_disjoint ((disj_edge F tf e).mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have h₁ := inside_one F bad A ai x hx
  have h₂ := inside_one F bad A ai y hy
  have xx := card_pos.mpr (show (F.neighborFinset x ∩ C).Nonempty from
    ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr e,hy⟩⟩)
  have yy := card_pos.mpr (show (F.neighborFinset y ∩ C).Nonempty from
    ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr e.symm,hx⟩⟩)
  have xy := degree_pair F (degree_at_most F tf bad) bad tf x y e
  refine pair_fees D C.card _ _ _ _ g which nc (top x) (top y) xx yy xy cap ?_ (by dsimp only [C]; omega) (by dsimp only [C]; omega)
  intro hD hv
  obtain ⟨v,hv'⟩ := center hD
  have dv : F.degree v = 12 := by
    rw [← card_neighborFinset_eq_degree, ← hv', asz, hD]
    decide
  have cs : C = (F.neighborFinset v)ᶜ := congrArg (fun S : Finset (Fin 23) => Sᶜ) hv'
  rw [cs]
  exact edge_marks F tf bad v dv (fun z => (top z).trans (le_of_eq hD)) x y e hv

lemma maximum_eleven (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) : ∀ x, F.degree x ≤ 11 := by
  obtain ⟨v, _, h⟩ := (univ : Finset (Fin 23)).exists_max_image (fun z => F.degree z) univ_nonempty
  have top (x) := h x (mem_univ x)
  intro x
  by_contra! large
  have cap := degree_at_most F tf bad v
  have dv := top x
  refine reject_large F tf lo bad _ (independent_neighbors F tf v) (F.degree v)
    (by omega) ?_ top (fun _ => ⟨v,rfl⟩)
  rw [card_neighborFinset_eq_degree]
  split <;> omega

lemma alpha_eleven (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) :
    A.card ≤ 11 := by
  by_contra! h
  obtain ⟨B,hb,bs⟩ := exists_subset_card_eq (show 12 ≤ A.card from h)
  exact reject_large F tf lo bad B
    (fun x hx y hy => ai x (hb hx) y (hb hy)) 11 (Or.inl rfl) bs
    (maximum_eleven F tf lo bad) (by intro e; omega)

lemma cross_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S X Y : Finset (Fin 23)) (d : Disjoint X Y) :
    (∑ z ∈ S, (F.neighborFinset z ∩ (X ∪ Y)).card) =
      (∑ z ∈ S, (F.neighborFinset z ∩ X).card) +
      (∑ z ∈ S, (F.neighborFinset z ∩ Y).card) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [inter_union_distrib_left, card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right)]

lemma inside_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) (d : Disjoint X Y) :
    (∑ z ∈ X ∪ Y, (F.neighborFinset z ∩ (X ∪ Y)).card) =
      (∑ z ∈ X, (F.neighborFinset z ∩ X).card) +
      (∑ z ∈ Y, (F.neighborFinset z ∩ Y).card) +
      2 * ∑ z ∈ X, (F.neighborFinset z ∩ Y).card := by
  rw [sum_union d, cross_join F X X Y d, cross_join F Y X Y d, sum_flip F Y X]
  omega

lemma paired_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 11)
    (X Y : Finset (Fin 23)) (d : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (sz : X.card + Y.card = 19)
    (r : Fin 23) (hr : r ∈ (X ∪ Y)ᶜ) : 5 ≤ (F.neighborFinset r ∩ X).card := by
  have nr := mem_compl.mp hr
  have rX : Disjoint {r} X := disjoint_singleton_left.mpr fun h => nr (mem_union_left _ h)
  have rY : Disjoint {r} Y := disjoint_singleton_left.mpr fun h => nr (mem_union_right _ h)
  have dy := disjoint_union_left.mpr ⟨rY,d⟩
  have win := pinned F bad _ _ dy
  have ri : ∀ i ∈ ({r} : Finset (Fin 23)), ∀ j ∈ ({r} : Finset (Fin 23)), ¬ F.Adj i j := by
    simp
  rw [inside_join F _ _ rX, inside_zero F _ ri, inside_zero F X xi, inside_zero F Y yi,
    sum_singleton] at win
  have bound : (∑ z ∈ (({r} ∪ X) ∪ Y)ᶜ, F.degree z / 2) ≤
      ∑ _z ∈ (({r} ∪ X) ∪ Y)ᶜ, 5 := by
    refine sum_le_sum fun z _ => ?_
    have := top z
    omega
  rw [sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    card_union_of_disjoint dy, card_union_of_disjoint rX, card_singleton] at bound
  omega

lemma parts_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y)
    (U T : Finset (Fin 23)) (ux : U ⊆ X) (ty : T ⊆ Y) :
    20 ≤ (∑ z ∈ U, (F.neighborFinset z ∩ T).card) +
      (∑ z ∈ X \ U, (F.neighborFinset z ∩ (Y \ T)).card) +
      (∑ z ∈ X \ U, (F.neighborFinset z ∩ R).card) +
      (∑ z ∈ Y \ T, (F.neighborFinset z ∩ R).card) := by
  let L := X \ U
  let M := Y \ T
  have xt : Disjoint U T := d.mono ux ty
  have lm : Disjoint L M := d.mono sdiff_subset sdiff_subset
  have ru : Disjoint (X ∪ Y) R := by rw [r]; exact disjoint_compl_right
  have lr : Disjoint (L ∪ M) R :=
    ru.mono_left (union_subset_union sdiff_subset sdiff_subset)
  have both : (L ∪ M) ∪ R = (U ∪ T)ᶜ := by
    ext z
    have hu : z ∈ U → z ∈ X := fun hz => ux hz
    have ht : z ∈ T → z ∈ Y := fun hz => ty hz
    have notboth : z ∈ X → z ∈ Y → False := fun hx hy => disjoint_left.mp d hx hy
    simp only [L,M,r,mem_union,mem_sdiff,mem_compl]
    tauto
  have win := pinned F bad (U ∪ T) ((L ∪ M) ∪ R) (by rw [both]; exact disjoint_compl_right)
  have nil : ((U ∪ T) ∪ ((L ∪ M) ∪ R))ᶜ = ∅ := by
    rw [both]
    ext z
    simp only [mem_compl, mem_union, notMem_empty, iff_false]
    tauto
  have si (A B : Finset (Fin 23)) (sub : A ⊆ B)
      (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y) :
      (∑ z ∈ A, (F.neighborFinset z ∩ A).card) = 0 :=
    inside_zero F A (fun x hx y hy => bi x (sub hx) y (sub hy))
  rw [nil, sum_empty, inside_join F U T xt, inside_join F _ _ lr, inside_join F L M lm,
    sum_union lm, si U X ux xi, si T Y ty yi, si L X sdiff_subset xi,
    si M Y sdiff_subset yi, inside_zero F R ri] at win
  dsimp only [L,M] at win
  omega

/- In a partition into three independent sets, some edge of the
   first two sets has both endpoints seeing the last set. Otherwise,
   five independent sets cover every vertex exactly twice. -/
lemma touched_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y) :
    ∃ x ∈ X, ∃ y ∈ Y, F.Adj x y ∧
      0 < (F.neighborFinset x ∩ R).card ∧ 0 < (F.neighborFinset y ∩ R).card := by
  let S := X.filter fun x => 0 < (F.neighborFinset x ∩ R).card
  let T := Y.filter fun x => 0 < (F.neighborFinset x ∩ R).card
  have sx : S ⊆ X := filter_subset _ _
  have ty : T ⊆ Y := filter_subset _ _
  by_contra no
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ T) (e : F.Adj x y) : False :=
    no ⟨x,sx hx,y,ty hy,e,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have st : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, ¬ F.Adj x y := by
    intro x hx y hy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact xi x (sx hx) y (sx hy) e
    · exact sep x hx y hy e
    · exact sep y hy x hx e.symm
    · exact yi x (ty hx) y (ty hy) e
  have rest (A : Finset (Fin 23)) (ar : Disjoint A R)
      (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) :
      let U := A.filter fun x => 0 < (F.neighborFinset x ∩ R).card
      (∑ x ∈ A \ U, F.degree x) + (∑ x ∈ R, F.degree x) + 20 ≤ F.edgeFinset.card := by
    intro U
    have sep' (x) (hx : x ∈ A \ U) (y) (hy : y ∈ R) (e : F.Adj x y) : False := by
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
        card_pos.mpr ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr e,hy⟩⟩⟩)
    rw [← sum_union (ar.mono_left (show A \ U ⊆ A from sdiff_subset))]
    refine independent_cap F bad _ ?_
    intro x hx y hy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact ai x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 e
    · exact sep' x hx y hy e
    · exact sep' y hy x hx e.symm
    · exact ri x hx y hy e
  have a := independent_cap F bad X xi
  have b := independent_cap F bad Y yi
  have c := independent_cap F bad _ st
  rw [sum_union (d.mono sx ty)] at c
  have ru : Disjoint (X ∪ Y) R := by rw [r]; exact disjoint_compl_right
  have f := rest X (ru.mono_left subset_union_left) xi
  have g := rest Y (ru.mono_left subset_union_right) yi
  have xsum := sum_sdiff sx (f := fun z => F.degree z)
  have ysum := sum_sdiff ty (f := fun z => F.degree z)
  have total := sum_add_sum_compl (X ∪ Y) (fun z => F.degree z)
  rw [← r, sum_union d, F.sum_degrees_eq_twice_card_edges] at total
  dsimp only [S,T] at c xsum ysum
  dsimp only at f g
  omega

lemma meet_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (R : Finset (Fin 23)) {x y : Fin 23} (e : F.Adj x y) :
    (F.neighborFinset x ∩ R).card + (F.neighborFinset y ∩ R).card ≤ R.card := by
  rw [← card_union_of_disjoint ((disj_edge F tf e).mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma touches (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (R Y : Finset (Fin 23))
    (many : ∀ r ∈ R, 5 ≤ (F.neighborFinset r ∩ Y).card)
    (z : Fin 23) (live : 0 < (F.neighborFinset z ∩ R).card) :
    let T := Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card
    (F.neighborFinset z ∩ T).card + 5 ≤ T.card := by
  intro T
  obtain ⟨r, hr⟩ := card_pos.mp live
  obtain ⟨zr,rr⟩ := mem_inter.mp hr
  have sub : F.neighborFinset r ∩ Y ⊆ F.neighborFinset r ∩ T := by
    intro w hw
    obtain ⟨rw',wy⟩ := mem_inter.mp hw
    refine mem_inter.mpr ⟨rw',mem_filter.mpr ⟨wy,card_pos.mpr ⟨r,mem_inter.mpr ⟨?_,rr⟩⟩⟩⟩
    exact (F.mem_neighborFinset w r).mpr ((F.mem_neighborFinset r w).mp rw').symm
  exact (Nat.add_le_add_left ((many r rr).trans (card_le_card sub)) _).trans
    (meet_bound F tf T ((F.mem_neighborFinset z r).mp zr))

lemma support_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X R : Finset (Fin 23)) (k : ℕ) (large : 2 ≤ k)
    (cap : ∀ x ∈ X, (F.neighborFinset x ∩ R).card ≤ k) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    (∑ x ∈ X, s x) + (k-1) * (X.filter fun x => s x = 1).card +
      (k-2) * (X.filter fun x => s x = 2).card ≤
    k * (X.filter fun x => 0 < s x).card := by
  intro s
  rw [card_filter, card_filter, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have h : s x ≤ k := cap x hx
  split_ifs <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

lemma all_seen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (Y R : Finset (Fin 23)) (rsize : R.card = 4) (x : Fin 23)
    (full : (F.neighborFinset x ∩ R).card = 4) :
    (F.neighborFinset x ∩ Y).card + (Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card).card
      ≤ Y.card := by
  let T := Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card
  have d : Disjoint (F.neighborFinset x ∩ Y) T := by
    refine disjoint_left.mpr fun y hy ht => ?_
    have h := meet_bound F tf R ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    have pos := (mem_filter.mp ht).2
    omega
  rw [← card_union_of_disjoint d]
  exact card_le_card (union_subset inter_subset_right (filter_subset _ _))

lemma support_options (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y)
    (rsize : R.card = 4) (many : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ X).card) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let a := (X.filter fun x => 0 < s x).card
    let b := (Y.filter fun y => 0 < s y).card
    let i := (X.filter fun x => s x = 1).card
    let j := (X.filter fun x => s x = 2).card
    3*i+2*j+20 ≤ 4*a ∧ (2*i+j+20 ≤ 3*a ∨ 3*i+2*j+24+b ≤ 4*a+Y.card) := by
  intro s a b i j
  have cap (x) (_ : x ∈ X) : s x ≤ 4 := (card_le_card inter_subset_right).trans rsize.le
  have base : 20 ≤ ∑ x ∈ X, s x := by
    have le : (∑ _z ∈ R, 5) ≤ ∑ z ∈ R, (F.neighborFinset z ∩ X).card :=
      sum_le_sum many
    rw [sum_const, smul_eq_mul, rsize, sum_flip F R X] at le
    exact le
  have w : (∑ x ∈ X, s x) + 3*i + 2*j ≤ 4*a :=
    support_weight F X R 4 (by decide) cap
  refine ⟨by omega, ?_⟩
  by_cases full : ∃ f ∈ X, s f = 4
  · obtain ⟨f,hf,sz⟩ := full
    right
    have h := parts_bound F bad X Y R d r xi yi ri {f} Y (singleton_subset_iff.mpr hf)
      (Subset.refl _)
    simp only [show Y \ Y = ∅ by simp, sum_empty, inter_empty, card_empty, sum_singleton,
      sum_const_zero, add_zero] at h
    have total := sum_sdiff (singleton_subset_iff.mpr hf) (f := s)
    rw [sum_singleton] at total
    have rem := all_seen F tf Y R rsize f sz
    change 20 ≤ (F.neighborFinset f ∩ Y).card + ∑ x ∈ X \ {f}, s x at h
    change (F.neighborFinset f ∩ Y).card + b ≤ Y.card at rem
    omega
  · left
    have lim (x) (hx : x ∈ X) : s x ≤ 3 := by
      have ne : s x ≠ 4 := fun e => full ⟨x,hx,e⟩
      have := cap x hx
      omega
    have w' : (∑ x ∈ X, s x) + 2*i + 1*j ≤ 3*a :=
      support_weight F X R 3 (by decide) lim
    omega

lemma touch_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (X Y R : Finset (Fin 23))
    (rsize : R.card = 4) (mx : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ X).card)
    (my : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ Y).card) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let S := X.filter fun x => 0 < s x
    let T := Y.filter fun y => 0 < s y
    let U := X.filter fun x => 2 ≤ s x
    let J := X.filter fun x => s x = 2
    let P := Y.filter fun y => s y = 1
    (∑ x ∈ U, (F.neighborFinset x ∩ T).card) ≤
      J.card * (T.card-5) + P.card * (S.card-5) := by
  intro s S T U J P
  have ju : J ⊆ U := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,le_of_eq b.symm⟩
  have pt : P ⊆ T := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨a,by omega⟩
  have us : U ⊆ S := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,by omega⟩
  have low : (∑ x ∈ J, (F.neighborFinset x ∩ T).card) ≤
      ∑ _x ∈ J, (T.card-5) := by
    refine sum_le_sum fun x hx => Nat.le_sub_of_add_le ?_
    exact touches F tf R Y my x (mem_filter.mp (us (ju hx))).2
  have sup (x) (hx : x ∈ U \ J) : F.neighborFinset x ∩ T ⊆ P := by
    have hu := (mem_sdiff.mp hx).1
    have ex : s x ≠ 2 := fun eq => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_filter.mp hu).1,eq⟩)
    have h₀ : 2 ≤ s x := (mem_filter.mp hu).2
    intro y hy
    obtain ⟨xy,ty⟩ := mem_inter.mp hy
    obtain ⟨yy,pos⟩ := mem_filter.mp ty
    have cc : s x + s y ≤ R.card := meet_bound F tf R ((F.mem_neighborFinset x y).mp xy)
    exact mem_filter.mpr ⟨yy,by omega⟩
  have high : (∑ x ∈ U \ J, (F.neighborFinset x ∩ T).card) ≤
      ∑ _y ∈ P, (S.card-5) := by
    have same : (∑ x ∈ U \ J, (F.neighborFinset x ∩ T).card) =
        ∑ x ∈ U \ J, (F.neighborFinset x ∩ P).card := by
      refine sum_congr rfl fun x hx => congrArg card (Subset.antisymm ?_ ?_)
      · exact subset_inter inter_subset_left (sup x hx)
      · exact inter_subset_inter (Subset.refl _) pt
    rw [same, sum_flip F _ P]
    refine sum_le_sum fun y hy => le_trans (card_le_card
      (inter_subset_inter (Subset.refl _) (show U \ J ⊆ S from sdiff_subset.trans us))) ?_
    exact Nat.le_sub_of_add_le (touches F tf R X mx y (mem_filter.mp (pt hy)).2)
  rw [← sum_sdiff ju, add_comm]
  simpa only [sum_const, smul_eq_mul] using add_le_add low high

lemma light_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X R : Finset (Fin 23)) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let S := X.filter fun x => 0 < s x
    let U := X.filter fun x => 2 ≤ s x
    let I := X.filter fun x => s x = 1
    (X \ U).card = X.card-S.card+I.card ∧
    (∑ x ∈ X \ U, s x) = I.card := by
  intro s S U I
  have eq : X \ U = (X \ S) ∪ I := by
    ext x
    simp only [U,S,I,mem_sdiff,mem_filter,mem_union]
    by_cases h : x ∈ X
    · simp only [h, true_and]
      omega
    · simp [h]
  have d : Disjoint (X \ S) I := by
    refine disjoint_left.mpr fun x hx hi => (mem_sdiff.mp hx).2 ?_
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,by omega⟩
  have zz : (∑ x ∈ X \ S, s x) = 0 := by
    refine sum_eq_zero fun x hx => Nat.eq_zero_of_not_pos fun p => ?_
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,p⟩)
  have oo : (∑ x ∈ I, s x) = ∑ _x ∈ I, (1 : ℕ) :=
    sum_congr rfl fun x hx => (mem_filter.mp hx).2
  rw [eq,card_union_of_disjoint d,card_sdiff_of_subset (show S ⊆ X from filter_subset _ _),
    sum_union d,zz,oo,sum_const,smul_eq_mul,zero_add,mul_one]
  exact ⟨rfl,rfl⟩

lemma layer_test (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y)
    (rsize : R.card = 4) (mx : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ X).card)
    (my : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ Y).card) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let a := (X.filter fun x => 0 < s x).card
    let b := (Y.filter fun y => 0 < s y).card
    let i := (X.filter fun x => s x = 1).card
    let j := (X.filter fun x => s x = 2).card
    let u := (Y.filter fun x => s x = 1).card
    20 ≤ j*(b-5) + u*(a-5) + (X.card-a+i)*(Y.card-b) + i := by
  intro s a b i j u
  let T := Y.filter fun y => 0 < s y
  let U := X.filter fun x => 2 ≤ s x
  have eq : (∑ z ∈ Y \ T, (F.neighborFinset z ∩ R).card) = 0 := by
    refine sum_eq_zero fun z hz => Nat.eq_zero_of_not_pos fun p => ?_
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,p⟩)
  have win := parts_bound F bad X Y R d r xi yi ri U T (filter_subset _ _) (filter_subset _ _)
  have pair : (∑ x ∈ U, (F.neighborFinset x ∩ T).card) ≤ j*(b-5)+u*(a-5) :=
    touch_count F tf X Y R rsize mx my
  have small : (X \ U).card = X.card-a+i ∧
      (∑ x ∈ X \ U, (F.neighborFinset x ∩ R).card) = i := light_rows F X R
  have other : (∑ x ∈ X \ U, (F.neighborFinset x ∩ (Y \ T)).card) ≤
      ∑ _x ∈ X \ U, (Y \ T).card := sum_le_sum fun _ _ => card_le_card inter_subset_right
  rw [sum_const, smul_eq_mul, small.1, card_sdiff_of_subset (show T ⊆ Y from filter_subset _ _)] at other
  rw [small.2,eq,add_zero] at win
  exact win.trans (Nat.add_le_add_right (add_le_add pair other) _)

/- The counts of double supports can be replaced by upper bounds from
   incidence counting. The remaining comparisons have four small indices. -/
set_option maxHeartbeats 900000 in
lemma tight_grid :
    ([10,11].all fun A : ℕ =>
      let B := 19-A
      (List.range (A-6)).all fun a' =>
        let a := 6+a'
        (List.range (B-6)).all fun b' =>
          let b := 6+b'
          (List.range 7).all fun i =>
            (List.range 5).all fun u =>
              let j := max (3*a-(20+2*i)) ((4*a+B-(24+b+3*i))/2)
              let v := max (3*b-(20+2*u)) ((4*b+A-(24+a+3*u))/2)
              decide (3*i+20 ≤ 4*a → 3*u+20 ≤ 4*b →
                (2*i+20 ≤ 3*a ∨ 3*i+24+b ≤ 4*a+B) →
                (2*u+20 ≤ 3*b ∨ 3*u+24+a ≤ 4*b+A) →
                j*(b-5) + u*(a-5) + (A-a+i)*(B-b) + i < 20 ∨
                v*(a-5) + i*(b-5) + (B-b+u)*(A-a) + u < 20)) = true := by
  decide +kernel

lemma end_grid (A B a b i j u v : ℕ)
    (ord : B ≤ A) (tot : A+B = 19) (top : A ≤ 11)
    (ha : 6 ≤ a) (hb : 6 ≤ b) (na : a < A) (nb : b < B)
    (x : 3*i+2*j+20 ≤ 4*a ∧ (2*i+j+20 ≤ 3*a ∨ 3*i+2*j+24+b ≤ 4*a+B))
    (y : 3*u+2*v+20 ≤ 4*b ∧ (2*u+v+20 ≤ 3*b ∨ 3*u+2*v+24+a ≤ 4*b+A))
    (l : 20 ≤ j*(b-5) + u*(a-5) + (A-a+i)*(B-b) + i)
    (r : 20 ≤ v*(a-5) + i*(b-5) + (B-b+u)*(A-a) + u) : False := by
  have book := tight_grid
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at book
  have ab : A ∈ ([10,11] : List ℕ) := by simp; omega
  have run := book A ab (a-6) (by omega) (b-6) (by omega) i (by omega) u (by omega)
  rw [show 19-A=B by omega, show 6+(a-6)=a by omega, show 6+(b-6)=b by omega] at run
  have jb : j ≤ max (3*a-(20+2*i)) ((4*a+B-(24+b+3*i))/2) := by omega
  have vb : v ≤ max (3*b-(20+2*u)) ((4*b+A-(24+a+3*u))/2) := by omega
  have left := Nat.mul_le_mul_right (b-5) jb
  have right := Nat.mul_le_mul_right (a-5) vb
  rcases run (by omega) (by omega) (by omega) (by omega) with f | f <;> omega

lemma proper_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x y : Fin 23) (e : F.Adj x y)
    (R : Finset (Fin 23)) (r : R = (F.neighborFinset x ∪ F.neighborFinset y)ᶜ) :
    ((F.neighborFinset x).filter fun z => 0 < (F.neighborFinset z ∩ R).card).card <
      (F.neighborFinset x).card := by
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  have pos := (mem_filter.mp (h ((F.mem_neighborFinset x y).mpr e))).2
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨yz,zr⟩ := mem_inter.mp hz
  rw [r] at zr
  exact mem_compl.mp zr (mem_union_right _ yz)

lemma nineteen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 11)
    (x y : Fin 23) (e : F.Adj x y)
    (sz : F.degree x + F.degree y = 19)
    (ord : F.degree y ≤ F.degree x) : False := by
  let X := F.neighborFinset x
  let Y := F.neighborFinset y
  let R := (X ∪ Y)ᶜ
  let s (z : Fin 23) := (F.neighborFinset z ∩ R).card
  let S := X.filter fun z => 0 < s z
  let T := Y.filter fun z => 0 < s z
  have d : Disjoint X Y := disj_edge F tf e
  have r : R = (X ∪ Y)ᶜ := rfl
  have r' : R = (Y ∪ X)ᶜ := by rw [union_comm]
  have dx : X.card = F.degree x := F.card_neighborFinset_eq_degree x
  have dy : Y.card = F.degree y := F.card_neighborFinset_eq_degree y
  have tot : X.card + Y.card = 19 := by omega
  have size : R.card = 4 := by
    rw [r,Finset.card_compl,Fintype.card_fin,card_union_of_disjoint d,tot]
  have xi := independent_neighbors F tf x
  have yi := independent_neighbors F tf y
  have mx (z) (hz : z ∈ R) : 5 ≤ (F.neighborFinset z ∩ X).card :=
    paired_edge F bad top X Y d xi yi tot z hz
  have my (z) (hz : z ∈ R) : 5 ≤ (F.neighborFinset z ∩ Y).card :=
    paired_edge F bad top Y X d.symm yi xi (by omega) z (by rwa [← r'])
  have high (z) (hz : z ∈ R) : 10 ≤ F.degree z := by
    have le := add_le_add (mx z hz) (my z hz)
    rw [← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right)] at le
    rw [← card_neighborFinset_eq_degree]
    exact le.trans (card_le_card (union_subset inter_subset_left inter_subset_left))
  have ri : ∀ u ∈ R, ∀ v ∈ R, ¬ F.Adj u v := by
    intro u hu v hv edge
    have cap := degree_pair F (fun z => Nat.le_trans (top z) (by decide)) bad tf u v edge
    have := high u hu
    have := high v hv
    omega
  obtain ⟨f,hf,g,hg,fg,fp,gp⟩ := touched_edge F hi bad X Y R d r xi yi ri
  have seen₁ : 6 ≤ S.card := by
    have grow : (F.neighborFinset g ∩ S).card + 5 ≤ S.card := touches F tf R X mx g gp
    have hpos := card_pos.mpr (show (F.neighborFinset g ∩ S).Nonempty from
      ⟨f,mem_inter.mpr ⟨(F.mem_neighborFinset g f).mpr fg.symm,mem_filter.mpr ⟨hf,fp⟩⟩⟩)
    omega
  have seen₂ : 6 ≤ T.card := by
    have grow : (F.neighborFinset f ∩ T).card + 5 ≤ T.card := touches F tf R Y my f fp
    have hpos := card_pos.mpr (show (F.neighborFinset f ∩ T).Nonempty from
      ⟨g,mem_inter.mpr ⟨(F.mem_neighborFinset f g).mpr fg,mem_filter.mpr ⟨hg,gp⟩⟩⟩)
    omega
  exact end_grid X.card Y.card S.card T.card _ _ _ _ (by omega) tot (by rw [dx]; exact top x)
    seen₁ seen₂ (proper_side F x y e R r) (proper_side F y x e.symm R r')
    (support_options F tf bad X Y R d r xi yi ri size mx)
    (support_options F tf bad Y X R d.symm r' yi xi ri size my)
    (layer_test F tf bad X Y R d r xi yi ri size mx my)
    (layer_test F tf bad Y X R d.symm r' yi xi ri size my mx)

lemma edge_eighteen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card) (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (x y : Fin 23) (e : F.Adj x y) : F.degree x + F.degree y ≤ 18 := by
  have top := maximum_eleven F tf lo bad
  have cap := degree_pair F (degree_at_most F tf bad) bad tf x y e
  by_contra! h
  rcases le_total (F.degree y) (F.degree x) with ord | ord
  · exact nineteen F tf hi bad top x y e (by omega) ord
  · exact nineteen F tf hi bad top y x e.symm (by omega) ord

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3000 in
lemma local_eleven :
    ((List.range 12).all fun d =>
      let e := min 11 (18-d)
      (List.range 11).all fun i =>
        (List.range (11-i)).all fun j =>
          let t := i+1
          let u := j+1
          decide ((11*12-95)*30+1 ≤
            (20+max (2*t-d) (2*u-e)) *
            (30+30*(11-d)/t+30*(11-e)/u))) = true := by
  decide +kernel

lemma pair_eleven (d e t u g : ℕ) (hd : d ≤ 11) (he : e ≤ 11)
    (tpos : 0 < t) (upos : 0 < u) (deg : d+e ≤ 18) (cap : t+u ≤ 12)
    (flip₁ : 2*t ≤ d+g) (flip₂ : 2*u ≤ e+g) :
    (11*12-95)*30+1 ≤ (20+g) * (30+30*(11-d)/t+30*(11-e)/u) := by
  refine le_trans ?_ (fee_mono 11 d e (min 11 (18-d)) t u g (by omega) flip₁ flip₂)
  have book := local_eleven
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at book
  have p := book d (by omega) (t-1) (by omega) (u-1) (by omega)
  rw [Nat.sub_add_cancel tpos, Nat.sub_add_cancel upos] at p
  exact p

lemma eleven_sparse (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card) (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (asz : A.card = 11) : F.edgeFinset.card ≤ 94 := by
  have top := maximum_eleven F tf lo bad
  have sumE := edge_eighteen F tf lo hi bad
  by_contra! h
  have lo' : 95 ≤ F.edgeFinset.card := h
  let C := Aᶜ
  let w := ∑ x ∈ A, F.degree x
  let g := F.edgeFinset.card - (w+20)
  have pay : w+20 ≤ F.edgeFinset.card := independent_cap F bad A ai
  have bal : w + 20 + g = F.edgeFinset.card := Nat.add_sub_of_le pay
  have nc : C.card = 12 := by
    dsimp only [C]
    rw [Finset.card_compl, Fintype.card_fin, asz]
  have ins := inside_count F A ai
  have tot := sum_add_sum_compl A (fun z => F.degree z)
  rw [F.sum_degrees_eq_twice_card_edges] at tot
  refine total_fees F C (20+g) 11 (by omega) top (by dsimp only [C]; omega) (by dsimp only [C]; omega) lo' ?_
  intro x hx y hy e
  have cap : (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ C.card := by
    rw [← card_union_of_disjoint ((disj_edge F tf e).mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have h₁ := inside_one F bad A ai x hx
  have h₂ := inside_one F bad A ai y hy
  have xx := card_pos.mpr (show (F.neighborFinset x ∩ C).Nonempty from
    ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr e,hy⟩⟩)
  have yy := card_pos.mpr (show (F.neighborFinset y ∩ C).Nonempty from
    ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr e.symm,hx⟩⟩)
  rw [nc] at cap ⊢
  exact pair_eleven _ _ _ _ g (top x) (top y) xx yy (sumE x y e) cap (by dsimp only [C]; omega) (by dsimp only [C]; omega)

lemma cover_weight (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (deg : ∀ x, G.degree x ≤ 11) (x) :
    22 ≤ (∑ a ∈ G.neighborFinset x, G.degree a) := by
  let A := G.neighborFinset x
  let R := (Aᶜ).erase x
  have xa : x ∈ Aᶜ := mem_compl.mpr (G.notMem_neighborFinset_self x)
  have size : R.card + A.card = 22 := by
    dsimp only [R]
    rw [card_erase_of_mem xa, Finset.card_compl, Fintype.card_fin]
    have h : A.card ≤ 11 := (G.card_neighborFinset_eq_degree x).trans_le (deg x)
    omega
  have cover : (∑ _y ∈ R, 1) ≤ ∑ y ∈ R, (G.neighborFinset y ∩ A).card := by
    refine sum_le_sum fun y hy => ?_
    have hn : ¬ G.Adj x y := fun e => mem_compl.mp (mem_erase.mp hy).2
      ((G.mem_neighborFinset x y).mpr e)
    obtain ⟨z, hxz, hyz⟩ := sat x y (mem_erase.mp hy).1.symm hn
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,
      (G.mem_neighborFinset x z).mpr hxz⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, sum_flip] at cover
  have cap : (∑ a ∈ A, ((G.neighborFinset a ∩ R).card + 1)) ≤
      ∑ a ∈ A, G.degree a := by
    refine sum_le_sum fun a ha => ?_
    have h : x ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a x).mpr ((G.mem_neighborFinset x a).mp ha).symm
    rw [← card_neighborFinset_eq_degree, ← card_erase_add_one h]
    exact Nat.add_le_add_right (card_le_card fun z hz => mem_erase.mpr
      ⟨(mem_erase.mp (mem_inter.mp hz).2).1,(mem_inter.mp hz).1⟩) 1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at cap
  change 22 ≤ (∑ a ∈ A, G.degree a)
  omega

lemma degree_three (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (top : ∀ x, F.degree x ≤ 11)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (x : Fin 23) : 3 ≤ F.degree x := by
  by_contra! h
  have high : (∑ a ∈ F.neighborFinset x, F.degree a) ≤ ∑ _a ∈ F.neighborFinset x, 11 :=
    sum_le_sum fun a _ => top a
  rw [sum_const, smul_eq_mul] at high
  have low := cover_weight F sat top x
  have size := F.card_neighborFinset_eq_degree x
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp (show (F.neighborFinset x).card = 2 by omega)
  let X := F.neighborFinset a
  let Y := F.neighborFinset b \ X
  have dis : Disjoint X Y := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have cap := two_sides F (fun z => Nat.le_trans (top z) (by decide)) bad X Y dis
    (independent_neighbors F tf a)
    (fun u hu v hv => independent_neighbors F tf b u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1)
  have sub : (F.neighborFinset x)ᶜ ⊆ X ∪ Y := by
    intro z hz
    by_cases hx : z ∈ X
    · exact mem_union_left _ hx
    refine mem_union_right _ (mem_sdiff.mpr ⟨?_,hx⟩)
    by_cases eq : x = z
    · subst z
      exact (F.mem_neighborFinset b x).mpr
        (((F.mem_neighborFinset x b).mp (by rw [ab]; simp)).symm)
    obtain ⟨u,hu,zu⟩ := sat x z eq (by simpa using mem_compl.mp hz)
    have hmem := (F.mem_neighborFinset x u).mpr hu
    rw [ab, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hx ((F.mem_neighborFinset _ z).mpr zu.symm)).elim
    · exact (F.mem_neighborFinset _ z).mpr zu.symm
  have many := card_le_card sub
  rw [card_union_of_disjoint dis, Finset.card_compl, Fintype.card_fin] at many
  omega

lemma choose_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (k : ℕ) (cap : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ k)
    (att : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) ∧ k ≤ I.card) :
    ∃ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) ∧ A.card = k ∧
      ((∀ z, F.degree z < k) ∨ ∃ v, A = F.neighborFinset v) ∧
      (∀ z ∈ Aᶜ, 1 ≤ (F.neighborFinset z ∩ A).card) := by
  have pick : ∃ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) ∧ A.card = k ∧
      ((∀ z, F.degree z < k) ∨ ∃ v, A = F.neighborFinset v) := by
    by_cases small : ∀ z, F.degree z < k
    · obtain ⟨A,hA,hk⟩ := att
      exact ⟨A,hA,le_antisymm (cap _ hA) hk,Or.inl small⟩
    push Not at small
    obtain ⟨v,hv⟩ := small
    have vi := independent_neighbors F tf v
    exact ⟨_,vi,le_antisymm (cap _ vi) (by rwa [card_neighborFinset_eq_degree]),
      Or.inr ⟨v,rfl⟩⟩
  obtain ⟨A,ai,sz,center⟩ := pick
  refine ⟨A,ai,sz,center,?_⟩
  intro z hz
  by_contra! h
  have no (x) (hx : x ∈ A) : ¬ F.Adj z x := by
    intro e
    have := card_pos.mpr (show (F.neighborFinset z ∩ A).Nonempty from
      ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset z x).mpr e,hx⟩⟩)
    omega
  have ex := cap (insert z A) (by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | ha <;> rcases mem_insert.mp hy with rfl | hb
    · exact F.loopless.irrefl _
    · exact no _ hb
    · exact fun e => no _ ha e.symm
    · exact ai _ ha _ hb)
  rw [card_insert_of_notMem (mem_compl.mp hz), sz] at ex
  omega

lemma degree_bound_of_size (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (k : ℕ) (cap : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ k)
    (x : Fin 23) : F.degree x ≤ k := by
  rw [← card_neighborFinset_eq_degree]
  exact cap _ (independent_neighbors F tf x)

lemma edge_cap_eight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ x, F.degree x ≤ 8) : F.edgeFinset.card ≤ 92 := by
  have b : ∑ v, F.degree v ≤ ∑ _v : Fin 23, 8 := sum_le_sum fun v _ => top v
  rw [F.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at b
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1.H2 := by
  intro eleven ten eight nine G di tri U sz lt ub
  by_contra! no
  obtain ⟨B,db,tb,lb,hb,nb⟩ := on_order G tri U sz lt ub no
  obtain ⟨F,df,tf,lo,hi,base,failure⟩ := saturate B tb lb hb nb 99 (by omega)
  have bad := failed_cuts F failure
  have top := maximum_eleven F tf lo bad
  have deg := edge_eighteen F tf lo hi bad
  have ip := independent_cap F bad
  have piF := pinned F bad
  have finish : F.edgeFinset.card = 99 ∨
      ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
        ∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) := by
    rcases base with edge | sat
    · exact Or.inl edge
    · exact Or.inr ⟨sat,fun x => ⟨degree_three F tf sat top bad x, cover_weight F sat top x⟩⟩
  have ca := alpha_eleven F tf lo bad
  by_cases a : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) ∧ 11 ≤ I.card
  · obtain ⟨A,ai,szA,center,cov⟩ := choose_side F tf 11 ca a
    have low := eleven_sparse F tf lo hi bad A ai szA
    exact eleven F tf lo low (finish.resolve_left (by omega)) top deg
      (fun I ii => ⟨ca I ii,ip I ii⟩) bad piF A ai szA center cov
  have cb (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) : I.card ≤ 10 :=
    Nat.le_of_not_gt fun h => a ⟨I,ii,h⟩
  by_cases b : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) ∧ 10 ≤ I.card
  · obtain ⟨A,ai,szA,center,cov⟩ := choose_side F tf 10 cb b
    exact ten F tf lo hi finish (degree_bound_of_size F tf 10 cb) deg
      (fun I ii => ⟨cb I ii,ip I ii⟩) bad piF A ai szA center cov
  have cc (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) : I.card ≤ 9 :=
    Nat.le_of_not_gt fun h => b ⟨I,ii,h⟩
  have up := degree_bound_of_size F tf 9 cc
  by_cases ex : ∃ v, F.degree v = 9
  · obtain ⟨v,hv⟩ := ex
    exact nine F tf lo hi finish up deg (fun I ii => ⟨cc I ii,ip I ii⟩) bad piF v hv
  have small (v : Fin 23) : F.degree v ≤ 8 := by
    have ne : F.degree v ≠ 9 := fun h => ex ⟨v,h⟩
    have := up v
    omega
  have low := edge_cap_eight F small
  obtain ⟨v,hv⟩ := high_degree F lo
  exact eight F tf lo low (finish.resolve_left (by omega)) small deg
    (fun I ii => ⟨cc I ii,ip I ii⟩) bad piF v (le_antisymm (small v) hv)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
