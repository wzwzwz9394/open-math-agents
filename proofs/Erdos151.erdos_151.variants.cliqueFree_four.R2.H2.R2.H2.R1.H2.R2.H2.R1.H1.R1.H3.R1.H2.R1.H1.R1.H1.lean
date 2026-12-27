import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Brian-Otten

-- Source: https://www.erdosproblems.com/151
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374517
-- Related neighborhood swaps and transversal arguments in #374515 and #375850.
-- We work with a maximum triangle-free set instead of a fixed neighborhood.
-- Double count both edges and possible replacements. If there is a vertex of
-- degree 18, its neighborhood is already maximum in a putative counterexample.
-- Removing the vertex from the count saves one degree at every member of that set.

section
namespace LocalTriangle

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

def Free (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

def Fits (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

-- For x outside T, an assignment to y means x can enter after y leaves.
def Assign (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

variable {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {x y : Fin n}

lemma free_insert (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0
  rintro ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

lemma free_neighbors (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

-- Maximality forces an edge among the neighbors of every omitted vertex.
lemma neighbor_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  have hf : Fits G T x := by
    intro a ha b hb hxa hxb hab
    exact hn ⟨a, ha, b, hb, hxa, hxb, hab⟩
  have hc := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hc
  exact Nat.not_succ_le_self _ hc

lemma adj_of_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) : G.Adj x y := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  by_contra hn
  have hay : a ≠ y := fun e => hn (e ▸ hxa)
  have hby : b ≠ y := fun e => hn (e ▸ hxb)
  exact hxy a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab

-- When x has just two neighbors in T, either of them can be removed.
private lemma assign_of_two (h2 : (T.filter (G.Adj x)).card ≤ 2) :
    T.filter (G.Adj x) ⊆ T.filter (Assign G T x) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  exact (Nat.not_lt.mpr h2) (two_lt_card_iff.mpr
    ⟨y, a, b, hy, mem_filter.mpr ⟨haT, hxa⟩, mem_filter.mpr ⟨hbT, hxb⟩,
      hay.symm, hby.symm, hab.ne⟩)

-- Deleting the third neighbor works whenever the remaining pair is a nonedge.
private lemma assign_of_nonedge {p q : Fin n} (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ T, G.Adj x z → z = y ∨ z = p ∨ z = q) : Assign G T x y := by
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  have ha' := (hc a haT hxa).resolve_left hay
  have hb' := (hc b hbT hxb).resolve_left hby
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hab.ne rfl
  · exact hpq hab
  · exact hpq hab.symm
  · exact hab.ne rfl

private lemma assign_of_three (h : Free G T) (h3 : (T.filter (G.Adj x)).card = 3) :
    0 < (T.filter (Assign G T x)).card := by
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp h3
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := he ▸ filter_subset (G.Adj x) T
  have ha := hsub (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hb := hsub (show b ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hc := hsub (show c ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hs : ∀ z ∈ T, G.Adj x z → z = a ∨ z = b ∨ z = c := by
    intro z hz hxz
    have hmem : z ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hmem
  apply card_pos.mpr
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · have hab : ¬ G.Adj a b := fun e => h a ha b hb c hc ⟨e, hac, hbc⟩
      refine ⟨c, mem_filter.mpr ⟨hc, assign_of_nonedge hab ?_⟩⟩
      exact fun z hz hxz => or_comm.mp (or_assoc.mpr (hs z hz hxz))
    · refine ⟨b, mem_filter.mpr ⟨hb, assign_of_nonedge hac ?_⟩⟩
      exact fun z hz hxz => or_left_comm.mp (hs z hz hxz)
  · exact ⟨a, mem_filter.mpr ⟨ha, assign_of_nonedge hbc hs⟩⟩

lemma four_le (_h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  have h2 : 1 < (T.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab.ne⟩
  by_cases hsmall : (T.filter (G.Adj x)).card ≤ 2
  · have := card_le_card (assign_of_two hsmall)
    omega
  by_cases hthree : (T.filter (G.Adj x)).card = 3
  · have := assign_of_three h hthree
    omega
  omega

end LocalTriangle
end

section
namespace LocalTriangle

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {x z y : Fin n}

/-- Two nonadjacent vertices assigned to the same vertex could replace it
simultaneously, increasing the size of the triangle-free set. -/
lemma adj_of_same_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hy : y ∈ T) (hx : x ∉ T) (hz : z ∉ T)
    (hxy : Assign G T x y) (hzy : Assign G T z y) (hxz : x ≠ z) :
    G.Adj x z := by
  by_contra hn
  have he : Free G (T.erase y) := by
    intro a ha b hb c hc
    exact h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hfit : Fits G (insert z (T.erase y)) x := by
    intro a ha b hb hxa hxb
    have hne {u : Fin n} (hu : G.Adj x u) : u ≠ z := fun e => hn (e ▸ hu)
    exact hxy a ((mem_insert.mp ha).resolve_left (hne hxa))
      b ((mem_insert.mp hb).resolve_left (hne hxb)) hxa hxb
  have hle := hm _ (free_insert (free_insert (x := z) he hzy) hfit)
  have hz' : z ∉ T.erase y := fun hz' => hz (mem_of_mem_erase hz')
  have hx' : x ∉ insert z (T.erase y) := by
    intro hx'
    exact hx (mem_of_mem_erase ((mem_insert.mp hx').resolve_left hxz))
  rw [card_insert_of_notMem hx', card_insert_of_notMem hz', card_erase_of_mem hy] at hle
  omega

/-- The vertices assigned to a fixed member of the maximum set form a clique
in its triangle-free neighborhood. -/
lemma assigned_card_le_two (h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hy : y ∈ T) :
    ((univ \ T).filter (fun x => Assign G T x y)).card ≤ 2 := by
  let S := (univ \ T).filter (fun x => Assign G T x y)
  have outside {u : Fin n} (hu : u ∈ S) : u ∉ T :=
    (mem_sdiff.mp (mem_filter.mp hu).1).2
  have assigned {u : Fin n} (hu : u ∈ S) : Assign G T u y :=
    (mem_filter.mp hu).2
  have neighbor {u : Fin n} (hu : u ∈ S) : u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (adj_of_assign h hm (outside hu) (assigned hu)).symm⟩
  have clique {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) : G.Adj u v :=
    adj_of_same_assign h hm hy (outside hu) (outside hv) (assigned hu) (assigned hv) hne
  change S.card ≤ 2
  apply le_of_not_gt
  intro hmany
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hmany
  exact free_neighbors h4 y a (neighbor ha) b (neighbor hb) c (neighbor hc)
    ⟨clique ha hb hab, clique ha hc hac, clique hb hc hbc⟩

end LocalTriangle
end

section
namespace LocalTriangle

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private lemma count_cross_swap (S T : Finset (Fin n)) (A : Fin n → Fin n → Prop) :
    (∑ x ∈ S, (T.filter (A x)).card) =
      ∑ y ∈ T, (S.filter (fun x => A x y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Count adjacency and assignment incidences separately. An ordered pair
that satisfies both relations contributes twice on each side. -/
lemma count_cross (G : SimpleGraph (Fin n)) (S T : Finset (Fin n))
    (A : Fin n → Fin n → Prop)
    (hr : ∀ x ∈ S, 4 ≤ (T.filter (G.Adj x)).card + (T.filter (A x)).card)
    (hc : ∀ y ∈ T, (S.filter (fun x => A x y)).card ≤ 2)
    (hd : ∀ y ∈ T, (S.filter (G.Adj y)).card ≤ 17) :
    4 * S.card ≤ 19 * T.card := by
  have hedge : (∑ x ∈ S, (T.filter (G.Adj x)).card) =
      ∑ y ∈ T, (S.filter (G.Adj y)).card := by
    refine (count_cross_swap S T G.Adj).trans ?_
    exact Finset.sum_congr rfl fun y _ =>
      congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)
  calc
    4 * S.card = ∑ _x ∈ S, 4 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ x ∈ S, ((T.filter (G.Adj x)).card + (T.filter (A x)).card) :=
      Finset.sum_le_sum hr
    _ = ∑ y ∈ T, ((S.filter (G.Adj y)).card + (S.filter (fun x => A x y)).card) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hedge, count_cross_swap S T A]
    _ ≤ ∑ _y ∈ T, 19 := Finset.sum_le_sum fun y hy => Nat.add_le_add (hd y hy) (hc y hy)
    _ = 19 * T.card := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end LocalTriangle
end

section
namespace LocalTriangle

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Without lone edges the complement of any triangle-free set is a transversal.
A big clique inside the set would have to be an edge, and that edge can be extended. -/
lemma hit {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := by
      intro x hx
      by_contra he
      exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

/-- At most one vertex outside the maximum set needs to be omitted to bring
all the degrees into the remaining outside set down to 17. -/
lemma large_free (hn : 105 ≤ n) (h4 : G.CliqueFree 4)
    (hd : ∀ v, (univ.filter (G.Adj v)).card < 19) :
    ∃ T, Free G T ∧ 19 ≤ T.card := by
  by_contra hnone
  have small (U : Finset (Fin n)) (h : Free G U) : U.card ≤ 18 := by
    by_contra! hbig
    exact hnone ⟨U, h, hbig⟩
  have impossible (T S : Finset (Fin n)) (h : Free G T)
      (hm : ∀ U, Free G U → U.card ≤ T.card)
      (hs : S ⊆ univ \ T) (hsize : n ≤ S.card + T.card + 1)
      (hdeg : ∀ y ∈ T, (S.filter (G.Adj y)).card ≤ 17) : False := by
    have hc (y) (hy : y ∈ T) : (S.filter (fun x => Assign G T x y)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hs)).trans (assigned_card_le_two h4 h hm hy)
    have total := count_cross G S T (Assign G T)
      (fun x hx => four_le h4 h hm (mem_sdiff.mp (hs hx)).2) hc hdeg
    have := small T h
    omega
  by_cases high : ∃ v, (univ.filter (G.Adj v)).card = 18
  · obtain ⟨v, hv⟩ := high
    let T := univ.filter (G.Adj v)
    have hT : Free G T := free_neighbors h4 v
    have hmax : ∀ U, Free G U → U.card ≤ T.card :=
      fun U hU => (small U hU).trans_eq hv.symm
    apply impossible T ((univ \ T).erase v) hT hmax (erase_subset _ _)
    · rw [card_erase_of_mem, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
      · omega
      · simp [T]
    · intro y hy
      have hyv : G.Adj y v := (mem_filter.mp hy).2.symm
      have sub : (((univ \ T).erase v).filter (G.Adj y)) ⊆
          (univ.filter (G.Adj y)).erase v := by
        intro u hu
        obtain ⟨hu, ha⟩ := mem_filter.mp hu
        exact mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
      apply (card_le_card sub).trans
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hyv⟩)]
      have := hd y
      omega
  · let sets := univ.filter (Free G)
    have h0 : Free G ∅ := by simp [Free]
    have hn0 : sets.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    obtain ⟨T, ht, htop⟩ := exists_max_image sets Finset.card hn0
    have hT := (mem_filter.mp ht).2
    have hmax : ∀ U, Free G U → U.card ≤ T.card :=
      fun U hU => htop U (mem_filter.mpr ⟨mem_univ _, hU⟩)
    apply impossible T (univ \ T) hT hmax (Subset.refl _)
    · rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
      omega
    · intro y _
      apply (card_le_card (filter_subset_filter _ (subset_univ (univ \ T)))).trans
      have hlt := hd y
      have hne : (univ.filter (G.Adj y)).card ≠ 18 := fun hy => high ⟨y, hy⟩
      omega

end LocalTriangle
end
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n _ hn _ G h4 hd _ hc _ _ _
  obtain ⟨T, hT, ht⟩ := LocalTriangle.large_free (by omega) h4 hd
  exact (LocalTriangle.hit hT hc).trans (Nat.sub_le_sub_left ht n)
