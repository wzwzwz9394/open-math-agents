import OMAReductions.R_Erdos151_erdos_151_R3

-- Reduction Erdos151.erdos_151.R3.H2.R2 of step Erdos151.erdos_151.R3.H2
-- Credit: @ThatServerGuy

/-!
# A threshold bound and a restriction on every remaining maximum free set

A set is free if it contains no big maximal clique. We separate the whole
range through sixty, including all orders with Ramsey threshold at most
twelve. This range is handled by an edge-minimal obstruction to meeting
the original cliques by a triangle-free graph. Its triangle incidence
matrix and a weighted count in the neighbours of a suitable vertex yield
a contradiction. A separate proof of this finite assertion is prepared.

For the remaining orders, we keep the neighbourhood and protected set
hypotheses of @ellisjr in R3. We also count incidences into every maximum
free set S. Outside vertices with a maximal two-clique into S cost at
least one incidence. Other vertices cost at least three, except when
their two neighbours in S form a pair of interchangeable guards. No two
of these exceptions can use the same guard. The internal degree sum of
S therefore pays for at least twice the number of exceptions.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2

open Finset SimpleGraph
open scoped Classical

/-- A bound for arbitrary graphs without any clique restriction. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  n ≤ 60 ∨ Erdos151.H n ≤ 12 →
  G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- At higher Ramsey jumps, a quantitative restriction on maximum free sets. -/
def H2 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : Fin (m+1)) (C : Finset (Fin (m+1))),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < Erdos151.H (m+1)) →
  61 ≤ m+1 → 13 ≤ Erdos151.H (m+1) →
  Erdos151.H m < Erdos151.H (m+1) →
  (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (m+1)) →
  (∀ A B : Finset (Fin (m+1)), B.Nonempty → A ⊆ B →
    (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
    A.card + Erdos151.H (m+1 - B.card) < Erdos151.H (m+1)) →
  (∃ U : Finset (Fin (m+1)), U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
    (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
    ∃ R : SimpleGraph (Fin (m+1)), R ≤ G ∧ R.CliqueFree 3 ∧
      ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m+1))) ∧
        ∀ q : Finset (Fin (m+1)), q.Nonempty →
          Maximal (fun t : Finset (Fin (m+1)) =>
            t ⊆ N ∧ G.IsClique (t : Set (Fin (m+1)))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
  (∀ S : Finset (Fin (m+1)),
    (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S) →
    (∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card) →
    6 * (m + 1 - S.card) + (∑ a ∈ S, (S.filter (G.Adj a)).card) ≤
      2 * ((Erdos151.H (m+1) - 1) * S.card) + 4 * (Sᶜ.filter fun x =>
        ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S).card) →
  G.cliqueTransversalNumber ≤ (m+1) - Erdos151.H (m+1)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

private lemma extend_false {C : Finset (Fin n)} (hc : G.IsBigMaximalClique C)
    (u : Fin n) (h : ∀ z ∈ C, G.Adj u z) : False := by
  have hi : G.IsClique (↑(insert u C) : Set (Fin n)) := by
    rw [Finset.coe_insert]
    exact hc.1.1.insert (fun z hz _ => h z hz)
  have sub : insert u C ⊆ C := hc.1.2 hi (Finset.subset_insert u C)
  exact (h u (sub (Finset.mem_insert_self u C))).ne rfl

private lemma guards (hs : ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S)
    (hm : ∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card)
    (a : Fin n) (ha : a ∈ S) (P : Finset (Fin n)) (hp : ∀ x ∈ P, x ∉ S)
    (hx : ∀ x ∈ P, G.Adj a x ∧ ∀ z ∈ S, G.Adj x z → z ≠ a → G.Adj a z) :
    P.card ≤ 1 := by
  have good : ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S.erase a ∪ P := by
    intro C hc incl
    by_cases v : (C ∩ P).Nonempty
    · obtain ⟨x,hx'⟩ := v
      obtain ⟨hxc,hxp⟩ := mem_inter.mp hx'
      apply extend_false hc a
      intro z hz
      rcases mem_union.mp (incl hz) with h | h
      · obtain ⟨hne,hzs⟩ := mem_erase.mp h
        have ne : x ≠ z := fun e => hp _ hxp (e ▸ hzs)
        exact (hx _ hxp).2 _ hzs (hc.1.1 hxc hz ne) hne
      exact (hx _ h).1
    · apply hs C hc
      intro z hz
      exact mem_of_mem_erase ((mem_union.mp (incl hz)).resolve_right
        (fun h => v ⟨z,mem_inter.mpr ⟨hz,h⟩⟩))
  have dis : Disjoint (S.erase a) P :=
    disjoint_left.mpr fun x hx hp' => hp _ hp' (mem_of_mem_erase hx)
  have bound := hm _ good
  rw [card_union_of_disjoint dis,card_erase_of_mem ha] at bound
  omega

private lemma witness (hs : ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S)
    (hm : ∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card)
    {x : Fin n} (hx : x ∉ S) :
    ∃ C, G.IsBigMaximalClique C ∧ x ∈ C ∧ C.erase x ⊆ S.filter (G.Adj x) := by
  have fail : ¬ ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ insert x S := by
    intro h
    have b := hm _ h
    rw [card_insert_of_notMem hx] at b
    omega
  push Not at fail
  obtain ⟨C,hc,sub⟩ := fail
  have v : x ∈ C := by
    by_contra nv
    exact hs _ hc fun z hz => (mem_insert.mp (sub hz)).resolve_left
      (fun e => nv (e ▸ hz))
  refine ⟨C,hc,v,?_⟩
  intro z hz
  obtain ⟨ne,hz'⟩ := mem_erase.mp hz
  exact mem_filter.mpr ⟨(mem_insert.mp (sub hz')).resolve_left ne,hc.1.1 v hz' ne.symm⟩

private lemma charging (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hs : ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S)
    (hm : ∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card)
    (P : Finset (Fin n)) (hp : ∀ x ∈ P, x ∉ S)
    (hP : ∀ x ∈ P, (S.filter (G.Adj x)).card ≤ 2 ∧
      ¬ ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S) :
    2 * P.card ≤ ∑ a ∈ S, (S.filter (G.Adj a)).card := by
  have sm (x) (hx : x ∈ P) : (S.filter (G.Adj x)).card = 2 ∧
      G.IsClique (↑(S.filter (G.Adj x)) : Set (Fin n)) := by
    obtain ⟨C,hc,v,sub⟩ := witness hs hm (hp _ hx)
    have ne : C.card ≠ 2 := fun h => (hP _ hx).2 ⟨C,hc,h,v,sub.trans (filter_subset _ _)⟩
    have lt := hc.2
    have sz := card_le_card sub
    rw [card_erase_of_mem v] at sz
    have le := (hP _ hx).1
    have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem v]; omega)
    refine ⟨by omega,?_⟩
    rw [← eq]
    intro a ha b hb hab
    exact hc.1.1 (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have bound (a) (ha : a ∈ S) : (P.filter (G.Adj a)).card ≤ (S.filter (G.Adj a)).card := by
    have atmost := guards hs hm a ha (P.filter (G.Adj a))
      (fun x hx => hp _ (mem_filter.mp hx).1) (by
        intro x hx
        obtain ⟨hx,ax⟩ := mem_filter.mp hx
        refine ⟨ax,fun z hz xz ne => ?_⟩
        exact (sm x hx).2 (mem_filter.mpr ⟨ha,ax.symm⟩) (mem_filter.mpr ⟨hz,xz⟩) ne.symm)
    by_cases h : (P.filter (G.Adj a)).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hx,ax⟩ := mem_filter.mp hx
      have hh := sm x hx
      have big : (1:ℕ) < (S.filter (G.Adj x)).card := by omega
      obtain ⟨z,hz,ne⟩ := exists_mem_ne big a
      have az : G.Adj a z := hh.2 (mem_filter.mpr ⟨ha,ax.symm⟩) hz ne.symm
      exact atmost.trans (card_pos.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,az⟩⟩)
    simp [not_nonempty_iff_eq_empty.mp h]
  calc
    2 * P.card = ∑ _x ∈ P, (2:ℕ) := by simp [mul_comm]
    _ = ∑ x ∈ P, (S.filter (G.Adj x)).card := sum_congr rfl fun x hx => (sm x hx).1.symm
    _ = ∑ a ∈ S, (P.filter (G.Adj a)).card := by
      simp only [card_filter]
      rw [sum_comm]
      simp only [adj_comm]
    _ ≤ _ := sum_le_sum bound

/-- A maximum free set must send enough lone edges outwards to pay for the
deficit in the three-neighbour estimate. The internal degree sum counts twice. -/
theorem count (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (b : ℕ)
    (deg : ∀ v, (univ.filter (G.Adj v)).card ≤ b)
    (hs : ∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S)
    (hm : ∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card) :
    6 * (n - S.card) + (∑ a ∈ S, (S.filter (G.Adj a)).card) ≤
      2 * (b * S.card) + 4 * (Sᶜ.filter fun x =>
        ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S).card := by
  let lone := fun x => ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S
  let low := fun x => (S.filter (G.Adj x)).card ≤ 2 ∧ ¬ lone x
  let P := Sᶜ.filter low
  let L := Sᶜ.filter lone
  let B := ∑ x ∈ Sᶜ, (S.filter (G.Adj x)).card
  let E := ∑ a ∈ S, (S.filter (G.Adj a)).card
  have hP (x) (hx : x ∈ P) := (mem_filter.mp hx).2
  have charge : 2 * P.card ≤ E := charging G S hs hm P
    (fun _ hx => mem_compl.mp (mem_filter.mp hx).1) hP
  have visit (x) (hx : x ∈ Sᶜ) : 3 ≤ (S.filter (G.Adj x)).card +
      (if low x then 1 else 0) + (if lone x then 2 else 0) := by
    obtain ⟨C,hc,v,sub⟩ := witness hs hm (mem_compl.mp hx)
    have le := card_le_card sub
    rw [card_erase_of_mem v] at le
    have sz := hc.2
    by_cases h : lone x
    · rw [if_pos h]
      omega
    have ne : C.card ≠ 2 := fun e => h ⟨C,hc,e,v,sub.trans (filter_subset _ _)⟩
    rw [if_neg h]
    split
    · omega
    · rename_i none
      have gt : ¬ (S.filter (G.Adj x)).card ≤ 2 := fun le => none ⟨le,h⟩
      omega
  have need : 3 * (n - S.card) ≤ B + P.card + 2 * L.card := by
    have v := sum_le_sum visit
    rw [sum_add_distrib, sum_add_distrib] at v
    have eq : (∑ x ∈ Sᶜ, if lone x then (2:ℕ) else 0) = 2 * L.card := by
      rw [← sum_filter]
      simp [L,mul_comm]
    rw [eq] at v
    have eqP : (∑ x ∈ Sᶜ, if low x then (1:ℕ) else 0) = P.card := by
      rw [← sum_filter]
      simp [P]
    rw [eqP, sum_const, smul_eq_mul, card_compl, Fintype.card_fin, mul_comm _ 3] at v
    exact v
  have cap : B + E ≤ b * S.card := by
    have e : B = ∑ a ∈ S, (Sᶜ.filter (G.Adj a)).card := by
      unfold B
      simp only [card_filter]
      rw [sum_comm]
      simp only [adj_comm]
    rw [e]
    unfold E
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _a ∈ S, b := by
        refine sum_le_sum ?_
        intro a ha
        have eq : Sᶜ.filter (G.Adj a) ∪ S.filter (G.Adj a) = univ.filter (G.Adj a) := by
          ext x
          simp only [mem_union,mem_filter,mem_compl,mem_univ]
          tauto
        have dis : Disjoint (Sᶜ.filter (G.Adj a)) (S.filter (G.Adj a)) :=
          disjoint_left.mpr fun x hx hy => mem_compl.mp (mem_filter.mp hx).1 (mem_filter.mp hy).1
        rw [← card_union_of_disjoint dis, eq]
        exact deg a
      _ = _ := by simp [mul_comm]
  change 6 * (n - S.card) + E ≤ 2 * (b * S.card) + 4 * L.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3.H2 := by
  intro early rest m G diam pairs _ _ jump degree blocks core
  by_cases low : m+1 ≤ 60 ∨ Erdos151.H (m+1) ≤ 12
  · exact early _ _ low
  refine rest _ G diam pairs (by omega) (by omega) jump degree blocks core ?_
  intro S hs hm
  exact count G S _ (fun v => Nat.le_sub_one_of_lt (degree v)) hs hm

end OMA.R_Erdos151_erdos_151_R3_H2_R2
