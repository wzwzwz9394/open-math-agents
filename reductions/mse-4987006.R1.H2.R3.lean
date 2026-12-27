import OMAReductions.R_mse_4987006_R1

/-!
# From cage Hamiltonicity to rooted walk counts

For a fixed root v, retain a vertex set S only if every vertex is reachable
from v by steps whose sources are in S. On graphs of order at least two
these are the connected dominating sets containing v. Each retained set
contributes the signed number of length n walks from v back to v inside S.
Such counts can be computed by tracking just the endpoint at each step.

The proof of H1 pairs discarded terms within each walk by toggling one
unreachable vertex. The choice depends only on the reachable region.
Summing H1 gives the exact signed count of rooted Hamiltonian cycles for
n at least three. The nonvanishing in H2 remains open.
-/

-- Reduction mse-4987006.R1.H2.R3 of step mse-4987006.R1.H2
-- Credit: @kumagi

namespace OMA.R_mse_4987006_R1_H2_R3

open SimpleGraph Finset OMA.S_mse_4987006
open scoped Classical

/-- Cancellation formula for a single walk. Steps may leave only vertices in S,
but the last vertex reached is allowed to be outside S. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (w : G.Walk v v),
    let D := univ.filter fun S : Finset (Fin n) =>
      ∀ b, Relation.ReflTransGen (fun x y => x ∈ S ∧ G.Adj x y) v b
    (∑ S ∈ D, if w.support.toFinset ⊆ S then (-1 : ℤ)^S.card else 0) =
      if w.support.toFinset = univ then (-1 : ℤ)^n else 0

/-- Nonvanishing of a signed sum of ordinary closed walk counts.
There are no path or simplicity conditions on the walks. -/
def H2 : Prop := ∀ r g n : ℕ, 3 ≤ r → 4 ≤ g → ∀ G : SimpleGraph (Fin n),
    IsCage r g n G → IsEmpty (G ≃g petersenGraph) →
    ∃ v : Fin n,
      let D := univ.filter fun S : Finset (Fin n) =>
        ∀ b, Relation.ReflTransGen (fun x y => x ∈ S ∧ G.Adj x y) v b
      (∑ S ∈ D, (-1 : ℤ)^S.card *
        ((G.finsetWalkLength n v v).filter (fun w => w.support.toFinset ⊆ S)).card) ≠ 0

/-- Toggle a vertex chosen by a rule invariant under that toggle. -/
theorem cancel {n : ℕ} (A : Finset (Finset (Fin n))) (pick : Finset (Fin n) → Fin n)
    (stable : ∀ S ∈ A, ∀ T : Finset (Fin n), (∀ j, j ≠ pick S → (j ∈ T ↔ j ∈ S)) →
      T ∈ A ∧ pick T = pick S) :
    ∑ S ∈ A, (-1 : ℤ)^S.card = 0 := by
  let flip (S : Finset (Fin n)) := if pick S ∈ S then S.erase (pick S) else insert (pick S) S
  have prop (S) (h : S ∈ A) : flip S ∈ A ∧ pick (flip S) = pick S := by
    apply stable S h
    intro j ne
    unfold flip
    split <;> simp [ne]
  refine sum_involution (fun S _ => flip S) ?_ ?_ (fun S h => (prop S h).1) ?_
  · intro S _
    by_cases m : pick S ∈ S
    · have e : S.card = (S.erase (pick S)).card + 1 :=
        by rw [card_erase_of_mem m, Nat.sub_add_cancel (card_pos.mpr ⟨_,m⟩)]
      simp only [flip, if_pos m]
      rw [e, pow_succ]
      ring
    · simp [flip,m,card_insert_of_notMem m,pow_succ]
  · intro S _ _ same
    have test : pick S ∈ flip S ↔ pick S ∉ S := by
      by_cases h : pick S ∈ S <;> simp [flip,h]
    rw [same] at test
    tauto
  · intro S h
    rw [show flip (flip S) = (if pick (flip S) ∈ flip S then (flip S).erase (pick (flip S)) else insert (pick (flip S)) (flip S)) from rfl]
    have e := (prop S h).2
    rw [e]
    unfold flip
    by_cases m : pick S ∈ S
    · simp [m,insert_erase m]
    · simp [m,erase_insert m]

private lemma walk_reach {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n}
    (p : G.Walk v w) {S : Finset (Fin n)} (sub : p.support.toFinset ⊆ S) :
    ∀ b ∈ p.support, Relation.ReflTransGen (fun x y => x ∈ S ∧ G.Adj x y) v b := by
  induction p with
  | nil =>
    intro b hb
    simp at hb
    subst b
    exact .refl
  | @cons a b c hab q ih =>
    have start : a ∈ S := sub (by simp)
    have sq : q.support.toFinset ⊆ S := fun x h => sub (by
      rw [List.mem_toFinset,Walk.support_cons,List.mem_cons]
      exact Or.inr (List.mem_toFinset.mp h))
    intro x hx
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl | hit
    · exact .refl
    · exact Relation.ReflTransGen.trans (.single ⟨start,hab⟩) (ih sq x hit)

private lemma cycle_of_full {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    {v : Fin n} (w : G.Walk v v) (len : w.length = n) (full : w.support.toFinset = univ) :
    w.IsHamiltonianCycle := by
  have nn : ¬w.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have tail : w.tail.support.toFinset = univ := by
    apply eq_univ_of_forall
    intro b
    have hb : b ∈ w.support := List.mem_toFinset.mp (full.symm ▸ mem_univ b)
    rw [← Walk.cons_support_tail nn, List.mem_cons] at hb
    apply List.mem_toFinset.mpr
    rcases hb with rfl | hit
    · exact w.tail.end_mem_support
    · exact hit
  have ll := w.length_support
  rw [← Walk.cons_support_tail nn, List.length_cons, len] at ll
  have nd : w.tail.support.Nodup := by
    apply List.dedup_eq_self.mp
    apply (List.dedup_sublist _).eq_of_length
    rw [← List.card_toFinset, tail, card_univ, Fintype.card_fin]
    omega
  exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨Walk.IsPath.mk' nd, by omega⟩, by simpa using len⟩

/-- Omitted sets cancel by toggling an unreachable vertex. This preserves
the entire reachable region and therefore the choice of vertex. -/
theorem pruning : H1 := by
  intro n G v w
  let R (S : Finset (Fin n)) (b : Fin n) :=
    Relation.ReflTransGen (fun x y => x ∈ S ∧ G.Adj x y) v b
  let good (S) := ∀ b, R S b
  let A := univ.filter fun S : Finset (Fin n) => w.support.toFinset ⊆ S
  let B := A.filter fun S => ¬good S
  let f (S : Finset (Fin n)) := (-1 : ℤ)^S.card
  have total : (∑ S ∈ A, f S) = if w.support.toFinset = univ then (-1 : ℤ)^n else 0 := by
    split
    next h =>
      have eq : A = {univ} := by ext S; simp [A,h,univ_subset_iff]
      simp [eq,f]
    next h =>
      obtain ⟨i,mi⟩ : ∃ i, i ∉ w.support.toFinset := by
        by_contra! all
        exact h (eq_univ_of_forall all)
      apply cancel A (fun _ => i)
      intro S hs T ht
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro j hj
      exact (ht j (by rintro rfl; contradiction)).mpr ((mem_filter.mp hs).2 hj)
  have bad : ∑ S ∈ B, f S = 0 := by
    let choose (r : Fin n → Prop) : Fin n := if h : ∃ i, ¬r i then h.choose else v
    let pick (S) := choose (R S)
    apply cancel B pick
    intro S hs T ht
    obtain ⟨hA,hbad⟩ := mem_filter.mp hs
    have sub := (mem_filter.mp hA).2
    have miss : ∃ i, ¬R S i := not_forall.mp hbad
    have no : ¬ R S (pick S) := by
      unfold pick choose
      rw [dif_pos miss]
      exact miss.choose_spec
    have eq : R T = R S := by
      funext b
      apply propext
      unfold R
      constructor
      · intro chain
        induction chain with
        | refl => exact .refl
        | @tail x y path step ih =>
          have ne : x ≠ pick S := fun e => no (e ▸ ih)
          exact ih.tail ⟨(ht x ne).mp step.1,step.2⟩
      · intro chain
        induction chain with
        | refl => exact .refl
        | @tail x y path step ih =>
          have ne : x ≠ pick S := fun e => no (e ▸ path)
          exact ih.tail ⟨(ht x ne).mpr step.1,step.2⟩
    have subT : w.support.toFinset ⊆ T := by
      intro j hj
      have m : R S j := walk_reach w sub j (List.mem_toFinset.mp hj)
      exact (ht j (fun e => no (e ▸ m))).mpr (sub hj)
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,subT⟩,?_⟩, congrArg choose eq⟩
    unfold good
    rw [eq]
    exact hbad
  have parts := sum_filter_add_sum_filter_not A good f
  change (∑ S ∈ A.filter good, f S) + (∑ S ∈ B, f S) = _ at parts
  rw [bad,add_zero] at parts
  change (∑ S ∈ univ.filter good, if w.support.toFinset ⊆ S then f S else 0) = _
  rw [← sum_filter, ← total, ← parts]
  have e : (univ.filter good).filter (fun S => w.support.toFinset ⊆ S) = A.filter good := by
    ext S
    simp [A,and_comm]
  rw [e]

/-- Swapping the two finite sums leaves exactly a signed count of spanning
walks. For length n on n vertices, with n at least three, these are cycles. -/
theorem count_walks (h : H1) {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    let D := univ.filter fun S : Finset (Fin n) =>
      ∀ b, Relation.ReflTransGen (fun x y => x ∈ S ∧ G.Adj x y) v b
    let W := G.finsetWalkLength n v v
    (∑ S ∈ D, (-1 : ℤ)^S.card *
      (W.filter (fun w => w.support.toFinset ⊆ S)).card) =
      (-1 : ℤ)^n * (W.filter (fun w => w.support.toFinset = univ)).card := by
  intro D W
  have row (S : Finset (Fin n)) : (-1 : ℤ)^S.card *
        (W.filter (fun w => w.support.toFinset ⊆ S)).card =
      ∑ w ∈ W, if w.support.toFinset ⊆ S then (-1 : ℤ)^S.card else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [row]
  rw [sum_comm]
  calc
    _ = ∑ w ∈ W, if w.support.toFinset = univ then (-1 : ℤ)^n else 0 :=
      sum_congr rfl (fun w _ => h n G v w)
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem count_cycles {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (v : Fin n) :
    let D := univ.filter fun S : Finset (Fin n) =>
      ∀ b, Relation.ReflTransGen (fun x y => x ∈ S ∧ G.Adj x y) v b
    let W := G.finsetWalkLength n v v
    (∑ S ∈ D, (-1 : ℤ)^S.card *
      (W.filter (fun w => w.support.toFinset ⊆ S)).card) =
      (-1 : ℤ)^n * (W.filter Walk.IsHamiltonianCycle).card := by
  intro D W
  have eq : W.filter (fun w => w.support.toFinset = univ) =
      W.filter Walk.IsHamiltonianCycle := by
    apply filter_congr
    intro w hw
    exact ⟨cycle_of_full hn w (mem_finsetWalkLength_iff.mp hw),
      fun cy => eq_univ_of_forall fun b => List.mem_toFinset.mpr (cy.mem_support b)⟩
  exact (count_walks pruning G v).trans (by rw [← eq])

theorem main : H1 → H2 → OMA.R_mse_4987006_R1.H2 := by
  intro h test r g n hr hg G cage iso
  obtain ⟨v,nz⟩ := test r g n hr hg G cage iso
  have size := G.degree_lt_card_verts v
  rw [cage.1 v, Fintype.card_fin] at size
  dsimp only at nz
  rw [count_walks h G v] at nz
  have pos := right_ne_zero_of_mul nz
  have ne : ((G.finsetWalkLength n v v).filter
      (fun w => w.support.toFinset = univ)).card ≠ 0 := by exact_mod_cast pos
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨len, full⟩ := mem_filter.mp hw
  exact fun _ => ⟨v, w, cycle_of_full (by omega) w (mem_finsetWalkLength_iff.mp len) full⟩

/-- The sole remaining nonvanishing problem is necessary as well. -/
theorem equivalence : OMA.R_mse_4987006_R1.H2 ↔ H2 := by
  refine ⟨?_, main pruning⟩
  intro ham r g n hr hg G cage iso
  obtain ⟨a, _, _, _⟩ := exists_egirth_eq_length.mpr
    (show ¬G.IsAcyclic by rw [← egirth_eq_top, cage.2.1]; simp)
  have size := G.degree_lt_card_verts a
  rw [cage.1 a, Fintype.card_fin] at size
  obtain ⟨v, w, hw⟩ := ham r g n hr hg G cage iso (by rw [Fintype.card_fin]; omega)
  refine ⟨v, ?_⟩
  dsimp only
  rw [count_cycles (by omega) G v]
  apply mul_ne_zero (pow_ne_zero _ (by decide))
  have len : w ∈ G.finsetWalkLength n v v :=
    mem_finsetWalkLength_iff.mpr (by simpa using hw.length_eq)
  exact_mod_cast (card_pos.mpr ⟨w, mem_filter.mpr ⟨len,hw⟩⟩ :
    0 < ((G.finsetWalkLength n v v).filter Walk.IsHamiltonianCycle).card).ne'


end OMA.R_mse_4987006_R1_H2_R3
