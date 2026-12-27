import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @ThatServerGuy

/-!
# A partner bound and the remaining order at threshold thirteen

H1 excludes the weighted star from order 62 onward. It does not need
the exchange hypothesis, diameter, hitting obstruction or the individual
lower bounds on the active neighbours of the centre.

H2 retains just order 61 and imposes a further restriction at every
active edge uv. The neighbours of u missed by v must contain an edge.
Otherwise those neighbours would be independent, and a maximal clique
through u avoiding them could be extended by v.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

lemma outside_pair {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (uv : G.Adj u v)
    (miss : ¬ ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj u) ∧
      G.IsIndepSet (I : Set (Fin n)) ∧
      ∀ t, G.IsBigMaximalClique t → u ∈ t → (t ∩ I).Nonempty) :
    ∃ x y, G.Adj u x ∧ G.Adj u y ∧ G.Adj x y ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y := by
  by_contra absent
  let I := (univ.filter (G.Adj u)).filter fun x => ¬ G.Adj v x
  have lookup (x) (hx : x ∈ I) : G.Adj u x ∧ ¬ G.Adj v x :=
    ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  apply miss
  refine ⟨I,filter_subset _ _,?_,?_⟩
  · intro x hx y hy _ xy
    exact absent ⟨x,y,(lookup x hx).1,(lookup y hy).1,xy,(lookup x hx).2,(lookup y hy).2⟩
  intro t ht ut
  by_contra dis
  have all (x) (hx : x ∈ t) : G.Adj v x := by
    by_cases eq : u = x
    · exact eq ▸ uv.symm
    by_contra no
    exact dis ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ht.1.1 ut hx eq⟩,no⟩⟩⟩
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have vt : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self _ _)
  exact G.irrefl (all v vt)

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let V := Fin n
  let N := fun v => univ.filter (G.Adj v)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let c := fun (x a : V) =>
    if ∃ y ∉ N x, G.Adj y a ∧ ¬ A y a ∧ ∀ b ∈ N x, G.Adj y b → b = a
    then (1 : ℕ) else 0
  62 ≤ n →
  (∀ S : Finset V, (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) →
  (∀ v, p v = 0 ∨ 5 ≤ p v) →
  ¬ ∃ v,
    let S := N v
    let P := univ.filter (A v)
    let w := fun y => 2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
    let r := ∑ x ∈ P, c x v
    let t := ∑ x ∈ P, c v x
    let loss := ∑ x ∈ S \ P, (12 - (N x).card)
    S.card = 12 ∧ P.card = 8 ∧
    4*n + t + (∑ y ∈ Sᶜ, (w y - 4)) + (∑ x ∈ S \ P, p x) + 2*loss ≤
      248 + r + ∑ y ∈ Sᶜ, (4 - w y)

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let V := Fin n
  let N := fun v => univ.filter (G.Adj v)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let c := fun (x a : V) =>
    if ∃ y ∉ N x, G.Adj y a ∧ ¬ A y a ∧ ∀ b ∈ N x, G.Adj y b → b = a
    then (1 : ℕ) else 0
  n = 61 → (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ S : Finset V, (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) →
  (¬ ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∀ v, p v = 0 ∨ 5 ≤ p v) →
  (∀ v, (∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) → ¬ ∃ I : Finset V, I ⊆ N v ∧ G.IsIndepSet (I : Set V) ∧
    ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty) →
  (∀ (u v : V) (C : Finset V),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card ≤ 12) →
  (∀ C : Finset V, 2*C.card ≤ n →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    ∀ R : SimpleGraph V, R.CliqueFree 3 →
    (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
    ∃ S B : Finset V, (S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set V) → 2 ≤ t.card →
      ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧ B ⊆ C ∧ B.Nonempty ∧ R.IsIndepSet (B : Set V) ∧
      (∀ v ∈ B, ∀ x ∈ S, ¬ R.Adj v x) ∧ n < S.card + B.card + G.cliqueTransversalNumber) →
  (∀ u v, A u v → ∃ x y, G.Adj u x ∧ G.Adj u y ∧ G.Adj x y ∧
    ¬ G.Adj v x ∧ ¬ G.Adj v y) →
  ¬ ∃ v,
    let S := N v
    let P := univ.filter (A v)
    let w := fun y => 2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
    let r := ∑ x ∈ P, c x v
    let t := ∑ x ∈ P, c v x
    let loss := ∑ x ∈ S \ P, (12 - (N x).card)
    S.card = 12 ∧ P.card = 8 ∧ (∀ x ∈ P, 8 ≤ p x) ∧ r ≤ 2*loss ∧
    4*n + t + (∑ y ∈ Sᶜ, (w y - 4)) + (∑ x ∈ S \ P, p x) + 2*loss ≤
      248 + r + ∑ y ∈ Sᶜ, (4 - w y)

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro many last n G _V _N _A _p _c lo _hi dia cap deg nh pos ng pair ex
  by_cases large : 62 ≤ n
  · rintro ⟨v,size,q,_,_,pressure⟩
    exact many n G large cap deg pos ⟨v,size,q,pressure⟩
  refine last n G (by omega) dia cap deg nh pos ng pair ex ?_
  intro u v act
  obtain ⟨uv,w,uw,vw⟩ := act
  exact outside_pair G u v uv (ng u ⟨v,w,uv,uw,vw⟩)

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
