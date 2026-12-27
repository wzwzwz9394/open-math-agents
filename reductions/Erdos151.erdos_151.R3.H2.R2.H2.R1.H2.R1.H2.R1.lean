import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2
-- Credit: @ThatServerGuy

/-!
# The last two orders at threshold thirteen

Write N for the neighbourhood, A for adjacency in a triangle, and p for
its degree. A charge c x a records a vertex whose sole contact with N x
is a, by an edge in no triangle. The weighted contact count w gives
these edges weight two and the remaining edges weight one.

H1 uses only a cap on the free sets, a degree bound and the absence of
a triangle-free hitting subgraph. At order 61 it also needs diameter
at most two. H2 concerns only the two surviving orders and a star
satisfying the displayed charge and weight bounds. A one-vertex
exchange rules out small nonempty active links.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

lemma noGuard {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (exchange : ∀ C : Finset (Fin n), 2 * C.card ≤ n →
      (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧
        ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
          ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
      ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
        (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
        ∃ S A : Finset (Fin n), out S ∧
          A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
          (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
          n < S.card + A.card + G.cliqueTransversalNumber) :
    ∀ v, (∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      ¬ ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
        G.IsIndepSet (I : Set (Fin n)) ∧
        ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  rintro v triangle ⟨I,sub,ind,hit⟩
  have vi : v ∉ I := fun h => G.irrefl (mem_filter.mp (sub h)).2
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => (x = v ∧ y ∈ I) ∨ (y = v ∧ x ∈ I)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      rintro x (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> exact vi h⟩
  }
  have leaf {y} (e : R.Adj v y) : y ∈ I :=
    (e.resolve_right fun h => vi h.2).2
  have no {x y} (vx : R.Adj v x) (vy : R.Adj v y) (xy : R.Adj x y) : False :=
    xy.elim (fun h => vx.ne.symm h.1) (fun h => vy.ne.symm h.1)
  have tf : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases xy with ⟨hx,yi⟩ | ⟨hy,xi⟩
    · subst x
      exact no (x := y) (Or.inl ⟨rfl,yi⟩) xz yz
    · subst y
      exact no (x := x) (Or.inl ⟨rfl,xi⟩) yz xz
  have good : ∀ w ∈ ({v} : Finset (Fin n)), ∀ x ∉ ({v} : Finset (Fin n)),
      ∀ y ∉ ({v} : Finset (Fin n)), R.Adj w x → R.Adj w y → ¬ G.Adj x y := by
    intro w hw x _ y _ wx wy xy
    obtain rfl := mem_singleton.mp hw
    exact ind (leaf wx) (leaf wy) xy.ne xy
  obtain ⟨S,A,out,asub,ane,_,sep,large⟩ := exchange {v} (by simpa using hn)
    ⟨v,mem_singleton_self _,triangle⟩ R tf good
  have eq : A = {v} := eq_of_subset_of_card_le asub (by
    rw [card_singleton]
    exact card_pos.mpr ane)
  subst A
  have vo : v ∉ S := fun h => mem_compl.mp (out.1 h) (mem_singleton_self _)
  have cover : G.IsCliqueTransversal (insert v S)ᶜ := by
    intro t ht
    by_contra! miss
    have inside (x : Fin n) (hx : x ∈ t) : x ∈ insert v S :=
      not_not.mp (fun h => miss x hx (mem_compl.mpr h))
    by_cases vt : v ∈ t
    · obtain ⟨x,hx⟩ := hit t ht vt
      obtain ⟨xt,xi⟩ := mem_inter.mp hx
      have xs := (mem_insert.mp (inside x xt)).resolve_left (fun e => vi (e ▸ xi))
      exact sep v (mem_singleton_self _) x xs (Or.inl ⟨rfl,xi⟩)
    have ts : t ⊆ S := fun x hx =>
      (mem_insert.mp (inside x hx)).resolve_left (fun e => vt (e ▸ hx))
    obtain ⟨z,_,all⟩ := out.2 t ts ht.1.1 ht.2
    have bigger : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => all y hy
    exact G.irrefl (all z (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)))
  have bound : G.cliqueTransversalNumber ≤ ((insert v S)ᶜ : Finset (Fin n)).card :=
    csInf_le' ⟨_,cover,rfl⟩
  have small := card_le_univ (insert v S)
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem vo] at bound
  rw [Fintype.card_fin,card_insert_of_notMem vo] at small
  rw [card_singleton] at large
  omega

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let V := Fin n
  let N := fun v => univ.filter (G.Adj v)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let c := fun (x a : V) =>
    if ∃ y ∉ N x, G.Adj y a ∧ ¬ A y a ∧ ∀ b ∈ N x, G.Adj y b → b = a
    then (1 : ℕ) else 0
  61 ≤ n → (62 ≤ n ∨ ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ S : Finset V, (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) →
  (¬ ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  n ≤ 62 ∧ (∀ v, p v ≤ 4 → ∃ I : Finset V, I ⊆ N v ∧ G.IsIndepSet (I : Set V) ∧
    ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty) ∧
  ∃ v,
    let S := N v
    let P := univ.filter (A v)
    let w := fun y => 2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
    let r := ∑ x ∈ P, c x v
    let t := ∑ x ∈ P, c v x
    let loss := ∑ x ∈ S \ P, (12 - (N x).card)
    S.card = 12 ∧ P.card = 8 ∧ (∀ x ∈ P, 8 ≤ p x) ∧ r ≤ 2*loss ∧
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
  61 ≤ n → n ≤ 62 → (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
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

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro locate exclude m G _V _h _tau dia pair lo _hi hh _jump deg nohit _core _wt exchange
  by_contra! bad
  have cap (S : Finset (Fin (m+1))) (free : ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) :
      S.card ≤ 12 := by
    have cover : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,h⟩ := not_subset.mp (free _ ht)
      exact ⟨x,hx,mem_compl.mpr h⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
    rw [card_compl,Fintype.card_fin] at h
    omega
  have bound (x : Fin (m+1)) : (univ.filter (G.Adj x)).card ≤ 12 := by
    have := deg x
    omega
  have nh : ¬ ∃ F : SimpleGraph (Fin (m+1)), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
    rintro ⟨F,_,tf,h⟩
    exact nohit ⟨F,tf,h⟩
  obtain ⟨small,links,star⟩ := locate _ G lo (.inr dia) cap bound nh
  have ng := noGuard G (by omega) (fun C sz touch => (exchange C sz touch).1)
  refine exclude _ G lo small dia cap bound nh ?_ ng ?_ (fun C sz touch => (exchange C sz touch).1) star
  · intro v
    by_cases tri : ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y
    · right
      by_contra! few
      exact ng v tri (links v (Nat.le_of_lt_succ few))
    · left
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
      exact tri ⟨x,y,vx,vy,xy⟩
  · intro u v C edges
    have := pair u v C edges
    omega

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1
