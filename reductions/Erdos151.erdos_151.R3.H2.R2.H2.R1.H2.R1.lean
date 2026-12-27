import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2
-- Credit: @ThatServerGuy

/-
# The thirteenth threshold and simultaneous independent attachments

H1 is the unconditional range at threshold thirteen from order 66.
H2 retains orders 61 through 65 and H3 treats larger thresholds.
The latter cases have an additional restriction on independent sets
meeting the largest free sets in the exterior of a deleted region.

Each template vertex can be joined to a prescribed independent list,
provided that adjacent template vertices use disjoint lists. At the
tight exterior cap, the selected template set must be maximum independent.
It therefore meets the closed neighbourhood of any vertex z. Attach one
list to z and a second disjoint list to every neighbour of z. Some
largest exterior free set must miss one of the two lists.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1
open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

lemma lists (exchange : ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
    (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
    ∃ S A : Finset (Fin n), S ⊆ Cᶜ ∧
      (∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧
      A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
      (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
      n < S.card + A.card + G.cliqueTransversalNumber) :
  ∀ T : SimpleGraph (Fin n), T.CliqueFree 3 →
  ∀ L : Fin n → Finset (Fin n),
    (∀ v ∈ C, G.IsIndepSet (L v : Set (Fin n))) →
    (∀ v ∈ C, ∀ w ∈ C, T.Adj v w → Disjoint (L v) (L w)) →
    ∃ S A : Finset (Fin n), (S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
    ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧ A ⊆ C ∧ A.Nonempty ∧
      T.IsIndepSet (A : Set (Fin n)) ∧ (∀ a ∈ A, Disjoint S (L a)) ∧
      n < S.card + A.card + G.cliqueTransversalNumber := by
  intro T tf L independent dis
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => if x ∈ C then (if y ∈ C then T.Adj x y else y ∈ L x)
                       else (if y ∈ C then x ∈ L y else False)
    symm := ⟨by
      intro x y e
      by_cases a : x ∈ C <;> by_cases b : y ∈ C <;>
        simp [a,b] at e ⊢ <;> first | exact e | exact e.symm⟩
    loopless := ⟨by
      intro x e
      by_cases a : x ∈ C <;> simp [a] at e⟩
  }
  have inner {x y} (a : x ∈ C) (b : y ∈ C) : R.Adj x y ↔ T.Adj x y := by simp [R,a,b]
  have cross {x y} (a : x ∈ C) (b : y ∉ C) : R.Adj x y ↔ y ∈ L x := by simp [R,a,b]
  have outer {x y} (a : x ∉ C) (b : y ∉ C) : ¬ R.Adj x y := by simp [R,a,b]
  have two {x y z} (a : x ∈ C) (b : y ∈ C) (c : z ∉ C)
      (xy : R.Adj x y) (xz : R.Adj x z) (yz : R.Adj y z) : False :=
    disjoint_left.mp (dis x a y b ((inner a b).mp xy)) ((cross a c).mp xz) ((cross b c).mp yz)
  have free : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp ht
    by_cases a : x ∈ C
    · by_cases b : y ∈ C
      · by_cases c : z ∈ C
        · exact tf _ (is3Clique_triple_iff.mpr
            ⟨(inner a b).mp xy,(inner a c).mp xz,(inner b c).mp yz⟩)
        · exact two a b c xy xz yz
      · by_cases c : z ∈ C
        · exact two a c b xz xy yz.symm
        · exact outer b c yz
    · by_cases b : y ∈ C
      · by_cases c : z ∈ C
        · exact two b c a yz xy.symm xz.symm
        · exact outer a c xz
      · exact outer a b xy
  have compat : ∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y := by
    intro v a x b y c vx vy xy
    exact independent v a ((cross a b).mp vx) ((cross a c).mp vy) xy.ne xy
  obtain ⟨S,A,ext,cl,sub,ne,ind,safe,sz⟩ :=
    exchange R free compat
  refine ⟨S,A,⟨ext,cl⟩,sub,ne,?_,?_,sz⟩
  · intro x hx y hy nxy xy
    exact ind hx hy nxy ((inner (sub hx) (sub hy)).mpr xy)
  · intro x hx
    exact disjoint_left.mpr fun y hy mem =>
      safe x hx y hy ((cross (sub hx) (mem_compl.mp (ext hy))).mpr mem)

lemma avoid (t : ∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) (h : ∀ T : SimpleGraph (Fin n), T.CliqueFree 3 →
  ∀ L : Fin n → Finset (Fin n),
    (∀ v ∈ C, G.IsIndepSet (L v : Set (Fin n))) →
    (∀ v ∈ C, ∀ w ∈ C, T.Adj v w → Disjoint (L v) (L w)) →
    ∃ S A : Finset (Fin n), (S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
    ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧ A ⊆ C ∧ A.Nonempty ∧
      T.IsIndepSet (A : Set (Fin n)) ∧ (∀ a ∈ A, Disjoint S (L a)) ∧
      n < S.card + A.card + G.cliqueTransversalNumber) :
  ∀ T : SimpleGraph (Fin n), T.CliqueFree 3 →
  ∀ k : ℕ, (∀ A ⊆ C, T.IsIndepSet (A : Set (Fin n)) → A.card ≤ k) →
  (∀ S : Finset (Fin n), (S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
    ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) → S.card + k + G.cliqueTransversalNumber ≤ n + 1) →
  ∀ I J : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
    G.IsIndepSet (J : Set (Fin n)) → Disjoint I J →
    ∃ S : Finset (Fin n), (S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
    ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) ∧ (Disjoint S I ∨ Disjoint S J) ∧
      n < S.card + k + G.cliqueTransversalNumber := by
  intro T tf k cap tight I J ip jp dij
  obtain ⟨z,zc,_⟩ := t
  let L : Fin n → Finset (Fin n) := fun v => if v = z then I else if T.Adj z v then J else ∅
  have ind : ∀ v ∈ C, G.IsIndepSet (L v : Set (Fin n)) := by
    intro v _
    unfold L
    split
    · exact ip
    split
    · exact jp
    · intro x hx
      exact False.elim (notMem_empty x hx)
  have sep : ∀ v ∈ C, ∀ w ∈ C, T.Adj v w → Disjoint (L v) (L w) := by
    intro v _ w _ vw
    by_cases a : v = z
    · subst v
      simpa [L,vw,vw.ne.symm] using dij
    by_cases b : w = z
    · subst w
      simpa [L,vw.symm,a] using dij.symm
    by_cases c : T.Adj z v
    · have d : ¬ T.Adj z w := fun zw => tf _ (is3Clique_triple_iff.mpr ⟨c,zw,vw⟩)
      simp [L,a,b,c,d]
    · simp [L,a,c]
  obtain ⟨S,A,ext,sub,_,indA,miss,sz⟩ := h T tf L ind sep
  by_cases member : z ∈ A
  · exact ⟨S,ext,.inl (by simpa [L] using miss z member),by have := cap A sub indA; omega⟩
  by_cases meet : ∃ w ∈ A, T.Adj z w
  · obtain ⟨w,wa,zw⟩ := meet
    exact ⟨S,ext,.inr (by simpa [L,zw,zw.ne.symm] using miss w wa),
      by have := cap A sub indA; omega⟩
  have plus : T.IsIndepSet (↑(insert z A) : Set (Fin n)) := by
    intro u hu v hv ne uv
    rcases mem_insert.mp hu with rfl | ma <;> rcases mem_insert.mp hv with rfl | mb
    · exact ne rfl
    · exact meet ⟨v,mb,uv⟩
    · exact meet ⟨u,ma,uv.symm⟩
    · exact indA ma mb ne uv
  have incr := cap _ (insert_subset zc sub) plus
  rw [card_insert_of_notMem member] at incr
  have hi := tight S ext
  omega
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 66 ≤ n → Erdos151.H n = 13 →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

def H2 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  let V := Fin (m+1)
  let h := Erdos151.H (m+1)
  let τ := G.cliqueTransversalNumber
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : V) (C : Finset V),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < h) →
  61 ≤ m+1 → m+1 ≤ 65 → h = 13 →
  Erdos151.H m < h →
  (∀ v, (univ.filter (G.Adj v)).card < h) →
  (¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∃ U : Finset V, U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) →
  (∀ S : Finset V,
    (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S) →
    (∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card) →
    6 * (m + 1 - S.card) + (∑ a ∈ S, (S.filter (G.Adj a)).card) ≤
      2 * ((h - 1) * S.card) + 4 * (Sᶜ.filter fun x =>
        ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S).card) →
  (∀ C : Finset V, 2 * C.card ≤ m+1 →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    let out := fun S : Finset V => S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set V) → 2 ≤ t.card →
      ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
    (∀ R : SimpleGraph V, R.CliqueFree 3 →
      (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
      ∃ S A : Finset V, out S ∧
        A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set V) ∧
        (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
        m+1 < S.card + A.card + τ) ∧
    (∀ T : SimpleGraph V, T.CliqueFree 3 →
      ∀ k : ℕ, (∀ A ⊆ C, T.IsIndepSet (A : Set V) → A.card ≤ k) →
      (∀ S : Finset V, out S → S.card + k + τ ≤ (m+1) + 1) →
      ∀ I J : Finset V, G.IsIndepSet (I : Set V) →
        G.IsIndepSet (J : Set V) → Disjoint I J →
        ∃ S : Finset V, out S ∧ (Disjoint S I ∨ Disjoint S J) ∧
          m+1 < S.card + k + τ)) →
  τ ≤ (m+1) - h

def H3 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  let V := Fin (m+1)
  let h := Erdos151.H (m+1)
  let τ := G.cliqueTransversalNumber
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : V) (C : Finset V),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < h) →
  61 ≤ m+1 → 14 ≤ h →
  Erdos151.H m < h →
  (∀ v, (univ.filter (G.Adj v)).card < h) →
  (¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∃ U : Finset V, U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) →
  (∀ S : Finset V,
    (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S) →
    (∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card) →
    6 * (m + 1 - S.card) + (∑ a ∈ S, (S.filter (G.Adj a)).card) ≤
      2 * ((h - 1) * S.card) + 4 * (Sᶜ.filter fun x =>
        ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S).card) →
  (∀ C : Finset V, 2 * C.card ≤ m+1 →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    let out := fun S : Finset V => S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set V) → 2 ≤ t.card →
      ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
    (∀ R : SimpleGraph V, R.CliqueFree 3 →
      (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
      ∃ S A : Finset V, out S ∧
        A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set V) ∧
        (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
        m+1 < S.card + A.card + τ) ∧
    (∀ T : SimpleGraph V, T.CliqueFree 3 →
      ∀ k : ℕ, (∀ A ⊆ C, T.IsIndepSet (A : Set V) → A.card ≤ k) →
      (∀ S : Finset V, out S → S.card + k + τ ≤ (m+1) + 1) →
      ∀ I J : Finset V, G.IsIndepSet (I : Set V) →
        G.IsIndepSet (J : Set V) → Disjoint I J →
        ∃ S : Finset V, out S ∧ (Disjoint S I ∨ Disjoint S J) ∧
          m+1 < S.card + k + τ)) →
  τ ≤ (m+1) - h

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1.H2 := by
  intro many few higher m G diam pair hn h jump deg nohit core weighted exchange
  have restrict := fun (C : Finset (Fin (m+1))) (size : 2*C.card ≤ m+1)
    (touch : ∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) => avoid (G := G) (C := C) touch
      (lists (G := G) (C := C) (exchange C size touch))
  by_cases big : 14 ≤ Erdos151.H (m+1)
  · exact higher m G diam pair hn big jump deg nohit core weighted
      (fun C size touch => ⟨fun R tf ok => by
        obtain ⟨S,A,u,e,r⟩ := exchange C size touch R tf ok
        exact ⟨S,A,⟨u,e⟩,r⟩, restrict C size touch⟩)
  have eq : Erdos151.H (m+1) = 13 := by omega
  by_cases far : 66 ≤ m+1
  · exact many _ G far eq
  exact few m G diam pair hn (by omega) eq jump deg nohit core weighted
      (fun C size touch => ⟨fun R tf ok => by
        obtain ⟨S,A,u,e,r⟩ := exchange C size touch R tf ok
        exact ⟨S,A,⟨u,e⟩,r⟩, restrict C size touch⟩)

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1
