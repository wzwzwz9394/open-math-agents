import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1

-- Credit: @ThatServerGuy

/-!
# Exchange at a set of vertices

Compare graphs on the same vertex set by the number of triangles.
A free set contains no maximal clique with two or more vertices.
On changing all edges meeting a prescribed set, a larger free set
decomposes into an independent part inside and a part free in the
induced graph outside. The theorem makes no assumption on Ramsey
numbers or on the sizes of cliques.
-/
namespace Multi151
open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G F R : SimpleGraph (Fin n)} {C : Finset (Fin n)}

private lemma largest (D : SimpleGraph (Fin n)) :
    ∃ L : Finset (Fin n), L.card + D.cliqueTransversalNumber = n ∧
      ∀ t ⊆ L, D.IsClique (t : Set (Fin n)) → 2 ≤ t.card → ∃ z, ∀ y ∈ t, D.Adj z y := by
  have hu : D.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨x,_,hx,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x,hx,mem_univ _⟩
  obtain ⟨X,hX,eq⟩ := Nat.sInf_mem (s := {k | ∃ X, D.IsCliqueTransversal X ∧ X.card = k})
    ⟨_,univ,hu,rfl⟩
  change X.card = D.cliqueTransversalNumber at eq
  refine ⟨Xᶜ,?_,?_⟩
  · rw [card_compl,Fintype.card_fin,← eq,Nat.sub_add_cancel (by simpa using card_le_univ X)]
  intro T sub cl c
  by_contra! no
  have big : D.IsBigMaximalClique T := by
    refine ⟨⟨cl,?_⟩,c⟩
    intro Z cz tz x hx
    by_contra xt
    obtain ⟨y,hy,non⟩ := no x
    exact non (cz hx (tz hy) (fun e => xt (e.symm ▸ hy)))
  obtain ⟨x,xt,hx⟩ := hX T big
  exact mem_compl.mp (sub xt) hx

private lemma cap (S : Finset (Fin n))
    (free : ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x) :
    S.card + G.cliqueTransversalNumber ≤ n := by
  have cover : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    by_contra! miss
    have ts : t ⊆ S := fun x hx => not_not.mp (fun h => miss _ hx (mem_compl.mpr h))
    obtain ⟨x,_,hx⟩ := free t ts ht.1.1 ht.2
    have ext : G.IsClique (↑(insert x t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => hx y hy
    have xt : x ∈ t := ht.1.2 ext (subset_insert _ _) (mem_insert_self _ _)
    exact (hx x xt).ne rfl
  have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
    Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
  rw [card_compl,Fintype.card_fin] at h
  have hs := card_le_univ S
  rw [Fintype.card_fin] at hs
  omega

private lemma remove_triangles
    (old : ∀ {a b}, a ∉ C → b ∉ C → (F.Adj a b ↔ G.Adj a b))
    (no : ∀ {v x y}, v ∈ C → F.Adj v x → F.Adj v y → F.Adj x y → False)
    (hit : ∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) :
    (F.cliqueFinset 3).card < (G.cliqueFinset 3).card := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro t h
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp h)
    have ha := fun h => no h ab ac bc
    have hb := fun h => no h ab.symm bc ac
    have hc := fun h => no h ac.symm bc.symm ab
    exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨(old ha hb).mp ab,(old ha hc).mp ac,(old hb hc).mp bc⟩)
  · intro inc
    obtain ⟨v,hv,x,y,vx,vy,xy⟩ := hit
    have h : ({v,x,y} : Finset (Fin n)) ∈ G.cliqueFinset 3 :=
      mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨vx,vy,xy⟩)
    obtain ⟨e,f,g⟩ := is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp (inc h))
    exact no hv e f g

theorem block_exchange : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1.H1 := by
  intro n G minimal C hit R tf compatible
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => if a ∈ C ∨ b ∈ C then R.Adj a b else G.Adj a b
    symm := ⟨by
      intro a b h
      by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
        simp [ha,hb] at h ⊢ <;> exact h.symm⟩
    loopless := ⟨by
      intro a h
      split at h <;> exact h.ne rfl⟩
  }
  have old {a b} (ha : a ∉ C) (hb : b ∉ C) : F.Adj a b ↔ G.Adj a b := by simp [F,ha,hb]
  have new {a b} (ha : a ∈ C) : F.Adj a b ↔ R.Adj a b := by simp [F,ha]
  have no {v x y} (h : v ∈ C) (vx : F.Adj v x) (vy : F.Adj v y) (xy : F.Adj x y) : False := by
    have a := (new h).mp vx
    have b := (new h).mp vy
    have ne (z : R.Adj x y) := tf _ (is3Clique_triple_iff.mpr ⟨a,b,z⟩)
    by_cases hx : x ∈ C
    · exact ne ((new hx).mp xy)
    by_cases hy : y ∈ C
    · exact ne ((new hy).mp xy.symm).symm
    exact compatible v h x hx y hy a b ((old hx hy).mp xy)
  have strict := minimal F (remove_triangles old no hit)
  obtain ⟨L,sz,fr⟩ := largest F
  let S := L \ C
  let A := L ∩ C
  have sz' : n < S.card + A.card + G.cliqueTransversalNumber := by
    have eq : S.card + A.card = L.card := card_sdiff_add_card_inter L C
    omega
  have ext : ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
        ∃ z ∉ C, ∀ x ∈ t, G.Adj z x := by
    intro t hs cl c
    have nx {x} (hx : x ∈ t) := (mem_sdiff.mp (hs hx)).2
    have cl' : F.IsClique (t : Set (Fin n)) := fun _ ha _ hb ne =>
      (old (nx ha) (nx hb)).mpr (cl ha hb ne)
    obtain ⟨z,hz⟩ := fr t (hs.trans sdiff_subset) cl' c
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp c
    have nz := fun h => no h (hz a ha) (hz b hb) (cl' ha hb ne)
    exact ⟨z,nz,fun x hx => (old nz (nx hx)).mp (hz x hx)⟩
  have safe {v x} (hv : v ∈ A) (hx : x ∈ L) (adj : R.Adj v x) : False := by
    obtain ⟨vl,vc⟩ := mem_inter.mp hv
    have vx := (new vc).mpr adj
    have cl : F.IsClique (({v,x} : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert,coe_singleton,isClique_pair]
      exact fun _ => vx
    obtain ⟨z,hz⟩ := fr {v,x} (insert_subset vl (singleton_subset_iff.mpr hx))
      cl (by rw [card_pair vx.ne])
    exact no vc vx (hz v (by simp)).symm (hz x (by simp)).symm
  refine ⟨S,A,fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,ext,inter_subset_right,?_,?_,?_,sz'⟩
  · have := cap S ext
    exact card_pos.mp (by omega)
  · exact fun _ hv _ hx _ => safe hv (mem_inter.mp hx).1
  · exact fun _ hv _ hx => safe hv (mem_sdiff.mp hx).1

end Multi151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1.H1 :=
  Multi151.block_exchange
