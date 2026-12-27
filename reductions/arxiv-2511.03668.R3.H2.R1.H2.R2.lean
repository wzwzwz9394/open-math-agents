import OMAReductions.R_arxiv_2511_03668_R3_H2_R1
import Mathlib

/-!
# A spectral bound for covering by short triples, pairs and singletons

For a short graph with adjacency matrix A, use S = 2k I + 2A - J.
The trace, Frobenius norm and a bound on rank constrain each negative
eigenvalue. Its lower bound forces a vertex of large degree in every
induced graph. Remove short triangles and apply Tutte to the remainder.

For two-distance sets with the squared distance ratio 5/6 and ambient
dimension at most 63, this covers the whole range n ≥ 2d+3.
The arithmetic conditions for smaller k are also sharpened.

Source: O. Musin, https://arxiv.org/abs/2511.03668
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-2511.03668.R3.H2.R1.lean (via LTS Wiki)
-- We use the distance expansion and rank lemma of @William7743.
-- Source: https://github.com/Antimony67/open-math-agents/blob/9dcbcc590150631ef70c775ac0b13caaa4a2ba51/reductions/arxiv-2511.03668.R3.H2.R1.H1.R2.lean
-- The matching completion and real spectral identities below are reused
-- from our companion work on the smaller cardinality range.

namespace OMA.R_arxiv_2511_03668_R3_H2_R1_H2_R2
open SimpleGraph Matrix
open OMA.R_arxiv_2511_03668_R3_H2_R1

section Pairing

variable {V : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos628.erdos_628.R2.H1.lean#L23-L40 (via LTS Wiki)
-- This count and the dummy-vertex argument below follow the Tutte-Berge
-- proof adapted from Juan Pablo Traverso Gianini, jtraverso/berge-matching.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos757.erdos_757.variants.lowerBound.R1.H1.R1.H3.R1.H1.lean (author @AlexZander-666)
open Finset in
private lemma ncard_verts_eq_two_mul [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have h := M.spanningCoe.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    split_ifs with hv
    · exact (Subgraph.isMatching_iff_forall_degree.1 hM) v hv
    · exact Subgraph.degree_of_notMem_verts hv
  simp only [hdeg, Finset.sum_boole, Nat.cast_id] at h
  have e1 : M.verts.ncard = #{x | x ∈ M.verts} := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp
  have e2 : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  rw [e1, e2, h]

lemma pair_color [Fintype V] (G : SimpleGraph V) {m : ℕ} (hn : Fintype.card V = 2*m)
    (M : G.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ c : V → Fin m, (∀ v w, v ≠ w → c v = c w → G.Adj v w) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  have h := ncard_verts_eq_two_mul hM.1
  rw [hM.2.verts_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hsize : Fintype.card M.edgeSet = m := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  let e := Fintype.equivFinOfCardEq hsize
  choose f hf using fun v => (Subgraph.isPerfectMatching_iff.mp hM v).exists
  let q : V → M.edgeSet := fun v => ⟨s(v,f v),Subgraph.mem_edgeSet.mpr (hf v)⟩
  have hmate (v w : V) (hvw : v ≠ w) (he : e (q v) = e (q w)) : f v = w := by
    have hq : s(v,f v) = s(w,f w) := congrArg Subtype.val (e.injective he)
    rcases Sym2.eq_iff.mp hq with h₁ | h₂
    · exact (hvw h₁.1).elim
    · exact h₂.2
  refine ⟨fun v => e (q v), ?_, ?_⟩
  · intro v w hvw he
    exact hmate v w hvw he ▸ (hf v).adj_sub
  · intro v x y hx hy ex ey
    exact (hmate v x hx ex).symm.trans (hmate v y hy ey)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/Erdos628.erdos_628.R2.H1.lean#L133-L188 (via LTS Wiki)
lemma card_deleteVerts_add [Finite V] (G : SimpleGraph V) (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
  have : ((⊤ : G.Subgraph).deleteVerts U).verts = Uᶜ := by ext; simp
  rw [this, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]

set_option maxHeartbeats 950000 in
/-- Complete to 2m vertices by universal vertices, then apply Tutte.
A remaining dummy makes the deleted graph connected. Otherwise use the
odd component estimate on the surviving original vertices. -/
theorem pair_with_dummies [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hn : Fintype.card V ≤ 2*m)
    (hc : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (e : W → V),
      Function.Injective e → (∀ i j, G.Adj (e i) (e j) → H.Adj i j) →
        Fintype.card W + H.oddComponents.ncard ≤ 2*m) :
    ∃ c : V → Fin m, (∀ v w, v ≠ w → c v = c w → G.Adj v w) ∧
      ∀ v x y, v ≠ x → v ≠ y → c v = c x → c v = c y → x = y := by
  classical
  let l := 2*m - Fintype.card V
  let A : SimpleGraph (V ⊕ Fin l) :=
    { Adj := fun x y => x ≠ y ∧ ∀ a b, x = .inl a → y = .inl b → G.Adj a b
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b hx hy => (h.2 b a hy hx).symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hsize : Fintype.card (V ⊕ Fin l) = 2*m := by
    rw [Fintype.card_sum,Fintype.card_fin]
    unfold l
    omega
  have hpm : ∃ M : A.Subgraph, M.IsPerfectMatching := by
    apply SimpleGraph.tutte.mpr
    intro U
    let W := ((⊤ : A.Subgraph).deleteVerts U).verts
    let H := ((⊤ : A.Subgraph).deleteVerts U).coe
    have hsum : Fintype.card W + U.ncard = 2*m := by
      rw [← Nat.card_eq_fintype_card,card_deleteVerts_add,Nat.card_eq_fintype_card,hsize]
    by_cases hall : ∀ i, (Sum.inr i : V ⊕ Fin l) ∈ U
    · have real (x : W) : ∃ v : V, x.val = Sum.inl v := by
        obtain ⟨x,hx⟩ := x
        have hnx : x ∉ U := by simpa [W] using hx
        cases x with
        | inl v => exact ⟨v,rfl⟩
        | inr i => exact (hnx (hall i)).elim
      choose e he using real
      have hi : Function.Injective e := by
        intro x y hxy
        exact Subtype.ext ((he x).trans ((congrArg Sum.inl hxy).trans (he y).symm))
      have ha (x y : W) (hxy : G.Adj (e x) (e y)) : H.Adj x y := by
        have hx : x.val ∉ U := by simpa [W] using x.property
        have hy : y.val ∉ U := by simpa [W] using y.property
        have hadj : A.Adj x.val y.val := by
          rw [he x, he y]
          refine ⟨fun h => hxy.ne (Sum.inl_injective h), ?_⟩
          rintro a b h1 h2
          cases h1; cases h2; exact hxy
        simpa only [H, Subgraph.coe_adj,Subgraph.deleteVerts_adj,Subgraph.top_adj,
          Subgraph.verts_top,Set.mem_univ,true_and] using And.intro hx (And.intro hy hadj)
      have := hc W H e hi ha
      change ¬ U.ncard < H.oddComponents.ncard
      omega
    · push Not at hall
      obtain ⟨i,hi⟩ := hall
      have hj : (Sum.inr i : V ⊕ Fin l) ∈ W := by simpa [W] using hi
      have hconn : ∀ x : W, H.connectedComponentMk x = H.connectedComponentMk ⟨_,hj⟩ := by
        rintro ⟨x,hx⟩
        by_cases hxi : x = Sum.inr i
        · subst x; rfl
        apply ConnectedComponent.connectedComponentMk_eq_of_adj
        have hx' : x ∉ U := by simpa [W] using hx
        simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top,
          Set.mem_univ,true_and,Subgraph.top_adj]
        exact ⟨hx',hi,hxi,fun _ _ _ h => by cases h⟩
      have hle : H.oddComponents.ncard ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).2 fun c _ c' _ => ?_
        induction c using ConnectedComponent.ind
        induction c' using ConnectedComponent.ind
        exact (hconn _).trans (hconn _).symm
      intro hbad
      change U.ncard < H.oddComponents.ncard at hbad
      have hodd : Odd H.oddComponents.ncard := by
        rw [show H.oddComponents.ncard = 1 by omega]
        exact odd_one
      rw [odd_ncard_oddComponents] at hodd
      change Odd (Nat.card W) at hodd
      rw [Nat.card_eq_fintype_card,Nat.odd_iff] at hodd
      omega
  obtain ⟨M,hm⟩ := hpm
  obtain ⟨c,hcol,hpair⟩ := pair_color A hsize M hm
  refine ⟨fun v => c (Sum.inl v), ?_, ?_⟩
  · intro v w hne heq
    exact (hcol (Sum.inl v) (Sum.inl w) (fun h => hne (Sum.inl_injective h)) heq).2 v w rfl rfl
  · intro v x y hx hy ex ey
    exact Sum.inl_injective (hpair (Sum.inl v) (Sum.inl x) (Sum.inl y)
      (fun h => hx (Sum.inl_injective h)) (fun h => hy (Sum.inl_injective h)) ex ey)

end Pairing

section Cliques

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q : ℕ}

theorem independent_bound
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (s : Finset V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j) : s.card ≤ q := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨i, hi, hb⟩ := hd s h
  have hempty : s.filter (G.Adj i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hs i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  simpa [hempty] using hb

set_option maxHeartbeats 1300000 in
/-- In a triangle-free restriction, all neighbors of a vertex and one
representative of each other component form an independent set. This
also works for the component relation of a supergraph H. -/
theorem triangle_free_bound
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (W : Type) [Fintype W] (H : SimpleGraph W) (e : W → V) (he : Function.Injective e)
    (hmap : ∀ i j, G.Adj (e i) (e j) → H.Adj i j)
    (ht : ∀ i j k, G.Adj (e i) (e j) → G.Adj (e i) (e k) → ¬ G.Adj (e j) (e k)) :
    Fintype.card W + 3 * H.oddComponents.ncard ≤ 4*q := by
  classical
  let C := H.ConnectedComponent
  letI : Fintype C := Fintype.ofFinite C
  let f : W → C := H.connectedComponentMk
  have onto : Function.Surjective f := fun c => c.exists_rep
  choose r hr using onto
  have hi : Function.Injective r := Function.RightInverse.injective hr
  have hi' : Function.Injective (e ∘ r) := he.comp hi
  have same (i j : W) (ha : G.Adj (e i) (e j)) : f i = f j :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (hmap i j ha)
  let reps (s : Finset C) := s.image (e ∘ r)
  have rep_size (s : Finset C) : (reps s).card = s.card :=
    Finset.card_image_of_injective _ hi'
  have rep_free (s : Finset C) (i : V) (hi0 : i ∈ reps s) (j : V) (hj : j ∈ reps s) :
      ¬ G.Adj i j := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi0
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    intro hab
    have heq : a = b := (hr a).symm.trans ((same _ _ hab).trans (hr b))
    subst b
    exact hab.ne rfl
  have hc := independent_bound G hd _ (rep_free Finset.univ)
  rw [rep_size, Finset.card_univ] at hc
  have ho : H.oddComponents.ncard ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  let U := Finset.univ.image e
  have hU : U.card = Fintype.card W := (Finset.card_image_of_injective _ he).trans Finset.card_univ
  rcases U.eq_empty_or_nonempty with h0 | hn
  · rw [h0, Finset.card_empty] at hU
    omega
  obtain ⟨v, hv, hdeg⟩ := hd U hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  let N := U.filter (G.Adj (e i))
  let T := Finset.univ.erase (f i)
  have hN (x : V) (hx : x ∈ N) : ∃ j : W, e j = x ∧ G.Adj (e i) (e j) := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h1
    exact ⟨j,rfl,h2⟩
  have hcros (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ reps T) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨j,rfl,hij⟩ := hN x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    have hne : f j ≠ f (r a) := fun h =>
      (Finset.mem_erase.mp ha).1 ((hr a).symm.trans (h.symm.trans (same i j hij).symm))
    exact ⟨fun h => hne (congrArg f (he h)), fun h => hne (same _ _ h)⟩
  have hdisj : Disjoint N (reps T) := Finset.disjoint_left.mpr fun x hx hy =>
    (hcros x hx x hy).1 rfl
  have hfree : ∀ x ∈ N ∪ reps T, ∀ y ∈ N ∪ reps T, ¬ G.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨j,rfl,hij⟩ := hN x hx
      obtain ⟨k,rfl,hik⟩ := hN y hy
      exact ht i j k hij hik
    · exact (hcros x hx y hy).2
    · exact fun h => (hcros y hy x hx).2 h.symm
    · exact rep_free T x hx y hy
  have hj := independent_bound G hd _ hfree
  rw [Finset.card_union_of_disjoint hdisj, rep_size, show T.card = Fintype.card C - 1 from
    (Finset.card_erase_of_mem (Finset.mem_univ (f i))).trans (by rw [Finset.card_univ])] at hj
  change U.card ≤ q + 2*N.card at hdeg
  -- Equality in the first estimate would require all q components to
  -- be odd. Each component would have to be a clique, hence a singleton.
  have parity := odd_ncard_oddComponents H
  rw [Nat.card_eq_fintype_card,Nat.odd_iff,Nat.odd_iff] at parity
  by_contra! fail
  have hq : Fintype.card C = q := by omega
  have hall : H.oddComponents = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    change Fintype.card C ≤ H.oddComponents.ncard
    omega
  have hclique (a b : W) (hab : f a = f b) (hne : a ≠ b) : G.Adj (e a) (e b) := by
    by_contra no
    let R := Finset.univ.erase (f a)
    let P : Finset V := {e a,e b}
    have hp (x : V) (hx : x ∈ P) : ∃ w : W, e w = x ∧ f w = f a := by
      simp only [P,Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨a,rfl,rfl⟩
      · exact ⟨b,rfl,hab.symm⟩
    have hR (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ reps R) :
        x ≠ y ∧ ¬ G.Adj x y := by
      obtain ⟨w,rfl,hw⟩ := hp _ hx
      obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp hy
      have hn' : f w ≠ f (r c) := fun h =>
        (Finset.mem_erase.mp hc').1 ((hr c).symm.trans (h.symm.trans hw))
      exact ⟨fun h => hn' (congrArg f (he h)), fun h => hn' (same _ _ h)⟩
    have hd' : Disjoint P (reps R) := Finset.disjoint_left.mpr fun x hx hy =>
      (hR x hx x hy).1 rfl
    have hI : ∀ x ∈ P ∪ reps R, ∀ y ∈ P ∪ reps R, ¬ G.Adj x y := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact fun h => h.ne rfl
        · exact no
        · exact fun h => no h.symm
        · exact fun h => h.ne rfl
      · exact (hR _ hx _ hy).2
      · exact fun h => (hR _ hy _ hx).2 h.symm
      · exact rep_free R x hx y hy
    have hcard := independent_bound G hd _ hI
    rw [Finset.card_union_of_disjoint hd',rep_size,show P.card = 2 by simp [P,he.ne hne],
      show R.card = Fintype.card C - 1 from
        (Finset.card_erase_of_mem (Finset.mem_univ (f a))).trans (by rw [Finset.card_univ])] at hcard
    omega
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    have ha : f a ∈ H.oddComponents := by rw [hall]; exact Set.mem_univ _
    change Odd (f a).supp.ncard at ha
    have hpair : (f a).supp = {a,b} := by
      ext y
      change f y = f a ↔ y = a ∨ y = b
      constructor
      · intro hy
        by_cases hya : y = a
        · exact .inl hya
        by_cases hyb : y = b
        · exact .inr hyb
        exact (ht y a b (hclique y a hy hya) (hclique y b (hy.trans hab) hyb)
          (hclique a b hab hne)).elim
      · rintro (rfl|rfl)
        · rfl
        · exact hab.symm
    rw [hpair,Set.ncard_pair hne,Nat.odd_iff] at ha
    omega
  have := Fintype.card_le_of_injective f hf
  omega

set_option maxHeartbeats 650000 in
theorem finish_pairs
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (s : Finset V) (m : ℕ) (hm : 2*s.card + 4*q ≤ 6*m+5)
    (ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.Adj i j → G.Adj i k → ¬ G.Adj j k) :
    ∃ c : s → Fin m, ∀ x y, x ≠ y → c x = c y → G.Adj x.val y.val := by
  classical
  let T := G.comap (fun i : s => i.val)
  have bound (W : Type) [Fintype W] (H : SimpleGraph W) (u : W → s)
      (hu : Function.Injective u) (hmap : ∀ i j, T.Adj (u i) (u j) → H.Adj i j) :
      Fintype.card W + H.oddComponents.ncard ≤ 2*m := by
    let e := fun i => (u i).val
    have he : Function.Injective e := Subtype.val_injective.comp hu
    have hb := triangle_free_bound G hd W H e he hmap
      (fun i j k => ht _ (u i).property _ (u j).property _ (u k).property)
    have hn : Fintype.card W ≤ s.card := by
      simpa using Fintype.card_le_of_injective u hu
    have parity := odd_ncard_oddComponents H
    rw [Nat.card_eq_fintype_card, Nat.odd_iff, Nat.odd_iff] at parity
    omega
  have hb := bound s T id Function.injective_id (fun _ _ h => h)
  obtain ⟨c, hc, _⟩ := pair_with_dummies T m (by omega) bound
  exact ⟨c, hc⟩

set_option maxHeartbeats 900000 in
/-- Remove a triangle for the price of one color. The numerical
condition is invariant under this operation. -/
theorem cover_subset
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (s : Finset V) (m : ℕ) (hm : 2*s.card + 4*q ≤ 6*m+5) :
    ∃ c : V → ℕ, (∀ x ∈ s, c x < m) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → G.Adj x y := by
  classical
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases ht : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.Adj i j → G.Adj i k → ¬ G.Adj j k
    · obtain ⟨c,hc⟩ := finish_pairs G hd s m hm ht
      refine ⟨fun x => if hx : x ∈ s then (c ⟨x,hx⟩).val else 0, ?_, ?_⟩
      · intro x hx
        simp only [dif_pos hx]
        exact (c _).isLt
      · intro x hx y hy hxy he
        simp only [dif_pos hx,dif_pos hy] at he
        exact hc ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h)) (Fin.ext he)
    push Not at ht
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := ht
    let L : Finset V := {i,j,k}
    have hL : L ⊆ s := by
      intro x hx
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have size : L.card = 3 := by simp [L,hij.ne,hik.ne,hjk.ne]
    have hfree (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) : G.Adj x y := by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | exact hij | exact hik | exact hjk |
          exact hij.symm | exact hik.symm | exact hjk.symm
    have hw := Finset.card_sdiff_add_card_eq_card hL
    obtain ⟨c,hc,hcol⟩ := ih (m-1) (by omega) (s \ L) (by omega)
    refine ⟨fun x => if x ∈ L then m-1 else c x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · omega
      · have := hc x (Finset.mem_sdiff.mpr ⟨hx, by assumption⟩)
        omega
    · intro x hx y hy hxy he
      dsimp only at he
      by_cases hxl : x ∈ L
      · rw [if_pos hxl] at he
        by_cases hyl : y ∈ L
        · exact hfree x hxl y hyl hxy
        rw [if_neg hyl] at he
        exact ((hc y (Finset.mem_sdiff.mpr ⟨hy,hyl⟩)).ne he.symm).elim
      rw [if_neg hxl] at he
      have hx' := Finset.mem_sdiff.mpr (show x ∈ s ∧ x ∉ L from ⟨hx,hxl⟩)
      by_cases hyl : y ∈ L
      · rw [if_pos hyl] at he
        exact ((hc x hx').ne he).elim
      rw [if_neg hyl] at he
      exact hcol x hx' y (Finset.mem_sdiff.mpr ⟨hy,hyl⟩) hxy he

/-- A bound on the number of disjoint cliques needed to cover a graph
from a lower bound on maximum degrees in its induced subgraphs. -/
theorem triple_cover [Fintype V]
    (hd : ∀ s : Finset V, s.Nonempty → ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card)
    (m : ℕ) (hm : 2*Fintype.card V + 4*q ≤ 6*m+5) :
    ∃ c : V → Fin m, ∀ i j, i ≠ j → c i = c j → G.Adj i j := by
  obtain ⟨c,hc,hcol⟩ := cover_subset G hd Finset.univ m (by simpa using hm)
  exact ⟨fun x => ⟨c x,hc x (Finset.mem_univ _)⟩, fun x y he h =>
    hcol x (Finset.mem_univ _) y (Finset.mem_univ _) he (congrArg Fin.val h)⟩

end Cliques

section Signs
variable {V : Type} [Fintype V] [DecidableEq V]

lemma symm_sum (M : Matrix V V ℝ) (h : Mᵀ = M) (v u : V → ℝ) :
    ∑ i, v i * (M *ᵥ u) i = ∑ i, u i * (M *ᵥ v) i := by
  simpa only [h, dotProduct] using Matrix.dotProduct_transpose_mulVec M v u

lemma real_parseval {M : Matrix V V ℝ} (h : M.IsHermitian) (x y : V → ℝ) :
    ∑ i, ((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ x) * (y ⬝ᵥ (h.eigenvectorBasis i : V → ℝ)) =
    y ⬝ᵥ x := by
  have hh := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] using hh

lemma lower_rayleigh {M : Matrix V V ℝ} (h : M.IsHermitian) (w : V → ℝ) (b : ℝ)
    (hm : ∀ i, b ≤ h.eigenvalues i) : b * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
  have hs : Mᵀ = M := by simpa [IsHermitian] using h
  calc
    _ = ∑ i, b * (((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ w) *
        (w ⬝ᵥ (h.eigenvectorBasis i : V → ℝ))) := by rw [← Finset.mul_sum, real_parseval]
    _ ≤ ∑ i, ((h.eigenvectorBasis i : V → ℝ) ⬝ᵥ (M *ᵥ w)) *
        (w ⬝ᵥ (h.eigenvectorBasis i : V → ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      let v : V → ℝ := h.eigenvectorBasis i
      have hi : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := symm_sum M hs v w
      rw [hi,h.mulVec_eigenvectorBasis, dotProduct_smul,smul_eq_mul,
        dotProduct_comm (h.eigenvectorBasis i : V → ℝ) w, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm i) (mul_self_nonneg _)
    _ = _ := real_parseval h _ _

set_option maxHeartbeats 600000 in
/-- The presence of a negative eigenvalue leaves at most d+1 positive
ones. For each positive eigenvalue, complete a square about t. -/
theorem negative_budget (S : Matrix V V ℝ) (h : S.IsHermitian)
    (d : ℕ) (hr : S.rank ≤ d+2) (t : ℝ) (ht : 0 ≤ t)
    (i : V) (hi : h.eigenvalues i < 0) :
    h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i ≤
      (S*S).trace - 2*t*S.trace + t^2*((d : ℝ)+1) := by
  classical
  let p (j : V) : ℝ := if 0 < h.eigenvalues j then 1 else 0
  have hs : (S*S).trace = ∑ j, h.eigenvalues j ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal,sq]
  have hlt : (Finset.univ.filter (fun j => 0 < h.eigenvalues j)).card < S.rank := by
    rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    apply Finset.card_lt_card
    constructor
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt (Finset.mem_filter.mp hj).2⟩
    · intro hsub
      have hh := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi.ne⟩)
      exact hi.not_ge (Finset.mem_filter.mp hh).2.le
  have hp : ∑ j, p j ≤ (d : ℝ) + 1 := by
    simp only [p, Finset.sum_boole]
    exact_mod_cast (show (Finset.univ.filter (fun j => 0 < h.eigenvalues j)).card ≤ d+1 by omega)
  let E := fun j => h.eigenvalues j ^ 2 - 2*t*h.eigenvalues j + t^2*p j
  have hn (j : V) (_ : j ∈ Finset.univ) : 0 ≤ E j := by
    dsimp only [E,p]
    split
    · nlinarith only [sq_nonneg (h.eigenvalues j - t)]
    · rename_i hj
      nlinarith only [sq_nonneg (h.eigenvalues j), mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hj)]
  have hsum : E i ≤ ∑ j, E j := Finset.single_le_sum hn (Finset.mem_univ i)
  have hei : E i = h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i := by
    simp [E,p,hi.not_gt]
  rw [hei] at hsum
  refine hsum.trans ?_
  dsimp only [E]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hs, h.trace_eq_sum_eigenvalues]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

lemma sign_moments (S : Matrix V V ℝ) (h : S.IsHermitian) (z : ℝ)
    (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j ^ 2 = 1) :
    S.trace = (Fintype.card V : ℝ) * z ∧
    (S*S).trace = (Fintype.card V : ℝ)*(z^2+(Fintype.card V : ℝ)-1) := by
  constructor
  · simp [Matrix.trace,hd]
  have he (i j : V) : S i j * S j i = (if i = j then z^2-1 else 0) + 1 := by
    have hij : S j i = S i j := by simpa using congrArg (fun N => N i j) h.eq
    rw [hij, ← sq]
    split
    · subst j; rw [hd]; ring
    · rw [ho i j (by assumption),zero_add]
  have he' (i : V) : (S*S) i i = z^2 + (Fintype.card V : ℝ) - 1 := by
    simp [Matrix.mul_apply,he,Finset.sum_add_distrib]
    ring
  simp [Matrix.trace,he']
  ring

set_option maxHeartbeats 800000 in
/-- Applying the Rayleigh bound to indicator vectors forces a high
degree vertex in every induced subgraph. -/
theorem degree_bound (S : Matrix V V ℝ) (h : S.IsHermitian)
    (G : SimpleGraph V) [DecidableRel G.Adj] (z u : ℝ) (q : ℕ)
    (hp : z+1+u < (q : ℝ)+1)
    (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j = if G.Adj i j then 1 else -1)
    (heig : ∀ i, -u ≤ h.eigenvalues i) (s : Finset V) (hne : s.Nonempty) :
    ∃ i ∈ s, s.card ≤ q + 2*(s.filter (G.Adj i)).card := by
  classical
  let w : V → ℝ := fun i => if i ∈ s then 1 else 0
  have dot (v : V → ℝ) : w ⬝ᵥ v = ∑ i ∈ s, v i := by
    simp only [dotProduct,w,ite_mul,one_mul,zero_mul,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  have norm : w ⬝ᵥ w = (s.card : ℝ) := by
    rw [dot]
    have hw (i : V) (hi : i ∈ s) : w i = 1 := if_pos hi
    rw [Finset.sum_congr rfl hw]
    simp
  have form (i j : V) : S i j = (if j = i then z+1 else 0) +
      2*(if G.Adj i j then (1 : ℝ) else 0) - 1 := by
    by_cases hij : j = i
    · subst j
      simp [hd]
    rw [ho i j (Ne.symm hij), if_neg hij]
    split <;> norm_num
  have row (i : V) (hi : i ∈ s) :
      (S *ᵥ w) i = z+1+2*((s.filter (G.Adj i)).card : ℝ) - (s.card : ℝ) := by
    change (S i) ⬝ᵥ w = _
    rw [dotProduct_comm, dot]
    simp_rw [form]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_boole]
    simp [hi]
  by_contra! bad
  have hb := lower_rayleigh h w (-u) heig
  rw [norm,dot] at hb
  have hl : (∑ i ∈ s, (S *ᵥ w) i) < ∑ _i ∈ s, (-u) := by
    refine Finset.sum_lt_sum_of_nonempty hne (fun i hi => ?_)
    rw [row i hi]
    have hh : (q : ℝ)+2*((s.filter (G.Adj i)).card : ℝ)+1 ≤ (s.card : ℝ) := by
      exact_mod_cast (show q+2*(s.filter (G.Adj i)).card+1 ≤ s.card from bad i hi)
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hl
  exact (not_lt_of_ge hb) hl

/-- A real-valued test, valid for every order and rank. No assumption
on sphericity or regularity is needed. -/
theorem sign_cover (S : Matrix V V ℝ) (h : S.IsHermitian)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hr : S.rank ≤ d+2)
    (z : ℝ) (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j = if G.Adj i j then 1 else -1)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (q m : ℕ) (hp : z+1+u < (q : ℝ)+1)
    (hm : 2*Fintype.card V + 4*q ≤ 6*m+5)
    (hb : let n : ℝ := Fintype.card V
          n*(z^2+n-1) - 2*t*(n*z) + t^2*((d : ℝ)+1) ≤ u^2 + 2*t*u) :
    ∃ c : V → Fin m, ∀ i j, i ≠ j → c i = c j → G.Adj i j := by
  obtain ⟨h1,h2⟩ := sign_moments S h z hd (fun i j hij => by
    rw [ho i j hij]
    split <;> norm_num)
  refine triple_cover G (q := q) ?_ m hm
  apply degree_bound S h G z u q hp hd ho
  intro i
  by_contra! hi
  have hl := negative_budget S h d hr t ht i (by linarith)
  rw [h1,h2] at hl
  have hlt : u^2 + 2*t*u < h.eigenvalues i ^ 2 - 2*t*h.eigenvalues i := by
    nlinarith only [mul_pos (show 0 < -h.eigenvalues i - u by linarith)
      (show 0 < -h.eigenvalues i + u + 2*t by linarith)]
  exact hlt.not_ge (hl.trans hb)

end Signs

set_option maxHeartbeats 700000 in
theorem positive_trace {V : Type} [Fintype V] [DecidableEq V] (S : Matrix V V ℝ) (h : S.IsHermitian) (hp : 0 ≤ S.trace)
    (hn : ¬ S.PosSemidef) :
    S.trace ^ 2 ≤ ((S.rank - 1 : ℕ) : ℝ) * (S*S).trace := by
  classical
  have hs : (S*S).trace = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal, sq]
  have hneg : ∃ i, h.eigenvalues i < 0 := by
    by_contra! he
    exact hn (h.posSemidef_iff_eigenvalues_nonneg.mpr he)
  obtain ⟨j,hj⟩ := hneg
  have hlt : (Finset.univ.filter (fun i => 0 < h.eigenvalues i)).card < S.rank := by
    rw [h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    apply Finset.card_lt_card
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt (Finset.mem_filter.mp hi).2⟩
    · intro hsub
      have hh := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj.ne⟩)
      exact hj.not_ge (Finset.mem_filter.mp hh).2.le
  let p (i : V) := if 0 < h.eigenvalues i then (1 : ℝ) else 0
  have hle : S.trace ≤ ∑ i, p i * h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues]
    apply Finset.sum_le_sum
    intro i _
    unfold p
    split_ifs with he
    · rw [one_mul]; exact le_rfl
    · rw [zero_mul]
      exact not_lt.mp he
  have hsq : ∑ i, p i ^ 2 ≤ ((S.rank - 1 : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter (fun i => 0 < h.eigenvalues i)).card ≤ S.rank - 1 := by omega
    simp only [p, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole]
    exact Nat.cast_le.mpr hcard
  rw [hs]
  exact ((pow_le_pow_left₀ hp hle 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p h.eigenvalues)).trans
    (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun i _ => sq_nonneg _))

section Geometry

set_option maxHeartbeats 700000 in
/-- Colorability from a scalar inequality involving only the dimension,
the cardinality and the two-distance parameter. The auxiliary variables
t and u choose the square center and a lower spectral bound. -/
theorem geometric_cover {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ) * a^2 + b^2 = k * b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (q : ℕ)
    (hp : 2*(k : ℝ)+u < (q : ℝ)+1)
    (hm : 2*X.card + 4*q ≤ 6*(d+1)+5)
    (hb : let n : ℝ := X.card
          let z : ℝ := 2*(k : ℝ)-1
          n*(z^2+n-1) - 2*t*(n*z) + t^2*((d : ℝ)+1) ≤ u^2 + 2*t*u) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  classical
  let z : ℝ := 2*k-1
  let G : SimpleGraph X :=
    { Adj := fun i j => dist i.val j.val = a
      symm := ⟨fun i j h => (_root_.dist_comm j.val i.val).trans h⟩
      loopless := ⟨fun i h => ha.ne (by simpa using h)⟩ }
  let S : Matrix X X ℝ := Matrix.of fun i j =>
    z - 2 / (b^2-a^2) * dist i.val j.val ^ 2
  have hS : S.IsHermitian := by
    ext i j
    simp [S, _root_.dist_comm j.val i.val]
  obtain ⟨l,r,v,w,hform⟩ := distance_form (fun i : X => i.val) z (2/(b^2-a^2))
  have hr : S.rank ≤ d+2 := affine_rank S l r v w hform
  have hz : z+1+u < (q : ℝ)+1 := by dsimp [z]; linarith
  have ho (i j : X) (hij : i ≠ j) :
      S i j = if G.Adj i j then 1 else -1 := by
    have hg : 0 < b^2 - a^2 := by nlinarith
    have hratio : (k : ℝ) * (b^2-a^2) = b^2 := by linarith
    have hk : (k : ℝ) = b^2 / (b^2-a^2) := (eq_div_iff hg.ne').mpr hratio
    rcases he i.val i.property j.val j.property (fun h => hij (Subtype.ext h)) with h | h
    · rw [if_pos (show G.Adj i j from h)]
      simp only [S,Matrix.of_apply,h,z,hk]
      field_simp
      ring
    · rw [if_neg (show ¬ G.Adj i j from fun ha' => hab.ne ((show dist i.val j.val = a from ha').symm.trans h))]
      simp only [S,Matrix.of_apply,h,z,hk]
      ring
  obtain ⟨c,hc⟩ := sign_cover S hS G d hr z (by simp [S]) ho t u ht hu q (d+1) hz
    (by simpa using hm) (by simpa only [Fintype.card_coe] using hb)
  refine ⟨c, fun i j h heq => ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    rw [_root_.dist_self] at h
    exact (ha.trans hab).ne h
  exact hab.ne ((show dist i.val j.val = a from hc i j hij heq).symm.trans h)

/-- A one-variable test obtained by taking t = 2(2k-1). -/
theorem square_test {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ)*a^2+b^2 = k*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (u : ℕ) (hm : 2*X.card + 4*(2*k+u) ≤ 6*(d+1)+5)
    (hb : let n : ℝ := X.card
          let z : ℝ := 2*(k : ℝ)-1
          n*(n-1-3*z^2) + 4*z^2*((d : ℝ)+1) ≤ (u : ℝ)^2 + 4*z*u) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  refine geometric_cover X k a b ha hab hrel he (2*(2*(k:ℝ)-1)) u
    (by linarith) (by positivity) (2*k+u) (by push_cast; linarith) hm ?_
  dsimp only at hb ⊢
  linarith only [hb]

lemma six_arithmetic (d n : ℕ)
    (hd : d ≤ 63) (hl : 2*d+3 ≤ n)
    (hs : (n-(d+2))*121 ≤ (d+2)*(n-1)) :
    2*n + 4*(2*6+12) ≤ 6*(d+1)+5 ∧
    (n:ℝ)*((n:ℝ)-1-3*(11:ℝ)^2) + 4*11^2*((d:ℝ)+1) ≤ 12^2 + 4*11*12 := by
  have hlow : 59 ≤ d := by
    have he := hs.trans (Nat.mul_le_mul_left (d+2)
      (show n-1 ≤ 2*(n-(d+2)) by omega))
    rw [← Nat.mul_assoc, Nat.mul_comm (n-(d+2))] at he
    have := Nat.le_of_mul_le_mul_right he (by omega)
    omega
  have hu : n ≤ 139 := by
    have he := hs.trans (Nat.mul_le_mul_right (n-1) (show d+2 ≤ 65 by omega))
    omega
  constructor
  · by_cases h : d ≤ 60
    · have he := hs.trans (Nat.mul_le_mul_right (n-1) (show d+2 ≤ 62 by omega))
      omega
    omega
  have hl' : 2*(d:ℝ)+3 ≤ n := by exact_mod_cast hl
  have hu' : (n:ℝ) ≤ 139 := by exact_mod_cast hu
  have hd' : (d:ℝ) ≤ 63 := by exact_mod_cast hd
  have hlo' : (59:ℝ) ≤ d := by exact_mod_cast hlow
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl')
    (show 0 ≤ 364-(n:ℝ)-(2*d+3) by linarith),
    mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ 4*(d:ℝ)+20 by linarith)]

/-- The entire k = 6 large-set branch. -/
theorem cover_six {d : ℕ} (hd : d ≤ 63) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 2*d+3 ≤ X.card) (hs : (X.card-(d+2))*121 ≤ (d+2)*(X.card-1))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 6*a^2+b^2 = 6*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  obtain ⟨hm,hb⟩ := six_arithmetic d X.card hd hl hs
  refine square_test X 6 (by decide) a b ha hab (by norm_num; exact hrel) he 12 hm ?_
  norm_num at hb ⊢
  exact hb

/-- This additionally treats the smaller cardinalities at or above the
first order not covered by the pairing theorem for k = 6. -/
theorem cover_six_small {d : ℕ} (hd : d ≤ 63) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 124 ≤ X.card) (hu : X.card ≤ 2*d+2)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 6*a^2+b^2 = 6*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  have hl' : (124:ℝ) ≤ X.card := by exact_mod_cast hl
  have hu' : (X.card:ℝ) ≤ 128 := by exact_mod_cast (show X.card ≤ 128 by omega)
  have hdec := mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ 240-(X.card:ℝ) by linarith)
  by_cases h : d = 63
  · subst d
    refine square_test X 6 (by decide) a b ha hab (by norm_num; exact hrel) he 20 (by omega) ?_
    norm_num
    linarith only [hdec]
  · have hd' : (d:ℝ) ≤ 62 := by exact_mod_cast (show d ≤ 62 by omega)
    refine square_test X 6 (by decide) a b ha hab (by norm_num; exact hrel) he 13 (by omega) ?_
    norm_num
    linarith only [hdec,hd']

lemma five_arithmetic (d n : ℕ)
    (hd : d ≤ 43) (hl : 2*d+3 ≤ n)
    (hs : (n-(d+2))*81 ≤ (d+2)*(n-1)) :
    ∃ u : ℕ, 2*n + 4*(2*5+u) ≤ 6*(d+1)+5 ∧
    (n:ℝ)*((n:ℝ)-1-3*(9:ℝ)^2) + 4*9^2*((d:ℝ)+1) ≤ (u:ℝ)^2 + 4*9*(u:ℝ) := by
  have hlow : 39 ≤ d := by
    have he := hs.trans (Nat.mul_le_mul_left (d+2)
      (show n-1 ≤ 2*(n-(d+2)) by omega))
    rw [← Nat.mul_assoc, Nat.mul_comm (n-(d+2))] at he
    have := Nat.le_of_mul_le_mul_right he (by omega)
    omega
  have hu : n + 29 ≤ 3*d := by
    interval_cases d <;> norm_num at hs <;> omega
  let u := 3*d - (n+29)
  have he : u + n + 29 = 3*d := by dsimp [u]; omega
  refine ⟨u, by omega, ?_⟩
  have hl' : 2*(d:ℝ)+3 ≤ n := by exact_mod_cast hl
  have hd' : (d:ℝ) ≤ 43 := by exact_mod_cast hd
  have he' : (u:ℝ)+n+29 = 3*d := by exact_mod_cast he
  rw [show (u:ℝ) = 3*d-n-29 by linarith only [he']]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl')
    (show 0 ≤ 266-6*(d:ℝ) by linarith),
    mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ 3*(d:ℝ)+5 by positivity)]

theorem cover_five {d : ℕ} (hd : d ≤ 43) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 2*d+3 ≤ X.card) (hs : (X.card-(d+2))*81 ≤ (d+2)*(X.card-1))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 5*a^2+b^2 = 5*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  obtain ⟨u,hm,hb⟩ := five_arithmetic d X.card hd hl hs
  refine square_test X 5 (by decide) a b ha hab (by norm_num; exact hrel) he u hm ?_
  norm_num at hb ⊢
  exact hb

end Geometry

section Refinement
variable {V : Type} [Fintype V]

/-- A positive semidefinite form with an affine expansion of this
type has rank at most d+1. The two affine terms cost only one rank. -/
theorem psd_affine_rank {d : ℕ} (M : Matrix V V ℝ) (q r : V → ℝ) (u v : V → Fin d → ℝ)
    (he : ∀ i j, M i j = q i + r j + ∑ l, u i l * v j l) (hp : M.PosSemidef) :
    M.rank ≤ d+1 := by
  classical
  let L : Matrix (Option (Fin d)) V ℝ :=
    Matrix.of fun i j => Option.elim i 1 (v j)
  have hle : LinearMap.ker L.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    intro x hx
    change L *ᵥ x = 0 at hx
    have hx0 : ∑ j, x j = 0 := by
      simpa [L,Matrix.mulVec,dotProduct] using congrFun hx none
    have hx1 (l : Fin d) : ∑ j, v j l * x j = 0 := by
      simpa [L,Matrix.mulVec,dotProduct] using congrFun hx (some l)
    have hx2 (i : V) :
        ∑ j, (∑ l, u i l * v j l) * x j = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum,hx1]
    have hy (i : V) : (M *ᵥ x) i = ∑ j, r j * x j := by
      simp only [Matrix.mulVec,dotProduct,he,add_mul,Finset.sum_add_distrib,hx2,
        ← Finset.mul_sum, hx0,mul_zero,zero_add,add_zero]
    have hz : star x ⬝ᵥ (M *ᵥ x) = 0 := by
      simp only [dotProduct,hy,star_trivial,← Finset.sum_mul,hx0,zero_mul]
    exact (hp.dotProduct_mulVec_zero_iff x).mp hz
  have hm := Submodule.finrank_mono hle
  have hM : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card V := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hL : L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) = Fintype.card V := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hw : L.rank ≤ d+1 := by simpa using L.rank_le_card_height
  omega

variable [DecidableEq V]

set_option maxHeartbeats 700000 in
/-- Improve d+2 to d+1 in the sign trace inequality. -/
theorem sharp_trace {d : ℕ} (S : Matrix V V ℝ) (h : S.IsHermitian) (z : ℝ) (hz : 0 ≤ z)
    (hd : ∀ i, S i i = z) (ho : ∀ i j, i ≠ j → S i j ^ 2 = 1)
    (q r : V → ℝ) (u v : V → Fin d → ℝ)
    (he : ∀ i j, S i j = q i + r j + ∑ l, u i l * v j l)
    (hn : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) * z^2 ≤ ((d : ℝ)+1) * (z^2+(Fintype.card V:ℝ)-1) := by
  obtain ⟨h1,h2⟩ := sign_moments S h z hd ho
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V from hn)
  have hpos : 0 < (Fintype.card V : ℝ) := by linarith
  have hs : 0 ≤ (S*S).trace := by
    rw [h2]
    exact mul_nonneg hpos.le (by nlinarith)
  have htr : S.trace^2 ≤ ((d : ℝ)+1) * (S*S).trace := by
    by_cases hp : S.PosSemidef
    · have hr := psd_affine_rank S q r u v he hp
      exact (trace_bound S h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hs)
    · have hr := affine_rank S q r u v he
      have hsr : S.rank - 1 ≤ d+1 := by omega
      have hh := positive_trace S h (by rw [h1]; exact mul_nonneg hpos.le hz) hp
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsr) hs)
  rw [h1,h2] at htr
  apply le_of_mul_le_mul_left _ hpos
  linarith only [htr]

/-- Arithmetic necessary condition valid without a spherical hypothesis. -/
theorem parameter_bound {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (hn : 0 < X.card)
    (k : ℕ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ)*a^2+b^2 = k*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    X.card * (2*k-1)^2 ≤ (d+1) * ((2*k-1)^2 + X.card - 1) := by
  classical
  let z : ℝ := 2*k-1
  let S : Matrix X X ℝ := Matrix.of fun i j =>
    z - 2/(b^2-a^2)*dist i.val j.val ^ 2
  have hS : S.IsHermitian := by
    ext i j
    simp [S, _root_.dist_comm j.val i.val]
  obtain ⟨l,r,v,w,hform⟩ := distance_form (fun i : X => i.val) z (2/(b^2-a^2))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have ho (i j : X) (hij : i ≠ j) : S i j ^ 2 = 1 := by
    have hg : 0 < b^2-a^2 := by nlinarith
    have hr : (k : ℝ) = b^2/(b^2-a^2) := (eq_div_iff hg.ne').mpr (by linarith)
    rcases he i.val i.property j.val j.property (fun h => hij (Subtype.ext h)) with h | h
    · have : S i j = 1 := by
        simp only [S,Matrix.of_apply,h,z,hr]
        field_simp
        ring
      rw [this,one_pow]
    · have : S i j = -1 := by
        simp only [S,Matrix.of_apply,h,z,hr]
        ring
      rw [this]; norm_num
  have hs := sharp_trace S hS z (by dsimp [z]; linarith)
    (by simp [S]) ho l r v w hform (by simpa using hn)
  rw [Fintype.card_coe] at hs
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_sub (by omega : 1 ≤ (2*k-1)^2+X.card)]
  exact hs

end Refinement

/-- With n at least 2d+3 the improved trace bound forces 2d ≥ (2k-1)². -/
lemma dimension_lower (d n w : ℕ) (hd : 0 < d) (hl : 2*d+3 ≤ n)
    (hs : n*w ≤ (d+1)*(w+n-1)) : w ≤ 2*d := by
  have hb : n*w + (d+1) ≤ (d+1)*(w+n) := by
    calc
      _ ≤ (d+1)*(w+n-1)+(d+1) := Nat.add_le_add hs le_rfl
      _ = _ := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  by_contra! h
  have H : (n:ℝ)*w + (d+1) ≤ (d+1)*(w+n) := by exact_mod_cast hb
  have hm : 2*(d:ℝ)+1 ≤ w := by exact_mod_cast (show 2*d+1 ≤ w from h)
  have ht : 2*(d:ℝ)+3 ≤ n := by exact_mod_cast hl
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  nlinarith only [H, mul_nonneg (show 0 ≤ (n:ℝ)-(d+1) by linarith)
    (sub_nonneg.mpr hm), mul_pos hd' (show 0 < (n:ℝ)-(2*d+2) by linarith)]

/-- The remaining low dimensions for k=3 have orders 29 or 30. -/
theorem cover_three {d : ℕ} (hd : 0 < d) (hu : d ≤ 13)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hl : 2*d+3 ≤ X.card)
    (hs : X.card*25 ≤ (d+1)*(25+X.card-1))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 3*a^2+b^2 = 3*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  have hdim := dimension_lower d X.card 25 hd hl hs
  have h : d = 13 := by omega
  subst d
  norm_num at hs
  rcases (show X.card = 29 ∨ X.card = 30 by omega) with hx | hx
  · refine geometric_cover X 3 a b ha hab (by norm_num; exact hrel) he
      10 (9/5) (by norm_num) (by norm_num) 7 (by norm_num) (by omega) ?_
    norm_num [hx]
  · refine geometric_cover X 3 a b ha hab (by norm_num; exact hrel) he
      10 (99/100) (by norm_num) (by norm_num) 6 (by norm_num) (by omega) ?_
    norm_num [hx]

set_option maxHeartbeats 600000 in
/-- The large k=4 branch starts in dimension 27 after this test. -/
theorem cover_four {d : ℕ} (hd : 0 < d) (hu : d ≤ 26)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hl : 2*d+3 ≤ X.card)
    (hs : X.card*49 ≤ (d+1)*(49+X.card-1))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 4*a^2+b^2 = 4*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  have hdim := dimension_lower d X.card 49 hd hl hs
  rcases (show d = 25 ∨ d = 26 by omega) with h | h
  · subst d
    norm_num at hs
    have hx : X.card = 53 ∨ X.card = 54 := by omega
    refine square_test X 4 (by decide) a b ha hab (by norm_num; exact hrel) he
      3 (by omega) ?_
    rcases hx with hx | hx <;> norm_num [hx]
  · subst d
    norm_num at hs
    have hr : 55 ≤ X.card ∧ X.card ≤ 58 := by omega
    by_cases hb : X.card ≤ 56
    · refine geometric_cover X 4 a b ha hab (by norm_num; exact hrel) he
        14 (11/2) (by norm_num) (by norm_num) 13 (by norm_num) (by omega) ?_
      rcases (show X.card = 55 ∨ X.card = 56 by omega) with hx | hx <;> norm_num [hx]
    · refine geometric_cover X 4 a b ha hab (by norm_num; exact hrel) he
        14 (9/2) (by norm_num) (by norm_num) 12 (by norm_num) (by omega) ?_
      rcases (show X.card = 57 ∨ X.card = 58 by omega) with hx | hx <;> norm_num [hx]

/-- Optimizing the square center in the spectral estimate gives a
necessary condition on the order of any counterexample. -/
theorem obstruction {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (hk : 0 < k) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hrel : (k : ℝ) * a^2 + b^2 = k * b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (bad : ¬ ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y)
    (q : ℕ) (u : ℝ) (hu : 0 ≤ u) (hp : 2*(k:ℝ)+u < (q:ℝ)+1)
    (hm : 2*X.card + 4*q ≤ 6*(d+1)+5) :
    let n : ℝ := X.card
    let z : ℝ := 2*(k:ℝ)-1
    (n*z+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(z^2+n-1) := by
  let n : ℝ := X.card
  let z : ℝ := 2*(k:ℝ)-1
  let t := (n*z+u)/((d:ℝ)+1)
  have hd : 0 < (d:ℝ)+1 := by positivity
  have ht : t*((d:ℝ)+1) = n*z+u := div_mul_cancel₀ _ hd.ne'
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change (n*z+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(z^2+n-1)
  by_contra! hb
  apply bad
  refine geometric_cover X k a b ha hab hrel he t u (by unfold t; positivity) hu q hp hm ?_
  change n*(z^2+n-1) - 2*t*(n*z) + t^2*((d:ℝ)+1) ≤ u^2 + 2*t*u
  apply le_of_mul_le_mul_left _ hd
  have hid : ((d:ℝ)+1)*(n*(z^2+n-1) - 2*t*(n*z) + t^2*((d:ℝ)+1)) -
      ((d:ℝ)+1)*(u^2+2*t*u) =
      ((d:ℝ)+1)*n*(z^2+n-1) - (n*z+u)^2 - ((d:ℝ)+1)*u^2 +
        (t*((d:ℝ)+1) - (n*z+u))^2 := by ring
  rw [ht,sub_self] at hid
  linarith only [hid,hb]

/-- At dimension 44 the large k=5 branch has 91 through 100 points.
A varying real allowance avoids losing a color to rounding. -/
theorem cover_five_44 (X : Finset (EuclideanSpace ℝ (Fin 44)))
    (hl : 91 ≤ X.card) (hu : X.card ≤ 100)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 5*a^2+b^2 = 5*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (44+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  let q := 114-X.card
  have hq : (q:ℝ)+X.card = 114 := by exact_mod_cast (show q+X.card = 114 by dsimp [q]; omega)
  have hu' : (X.card:ℝ) ≤ 100 := by exact_mod_cast hu
  refine geometric_cover X 5 a b ha hab (by norm_num; exact hrel) he
    18 (209/2-(X.card:ℝ)) (by norm_num) (by linarith) q (by norm_num; linarith)
      (by dsimp [q]; omega) ?_
  norm_num
  linarith only [hu']

/-- The first possible order 28 for k=3 is also covered at d=13. -/
theorem cover_three_28 (X : Finset (EuclideanSpace ℝ (Fin 13))) (hx : X.card = 28)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 3*a^2+b^2 = 3*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (13+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  refine geometric_cover X 3 a b ha hab (by norm_num; exact hrel) he
    10 (5/2) (by norm_num) (by norm_num) 8 (by norm_num) (by omega) ?_
  norm_num [hx]

/-- For k=4 this covers the first dimension and all but one order
in the second dimension in the smaller cardinality range. -/
theorem cover_four_small {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 52 ≤ X.card) (hu : X.card ≤ 2*d+2) (hd : d ≤ 26)
    (hn : d = 26 → X.card ≠ 52)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 4*a^2+b^2 = 4*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  rcases (show d = 25 ∨ d = 26 by omega) with h | h
  · subst d
    have hx : X.card = 52 := by omega
    refine square_test X 4 (by decide) a b ha hab (by norm_num; exact hrel) he
      4 (by omega) ?_
    norm_num [hx]
  · subst d
    rcases (show X.card = 53 ∨ X.card = 54 by have := hn rfl; omega) with hx | hx
    · refine geometric_cover X 4 a b ha hab (by norm_num; exact hrel) he
        14 (15/2) (by norm_num) (by norm_num) 15 (by norm_num) (by omega) ?_
      norm_num [hx]
    · refine geometric_cover X 4 a b ha hab (by norm_num; exact hrel) he
        14 (13/2) (by norm_num) (by norm_num) 14 (by norm_num) (by omega) ?_
      norm_num [hx]

/-- At k=5 the same method includes the whole smaller range up to d=43. -/
theorem cover_five_small {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hl : 84 ≤ X.card) (hu : X.card ≤ 2*d+2) (hd : d ≤ 43)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hrel : 5*a^2+b^2 = 5*b^2)
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y := by
  let q := 3*d-(20+X.card)
  have hq : (q:ℝ)+20+X.card = 3*d := by
    exact_mod_cast (show q+20+X.card = 3*d by dsimp [q]; omega)
  have hlo : (41:ℝ) ≤ d := by exact_mod_cast (show 41 ≤ d by omega)
  have hhi : (d:ℝ) ≤ 43 := by exact_mod_cast hd
  have hn : (84:ℝ) ≤ X.card := by exact_mod_cast hl
  have hn' : (X.card:ℝ) ≤ 88 := by exact_mod_cast (show X.card ≤ 88 by omega)
  refine geometric_cover X 5 a b ha hab (by norm_num; exact hrel) he
    18 (3*(d:ℝ)-291/10-X.card) (by norm_num) (by linarith) q
    (by norm_num; linarith) (by dsimp [q]; omega) ?_
  norm_num
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ (1331:ℝ)/5-6*d by linarith),
    mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (2538:ℝ)/5-9*d by linarith)]

lemma recover_parent_bound (d n w : ℕ) (hl : 2*d+3 ≤ n)
    (hs : n*w ≤ (d+1)*(w+n-1)) : (n-(d+2))*w ≤ (d+2)*(n-1) := by
  have hn : 1 ≤ n := by omega
  rw [Nat.add_sub_assoc hn, Nat.mul_add] at hs
  rw [Nat.sub_mul]
  apply (Nat.sub_le_iff_le_add).mpr
  exact hs.trans (by
    rw [Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)))

/-- The remaining squared ratio 1/2. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    2*d+3 ≤ X.card → X.card ≤ (d+2).choose 2 →
    X.card*9 ≤ (d+1)*(9+X.card-1) →
    (∀ (q : ℕ) (u : ℝ), 0 ≤ u → 4+u < (q:ℝ)+1 → 2*X.card+4*q ≤ 6*(d+1)+5 →
      let n : ℝ := X.card
      (n*3+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(3^2+n-1)) →
    ∀ a b : ℝ, 0 < a → a < b → 2*a^2+b^2 = 2*b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y

/-- Only k=3,4,5 remain, starting at dimensions 14,27,45 respectively.
The optimized obstruction also applies in these higher dimensions. -/
def H2 : Prop :=
  ∀ d : ℕ, 14 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    2*d+3 ≤ X.card → X.card ≤ (d+2).choose 2 →
    ∀ k : ℕ, 3 ≤ k → k ≤ 5 → (k = 4 → 27 ≤ d) → (k = 5 → 45 ≤ d) →
    X.card*(2*k-1)^2 ≤ (d+1)*((2*k-1)^2+X.card-1) →
    (∀ (q : ℕ) (u : ℝ), 0 ≤ u → 2*(k:ℝ)+u < (q:ℝ)+1 → 2*X.card+4*q ≤ 6*(d+1)+5 →
      let n : ℝ := X.card
      let z : ℝ := 2*(k:ℝ)-1
      (n*z+u)^2 + ((d:ℝ)+1)*u^2 < ((d:ℝ)+1)*n*(z^2+n-1)) →
    ∀ a b : ℝ, 0 < a → a < b → (k:ℝ)*a^2+b^2 = k*b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d+1), ∀ x y : X, dist x.val y.val = b → c x ≠ c y

theorem necessary (h : OMA.R_arxiv_2511_03668_R3_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro d hd hu X hl hn hs _ a b ha hab hrel he
    exact h d (by omega) hu X hl hn 2 (by decide) (by decide)
      (recover_parent_bound d X.card 9 hl hs) a b ha hab (by norm_num; exact hrel) he
  intro d hd hu X hl hn k hk hk' _ _ hs _
  exact h d (by omega) hu X hl hn k (by omega) (by omega)
    (recover_parent_bound d X.card _ hl hs)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3_H2_R1.H2 := by
  intro first rest d hd hu X hl hn k hk hk' hs a b ha hab hrel he
  have hpar := parameter_bound X (by omega) k (by omega) a b ha hab hrel he
  have hdim := dimension_lower d X.card _ (by omega) hl hpar
  by_contra bad
  have hob := obstruction X k (by omega) a b ha hab hrel he bad
  apply bad
  by_cases h2 : k = 2
  · subst k
    norm_num at hdim hrel hob
    refine first d (by omega) hu X hl hn hpar ?_ a b ha hab hrel he
    norm_num
    exact hob
  by_cases h6 : k = 6
  · subst k
    norm_num at hrel
    exact cover_six hu X hl hs a b ha hab hrel he
  have h5 : k = 5 → 45 ≤ d := by
    intro h
    subst k
    by_contra! hsmall
    norm_num at hrel
    by_cases h44 : d = 44
    · subst d
      norm_num at hpar
      exact bad (cover_five_44 X hl (by omega) a b ha hab hrel he)
    exact bad (cover_five (by omega) X hl hs a b ha hab hrel he)
  have h4 : k = 4 → 27 ≤ d := by
    intro h
    subst k
    by_contra! hsmall
    norm_num at hrel
    exact bad (cover_four (by omega) (by omega) X hl hpar a b ha hab hrel he)
  have hd' : 14 ≤ d := by
    by_contra! hsmall
    have : k = 3 := by omega
    subst k
    norm_num at hrel
    exact bad (cover_three (by omega) (by omega) X hl hpar a b ha hab hrel he)
  exact rest d hd' hu X hl hn k (by omega) (by omega) h4 h5 hpar hob a b ha hab hrel he

theorem characterization : OMA.R_arxiv_2511_03668_R3_H2_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_arxiv_2511_03668_R3_H2_R1_H2_R2
