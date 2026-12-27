import OMAReductions.R_Erdos568_erdos_568_R1_H2_R2

/-!
# Sparse hosts and critical targets for Erdős problem 568

Fix any threshold d at least two. Inside a host without a red copy of G
one can retain a constant fraction with red degree at most 1/(2(d+1))
of its order. A smallest induced target failing to embed in blue there
has minimum degree greater than d, since otherwise we could add a vertex
greedily. The clique hypothesis also forces its edge count below v²/d.

H1 is proved below. H2 only asks for one threshold d, allowed to depend
on G, at which the remaining critical instances always embed. This
assertion is open. All edge counts use one orientation per edge.
-/

-- Reduction Erdos568.erdos_568.R1.H2.R2.H2.R1 of step Erdos568.erdos_568.R1.H2.R2.H2
-- Credit: @kumagi

namespace OMA.R_Erdos568_erdos_568_R1_H2_R2_H2_R1

open scoped Classical
open Finset SimpleGraph

def H1 : Prop := ∀ (k N D M : ℕ) (C : SimpleGraph (Fin N)), 1 ≤ D → D^k * M ≤ N →
  (∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ i j, i ≠ j → C.Adj (f i) (f j)) ∨
  ∃ U : Finset (Fin N), M ≤ U.card ∧
    ∀ x ∈ U, (U.filter (C.Adj x)).card ≤ U.card / D

def H2 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)), 3 ≤ k →
    (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ d : ℕ, 2 ≤ d ∧ ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
        (W : Finset (Fin n)) (U : Finset (Fin N)),
    let m := ((W ×ˢ W).filter fun p => p.1 < p.2 ∧ H.Adj p.1 p.2).card
    let fits (A : Finset (Fin n)) := ∃ f : Fin n → Fin N, Set.InjOn f A ∧
      (∀ x ∈ A, f x ∈ U) ∧ ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → ¬ C.Adj (f x) (f y)
    W.Nonempty → d * m < W.card^2 → d * m ≤ U.card →
    (∀ x ∈ W, d < (W.filter (H.Adj x)).card) →
    (∀ x ∈ U, (U.filter (C.Adj x)).card ≤ U.card / (2*(d+1))) →
    (¬∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) →
    (∀ x ∈ W, fits (W.erase x)) → fits W

/-- Follow large red neighborhoods until either the red clique is complete
or the desired sparse set is reached. -/
theorem sparse_host : H1 := by
  intro k N D M C hD big
  have aux (r : ℕ) (A : Finset (Fin N)) (size : D^r * M ≤ A.card) :
      (∃ f : Fin r → Fin N, (∀ i, f i ∈ A) ∧ ∀ i j, i ≠ j → C.Adj (f i) (f j)) ∨
      ∃ U : Finset (Fin N), M ≤ U.card ∧
        ∀ x ∈ U, (U.filter (C.Adj x)).card ≤ U.card / D := by
    induction r generalizing A with
    | zero => exact Or.inl ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ r ih =>
      by_cases low : ∀ x ∈ A, (A.filter (C.Adj x)).card ≤ A.card / D
      · exact Or.inr ⟨A,(Nat.le_mul_of_pos_left M (by positivity : 0 < D^(r+1))).trans size,low⟩
      push Not at low
      obtain ⟨x,hx,high⟩ := low
      have le : D^r * M ≤ (A.filter (C.Adj x)).card := by
        have h := (Nat.div_lt_iff_lt_mul hD).mp high
        rw [pow_succ, mul_right_comm] at size
        exact (Nat.lt_of_mul_lt_mul_right (size.trans_lt h)).le
      rcases ih _ le with ⟨f,inside,adj⟩ | found
      · let g : Fin (r+1) → Fin N := Fin.cons x f
        left
        refine ⟨g,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact hx
          | succ i => simpa [g] using (mem_filter.mp (inside i)).1
        · intro i j ne
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact (ne rfl).elim
          · rename_i j
            simpa [g] using (mem_filter.mp (inside j)).2
          · rename_i i
            simpa [g] using (mem_filter.mp (inside i)).2.symm
          · rename_i i j
            simpa [g] using adj i j (fun e => ne (congrArg Fin.succ e))
      · exact Or.inr found
  rcases aux k univ (by simpa using big) with ⟨f,_,adj⟩ | h
  · exact Or.inl ⟨f,fun i j eq => by_contra fun ne => (adj i j ne).ne eq,adj⟩
  · exact Or.inr h

private lemma endpoints {n : ℕ} (H : SimpleGraph (Fin n))
    (noiso : ∀ v, ∃ w, H.Adj v w) :
    n ≤ 2 * (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have sub : univ ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
    intro v _
    obtain ⟨w,hw⟩ := noiso v
    rcases lt_or_gt_of_ne hw.ne with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_univ _,h,hw⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(w,v),mem_filter.mpr ⟨mem_univ _,h,hw.symm⟩,rfl⟩)
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  simpa only [card_univ,Fintype.card_fin,two_mul,E] using le

private lemma dense {n N k C₂ : ℕ} (G : SimpleGraph (Fin k)) (H : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin N)) (U : Finset (Fin N)) (W : Finset (Fin n))
    (hu : U.Nonempty) (clique : ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v))
    (free : (¬∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)))
    (size : C₂ * W.card^2 ≤ U.card) :
    let fits (A : Finset (Fin n)) := ∃ f : Fin n → Fin N, Set.InjOn f A ∧
      (∀ x ∈ A, f x ∈ U) ∧ ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → ¬ C.Adj (f x) (f y)
    fits W := by
  intro fits
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (C₂ * W.card^2)) ≤ Fintype.card U by simpa using size)
  let a := fun i => (e i).val
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  rcases clique W.card (C.comap a) with ⟨f,hf,edges⟩ | ⟨S,hs,ind⟩
  · exact (free ⟨a ∘ f,inj.comp hf,fun u v h => edges u v h⟩).elim
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card S by simp [hs])
  obtain ⟨z,hz⟩ := hu
  let g (x : Fin n) := if h : x ∈ W then a (b ⟨x,h⟩) else z
  have pair {x y : Fin n} (hx : x ∈ W) (hy : y ∈ W)
      (eq : (b ⟨x,hx⟩).val = (b ⟨y,hy⟩).val) : x = y :=
    congrArg Subtype.val (b.injective (Subtype.ext eq))
  refine ⟨g,?_,?_,?_⟩
  · intro x hx y hy eq
    change x ∈ W at hx
    change y ∈ W at hy
    simp only [g,dif_pos hx,dif_pos hy] at eq
    exact pair hx hy (inj eq)
  · intro x hx
    rw [show g x = a (b ⟨x,hx⟩) by simp [g,hx]]
    exact (e _).property
  · intro x hx y hy h
    simp only [g,dif_pos hx,dif_pos hy]
    exact ind _ (b ⟨x,hx⟩).property _ (b ⟨y,hy⟩).property (fun eq => h.ne (pair hx hy eq))

/-- A blue copy extends across a deleted vertex of degree at most d.
The used images and the red neighborhoods of its neighbors cost less than U. -/
theorem extend_copy {n N d : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (U : Finset (Fin N)) (W : Finset (Fin n)) (x : Fin n)
    (room : 2 * n < U.card)
    (small : ∀ y ∈ U, (U.filter (C.Adj y)).card ≤ U.card / (2*(d+1)))
    (deg : (W.filter (H.Adj x)).card ≤ d) :
    let fits (A : Finset (Fin n)) := ∃ f : Fin n → Fin N, Set.InjOn f A ∧
      (∀ x ∈ A, f x ∈ U) ∧ ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → ¬ C.Adj (f x) (f y)
    fits (W.erase x) → fits W := by
  intro fits h
  obtain ⟨f,inj,inside,blue⟩ := h
  let A := W.erase x
  let L := W.filter (H.Adj x)
  let R := fun y => U.filter (C.Adj (f y))
  let b := U.card / (2*(d+1))
  have bound : (L.biUnion R).card ≤ d*b := by
    apply (card_biUnion_le_card_mul L R b ?_).trans (Nat.mul_le_mul_right b deg)
    intro y hy
    obtain ⟨w,edge⟩ := mem_filter.mp hy
    exact small _ (inside _ (mem_erase.mpr ⟨edge.ne.symm,w⟩))
  have bnd : 2*(d*b) ≤ U.card := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right b (by omega : 2*d ≤ 2*(d+1))).trans (Nat.mul_div_le _ _)
  have used : (A.image f).card ≤ n := by
    apply card_image_le.trans
    simpa using card_le_univ A
  have le := (card_union_le _ _).trans (Nat.add_le_add used bound)
  obtain ⟨z,hz,hfree⟩ := exists_mem_notMem_of_card_lt_card
    (le.trans_lt (by omega : n + d*b < U.card))
  have fresh (y) (hy : y ∈ A) : f y ≠ z := fun e =>
    hfree (mem_union_left _ (mem_image.mpr ⟨y,hy,e⟩))
  have good (y) (hy : y ∈ W) (e : H.Adj x y) : ¬ C.Adj (f y) z := fun red =>
    hfree (mem_union_right _ (mem_biUnion.mpr
      ⟨y,mem_filter.mpr ⟨hy,e⟩,mem_filter.mpr ⟨hz,red⟩⟩))
  refine ⟨fun y => if y = x then z else f y,?_,?_,?_⟩
  · intro u hu v hv eq
    dsimp only at eq
    split_ifs at eq with a b c
    · exact a.trans b.symm
    · exact (fresh v (mem_erase.mpr ⟨b,hv⟩) eq.symm).elim
    · exact (fresh u (mem_erase.mpr ⟨a,hu⟩) eq).elim
    · exact inj (mem_erase.mpr ⟨a,hu⟩) (mem_erase.mpr ⟨c,hv⟩) eq
  · intro u hu
    dsimp only
    split
    · exact hz
    · rename_i ne
      exact inside u (mem_erase.mpr ⟨ne,hu⟩)
  · intro u hu v hv edge
    dsimp only
    split_ifs with a b c
    · exact (edge.ne (a.trans b.symm)).elim
    · subst u
      exact fun red => good v hv edge red.symm
    · subst v
      exact good u hu edge.symm
    · exact blue u (mem_erase.mpr ⟨a,hu⟩) v (mem_erase.mpr ⟨c,hv⟩) edge


theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R1_H2_R2.H2 := by
  intro sparse critical k G hk trees cliques
  obtain ⟨d,hd,step⟩ := critical k G hk trees cliques
  obtain ⟨c,hc,clique⟩ := cliques
  let D := 2*(d+1)
  let L := 5 + d + c*d
  have hdpos : 0 < D := by unfold D; omega
  have hlpos : 0 < L := by unfold L; omega
  refine ⟨D^k * L,by exact Nat.mul_pos (pow_pos hdpos k) hlpos,?_⟩
  intro n H noiso C
  by_cases hz : n = 0
  · subst n
    exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let m := (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2).card
  let N := D^k * L * m
  have verts : n ≤ 2*m := endpoints H noiso
  by_cases red : ∃ f : Fin k → Fin N, Function.Injective f ∧
      ∀ u v, G.Adj u v → C.Adj (f u) (f v)
  · exact Or.inl red
  right
  have large : D^k * (L*m) ≤ N := by unfold N; rw [mul_assoc]
  rcases sparse k N D (L*m) C hdpos large with ⟨f,inj,all⟩ | ⟨U,hu,low⟩
  · exact (red ⟨f,inj,fun u v h => all u v h.ne⟩).elim
  have room : 2*n < U.card := by
    have h := (Nat.mul_le_mul_right m (by unfold L; omega : 5 ≤ L)).trans hu
    omega
  have live : U.Nonempty := card_pos.mp (by omega)
  let fits (A : Finset (Fin n)) := ∃ f : Fin n → Fin N, Set.InjOn f A ∧
    (∀ x ∈ A, f x ∈ U) ∧ ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → ¬ C.Adj (f x) (f y)
  suffices ok : fits univ by
    obtain ⟨f,inj,_,blue⟩ := ok
    exact ⟨f,fun x y => inj (mem_univ x) (mem_univ y),
      fun x y => blue x (mem_univ _) y (mem_univ _)⟩
  by_contra fail
  let bad := univ.filter fun A : Finset (Fin n) => ¬fits A
  obtain ⟨W,hw,minimal⟩ := exists_min_image bad Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fail⟩⟩
  have miss : ¬fits W := (mem_filter.mp hw).2
  have erase (x) (hx : x ∈ W) : fits (W.erase x) := by
    by_contra h
    exact (card_erase_lt_of_mem hx).not_ge (minimal _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have high (x) (hx : x ∈ W) : d < (W.filter (H.Adj x)).card := by
    by_contra! le
    exact miss (extend_copy H C U W x room low le (erase x hx))
  let e := ((W ×ˢ W).filter fun p => p.1 < p.2 ∧ H.Adj p.1 p.2).card
  have sub : e ≤ m := by
    apply card_le_card
    exact filter_subset_filter _ (subset_univ _)
  have budget : d*e ≤ U.card :=
    (Nat.mul_le_mul (by unfold L; omega : d ≤ L) sub).trans hu
  have thin : d*e < W.card^2 := by
    by_contra! ge
    have enough : c*W.card^2 ≤ U.card := by
      calc
        _ ≤ c*(d*e) := Nat.mul_le_mul_left c ge
        _ = (c*d)*e := (mul_assoc _ _ _).symm
        _ ≤ L*m := Nat.mul_le_mul (by unfold L; omega) sub
        _ ≤ _ := hu
    exact miss (dense G H C U W live clique red enough)
  have nonempty : W.Nonempty := card_pos.mp (by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at thin
    simp at thin)
  exact miss (step n N H C W U nonempty thin budget high low red erase)

/-- Conversely, the original linear bound supplies a threshold by relabeling
the induced target in increasing order. This preserves the edge orientation. -/
theorem equivalence : OMA.R_Erdos568_erdos_568_R1_H2_R2.H2 ↔ H2 := by
  refine ⟨?_,main sparse_host⟩
  intro linear k G hk trees cliques
  obtain ⟨L,_,bound⟩ := linear k G hk trees cliques
  refine ⟨L+2,by omega,?_⟩
  intro n N H C W U m fits live _ room high _ free _
  let r := W.orderIsoOfFin rfl
  let a := W.orderEmbOfFin rfl
  let F := H.comap a
  have inv (x : W) : a (r.symm x) = x.val :=
    congrArg Subtype.val (r.apply_symm_apply x)
  have noiso (i : Fin W.card) : ∃ j, F.Adj i j := by
    have hi : a i ∈ W := W.orderEmbOfFin_mem rfl i
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt (high _ hi))
    obtain ⟨yw,edge⟩ := mem_filter.mp hy
    refine ⟨r.symm ⟨y,yw⟩,?_⟩
    change H.Adj (a i) (a (r.symm ⟨y,yw⟩))
    rw [inv]
    exact edge
  let e := (univ.filter fun p : Fin W.card × Fin W.card => p.1 < p.2 ∧ F.Adj p.1 p.2).card
  have le : e ≤ m := by
    apply card_le_card_of_injOn (fun p => (a p.1,a p.2))
    · intro p hp
      obtain ⟨lt,h⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨W.orderEmbOfFin_mem rfl _,W.orderEmbOfFin_mem rfl _⟩,a.strictMono lt,h⟩
    · intro p _ q _ eq
      exact Prod.ext (a.injective (congrArg Prod.fst eq)) (a.injective (congrArg Prod.snd eq))
  have enough := (Nat.mul_le_mul (by omega : L ≤ L+2) le).trans room
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (L*e)) ≤ Fintype.card U by simpa using enough)
  let t := fun i => (b i).val
  have tinj : Function.Injective t := fun _ _ h => b.injective (Subtype.ext h)
  rcases bound W.card F noiso (C.comap t) with ⟨f,hf,adj⟩ | ⟨g,hg,blue⟩
  · exact (free ⟨t ∘ f,tinj.comp hf,fun u v h => adj u v h⟩).elim
  obtain ⟨x,hx⟩ := live
  let back (y : Fin n) := if h : y ∈ W then r.symm ⟨y,h⟩ else r.symm ⟨x,hx⟩
  have undo (y) (hy : y ∈ W) : a (back y) = y := by
    unfold back
    rw [dif_pos hy,inv]
  refine ⟨fun y => t (g (back y)),?_,fun y _ => (b _).property,?_⟩
  · intro u hu v hv eq
    exact (undo u hu).symm.trans ((congrArg a (hg (tinj eq))).trans (undo v hv))
  · intro u hu v hv edge
    apply blue (back u) (back v)
    change H.Adj (a (back u)) (a (back v))
    rwa [undo u hu,undo v hv]

end OMA.R_Erdos568_erdos_568_R1_H2_R2_H2_R1
