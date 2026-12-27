import OMAReductions.R_Erdos743_erdos_743_R2

-- Reduction Erdos743.erdos_743.R2.H2.R1 of step Erdos743.erdos_743.R2.H2
-- Credit: @winsid96

/-!
# Tree packing with only opposite leaf overlaps

The two kinds of Hall inequalities in the parent can be realized
simultaneously. H1 proves a colored version of Hall's theorem. Color
each leaf by the host vertex of its parent. One can choose an option
for every leaf, without repeats of the same color, losing at most d
distinct options overall. The proof gives each (color, option) pair its
own auxiliary row in an ordinary Hall problem.

The lemma `realize` proves that Fits d is equivalent to placing the whole
trees with at most d repetitions among the selected leaf edges. Core
edges cannot overlap any other edge, and any repeated leaf edge is used
by two different parents in opposite directions.

H2 asks for more distinct leaf edges only when the present cores cannot
support an improvement. The witness S contains every leaf involved in
a repetition, and even allowing all fresh endpoints does not let a leaf
of S use an edge outside the current image of S. The lemma
`maximal_at_fixed_lists` proves this certificate suffices. The converse
shows the remaining question is necessary. Moving the cores in this
case remains open.
-/

namespace OMA.R_Erdos743_erdos_743_R2_H2_R1

open Finset

section

/-- A sharp colored marriage theorem. The local inequalities allow full
distinctness within colors, simultaneously with the global loss bound. -/
def H1 : Prop :=
  ∀ (P W E : Type) [Fintype P] [Fintype W] [Fintype E] [DecidableEq E]
    [DecidableEq W] (v : P → W) (A : P → Finset E) (d : ℕ),
    (∀ S : Finset P, (∀ p ∈ S, ∀ q ∈ S, v p = v q) → S.card ≤ (S.biUnion A).card) →
    (∀ S : Finset P, S.card ≤ (S.biUnion A).card + d) →
      ∃ g : P → E, (∀ p, g p ∈ A p) ∧
        Function.Injective (fun p => (v p, g p)) ∧
        Fintype.card P ≤ (univ.image g).card + d

lemma color_bound {P W E : Type} [Fintype W] [DecidableEq W] [DecidableEq E]
    (v : P → W) (A : P → Finset E)
    (h : ∀ S : Finset P, (∀ p ∈ S, ∀ q ∈ S, v p = v q) → S.card ≤ (S.biUnion A).card)
    (S : Finset P) :
    S.card ≤ (S.biUnion (fun p => (A p).image (Prod.mk (v p)))).card := by
  let C := S.biUnion (fun p => (A p).image (Prod.mk (v p)))
  have hl : S.card = ∑ w : W, (S.filter fun p => v p = w).card :=
    card_eq_sum_card_fiberwise (fun p _ => mem_univ (v p))
  have hr : C.card = ∑ w : W, (C.filter fun t => t.1 = w).card :=
    card_eq_sum_card_fiberwise (fun t _ => mem_univ t.1)
  change S.card ≤ C.card
  rw [hl, hr]
  refine Finset.sum_le_sum fun w _ => le_trans (h _ (fun p hp q hq =>
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) ?_
  refine card_le_card_of_injOn (Prod.mk w) ?_
    (fun e _ e' _ he => congrArg Prod.snd he)
  intro e he
  obtain ⟨p, hp, he⟩ := mem_biUnion.mp he
  obtain ⟨hp, hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨e, he, by rw [hw]⟩⟩, rfl⟩

lemma project_bound {P W E : Type} [DecidableEq W] [DecidableEq E]
    (v : P → W) (A : P → Finset E) (S : Finset P) (R : Finset (W × E)) :
    (S.biUnion A).card + R.card ≤
      ((S.biUnion fun p => (A p).image (Prod.mk (v p))) ∪ R).card +
        (R.image Prod.snd).card := by
  let C := S.biUnion fun p => (A p).image (Prod.mk (v p))
  have hs : S.biUnion A ⊆ ((C ∪ R) \ R).image Prod.snd ∪ R.image Prod.snd := by
    intro e he
    obtain ⟨p, hp, ha⟩ := mem_biUnion.mp he
    by_cases hr : (v p,e) ∈ R
    · exact mem_union_right _ (mem_image_of_mem Prod.snd hr)
    have ht : (v p,e) ∈ C := mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ ha⟩
    exact mem_union_left _ (mem_image_of_mem Prod.snd
      (mem_sdiff.mpr ⟨mem_union_left R ht,hr⟩))
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hle : (((C ∪ R) \ R).image Prod.snd).card ≤ ((C ∪ R) \ R).card := card_image_le
  have hr := card_sdiff_add_card_eq_card (show R ⊆ C ∪ R from subset_union_right)
  change _ ≤ (C ∪ R).card + _
  omega

end

section

/-- A second row for each (color, option) can use its own slot, the
underlying option, or one of the d extra positions. When a real row takes
a slot, that second row has to account for the use of the option. -/
theorem h1_proved : H1 := by
  classical
  intro P W E _ _ _ _ _ v A d hl hg
  let B (p : P) := (A p).image (Prod.mk (v p))
  let D : P ⊕ (W × E) → Finset ((W × E) ⊕ (E ⊕ Fin d)) :=
    Sum.elim (fun p => (B p).disjSum ∅) (fun t => ({t} : Finset _).disjSum
      (({t.2} : Finset E).disjSum univ))
  have hall (U : Finset (P ⊕ (W × E))) : U.card ≤ (U.biUnion D).card := by
    let S := U.toLeft
    let R := U.toRight
    let N := U.biUnion D
    have hu : S.card + R.card = U.card := card_toLeft_add_card_toRight
    have hn : N.toLeft.card + N.toRight.card = N.card := card_toLeft_add_card_toRight
    have sub : S.biUnion B ∪ R ⊆ N.toLeft := by
      intro t ht
      apply mem_toLeft.mpr
      rcases mem_union.mp ht with h|h
      · obtain ⟨p,hp,ht⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨Sum.inl p,mem_toLeft.mp hp,inl_mem_disjSum.mpr ht⟩
      · exact mem_biUnion.mpr ⟨Sum.inr t,mem_toRight.mp h,
          inl_mem_disjSum.mpr (mem_singleton_self t)⟩
    change U.card ≤ N.card
    rcases R.eq_empty_or_nonempty with h | ⟨r,hr⟩
    · have he : R.card = 0 := by rw [h,card_empty]
      have ht := (color_bound v A hl S).trans
        (card_le_card (show S.biUnion B ⊆ N.toLeft from fun _ ht => sub (mem_union_left R ht)))
      omega
    have right : (R.image Prod.snd).disjSum (univ : Finset (Fin d)) ⊆ N.toRight := by
      intro e he
      apply mem_toRight.mpr
      rcases mem_disjSum.mp he with ⟨x,hx,rfl⟩|⟨i,hi,rfl⟩
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨Sum.inr t,mem_toRight.mp ht,
          inr_mem_disjSum.mpr (inl_mem_disjSum.mpr (mem_singleton_self _))⟩
      · exact mem_biUnion.mpr ⟨Sum.inr r,mem_toRight.mp hr,
          inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hi)⟩
    have hl' := card_le_card sub
    have hr' := card_le_card right
    rw [card_disjSum, card_univ, Fintype.card_fin] at hr'
    have hpr : (S.biUnion A).card + R.card ≤
        (S.biUnion B ∪ R).card + (R.image Prod.snd).card := project_bound v A S R
    have := hg S
    omega
  obtain ⟨k, hk, hD⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' D).mp hall
  have real (p : P) : ∃ e ∈ A p, k (Sum.inl p) = Sum.inl (v p,e) := by
    have hh : k (Sum.inl p) ∈ (B p).disjSum (∅ : Finset (E ⊕ Fin d)) := hD _
    rcases mem_disjSum.mp hh with ⟨t,ht,he⟩|⟨t,ht,_⟩
    · obtain ⟨e,h,rfl⟩ := mem_image.mp ht
      exact ⟨e,h,he.symm⟩
    · exact (notMem_empty _ ht).elim
  choose g hgood he using real
  have inj : Function.Injective (fun p => (v p,g p)) := by
    intro p q eq
    apply Sum.inl.inj (β := W × E)
    apply hk
    rw [he,he,show (v p, g p) = (v q, g q) from eq]
  refine ⟨g,hgood,inj,?_⟩
  let H := (univ.image g).disjSum (univ : Finset (Fin d))
  have sub : univ.image (fun p => k (Sum.inr (v p,g p))) ⊆
      (∅ : Finset (W × E)).disjSum H := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    have hh := hD (Sum.inr (v p,g p))
    rcases mem_disjSum.mp hh with ⟨u,hu,eq⟩|⟨u,hu,eq⟩
    · have hu' : u = (v p,g p) := mem_singleton.mp hu
      subst u
      have bad := hk ((he p).trans eq)
      cases bad
    · rw [← eq]
      apply inr_mem_disjSum.mpr
      rcases mem_disjSum.mp hu with ⟨e,h,rfl⟩|⟨i,hi,rfl⟩
      · have hh' : e = g p := mem_singleton.mp h
        rw [hh']
        exact inl_mem_disjSum.mpr (mem_image_of_mem g (mem_univ p))
      · exact inr_mem_disjSum.mpr hi
  have hcard := card_le_card sub
  have hinj : Function.Injective (fun p => k (Sum.inr (v p,g p))) :=
    fun _ _ h => inj (Sum.inr.inj (hk h))
  rw [card_image_of_injective _ hinj, card_univ, card_disjSum, card_empty, zero_add] at hcard
  simpa [H] using hcard

end

section

variable {I W E : Type} [Fintype I] [DecidableEq E]
  {U : I → Type}

/-- Restricting the domain cannot increase the number of repeated outputs. -/
lemma loss_subset {P : Type} [Fintype P] (g : P → E) (d : ℕ)
    (h : Fintype.card P ≤ (univ.image g).card + d) (s : Finset P) :
    s.card ≤ (s.image g).card + d := by
  classical
  have hsub : univ.image g ⊆ s.image g ∪ (univ \ s).image g := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    by_cases hps : p ∈ s
    · exact mem_union_left _ (mem_image_of_mem _ hps)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,hps⟩))
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hc : ((univ \ s).image g).card ≤ (univ \ s).card := card_image_le
  have heq := card_sdiff_add_card_eq_card (subset_univ s)
  rw [card_univ] at heq
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos743.erdos_743.R2.lean#L21-L41 (via LTS Wiki)
lemma group_select [DecidableEq W] [Fintype E] [Fintype W] (pick : H1) (F : ∀ i, Finset (U i)) (v : I → W)
    (A : I → Finset E) (d : ℕ)
    (hl : ∀ S : Finset I, (∀ i ∈ S, ∀ j ∈ S, v i = v j) →
      (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card)
    (hg : ∀ S : Finset I, (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card + d) :
    ∃ g : (Σ i, ↥(F i)) → E, (∀ p, g p ∈ A p.1) ∧
      Function.Injective (fun p => (v p.1, g p)) ∧
      Fintype.card (Σ i, ↥(F i)) ≤ (univ.image g).card + d := by
  classical
  have aux (s : Finset (Σ i, ↥(F i))) :
      s.card ≤ ∑ i ∈ s.image Sigma.fst, (F i).card ∧
      (s.image Sigma.fst).biUnion A ⊆ s.biUnion fun p => A p.1 := by
    constructor
    · have ht : s ⊆ (s.image Sigma.fst).sigma (fun i => (F i).attach) :=
        fun p hp => mem_sigma.mpr ⟨mem_image_of_mem _ hp, mem_attach _ _⟩
      simpa only [card_sigma, card_attach] using card_le_card ht
    · intro e he
      obtain ⟨i, hi, ha⟩ := mem_biUnion.mp he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨p, hp, ha⟩
  apply pick (Σ i, ↥(F i)) W E (fun p => v p.1) (fun p => A p.1) d
  · intro s hs
    refine (aux s).1.trans ((hl _ ?_).trans (card_le_card (aux s).2))
    intro i hi j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hj
    exact hs p hp q hq
  · intro s
    exact (aux s).1.trans ((hg _).trans (Nat.add_le_add_right (card_le_card (aux s).2) _))

lemma group_cuts (F : ∀ i, Finset (U i)) (v : I → W)
    (A : I → Finset E) (d : ℕ)
    (g : (Σ i, ↥(F i)) → E) (ha : ∀ p, g p ∈ A p.1)
    (inj : Function.Injective (fun p => (v p.1,g p)))
    (loss : Fintype.card (Σ i, ↥(F i)) ≤ (univ.image g).card + d) :
    (∀ S : Finset I, (∀ i ∈ S, ∀ j ∈ S, v i = v j) →
      (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card) ∧
    (∀ S : Finset I, (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card + d) := by
  classical
  let L (S : Finset I) := S.sigma (fun i => (F i).attach)
  have hc (S : Finset I) : (L S).card = ∑ i ∈ S, (F i).card := by simp [L, card_sigma]
  have sub (S : Finset I) : (L S).image g ⊆ S.biUnion A := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨p.1, (mem_sigma.mp hp).1, ha p⟩
  constructor
  · intro S hs
    have hi : Set.InjOn g (L S) := by
      intro p hp q hq he
      exact inj (Prod.ext (hs _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hq).1) he)
    rw [← hc, ← card_image_of_injOn hi]
    exact card_le_card (sub S)
  · intro S
    rw [← hc]
    exact (loss_subset g d loss _).trans (Nat.add_le_add_right (card_le_card (sub S)) _)

end

section

-- Adapt the attachment construction of @minimumnz to permit opposite orientations.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos743.erdos_743.R2.lean#L44-L84 (via LTS Wiki)
lemma attach_colored {I W : Type} {U : I → Type}
    (F : ∀ i, Finset (U i)) (c : ∀ i, U i) (hc : ∀ i, c i ∉ F i)
    (f : ∀ i, U i → W) (hf : ∀ i, Set.InjOn (f i) (↑(F i) : Set (U i))ᶜ)
    (g : (Σ i, ↥(F i)) → Sym2 W)
    (ha : ∀ p : Σ i, ↥(F i), ∃ z, (∀ x ∉ F p.1, z ≠ f p.1 x) ∧ g p = s(f p.1 (c p.1),z))
    (hinj : Function.Injective fun p : Σ i, ↥(F i) => (f p.1 (c p.1),g p)) :
    ∃ u : ∀ i, U i → W, (∀ i, Function.Injective (u i)) ∧
      (∀ i, ∀ x ∉ F i, u i x = f i x) ∧
      (∀ p : (Σ i, ↥(F i)), s(u p.1 (c p.1),u p.1 p.2) = g p) := by
  classical
  choose z hz he using ha
  let u (i : I) (x : U i) := if hx : x ∈ F i then z ⟨i,x,hx⟩ else f i x
  have core (i) (x) (hx : x ∉ F i) : u i x = f i x := dif_neg hx
  have edge (i) (x) (hx : x ∈ F i) : s(u i (c i),u i x) = g ⟨i,x,hx⟩ := by
    rw [core i _ (hc i),he]
    simp [u,hx]
  refine ⟨u,?_,core,fun ⟨i,x,hx⟩ => edge i x hx⟩
  intro i x y eq
  by_cases hx : x ∈ F i
  · by_cases hy : y ∈ F i
    · have h : g ⟨i,x,hx⟩ = g ⟨i,y,hy⟩ := by rw [← edge, ← edge, eq]
      have hh : (⟨i,x,hx⟩ : Σ i, ↥(F i)) = ⟨i,y,hy⟩ := hinj (Prod.ext rfl h)
      cases hh
      rfl
    · rw [core i y hy] at eq
      exact (hz ⟨i,x,hx⟩ y hy (by simpa [u,hx] using eq)).elim
  · rw [core i x hx] at eq
    by_cases hy : y ∈ F i
    · exact (hz ⟨i,y,hy⟩ x hx (by simpa [u,hy] using eq.symm)).elim
    · rw [core i y hy] at eq
      exact hf i hx hy eq

-- Core sets and leaf lists follow @minimumnz's reverse construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos743.erdos_743.R2.lean#L126-L182 (via LTS Wiki)
/-- Equality of the two feasible budgets holds for each d separately. -/
theorem realize (pick : H1) (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (F : ∀ i : Set.Icc 2 n, Finset (Fin i)) (c : ∀ i : Set.Icc 2 n, Fin i)
    (hc : ∀ i, c i ∉ F i) :
    let Core := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) (i : Set.Icc 2 n) =>
      {e : Sym2 (Fin n) | ∃ x ∉ F i, ∃ y ∉ F i, (T i).Adj x y ∧ e = s(f i x,f i y)}
    let Edge := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) (p : Σ i, ↥(F i)) =>
      s(f p.1 (c p.1),f p.1 p.2)
    let Clean := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) =>
      (∀ i, Function.Injective (f i)) ∧
      (∀ i j : Set.Icc 2 n, i.val < j.val → Disjoint (Core f i) (Core f j)) ∧
      (∀ p j, Edge f p ∉ Core f j) ∧
      Function.Injective (fun p : Σ i, ↥(F i) => (f p.1 (c p.1),Edge f p))
    let score := fun f => (univ.image (Edge f)).card
    let Fits := fun d : ℕ =>
        ∃ (f : ∀ i : Set.Icc 2 n, Fin i → Fin n)
          (B : Set.Icc 2 n → Set (Sym2 (Fin n))) (A : Set.Icc 2 n → Finset (Sym2 (Fin n))),
          (∀ i, Set.InjOn (f i) (↑(F i) : Set (Fin i))ᶜ) ∧
          (∀ i, ∀ x ∉ F i, ∀ y ∉ F i, (T i).Adj x y → s(f i x,f i y) ∈ B i) ∧
          (∀ i j, i.val < j.val → Disjoint (B i) (B j)) ∧
          (∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z)) ∧
          (∀ i, ∀ e ∈ A i, ∀ j, e ∉ B j) ∧
          (∀ S : Finset (Set.Icc 2 n), (∀ i ∈ S, ∀ j ∈ S, f i (c i) = f j (c j)) →
            (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card) ∧
          ∀ S : Finset (Set.Icc 2 n), (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card + d
    ∀ d, Fits d ↔ ∃ f, Clean f ∧ Fintype.card (Σ i, ↥(F i)) ≤ score f + d := by
  classical
  intro Core Edge Clean score Fits d
  constructor
  · rintro ⟨f,B,A,hf,hb,hd,ha,hfree,hl,hg⟩
    obtain ⟨g,hgA,hi,loss⟩ := group_select pick F (fun i => f i (c i)) A d hl hg
    obtain ⟨u,hu,hcore,hg'⟩ :=
      attach_colored F c hc f hf g (fun p => ha _ _ (hgA p)) hi
    have edges : Edge u = g := funext hg'
    have sub (i) : Core u i ⊆ B i := by
      rintro _ ⟨x,hx,y,hy,h,rfl⟩
      rw [hcore i x hx,hcore i y hy]
      exact hb i x hx y hy h
    refine ⟨u, ⟨hu, fun i j h => (hd i j h).mono (sub i) (sub j), ?_, ?_⟩, ?_⟩
    · intro p j hp
      rw [edges] at hp
      exact hfree _ _ (hgA p) j (sub j hp)
    · intro p q he
      apply hi
      change (u p.1 (c p.1),Edge u p) = (u q.1 (c q.1),Edge u q) at he
      rw [edges, hcore _ _ (hc _), hcore _ _ (hc _)] at he
      exact he
    · change _ ≤ (univ.image (Edge u)).card + d
      rw [edges]
      exact loss
  · rintro ⟨u,⟨hu,hd,hfree,hi⟩,loss⟩
    let A (i : Set.Icc 2 n) := (F i).image fun x => s(u i (c i),u i x)
    have ha (p : Σ i, ↥(F i)) : Edge u p ∈ A p.1 :=
      mem_image.mpr ⟨p.2.val,p.2.property,rfl⟩
    have hh := group_cuts F (fun i => u i (c i)) A d (Edge u) ha hi loss
    refine ⟨u,Core u,A,fun i => (hu i).injOn,
      fun _ x hx y hy h => ⟨x,hx,y,hy,h,rfl⟩,hd,?_,?_,hh⟩
    · intro i e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact ⟨u i x,fun y hy eq => hy ((hu i eq) ▸ hx),rfl⟩
    · intro i e he j
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact hfree ⟨i,x,hx⟩ j

end

section

/-- A set attaining the full loss uses its entire neighborhood and
contains both endpoints of every repetition. -/
lemma closed_cut {P E : Type} [Fintype P] [DecidableEq E]
    (g : P → E) (d : ℕ) (s : Finset P) (N : Finset E)
    (loss : Fintype.card P ≤ (univ.image g).card + (d+1))
    (sub : s.image g ⊆ N) (tight : N.card + d < s.card) :
    s.image g = N ∧ ∀ p q, p ≠ q → g p = g q → p ∈ s := by
  classical
  have hl := loss_subset g (d+1) loss s
  have hn := card_le_card sub
  refine ⟨eq_of_subset_of_card_le sub (by omega), ?_⟩
  intro p q hpq eq
  by_contra hp
  by_cases hq : q ∈ s
  · have hm : g p ∈ s.image g := eq.symm ▸ mem_image_of_mem g hq
    have h := loss_subset g (d+1) loss (insert p s)
    rw [card_insert_of_notMem hp, image_insert, insert_eq_of_mem hm] at h
    omega
  · have ht : p ∉ insert q s := by simp [hpq,hp]
    have h := loss_subset g (d+1) loss (insert p (insert q s))
    rw [card_insert_of_notMem ht, card_insert_of_notMem hq, image_insert, image_insert,
      eq, insert_idem] at h
    have hb := card_insert_le (g q) (s.image g)
    omega

/-- A closed set containing all repetitions certifies optimality among
placements that only change the assigned options. -/
lemma maximal_at_fixed_lists {P E : Type} [Fintype P] [DecidableEq E]
    (g u : P → E) (s : Finset P)
    (hrep : ∀ p q, p ≠ q → g p = g q → p ∈ s)
    (hinside : ∀ p ∈ s, u p ∈ s.image g) :
    (univ.image u).card ≤ (univ.image g).card := by
  classical
  have hi : Set.InjOn g (↑(univ \ s) : Set P) := by
    intro p hp q _ he
    exact Classical.byContradiction fun hn => (mem_sdiff.mp hp).2 (hrep p q hn he)
  have hd : Disjoint ((univ \ s).image g) (s.image g) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,eq⟩ := mem_image.mp he'
    have hp' := (mem_sdiff.mp hp).2
    exact hp' (hrep p q (fun h => hp' (h.symm ▸ hq)) eq.symm)
  have hsubset : s.image u ⊆ s.image g := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact hinside p hp
  have he : (univ \ s) ∪ s = univ := sdiff_union_of_subset (subset_univ s)
  rw [← he, image_union, image_union, card_union_of_disjoint hd, card_image_of_injOn hi]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_le_card hsubset))

end

/-- Only configurations certified optimal for their current cores need a new
placement. Every repeated edge runs in opposite directions between two
parents. The set S traps every possible reassignment of its own leaves. -/
def H2 : Prop := ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    ∀ (F : ∀ i : Set.Icc 2 n, Finset (Fin i)) (c : ∀ i : Set.Icc 2 n, Fin i),
    (∀ i, (F i).Nonempty) →
    (∀ i, c i ∉ F i) →
    (∀ i, ∀ x ∈ F i, ∀ y, (T i).Adj x y ↔ y = c i) →
    let Core := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) (i : Set.Icc 2 n) =>
      {e : Sym2 (Fin n) | ∃ x ∉ F i, ∃ y ∉ F i, (T i).Adj x y ∧ e = s(f i x,f i y)}
    let Edge := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) (p : Σ i, ↥(F i)) =>
      s(f p.1 (c p.1),f p.1 p.2)
    let Clean := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) =>
      (∀ i, Function.Injective (f i)) ∧
      (∀ i j : Set.Icc 2 n, i.val < j.val → Disjoint (Core f i) (Core f j)) ∧
      (∀ p j, Edge f p ∉ Core f j) ∧
      Function.Injective (fun p : Σ i, ↥(F i) => (f p.1 (c p.1),Edge f p))
    let score := fun f => (univ.image (Edge f)).card
    ∀ f, Clean f → score f < Fintype.card (Σ i, ↥(F i)) →
    ∀ S : Finset (Σ i, ↥(F i)),
      (∀ p q, p ≠ q → Edge f p = Edge f q → p ∈ S) →
      (∀ p ∈ S, ∀ z, (∀ x ∉ F p.1, z ≠ f p.1 x) →
        (∀ j, s(f p.1 (c p.1),z) ∉ Core f j) →
        s(f p.1 (c p.1),z) ∈ S.image (Edge f)) →
      ∃ u, Clean u ∧ score f < score u

theorem converse (step : OMA.R_Erdos743_erdos_743_R2.H2) : H2 := by
  intro n T hT F c hn hc hl Core Edge Clean score f hf bad _ _ _
  let d := Fintype.card (Σ i, ↥(F i)) - score f - 1
  have hle : Fintype.card (Σ i, ↥(F i)) ≤ score f + (d+1) := by dsimp [d]; omega
  have pre := (realize h1_proved n T F c hc (d+1)).mpr ⟨f,hf,hle⟩
  have post := step n T hT F c hn hc hl d pre
  obtain ⟨u,hu,h⟩ := (realize h1_proved n T F c hc d).mp post
  change Fintype.card (Σ i, ↥(F i)) ≤ score u + d at h
  exact ⟨u,hu,by dsimp [d] at h; omega⟩

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R2.H2 := by
  classical
  intro pick repair n T hT F c hn hc hl Fits d prev
  let Core := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) (i : Set.Icc 2 n) =>
    {e : Sym2 (Fin n) | ∃ x ∉ F i, ∃ y ∉ F i, (T i).Adj x y ∧ e = s(f i x,f i y)}
  let Edge := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) (p : Σ i, ↥(F i)) =>
    s(f p.1 (c p.1),f p.1 p.2)
  let Clean := fun (f : ∀ i : Set.Icc 2 n, Fin i → Fin n) =>
    (∀ i, Function.Injective (f i)) ∧
    (∀ i j : Set.Icc 2 n, i.val < j.val → Disjoint (Core f i) (Core f j)) ∧
    (∀ p j, Edge f p ∉ Core f j) ∧
    Function.Injective (fun p : Σ i, ↥(F i) => (f p.1 (c p.1),Edge f p))
  let score := fun f => (univ.image (Edge f)).card
  obtain ⟨f,hf,loss⟩ := (realize pick n T F c hc (d+1)).mp prev
  change Clean f at hf
  change Fintype.card (Σ i, ↥(F i)) ≤ score f + (d+1) at loss
  by_cases h : Fintype.card (Σ i, ↥(F i)) ≤ score f + d
  · exact (realize pick n T F c hc d).mpr ⟨f,hf,h⟩
  -- Put every edge allowed by the current cores on each list.
  let A (i : Set.Icc 2 n) : Finset (Sym2 (Fin n)) := univ.filter fun e =>
    (∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z)) ∧ ∀ j, e ∉ Core f j
  obtain ⟨hi,hd,hfree,hinj⟩ := hf
  have ha (p : Σ i, ↥(F i)) : Edge f p ∈ A p.1 :=
    mem_filter.mpr ⟨mem_univ _, ⟨f p.1 p.2.val, fun x hx eq =>
      hx ((hi p.1 eq) ▸ p.2.property), rfl⟩, hfree p⟩
  have localCuts := (group_cuts F (fun i => f i (c i)) A (d+1) (Edge f) ha hinj loss).1
  by_cases better : ∀ J : Finset (Set.Icc 2 n),
      (∑ i ∈ J, (F i).card) ≤ (J.biUnion A).card + d
  · exact ⟨f,Core f,A,fun i => (hi i).injOn, fun _ x hx y hy ht => ⟨x,hx,y,hy,ht,rfl⟩,
      hd, fun _ _ he => (mem_filter.mp he).2.1,
      fun _ _ he => (mem_filter.mp he).2.2,localCuts,better⟩
  push Not at better
  obtain ⟨J,hJ⟩ := better
  let S := J.sigma fun i => (F i).attach
  have ht : (J.biUnion A).card + d < S.card := by simpa [S,card_sigma] using hJ
  have sub : S.image (Edge f) ⊆ J.biUnion A := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨p.1,(mem_sigma.mp hp).1,ha p⟩
  obtain ⟨eq,rep⟩ := closed_cut (Edge f) d S _ loss sub ht
  have trapped (p : Σ i, ↥(F i)) (hp : p ∈ S) (z : Fin n)
      (hz : ∀ x ∉ F p.1, z ≠ f p.1 x) (he : ∀ j, s(f p.1 (c p.1),z) ∉ Core f j) :
      s(f p.1 (c p.1),z) ∈ S.image (Edge f) := by
    rw [eq]
    exact mem_biUnion.mpr ⟨p.1,(mem_sigma.mp hp).1,
      mem_filter.mpr ⟨mem_univ _,⟨z,hz,rfl⟩,he⟩⟩
  have bad : score f < Fintype.card (Σ i, ↥(F i)) := by omega
  obtain ⟨u,hu,more⟩ := repair n T hT F c hn hc hl f
    ⟨hi,hd,hfree,hinj⟩ bad S rep trapped
  change score f < score u at more
  have hle : Fintype.card (Σ i, ↥(F i)) ≤ score u + d := by omega
  exact (realize pick n T F c hc d).mpr ⟨u,hu,hle⟩

end OMA.R_Erdos743_erdos_743_R2_H2_R1
