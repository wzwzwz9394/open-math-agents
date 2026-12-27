import OMAReductions.R_Erdos910_erdos_910_parts_i_R3

-- Reduction Erdos910.erdos_910.parts.i.R3.H2.R3 of step Erdos910.erdos_910.parts.i.R3.H2
-- Credit: @kumagi
-- Source: https://www.erdosproblems.com/910
/-!
# Small separators inside prescribed large sets

A counterexample has a strong hereditary separation property. In each
nondegenerate connected Z, every continuum-sized set T contains a relatively
closed separator of Z of cardinality strictly below continuum. The separator
need not be countable. No regularity assumption on the continuum is used.

We choose fresh points simultaneously for continuous maps and for countable
sequences. The first choices diagonalize against images, and the second
prevent the deleted set from containing a large relatively closed set.
This is a Bernstein-type argument (compare the discussion of countable
separators in D. Lipham, arXiv:1608.00292, §7).
-/
namespace OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R3

open Set Cardinal TopologicalSpace Topology
open scoped Cardinal Classical

lemma transversal {I E : Type} (A : I → Set E) (h : ∀ i, #I ≤ #(A i)) :
    ∃ f : I → E, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  obtain ⟨o,w,ord⟩ := Cardinal.exists_ord_eq_type_lt I
  have fresh (i : I) (g : ∀ j : I, j < i → E) :
      ∃ x ∈ A i, ∀ j (h : j < i), x ≠ g j h := by
    by_contra! bad
    let f : Iio i → E := fun j => g j j.2
    have sub : A i ⊆ range f := by
      intro x hx
      obtain ⟨j,hj,eq⟩ := bad x hx
      exact ⟨⟨j,hj⟩,eq.symm⟩
    exact (Cardinal.mk_Iio_lt i ord).not_ge ((h i).trans
      ((mk_le_mk_of_subset sub).trans mk_range_le))
  choose pick hp using fresh
  let f := wellFounded_lt.fix (C := fun _ : I => E) pick
  have step (i : I) : f i ∈ A i ∧ ∀ j : I, j < i → f i ≠ f j := by
    have e : f i = pick i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    rw [e]
    exact hp i _
  refine ⟨f,?_,fun i => (step i).1⟩
  intro i j eq
  rcases lt_trichotomy i j with l|r|g
  · exact ((step j).2 i l eq.symm).elim
  · exact r
  · exact ((step i).2 j g eq).elim

lemma keep_large {E : Type} (T d : Set E) (ht : 𝔠 ≤ #T) (hd : d.Countable) :
    𝔠 ≤ #↥(T \ d) := by
  by_contra! small
  have sub : T ⊆ (T \ d) ∪ d := by intro x hx; by_cases h : x ∈ d <;> simp [h,hx]
  exact (add_lt_of_lt aleph0_lt_continuum.le small (hd.le_aleph0.trans_lt aleph0_lt_continuum)).not_ge
    (ht.trans ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos910.erdos_910.parts.i.R3.H2.R2.lean
-- Credit: @teamwong111 (adapted the Euclidean cardinal bound in wide_card_maps)
lemma card_sequences {n : ℕ} : #(ℕ → EuclideanSpace ℝ (Fin n)) ≤ 𝔠 := by
  have h : #(EuclideanSpace ℝ (Fin n)) ≤ 𝔠 := by
    calc
      _ = #(Fin n → ℝ) := Cardinal.mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv
      _ = 𝔠 ^ #(Fin n) := by simp [mk_real]
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero mk_le_aleph0
      _ = 𝔠 := continuum_power_aleph0
  rw [mk_arrow,mk_nat,lift_id,lift_id]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

lemma card_maps {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (hx : X.Nonempty) :
    #(C(X, EuclideanSpace ℝ (Fin n))) ≤ 𝔠 := by
  have := hx.to_subtype
  obtain ⟨d,hd⟩ := exists_dense_seq X
  let F : C(X, EuclideanSpace ℝ (Fin n)) → (ℕ → EuclideanSpace ℝ (Fin n)) :=
    fun f => f ∘ d
  have inj : Function.Injective F := by
    intro f g e
    exact DFunLike.ext _ _ (fun x => congrFun (hd.equalizer f.continuous g.continuous e) x)
  exact (mk_le_of_injective inj).trans card_sequences

lemma sequence_model {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    (K : Set E) (hne : K.Nonempty) :
    ∃ f : ℕ → E, range f ⊆ K ∧ K ⊆ closure (range f) := by
  have := hne.to_subtype
  obtain ⟨u,hu⟩ := exists_dense_seq K
  let f : ℕ → E := fun i => u i
  refine ⟨f,range_subset_iff.mpr (fun i => (u i).property),?_⟩
  intro x hx
  exact hu.induction_on (p := fun y : K => y.val ∈ closure (range f)) ⟨x,hx⟩
    (isClosed_closure.preimage continuous_subtype_val)
    (fun i => subset_closure (mem_range_self (f := f) i))

/-- Reserve a dense sequence and a point in every large relatively closed set.
All other choices are used against continuous maps, one point per map. -/
lemma diagonal {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    {Z T : Set E} (hz : Z.Nonempty) (sub : T ⊆ Z) (ht : 𝔠 ≤ #T)
    (I : Type) (hi : #I ≤ 𝔠) (seqs : #(ℕ → E) ≤ 𝔠) (F : I → Set E) :
    ∃ D ⊆ T, Z ⊆ closure (Z \ D) ∧ (∀ i, Z \ D ≠ F i) ∧
      ∀ K ⊆ D, Z ∩ closure K ⊆ K → #K < 𝔠 := by
  obtain ⟨u,hu,hdense⟩ := sequence_model Z hz
  let R (v : ℕ → E) := Z ∩ closure (range v)
  let A : I ⊕ (ℕ → E) → Set E := Sum.elim (fun _ => T \ range u)
    (fun v => if 𝔠 ≤ #(R v) then R v else T)
  have card : #(I ⊕ (ℕ → E)) ≤ 𝔠 := by
    rw [mk_sum,lift_id,lift_id]
    exact add_le_of_le aleph0_lt_continuum.le hi seqs
  have big (i) : #(I ⊕ (ℕ → E)) ≤ #(A i) := by
    apply card.trans
    cases i with
    | inl i => exact keep_large T _ ht (countable_range u)
    | inr v =>
      change 𝔠 ≤ #↥(if 𝔠 ≤ #(R v) then R v else T)
      split <;> assumption
  obtain ⟨p,inj,mem⟩ := transversal A big
  let D := {x | ∃ i, p (.inl i) = x ∧ x ∈ F i}
  have left (i : I) : p (.inl i) ∈ T \ range u := mem (.inl i)
  refine ⟨D,?_,?_,?_,?_⟩
  · rintro x ⟨i,rfl,_⟩
    exact (left i).1
  · apply hdense.trans
    apply closure_mono
    intro x hx
    refine ⟨hu hx,?_⟩
    rintro ⟨i,rfl,_⟩
    exact (left i).2 hx
  · intro i eq
    have miss : p (.inl i) ∉ F i := by
      intro h
      have inD : p (.inl i) ∈ D := ⟨i,rfl,h⟩
      rw [← eq] at h
      exact h.2 inD
    apply miss
    rw [← eq]
    refine ⟨sub (left i).1,?_⟩
    rintro ⟨j,hj,hit⟩
    obtain rfl := Sum.inl.inj (inj hj)
    exact miss hit
  · intro K kd kc
    by_contra! large
    have ne : Nonempty K := mk_ne_zero_iff.mp ((lt_of_lt_of_le (pos_iff_ne_zero.mpr continuum_ne_zero) large).ne')
    obtain ⟨v,vk,kv⟩ := sequence_model K (Set.nonempty_coe_sort.mp ne)
    have kz : K ⊆ Z := by
      intro x hx
      obtain ⟨i,rfl,_⟩ := kd hx
      exact sub (left i).1
    have eq : R v = K := Subset.antisymm
      ((inter_subset_inter_right Z (closure_mono vk)).trans kc) (subset_inter kz kv)
    have h : p (.inr v) ∈ K := by
      have m := mem (.inr v)
      change p (.inr v) ∈ (if 𝔠 ≤ #(R v) then R v else T) at m
      rwa [eq,if_pos large] at m
    obtain ⟨i,hit,_⟩ := kd h
    cases inj hit

/-- If the diagonal set fails to be connected, the failure produces a small
separator. Relative density keeps the two open sides disjoint inside Z. -/
lemma separator {E : Type} [TopologicalSpace E] {Z D : Set E}
    (dense : Z ⊆ closure (Z \ D)) (bad : ¬ IsPreconnected (Z \ D)) :
    ∃ K ⊆ D, Z ∩ closure K ⊆ K ∧ ¬ IsPreconnected (Z \ K) := by
  rw [isPreconnected_iff_subset_of_disjoint] at bad
  push Not at bad
  obtain ⟨u,v,hu,hv,cov,dis,nu,nv⟩ := bad
  let K := Z \ (u ∪ v)
  have sub : K ⊆ D := by
    intro x hx
    by_contra miss
    exact hx.2 (cov ⟨hx.1,miss⟩)
  refine ⟨K,sub,?_,?_⟩
  · have cl : closure K ⊆ (u ∪ v)ᶜ :=
      closure_minimal (fun x hx => hx.2) (hu.union hv).isClosed_compl
    exact fun x hx => ⟨hx.1,cl hx.2⟩
  · intro conn
    have cover : Z \ K ⊆ u ∪ v := by
      intro x hx
      exact by_contra fun h => hx.2 ⟨hx.1,h⟩
    have dj : Z \ K ∩ (u ∩ v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨y,hy,mem⟩ := mem_closure_iff.mp (dense hx.1.1) (u ∩ v) (hu.inter hv) hx.2
      have : y ∈ (Z \ D) ∩ (u ∩ v) := ⟨mem,hy⟩
      rwa [dis] at this
    have incl : Z \ D ⊆ Z \ K := fun x hx => ⟨hx.1,fun h => hx.2 (sub h)⟩
    exact (isPreconnected_iff_subset_of_disjoint.mp conn _ _ hu hv cover dj).elim
      (fun h => nu (incl.trans h)) (fun h => nv (incl.trans h))

theorem local_separator {n : ℕ} {X Z T : Set (EuclideanSpace ℝ (Fin n))}
    (zx : Z ⊆ X) (zn : Z.Nontrivial) (tz : T ⊆ Z) (ht : 𝔠 ≤ #T)
    (same : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    ∃ K ⊆ T, #K < 𝔠 ∧ Z ∩ closure K ⊆ K ∧ ¬ IsPreconnected (Z \ K) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨D,dt,dense,noimage,thin⟩ :=
    diagonal zn.nonempty tz ht C(X,E) (card_maps X (zn.nonempty.mono zx)) card_sequences
      (fun f => range f)
  have bad : ¬ IsPreconnected (Z \ D) := by
    intro conn
    have nt : (Z \ D).Nontrivial := by
      by_contra! ss
      exact (zn.mono dense).not_subsingleton ss.closure
    obtain ⟨e⟩ := same (Z \ D) (sdiff_subset.trans zx) ⟨nt.nonempty,conn⟩ nt
    let f : C(X,E) := ⟨fun x => (e.symm x).val, continuous_subtype_val.comp e.symm.continuous⟩
    apply noimage f
    ext y
    constructor
    · intro hy
      refine ⟨e ⟨y,hy⟩,?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)
    · rintro ⟨x,rfl⟩
      exact (e.symm x).property
  obtain ⟨K,kd,kc,kbad⟩ := separator dense bad
  exact ⟨K,kd.trans dt,thin K kd kc,kc,kbad⟩

/-- A point separator transfers across a homeomorphism of subspaces. -/
lemma transfer_cut {E : Type} [TopologicalSpace E] {A B : Set E} (e : A ≃ₜ B)
    {p : E} (hp : p ∈ A) (h : ¬ IsPreconnected (A \ {p})) :
    ∃ q ∈ B, ¬ IsPreconnected (B \ {q}) := by
  let a : A := ⟨p,hp⟩
  let S : Set A := {a}ᶜ
  have image (Z : Set E) (z : Z) :
      Subtype.val '' ({z}ᶜ : Set Z) = Z \ {z.val} := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,fun eq => hw (Subtype.ext eq)⟩
    · rintro ⟨hy,n⟩
      exact ⟨⟨y,hy⟩,fun eq => n (congrArg Subtype.val eq),rfl⟩
  refine ⟨(e a).val,(e a).property,?_⟩
  intro hb
  apply h
  have ix : e '' S = {e a}ᶜ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact fun eq => hz (e.injective eq)
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply _⟩
      exact fun eq => hy ((e.apply_symm_apply y).symm.trans (congrArg e eq))
  rw [← image B (e a), IsInducing.subtypeVal.isPreconnected_image,← ix,
    e.isPreconnected_image] at hb
  change IsPreconnected (A \ {a.val})
  rw [← image A a,IsInducing.subtypeVal.isPreconnected_image]
  exact hb

/-- If no nontrivial connected subspace has a cut point, finite deletions
preserve preconnectedness, even in smaller connected subspaces. -/
lemma finite_deletion {E : Type} [TopologicalSpace E] {X : Set E}
    (nocut : ∀ W ⊆ X, IsConnected W → W.Nontrivial → ∀ p ∈ W, IsPreconnected (W \ {p}))
    {Z : Set E} (sub : Z ⊆ X) (conn : IsConnected Z) (F : Set E) (hf : F.Finite) :
    IsPreconnected (Z \ F) := by
  induction F,hf using Set.Finite.induction_on with
  | empty => simpa using conn.isPreconnected
  | @insert p S _ _ ih =>
    rw [show Z \ insert p S = (Z \ S) \ {p} by ext; simp; tauto]
    rcases Set.subsingleton_or_nontrivial (Z \ S : Set E) with small|nt
    · exact Set.Subsingleton.isPreconnected (fun _ hx _ hy => small hx.1 hy.1)
    by_cases hp : p ∈ Z \ S
    · exact nocut _ (sdiff_subset.trans sub) ⟨nt.nonempty,ih⟩ nt p hp
    · rwa [show (Z \ S) \ {p} = Z \ S by ext; simp; grind]

/-- Counterexample class in which cut points occur hereditarily. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ T ⊆ Z, 𝔠 ≤ #T →
      ∃ K ⊆ T, #K < 𝔠 ∧ Z ∩ closure K ⊆ K ∧ ¬ IsPreconnected (Z \ K)) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∃ p ∈ Z, ¬ IsPreconnected (Z \ {p})) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- In the remaining class, every prescribed continuum-sized set in a
nontrivial connected Z contains an infinite, relatively closed separator
of Z of size strictly less than continuum. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ T ⊆ Z, 𝔠 ≤ #T →
      ∃ K ⊆ T, K.Infinite ∧ #K < 𝔠 ∧ Z ∩ closure K ⊆ K ∧ ¬ IsPreconnected (Z \ K)) →
    (∀ Z ⊆ X, IsConnected Z → ∀ F, F.Finite → IsPreconnected (Z \ F)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R3.H2 := by
  intro h1 h2 n X hc hn pk
  by_contra bad
  have same (Z) (sub : Z ⊆ X) (con : IsConnected Z) (nt : Z.Nontrivial) : Nonempty (Z ≃ₜ X) :=
    Classical.byContradiction fun h => bad ⟨Z,sub,con,nt,h⟩
  have sep (Z) (zx : Z ⊆ X) (_ : IsConnected Z) (nt : Z.Nontrivial) (T) (tz : T ⊆ Z)
      (ht : 𝔠 ≤ #T) := local_separator zx nt tz ht same
  by_cases cut : ∃ W ⊆ X, IsConnected W ∧ W.Nontrivial ∧ ∃ p ∈ W, ¬ IsPreconnected (W \ {p})
  · obtain ⟨W,wx,wc,wn,p,hp,dis⟩ := cut
    obtain ⟨e⟩ := same W wx wc wn
    apply bad
    apply h1 n X hc hn pk sep
    intro Z zx zc zn
    obtain ⟨f⟩ := same Z zx zc zn
    exact transfer_cut (e.trans f.symm) hp dis
  · push Not at cut
    apply bad
    apply h2 n X hc hn pk
    · intro Z zx zc zn T tz ht
      obtain ⟨K,kt,size,rel,dis⟩ := sep Z zx zc zn T tz ht
      exact ⟨K,kt,fun fin => dis (finite_deletion cut zx zc K fin),size,rel,dis⟩
    · exact fun _ zx zc => finite_deletion cut zx zc

end OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R3
