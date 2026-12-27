import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1
import Mathlib

/-! Coherent finite-to-one ranks for every set of size below aleph omega. -/

-- Credit: @bigdegenenergy
-- Staged extension along covering subfamilies, by induction on the index of the cardinal.

open Set

namespace OMA.P_mo_492388_R1_H2_R1_H1_R1_H1

variable {X : Type}

/-- Coherent finite-to-one ranks on a family of sets. -/
def Coh (S : Set (Set X)) (f : Set X → X → ℕ) : Prop :=
  (∀ A ∈ S, ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
  ∀ A ∈ S, ∀ B ∈ S, {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite

/-- Each countable subset of the union lies in one member. -/
def Cov (T : Set (Set X)) : Prop :=
  ∀ C : Set X, C.Countable → C ⊆ ⋃₀ T → ∃ t ∈ T, C ⊆ t

/-- Countably many members of `T` control all traces of `T` on a member of `S`. -/
def Good (S T : Set (Set X)) : Prop :=
  ∀ s ∈ S, ∃ W ⊆ T, W.Countable ∧ ∀ t ∈ T, ∃ w ∈ W, s ∩ t ⊆ w

theorem Coh.mono {S T : Set (Set X)} {f : Set X → X → ℕ} (h : Coh S f) (hT : T ⊆ S) :
    Coh T f :=
  ⟨fun A hA => h.1 A (hT hA), fun A hA B hB => h.2 A (hT hA) B (hT hB)⟩

/-- Recursive choice of a chain of sets. -/
theorem chain {α I : Type} [LinearOrder I] [WellFoundedLT I]
    (P : I → Set α → Set α → Prop) (Q : I → Set α → Prop)
    (step : ∀ i U, Q i U → ∃ V, P i U V)
    (inv : ∀ i (H : I → Set α),
      (∀ j < i, P j {a | ∃ k, k < j ∧ a ∈ H k} (H j)) → Q i {a | ∃ j, j < i ∧ a ∈ H j}) :
    ∃ H : I → Set α, ∀ i, P i {a | ∃ j, j < i ∧ a ∈ H j} (H i) := by
  classical
  let op (i : I) (U : Set α) : Set α := if h : ∃ V, P i U V then h.choose else ∅
  let ind (i : I) (r : ∀ j : I, j < i → Set α) : Set α :=
    op i {a | ∃ j, ∃ h : j < i, a ∈ r j h}
  let H : I → Set α := WellFoundedLT.fix ind
  have heq (i : I) : H i = op i {a | ∃ j, j < i ∧ a ∈ H j} := by
    have h := WellFoundedLT.fix_eq ind i
    change H i = op i {a | ∃ j, ∃ _ : j < i, a ∈ H j} at h
    simpa only [exists_prop] using h
  refine ⟨H, fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hex := step i _ (inv i H ih)
    rw [heq i]
    simp only [op, dif_pos hex]
    exact hex.choose_spec

abbrev Om (n : ℕ) : Type := (Cardinal.aleph (n : Ordinal.{0})).ord.ToType

theorem aleph_nat_succ (n : ℕ) :
    Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0}) = Order.succ (Cardinal.aleph (n : Ordinal.{0})) := by
  rw [Cardinal.succ_aleph]
  congr 1

theorem mk_Om (n : ℕ) : Cardinal.mk (Om n) = Cardinal.aleph (n : Ordinal.{0}) :=
  Cardinal.mk_ord_toType _

theorem card_Iio (n : ℕ) (i : Om (n + 1)) :
    Cardinal.mk (Iio i) ≤ Cardinal.aleph (n : Ordinal.{0}) := by
  apply Order.lt_succ_iff.mp
  rw [← aleph_nat_succ]
  exact (Cardinal.mk_Iio_lt i (by simp [Om])).trans_eq (mk_Om (n + 1))

theorem bounded (n : ℕ) (D : Set (Om (n + 1))) (hD : D.Countable) :
    ∃ i, ∀ d ∈ D, d < i := by
  apply not_isCofinal_iff.mp
  intro hh
  have hreg : (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0})).IsRegular := by
    rw [aleph_nat_succ]
    exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph _)
  have hcof : Order.cof (Om (n + 1)) = Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0}) := by
    rw [Ordinal.cof_toType]
    exact hreg.cof_ord
  have hle := (Order.cof_le hh).trans (Cardinal.le_aleph0_iff_set_countable.mpr hD)
  rw [hcof, aleph_nat_succ] at hle
  exact (Order.succ_le_iff.mp hle).not_ge (Cardinal.aleph0_le_aleph _)

theorem card_union {α I : Type} (n : ℕ) (J : Set I) (H : I → Set α)
    (hJ : Cardinal.mk J ≤ Cardinal.aleph (n : Ordinal.{0}))
    (hH : ∀ j ∈ J, Cardinal.mk (H j) ≤ Cardinal.aleph (n : Ordinal.{0})) :
    Cardinal.mk {a | ∃ j, j ∈ J ∧ a ∈ H j} ≤ Cardinal.aleph (n : Ordinal.{0}) := by
  have he : {a | ∃ j, j ∈ J ∧ a ∈ H j} = ⋃ j ∈ J, H j := by
    ext a
    simp
  rw [he]
  refine (Cardinal.mk_biUnion_le H J).trans ?_
  calc Cardinal.mk J * (⨆ x : J, Cardinal.mk (H x.1))
      ≤ Cardinal.aleph (n : Ordinal.{0}) * Cardinal.aleph (n : Ordinal.{0}) :=
        mul_le_mul' hJ (ciSup_le' fun x => hH x.1 x.2)
    _ = _ := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)

theorem countable_of_zero {α : Type} {S : Set α}
    (h : Cardinal.mk S ≤ Cardinal.aleph ((0 : ℕ) : Ordinal.{0})) : S.Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  simpa using h

theorem card_of_countable {α : Type} (n : ℕ) {S : Set α} (h : S.Countable) :
    Cardinal.mk S ≤ Cardinal.aleph (n : Ordinal.{0}) :=
  (Cardinal.le_aleph0_iff_set_countable.mpr h).trans (Cardinal.aleph0_le_aleph _)

theorem card_sup {α : Type} (n : ℕ) {S T : Set α}
    (hS : Cardinal.mk S ≤ Cardinal.aleph (n : Ordinal.{0}))
    (hT : Cardinal.mk T ≤ Cardinal.aleph (n : Ordinal.{0})) :
    Cardinal.mk (S ∪ T : Set α) ≤ Cardinal.aleph (n : Ordinal.{0}) :=
  (Cardinal.mk_union_le S T).trans
    ((add_le_add hS hT).trans_eq (Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)))

/-- A family of bounded size is the range of a function on the index order. -/
theorem enum {α : Type} (n : ℕ) {S : Set α} (hne : S.Nonempty)
    (h : Cardinal.mk S ≤ Cardinal.aleph (n : Ordinal.{0})) :
    ∃ e : Om n → α, range e = S := by
  classical
  rw [← mk_Om n] at h
  obtain ⟨g⟩ := h
  obtain ⟨s, hs⟩ := hne
  have : Nonempty S := ⟨⟨s, hs⟩⟩
  refine ⟨fun i => (Function.invFun g i).1, ?_⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact (Function.invFun g i).2
  · intro ha
    obtain ⟨i, hi⟩ := Function.invFun_surjective g.injective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem hull_countable {α : Type} {S R : Set α} (hR : R ⊆ S) (hc : R.Countable)
    (w : α → Set α) (hw : ∀ s ∈ S, w s ⊆ S ∧ (w s).Countable) :
    ∃ W, R ⊆ W ∧ W ⊆ S ∧ W.Countable ∧ ∀ s ∈ W, w s ⊆ W := by
  let L : ℕ → Set α := fun m => Nat.rec R (fun _ U => U ∪ ⋃ s ∈ U, w s) m
  have hs (m : ℕ) : L (m + 1) = L m ∪ ⋃ s ∈ L m, w s := rfl
  have hL (m : ℕ) : L m ⊆ S ∧ (L m).Countable := by
    induction m with
    | zero => exact ⟨hR, hc⟩
    | succ m ih =>
      rw [hs]
      exact ⟨union_subset ih.1 (iUnion₂_subset fun s h => (hw s (ih.1 h)).1),
        ih.2.union (ih.2.biUnion fun s h => (hw s (ih.1 h)).2)⟩
  refine ⟨⋃ m, L m, subset_iUnion L 0, iUnion_subset fun m => (hL m).1,
    countable_iUnion fun m => (hL m).2, ?_⟩
  intro s h a ha
  obtain ⟨m, hm⟩ := mem_iUnion.mp h
  refine mem_iUnion.mpr ⟨m + 1, ?_⟩
  rw [hs]
  exact Or.inr (mem_iUnion₂.mpr ⟨s, hm, ha⟩)

/-- Small covering subfamilies closed under a countable-valued operation. -/
theorem hull (S : Set (Set X)) (hS : ∀ s ∈ S, s.Countable) (hcov : Cov S) :
    ∀ (n : ℕ) (R : Set (Set X)), R ⊆ S →
      Cardinal.mk R ≤ Cardinal.aleph (n : Ordinal.{0}) →
      ∀ w : Set X → Set (Set X), (∀ s ∈ S, w s ⊆ S ∧ (w s).Countable) →
      ∃ W, R ⊆ W ∧ W ⊆ S ∧ Cardinal.mk W ≤ Cardinal.aleph (n : Ordinal.{0}) ∧
        (n ≠ 0 → Cov W) ∧ ∀ s ∈ W, w s ⊆ W := by
  classical
  intro n
  induction n with
  | zero =>
    intro R hR hc w hw
    obtain ⟨W, h1, h2, h3, h4⟩ := hull_countable hR (countable_of_zero hc) w hw
    exact ⟨W, h1, h2, card_of_countable 0 h3, fun h => absurd rfl h, h4⟩
  | succ n ih =>
    intro R hR hc w hw
    obtain ⟨s0, hs0, _⟩ := hcov ∅ countable_empty (empty_subset _)
    have hR' : insert s0 R ⊆ S := insert_subset hs0 hR
    have hc' : Cardinal.mk (insert s0 R : Set (Set X)) ≤
        Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0}) := by
      rw [insert_eq]
      exact card_sup (n + 1) (card_of_countable _ (countable_singleton _)) hc
    obtain ⟨r, hr⟩ := enum (n + 1) (insert_nonempty s0 R) hc'
    have hrS (i) : r i ∈ S := hR' (hr ▸ mem_range_self i)
    obtain ⟨H, hH⟩ := chain (I := Om (n + 1))
      (fun i V W => V ⊆ W ∧ r i ∈ W ∧ W ⊆ S ∧
        Cardinal.mk W ≤ Cardinal.aleph (n : Ordinal.{0}) ∧ (n ≠ 0 → Cov W) ∧
        (∀ s ∈ W, w s ⊆ W) ∧ (V.Countable → ∃ c ∈ W, ⋃₀ V ⊆ c))
      (fun _ V => V ⊆ S ∧ Cardinal.mk V ≤ Cardinal.aleph (n : Ordinal.{0}))
      (by
        rintro i V ⟨hV, hVc⟩
        have hex : ∃ c ∈ S, V.Countable → ⋃₀ V ⊆ c := by
          by_cases hh : V.Countable
          · obtain ⟨c, hc, h⟩ := hcov (⋃₀ V) (hh.sUnion fun s hs => hS s (hV hs))
              (sUnion_subset_sUnion hV)
            exact ⟨c, hc, fun _ => h⟩
          · exact ⟨s0, hs0, fun h => absurd h hh⟩
        obtain ⟨c, hcS, hcV⟩ := hex
        obtain ⟨W, h1, h2, h3, h4, h5⟩ := ih (V ∪ {r i, c})
          (union_subset hV (insert_subset (hrS i) (singleton_subset_iff.mpr hcS)))
          (card_sup n hVc (card_of_countable n ((countable_singleton c).insert _))) w hw
        exact ⟨W, subset_union_left.trans h1, h1 (Or.inr (Or.inl rfl)), h2, h3, h4, h5,
          fun h => ⟨c, h1 (Or.inr (Or.inr rfl)), hcV h⟩⟩)
      (by
        intro i H hj
        refine ⟨?_, card_union n (Iio i) H (card_Iio n i) fun j h => (hj j h).2.2.2.1⟩
        rintro a ⟨j, h, ha⟩
        exact (hj j h).2.2.1 ha)
    refine ⟨{a | ∃ j, j ∈ (univ : Set (Om (n + 1))) ∧ a ∈ H j}, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ : a ∈ range r := hr ▸ mem_insert_of_mem _ ha
      exact ⟨i, mem_univ _, (hH i).2.1⟩
    · rintro a ⟨j, _, ha⟩
      exact (hH j).2.2.1 ha
    · apply card_union (n + 1) univ H
      · rw [Cardinal.mk_univ, mk_Om]
      · intro j _
        refine (hH j).2.2.2.1.trans ?_
        rw [aleph_nat_succ]
        exact Order.le_succ _
    · intro _ C hC hCs
      have hx (x : C) : ∃ j, ∃ a ∈ H j, x.1 ∈ a := by
        obtain ⟨a, ⟨j, _, ha⟩, hxa⟩ := hCs x.2
        exact ⟨j, a, ha, hxa⟩
      choose j a ha hxa using hx
      have : Countable C := hC.to_subtype
      obtain ⟨i, hi⟩ := bounded n (range j) (countable_range j)
      have hCV : C ⊆ ⋃₀ {a | ∃ j, j < i ∧ a ∈ H j} := fun x hx =>
        ⟨a ⟨x, hx⟩, ⟨j ⟨x, hx⟩, hi _ (mem_range_self _), ha ⟨x, hx⟩⟩, hxa ⟨x, hx⟩⟩
      by_cases hn : n = 0
      · subst hn
        have hcard := card_union 0 (Iio i) H (card_Iio 0 i) fun j _ => (hH j).2.2.2.1
        obtain ⟨c, hc, h⟩ := (hH i).2.2.2.2.2.2 (countable_of_zero hcard)
        exact ⟨c, ⟨i, mem_univ _, hc⟩, hCV.trans h⟩
      · obtain ⟨c, hc, h⟩ := (hH i).2.2.2.2.1 hn C hC
          (hCV.trans (sUnion_subset_sUnion (hH i).1))
        exact ⟨c, ⟨i, mem_univ _, hc⟩, h⟩
    · rintro s ⟨j, hj, hs⟩ a ha
      exact ⟨j, hj, (hH j).2.2.2.2.2.1 s hs ha⟩

theorem small_of_injOn {A : Set X} {e : X → ℕ} (he : InjOn e A) (n : ℕ) :
    {x | x ∈ A ∧ e x ≤ n}.Finite := by
  refine (((finite_Iic n).subset ?_).of_finite_image (he.mono fun x hx => hx.1))
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

/-- Use the first domain that contains a point. The domain index bounds the rank below. -/
theorem patch (A : Set X) (hA : A.Countable) (D : ℕ → Set X) (g : ℕ → X → ℕ)
    (hB : ∀ i, ∀ k : ℕ, {x | x ∈ D i ∧ g i x ≤ k}.Finite)
    (hpair : ∀ i j, {x | x ∈ D i ∧ x ∈ D j ∧ g i x ≠ g j x}.Finite) :
    ∃ f : X → ℕ, (∀ k : ℕ, {x | x ∈ A ∧ f x ≤ k}.Finite) ∧
      ∀ i, {x | x ∈ A ∧ x ∈ D i ∧ f x ≠ g i x}.Finite := by
  classical
  obtain ⟨e, he⟩ := countable_iff_exists_injOn.mp hA
  let f (x : X) : ℕ :=
    if h : ∃ i, x ∈ D i then max (Nat.find h) (g (Nat.find h) x) else e x
  refine ⟨f, ?_, ?_⟩
  · intro n
    refine ((small_of_injOn he n).union
      ((finite_Iic n).biUnion fun i _ => hB i n)).subset ?_
    intro x hx
    change x ∈ A ∧ f x ≤ n at hx
    by_cases h : ∃ i, x ∈ D i
    · have hh : max (Nat.find h) (g (Nat.find h) x) ≤ n := by
        simpa only [f, dif_pos h] using hx.2
      exact Or.inr (mem_iUnion₂.mpr ⟨Nat.find h, (max_le_iff.mp hh).1,
        Nat.find_spec h, (max_le_iff.mp hh).2⟩)
    · exact Or.inl ⟨hx.1, by simpa only [f, dif_neg h] using hx.2⟩
  · intro j
    refine ((finite_Iic j).biUnion
      (fun i _ => (hB i j).union (hpair i j))).subset ?_
    intro x hx
    change x ∈ A ∧ x ∈ D j ∧ f x ≠ g j x at hx
    let h : ∃ i, x ∈ D i := ⟨j, hx.2.1⟩
    have hj : Nat.find h ≤ j := Nat.find_min' h hx.2.1
    refine mem_iUnion₂.mpr ⟨Nat.find h, hj, ?_⟩
    by_cases hval : g (Nat.find h) x ≤ j
    · exact Or.inl ⟨Nat.find_spec h, hval⟩
    · refine Or.inr ⟨Nat.find_spec h, hx.2.1, ?_⟩
      have hf : f x = g (Nat.find h) x := by
        simp only [f, dif_pos h]
        exact max_eq_right (hj.trans (Nat.le_of_lt (lt_of_not_ge hval)))
      simpa only [hf] using hx.2.2

theorem swap {A B : Set X} {f g : X → ℕ} (h : {x | x ∈ A ∧ x ∈ B ∧ f x ≠ g x}.Finite) :
    {x | x ∈ B ∧ x ∈ A ∧ g x ≠ f x}.Finite :=
  h.subset fun _ hx => ⟨hx.2.1, hx.1, hx.2.2.symm⟩

/-- One more countable set extends a countable coherent family. -/
theorem add_one {M : Set (Set X)} {f : Set X → X → ℕ} (hM : M.Countable) (hf : Coh M f)
    (A : Set X) (hA : A.Countable) :
    ∃ g, Coh (insert A M) g ∧ ∀ B ∈ M, g B = f B := by
  classical
  by_cases hAM : A ∈ M
  · exact ⟨f, by rwa [insert_eq_of_mem hAM], fun _ _ => rfl⟩
  have hex : ∃ (D : ℕ → Set X) (g : ℕ → X → ℕ),
      (∀ i, D i = ∅ ∨ D i ∈ M ∧ g i = f (D i)) ∧ ∀ B ∈ M, ∃ i, D i = B ∧ g i = f B := by
    rcases M.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => ∅, fun _ _ => 0, fun _ => Or.inl rfl, by simp [h]⟩
    · obtain ⟨D, hD⟩ := hM.exists_eq_range h
      refine ⟨D, fun i => f (D i), fun i => Or.inr ⟨hD ▸ mem_range_self i, rfl⟩, ?_⟩
      intro B hB
      obtain ⟨i, rfl⟩ := hD ▸ hB
      exact ⟨i, rfl, rfl⟩
  obtain ⟨D, g, hD, hDM⟩ := hex
  obtain ⟨p, hp, hpD⟩ := patch A hA D g
    (by
      intro i k
      rcases hD i with h | ⟨h, hg⟩
      · simp [h]
      · rw [hg]
        exact hf.1 _ h k)
    (by
      intro i j
      rcases hD i with h | ⟨h, hg⟩
      · simp [h]
      rcases hD j with h' | ⟨h', hg'⟩
      · simp [h']
      rw [hg, hg']
      exact hf.2 _ h _ h')
  have hpM (B) (hB : B ∈ M) : {x | x ∈ A ∧ x ∈ B ∧ p x ≠ f B x}.Finite := by
    obtain ⟨i, h1, h2⟩ := hDM B hB
    have := hpD i
    rwa [h1, h2] at this
  have hne (B) (hB : B ∈ M) : Function.update f A p B = f B :=
    Function.update_of_ne (by rintro rfl; exact hAM hB) _ _
  refine ⟨Function.update f A p, ⟨?_, ?_⟩, hne⟩
  · intro B hB k
    rcases mem_insert_iff.mp hB with rfl | hB
    · rw [Function.update_self]
      exact hp k
    · rw [hne B hB]
      exact hf.1 B hB k
  · intro B hB C hC
    rcases mem_insert_iff.mp hB with hBA | hB'
    · rcases mem_insert_iff.mp hC with hCA | hC'
      · simp [hBA, hCA]
      · rw [hBA, Function.update_self, hne C hC']
        exact hpM C hC'
    · rcases mem_insert_iff.mp hC with hCA | hC'
      · rw [hCA, Function.update_self, hne B hB']
        exact swap (hpM B hB')
      · rw [hne B hB', hne C hC']
        exact hf.2 B hB' C hC'

/-- The base family with the stages indexed by `J`. -/
def Upto {I : Type} (T : Set (Set X)) (H : I → Set (Set X)) (J : Set I) : Set (Set X) :=
  {A | A ∈ T ∨ ∃ j ∈ J, A ∈ H j}

theorem upto_mono {I : Type} {T : Set (Set X)} {H : I → Set (Set X)} {J K : Set I}
    (h : J ⊆ K) : Upto T H J ⊆ Upto T H K := by
  rintro A (hA | ⟨j, hj, hA⟩)
  · exact Or.inl hA
  · exact Or.inr ⟨j, h hj, hA⟩

/-- Extension by stages, by the lemma of Zorn. -/
theorem glue {I : Type} [LinearOrder I] [WellFoundedLT I] (T : Set (Set X))
    (H : I → Set (Set X)) (f : Set X → X → ℕ) (hf : Coh T f)
    (step : ∀ i g, Coh (Upto T H (Iio i)) g →
      ∃ g', Coh (Upto T H (Iic i)) g' ∧ ∀ A ∈ Upto T H (Iio i), g' A = g A) :
    ∃ g, Coh (Upto T H univ) g ∧ ∀ A ∈ T, g A = f A := by
  classical
  let P := {p : Set I × (Set X → X → ℕ) //
    (∀ i ∈ p.1, ∀ j < i, j ∈ p.1) ∧ Coh (Upto T H p.1) p.2 ∧ ∀ A ∈ T, p.2 A = f A}
  let r (p q : P) : Prop := p.1.1 ⊆ q.1.1 ∧ ∀ A ∈ Upto T H p.1.1, q.1.2 A = p.1.2 A
  have rfl' (p : P) : r p p := ⟨Subset.rfl, fun _ _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : P, ∀ a, r m a → r a m := by
    apply exists_maximal_of_chains_bounded (r := r)
    · intro c hc
      have total (p) (hp : p ∈ c) (q) (hq : q ∈ c) : r p q ∨ r q p := by
        by_cases h : p = q
        · exact Or.inl (h ▸ rfl' p)
        · exact hc hp hq h
      let J : Set I := {i | ∃ p ∈ c, i ∈ p.1.1}
      let u (A : Set X) : X → ℕ :=
        if h : ∃ p ∈ c, A ∈ Upto T H p.1.1 then h.choose.1.2 A else f A
      have hu (p) (hp : p ∈ c) (A) (hA : A ∈ Upto T H p.1.1) : u A = p.1.2 A := by
        have h : ∃ p ∈ c, A ∈ Upto T H p.1.1 := ⟨p, hp, hA⟩
        simp only [u, dif_pos h]
        rcases total p hp h.choose h.choose_spec.1 with hh | hh
        · exact hh.2 A hA
        · exact (hh.2 A h.choose_spec.2).symm
      have huT (A) (hA : A ∈ T) : u A = f A := by
        by_cases h : ∃ p ∈ c, A ∈ Upto T H p.1.1
        · obtain ⟨p, hp, h⟩ := h
          rw [hu p hp A h]
          exact p.2.2.2 A hA
        · simp only [u, dif_neg h]
      have hloc (A) (hA : A ∈ Upto T H J) : A ∈ T ∨ ∃ p ∈ c, A ∈ Upto T H p.1.1 := by
        rcases hA with hA | ⟨j, ⟨p, hp, hj⟩, hA⟩
        · exact Or.inl hA
        · exact Or.inr ⟨p, hp, Or.inr ⟨j, hj, hA⟩⟩
      have hcoh : Coh (Upto T H J) u := by
        constructor
        · intro A hA k
          rcases hloc A hA with hA | ⟨p, hp, hA⟩
          · rw [huT A hA]
            exact hf.1 A hA k
          · rw [hu p hp A hA]
            exact p.2.2.1.1 A hA k
        · intro A hA B hB
          rcases hloc A hA with hA | ⟨p, hp, hA⟩
          · rcases hloc B hB with hB | ⟨q, hq, hB⟩
            · rw [huT A hA, huT B hB]
              exact hf.2 A hA B hB
            · rw [hu q hq A (Or.inl hA), hu q hq B hB]
              exact q.2.2.1.2 A (Or.inl hA) B hB
          · rcases hloc B hB with hB | ⟨q, hq, hB⟩
            · rw [hu p hp A hA, hu p hp B (Or.inl hB)]
              exact p.2.2.1.2 A hA B (Or.inl hB)
            · rcases total p hp q hq with h | h
              · have hA' := upto_mono (T := T) (H := H) h.1 hA
                rw [hu q hq A hA', hu q hq B hB]
                exact q.2.2.1.2 A hA' B hB
              · have hB' := upto_mono (T := T) (H := H) h.1 hB
                rw [hu p hp A hA, hu p hp B hB']
                exact p.2.2.1.2 A hA B hB'
      refine ⟨⟨(J, u), ?_, hcoh, huT⟩, ?_⟩
      · rintro i ⟨p, hp, hi⟩ j hj
        exact ⟨p, hp, p.2.1 i hi j hj⟩
      · intro p hp
        exact ⟨fun i hi => ⟨p, hp, hi⟩, hu p hp⟩
    · intro a b c hab hbc
      exact ⟨hab.1.trans hbc.1, fun A hA =>
        (hbc.2 A (upto_mono hab.1 hA)).trans (hab.2 A hA)⟩
  have huniv : m.1.1 = univ := by
    by_contra hne
    obtain ⟨i0, hi0⟩ := (ne_univ_iff_exists_notMem _).mp hne
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) (m.1.1)ᶜ ⟨i0, hi0⟩
    have hJ : m.1.1 = Iio i := by
      ext j
      constructor
      · intro hj
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
        · exact hi (h ▸ hj)
        · exact hi (m.2.1 j hj i h)
      · intro hj
        by_contra hn
        exact hmin j hn hj
    have hcoh := m.2.2.1
    have hT := m.2.2.2
    rw [hJ] at hcoh
    obtain ⟨g, hg, hgm⟩ := step i m.1.2 hcoh
    let q : P := ⟨(Iic i, g), fun a ha b hb => hb.le.trans ha, hg,
      fun A hA => (hgm A (Or.inl hA)).trans (hT A hA)⟩
    have hq : r m q := by
      refine ⟨?_, ?_⟩
      · rw [hJ]
        exact Iio_subset_Iic_self
      · intro A hA
        rw [hJ] at hA
        exact hgm A hA
    exact hi ((hm q hq).1 (show i ∈ Iic i from le_rfl))
  refine ⟨m.1.2, ?_, m.2.2.2⟩
  have := m.2.2.1
  rwa [huniv] at this

theorem ext_countable {S T : Set (Set X)} (hS : ∀ s ∈ S, s.Countable) (hc : S.Countable)
    (hT : T ⊆ S) {f : Set X → X → ℕ} (hf : Coh T f) :
    ∃ g, Coh S g ∧ ∀ A ∈ T, g A = f A := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨f, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, fun _ _ => rfl⟩
  obtain ⟨e, he⟩ := hc.exists_eq_range hne
  obtain ⟨g, hg, hgT⟩ := glue T (fun n : ℕ => {e n}) f hf (by
    intro i g hg
    have hcount : (Upto T (fun n : ℕ => {e n}) (Iio i)).Countable := by
      apply hc.mono
      rintro A (hA | ⟨j, _, hA⟩)
      · exact hT hA
      · rw [mem_singleton_iff.mp hA, he]
        exact mem_range_self j
    obtain ⟨g', h1, h2⟩ := add_one hcount hg (e i) (hS _ (he ▸ mem_range_self i))
    refine ⟨g', h1.mono ?_, h2⟩
    rintro A (hA | ⟨j, hj, hA⟩)
    · exact Or.inr (Or.inl hA)
    · rcases eq_or_lt_of_le (show j ≤ i from hj) with rfl | h
      · exact Or.inl hA
      · exact Or.inr (Or.inr ⟨j, h, hA⟩))
  refine ⟨g, hg.mono ?_, hgT⟩
  intro A hA
  obtain ⟨n, rfl⟩ := he ▸ hA
  exact Or.inr ⟨n, mem_univ _, rfl⟩

theorem good_of_countable {S T : Set (Set X)} (h : T.Countable) : Good S T :=
  fun _ _ => ⟨T, Subset.rfl, h, fun t ht => ⟨t, ht, inter_subset_right⟩⟩

theorem good_of_cov {S T : Set (Set X)} (hS : ∀ s ∈ S, s.Countable) (h : Cov T) :
    Good S T := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := h (s ∩ ⋃₀ T) ((hS s hs).mono inter_subset_left) inter_subset_right
  refine ⟨{t}, singleton_subset_iff.mpr ht, countable_singleton _, fun u hu => ⟨t, rfl, ?_⟩⟩
  exact fun x hx => hst ⟨hx.1, u, hu, hx.2⟩

theorem good_union {S T V : Set (Set X)} (hT : Good S T) (hV : Good S V) :
    Good S (T ∪ V) := by
  intro s hs
  obtain ⟨W, h1, h2, h3⟩ := hT s hs
  obtain ⟨W', h1', h2', h3'⟩ := hV s hs
  refine ⟨W ∪ W', union_subset_union h1 h1', h2.union h2', ?_⟩
  rintro t (ht | ht)
  · obtain ⟨w, hw, h⟩ := h3 t ht
    exact ⟨w, Or.inl hw, h⟩
  · obtain ⟨w, hw, h⟩ := h3' t ht
    exact ⟨w, Or.inr hw, h⟩

/-- Unions along an initial segment stay good. -/
theorem good_stage {S : Set (Set X)} (hS : ∀ s ∈ S, s.Countable) (n : ℕ)
    (H : Om (n + 1) → Set (Set X)) (i : Om (n + 1))
    (hmono : ∀ j k, j ≤ k → H j ⊆ H k)
    (hcard : ∀ j, Cardinal.mk (H j) ≤ Cardinal.aleph (n : Ordinal.{0}))
    (hcov : n ≠ 0 → ∀ j, Cov (H j)) : Good S {a | ∃ j, j < i ∧ a ∈ H j} := by
  classical
  by_cases hn : n = 0
  · subst hn
    exact good_of_countable
      (countable_of_zero (card_union 0 (Iio i) H (card_Iio 0 i) fun j _ => hcard j))
  by_cases hD : ∃ D ⊆ Iio i, D.Countable ∧ ∀ j < i, ∃ d ∈ D, j ≤ d
  · obtain ⟨D, hDi, hDc, hDj⟩ := hD
    intro s hs
    choose W h1 h2 h3 using fun d => good_of_cov hS (hcov hn d) s hs
    refine ⟨⋃ d ∈ D, W d, iUnion₂_subset fun d hd a ha => ⟨d, hDi hd, h1 d ha⟩,
      hDc.biUnion fun d _ => h2 d, ?_⟩
    rintro t ⟨j, hj, ht⟩
    obtain ⟨d, hd, hjd⟩ := hDj j hj
    obtain ⟨w, hw, h⟩ := h3 d t (hmono j d hjd ht)
    exact ⟨w, mem_iUnion₂.mpr ⟨d, hd, hw⟩, h⟩
  · push Not at hD
    apply good_of_cov hS
    intro C hC hCs
    have hx (x : C) : ∃ j, j < i ∧ ∃ a ∈ H j, x.1 ∈ a := by
      obtain ⟨a, ⟨j, hj, ha⟩, hxa⟩ := hCs x.2
      exact ⟨j, hj, a, ha, hxa⟩
    choose j hj a ha hxa using hx
    have : Countable C := hC.to_subtype
    obtain ⟨k, hk, hlt⟩ := hD (range j) (by rintro _ ⟨x, rfl⟩; exact hj x) (countable_range j)
    obtain ⟨c, hc, h⟩ := hcov hn k C hC (fun x hx =>
      ⟨a ⟨x, hx⟩, hmono _ _ (hlt _ (mem_range_self ⟨x, hx⟩)).le (ha ⟨x, hx⟩), hxa ⟨x, hx⟩⟩)
    exact ⟨c, ⟨k, hk, hc⟩, h⟩

/-- Coherent ranks extend from a good subfamily to a covering family of size aleph `n`. -/
theorem extend : ∀ (n : ℕ) (S T : Set (Set X)) (f : Set X → X → ℕ),
    (∀ s ∈ S, s.Countable) → Cardinal.mk S ≤ Cardinal.aleph (n : Ordinal.{0}) →
    (n ≠ 0 → Cov S) → T ⊆ S → Good S T → Coh T f →
    ∃ g, Coh S g ∧ ∀ A ∈ T, g A = f A := by
  classical
  intro n
  induction n with
  | zero =>
    intro S T f hS hc _ hT _ hf
    exact ext_countable hS (countable_of_zero hc) hT hf
  | succ n ih =>
    intro S T f hS hc hcov hT hgood hf
    have hcov := hcov (Nat.succ_ne_zero n)
    obtain ⟨s0, hs0, _⟩ := hcov ∅ countable_empty (empty_subset _)
    obtain ⟨e, he⟩ := enum (n + 1) ⟨s0, hs0⟩ hc
    have heS (i) : e i ∈ S := he ▸ mem_range_self i
    obtain ⟨H, hH⟩ := chain (I := Om (n + 1))
      (fun i V W => V ⊆ W ∧ e i ∈ W ∧ W ⊆ S ∧
        Cardinal.mk W ≤ Cardinal.aleph (n : Ordinal.{0}) ∧ (n ≠ 0 → Cov W) ∧
        (Good S (T ∪ V) → ∀ s ∈ W, ∃ Z ⊆ (T ∪ V) ∩ W, Z.Countable ∧
          ∀ t ∈ T ∪ V, ∃ z ∈ Z, s ∩ t ⊆ z))
      (fun _ V => V ⊆ S ∧ Cardinal.mk V ≤ Cardinal.aleph (n : Ordinal.{0}))
      (by
        rintro i V ⟨hV, hVc⟩
        have hw : ∃ w : Set X → Set (Set X), (∀ s ∈ S, w s ⊆ S ∧ (w s).Countable) ∧
            (Good S (T ∪ V) → ∀ s ∈ S, w s ⊆ T ∪ V ∧
              ∀ t ∈ T ∪ V, ∃ z ∈ w s, s ∩ t ⊆ z) := by
          by_cases hG : Good S (T ∪ V)
          · choose! w h1 h2 h3 using hG
            exact ⟨w, fun s hs => ⟨(h1 s hs).trans (union_subset hT hV), h2 s hs⟩,
              fun _ s hs => ⟨h1 s hs, h3 s hs⟩⟩
          · exact ⟨fun _ => ∅, fun _ _ => ⟨empty_subset _, countable_empty⟩,
              fun h => absurd h hG⟩
        obtain ⟨w, hwS, hwG⟩ := hw
        obtain ⟨W, h1, h2, h3, h4, h5⟩ := hull S hS hcov n (V ∪ {e i})
          (union_subset hV (singleton_subset_iff.mpr (heS i)))
          (card_sup n hVc (card_of_countable n (countable_singleton _))) w hwS
        refine ⟨W, subset_union_left.trans h1, h1 (Or.inr rfl), h2, h3, h4, ?_⟩
        intro hG s hs
        exact ⟨w s, subset_inter (hwG hG s (h2 hs)).1 (h5 s hs), (hwS s (h2 hs)).2,
          (hwG hG s (h2 hs)).2⟩)
      (by
        intro i H hj
        refine ⟨?_, card_union n (Iio i) H (card_Iio n i) fun j h => (hj j h).2.2.2.1⟩
        rintro a ⟨j, h, ha⟩
        exact (hj j h).2.2.1 ha)
    have hmono (j k : Om (n + 1)) (h : j ≤ k) : H j ⊆ H k := by
      rcases eq_or_lt_of_le h with rfl | h
      · exact Subset.rfl
      · exact fun a ha => (hH k).1 ⟨j, h, ha⟩
    obtain ⟨g, hg, hgT⟩ := glue T H f hf (by
      intro i g hg
      have hG : Good S (T ∪ {a | ∃ j, j < i ∧ a ∈ H j}) := good_union hgood
        (good_stage hS n H i hmono (fun j => (hH j).2.2.2.1) fun hn j => (hH j).2.2.2.2.1 hn)
      have hZ := (hH i).2.2.2.2.2 hG
      change ∀ s ∈ H i, ∃ Z ⊆ Upto T H (Iio i) ∩ H i, Z.Countable ∧
          ∀ t ∈ Upto T H (Iio i), ∃ z ∈ Z, s ∩ t ⊆ z at hZ
      obtain ⟨g1, hg1, hg1T⟩ := ih (H i) (Upto T H (Iio i) ∩ H i) g
        (fun s hs => hS s ((hH i).2.2.1 hs)) (hH i).2.2.2.1 (hH i).2.2.2.2.1
        inter_subset_right
        (fun s hs => by
          obtain ⟨Z, h1, h2, h3⟩ := hZ s hs
          exact ⟨Z, h1, h2, fun t ht => h3 t ht.1⟩)
        (hg.mono inter_subset_left)
      have cross (A) (hA : A ∈ H i) (B) (hB : B ∈ Upto T H (Iio i)) :
          {x | x ∈ A ∧ x ∈ B ∧ g1 A x ≠ g B x}.Finite := by
        obtain ⟨Z, h1, _, h3⟩ := hZ A hA
        obtain ⟨z, hz, hsub⟩ := h3 B hB
        refine ((hg1.2 A hA z (h1 hz).2).union (hg.2 z (h1 hz).1 B hB)).subset ?_
        rintro x ⟨hxA, hxB, hne⟩
        have hxz := hsub ⟨hxA, hxB⟩
        have hzz := congrFun (hg1T z (h1 hz)) x
        by_cases h : g1 A x = g1 z x
        · exact Or.inr ⟨hxz, hxB, fun hh => hne (h.trans (hzz.trans hh))⟩
        · exact Or.inl ⟨hxA, hxz, h⟩
      have hloc (A) (hA : A ∈ Upto T H (Iic i)) (hn : A ∉ H i) : A ∈ Upto T H (Iio i) := by
        rcases hA with hA | ⟨j, hj, hA⟩
        · exact Or.inl hA
        · exact absurd (hmono j i hj hA) hn
      refine ⟨fun A => if A ∈ H i then g1 A else g A, ⟨?_, ?_⟩, ?_⟩
      · intro A hA k
        by_cases h : A ∈ H i
        · simpa only [if_pos h] using hg1.1 A h k
        · simpa only [if_neg h] using hg.1 A (hloc A hA h) k
      · intro A hA B hB
        by_cases h : A ∈ H i
        · by_cases h' : B ∈ H i
          · simpa only [if_pos h, if_pos h'] using hg1.2 A h B h'
          · simpa only [if_pos h, if_neg h'] using cross A h B (hloc B hB h')
        · by_cases h' : B ∈ H i
          · simpa only [if_neg h, if_pos h'] using swap (cross B h' A (hloc A hA h))
          · simpa only [if_neg h, if_neg h'] using hg.2 A (hloc A hA h) B (hloc B hB h')
      · intro A hA
        by_cases h : A ∈ H i
        · simpa only [if_pos h] using hg1T A ⟨hA, h⟩
        · simp only [if_neg h])
    refine ⟨g, hg.mono ?_, hgT⟩
    intro A hA
    obtain ⟨i, rfl⟩ : A ∈ range e := he ▸ hA
    exact Or.inr ⟨i, mem_univ _, (hH i).2.1⟩

theorem coherent (n : ℕ) (T : Set X)
    (hT : Cardinal.mk T ≤ Cardinal.aleph (n : Ordinal.{0})) :
    ∃ f : Set X → X → ℕ,
      (∀ A : Set X, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
      ∀ A B : Set X, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
        {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite := by
  classical
  let S : Set (Set X) := {A | A.Countable ∧ A ⊆ T}
  have hS : ∀ s ∈ S, s.Countable := fun s hs => hs.1
  have hcov : Cov S := fun C hC hCs =>
    ⟨C, ⟨hC, fun x hx => by
      obtain ⟨a, ha, hxa⟩ := hCs hx
      exact ha.2 hxa⟩, Subset.rfl⟩
  have hle : Cardinal.aleph (n : Ordinal.{0}) ≤ Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0}) := by
    rw [aleph_nat_succ]
    exact Order.le_succ _
  obtain ⟨W, h1, h2, h3, h4, _⟩ := hull S hS hcov (n + 1) ((fun x => {x}) '' T)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨countable_singleton x, singleton_subset_iff.mpr hx⟩)
    (Cardinal.mk_image_le.trans (hT.trans hle)) (fun _ => ∅)
    (fun _ _ => ⟨empty_subset _, countable_empty⟩)
  have h4 := h4 (Nat.succ_ne_zero n)
  obtain ⟨g, hg, _⟩ := extend (n + 1) W ∅ (fun _ _ => 0) (fun s hs => hS s (h2 hs)) h3
    (fun _ => h4) (empty_subset _) (good_of_countable countable_empty)
    ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  have hc (A : Set X) (hA : A.Countable ∧ A ⊆ T) : ∃ B ∈ W, A ⊆ B :=
    h4 A hA.1 fun x hx => ⟨{x}, h1 ⟨x, hA.2 hx, rfl⟩, rfl⟩
  choose c hcW hcs using hc
  refine ⟨fun A => if h : A.Countable ∧ A ⊆ T then g (c A h) else fun _ => 0, ?_, ?_⟩
  · intro A hA hAT k
    refine (hg.1 _ (hcW A ⟨hA, hAT⟩) k).subset ?_
    rintro x ⟨hx, hk⟩
    exact ⟨hcs A ⟨hA, hAT⟩ hx, by simpa only [dif_pos (And.intro hA hAT)] using hk⟩
  · intro A B hA hB hAT hBT
    refine (hg.2 _ (hcW A ⟨hA, hAT⟩) _ (hcW B ⟨hB, hBT⟩)).subset ?_
    rintro x ⟨hxA, hxB, hne⟩
    exact ⟨hcs A ⟨hA, hAT⟩ hxA, hcs B ⟨hB, hBT⟩ hxB,
      by simpa only [dif_pos (And.intro hA hAT), dif_pos (And.intro hB hBT)] using hne⟩

end OMA.P_mo_492388_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1.H1 :=
  fun n T hT => OMA.P_mo_492388_R1_H2_R1_H1_R1_H1.coherent n T hT
