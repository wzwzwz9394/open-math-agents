-- Credit: @ordinarybob
-- Credit: @longvvy
import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1

/-!
Close a family of basic open sets under the following operation. Given countably many
rows of open sets, choose a point outside all the closures of the row unions, if one
exists, and add its local basis. Maximal cellular families then recover every point.
-/

open Cardinal Set TopologicalSpace Topology WeaklyFirstCountable

private lemma matrix_bound {Y : Type} (h : #Y ≤ 𝔠) : #(ℕ × ℕ → Y) ≤ 𝔠 := by
  rw [← power_def, mk_denumerable (ℕ × ℕ)]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

private lemma union_bound {I Y : Type} {s : I → Set Y} (hI : #I ≤ 𝔠)
    (hs : ∀ i, #(s i) ≤ 𝔠) : #(⋃ i, s i) ≤ 𝔠 :=
  (mk_iUnion_le s).trans (mul_le_of_le aleph0_le_continuum hI (ciSup_le' hs))

/-- Close under countably many operations of countable arity in ω₁ stages. -/
private lemma small_family {Y : Type} (e : Y) (F : (ℕ × ℕ → Y) → ℕ → Y) :
    ∃ B : Set Y, #B ≤ 𝔠 ∧ e ∈ B ∧ ∀ f : ℕ × ℕ → B, ∀ n, F (fun i => f i) n ∈ B := by
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hI : #I = ℵ₁ := mk_ord_toType ℵ₁
  have hle := hI.le.trans aleph_one_le_continuum
  let step (S : Set Y) := insert e (⋃ f : ℕ × ℕ → S, range (F fun i => f i))
  let B : I → Set Y := WellFoundedLT.fix fun i rec => step (⋃ j : Iio i, rec j.1 j.2)
  have eqn (i : I) : B i = step (⋃ j : Iio i, B j.1) := WellFoundedLT.fix_eq _ i
  have bound (i : I) : #(B i) ≤ 𝔠 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [eqn]
      have hu : #(⋃ j : Iio i, B j.1) ≤ 𝔠 :=
        union_bound ((mk_set_le _).trans hle) fun j => ih j.1 j.2
      refine mk_insert_le.trans (add_le_of_le aleph0_le_continuum ?_
        (one_le_aleph0.trans aleph0_le_continuum))
      exact union_bound (matrix_bound hu) fun _ =>
        mk_range_le.trans (mk_le_aleph0.trans aleph0_le_continuum)
  refine ⟨⋃ i, B i, union_bound hle bound, ?_, ?_⟩
  · have hne : Nonempty I := mk_ne_zero_iff.mp (by
      rw [hI]
      exact (aleph0_pos.trans aleph0_lt_aleph_one).ne')
    obtain ⟨i⟩ := hne
    exact mem_iUnion.mpr ⟨i, by rw [eqn]; exact mem_insert _ _⟩
  intro f n
  choose g hg using fun k => mem_iUnion.mp (f k).property
  have hcof : Order.cof I = ℵ₁ := (Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord
  have hsmall : #(range g) < Order.cof I :=
    (countable_range g).le_aleph0.trans_lt (aleph0_lt_aleph_one.trans_eq hcof.symm)
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp (fun h => hsmall.not_ge (Order.cof_le h))
  let u : ℕ × ℕ → (⋃ j : Iio i, B j.1) := fun k =>
    ⟨f k, mem_iUnion.mpr ⟨⟨g k, hi _ (mem_range_self k)⟩, hg k⟩⟩
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [eqn]
  exact Or.inr (mem_iUnion.mpr ⟨u, mem_range_self n⟩)

private lemma cellular_countable {X : Type} [TopologicalSpace X] [HasCountableSouslinNumber X]
    {D : Set (Set X)} (hD : IsCellularFamily X D) : D.Countable := by
  apply le_aleph0_iff_set_countable.mp
  refine le_trans ?_ (HasCountableSouslinNumber.souslinNumber_le (X := X))
  unfold souslinNumber
  refine le_ciSup (f := fun A : {A : Set (Set X) // IsCellularFamily X A} => #(A : Set (Set X)))
    ?_ ⟨D, hD⟩
  refine ⟨#(Set X), ?_⟩
  rintro _ ⟨A, rfl⟩
  exact mk_set_le A.val

/-- Enumerate a maximal cellular family avoiding W, padding the empty family with ∅. -/
private lemma maximal_row {X : Type} [TopologicalSpace X] [HasCountableSouslinNumber X]
    {B : Set (Set X)} (he : ∅ ∈ B) (W : Set X) :
    ∃ f : ℕ → B, Disjoint (⋃ m, (f m : Set X)) W ∧
      ∀ V ∈ B, IsOpen V → V.Nonempty → Disjoint V W → ¬ Disjoint V (⋃ m, (f m : Set X)) := by
  let P (V : Set X) := V ∈ B ∧ IsOpen V ∧ V.Nonempty ∧ Disjoint V W
  let S := {D : Set (Set X) | D.PairwiseDisjoint id ∧ ∀ V ∈ D, P V}
  obtain ⟨D, hD⟩ := zorn_subset S fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨hchain.pairwise_sUnion.mpr fun d hd => (hc hd).1, ?_⟩,
      fun _ hd => subset_sUnion_of_mem hd⟩
    rintro V ⟨d, hd, hv⟩
    exact (hc hd).2 V hv
  have hd : D.PairwiseDisjoint id := hD.prop.1
  have hp : ∀ V ∈ D, P V := hD.prop.2
  have hcnt : D.Countable :=
    cellular_countable ⟨hd, fun V hv => ⟨(hp V hv).2.1, (hp V hv).2.2.1⟩⟩
  obtain ⟨g, hg⟩ := (hcnt.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hgB : range g ⊆ B := hg ▸ insert_subset he (fun V hv => (hp V hv).1)
  refine ⟨fun m => ⟨g m, hgB (mem_range_self m)⟩, ?_⟩
  change Disjoint (⋃ m, g m) W ∧ ∀ V ∈ B, IsOpen V → V.Nonempty →
    Disjoint V W → ¬ Disjoint V (⋃ m, g m)
  rw [← sUnion_range, ← hg, sUnion_insert, empty_union]
  refine ⟨disjoint_sUnion_left.mpr fun V hv => (hp V hv).2.2.2, ?_⟩
  intro V hv ho hn hw hdis
  have hins : insert V D ∈ S :=
    ⟨hd.insert fun _ ha _ => disjoint_sUnion_right.mp hdis _ ha,
      forall_mem_insert.mpr ⟨⟨hv, ho, hn, hw⟩, hp⟩⟩
  have hvD : V ∈ D := hD.eq_of_subset hins (subset_insert V D) ▸ mem_insert V D
  obtain ⟨x, hx⟩ := hn
  exact disjoint_left.mp hdis hx (subset_sUnion_of_mem hvD hx)

theorem OMA.solution : OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1.H1 := by
  intro X t ht hfc hccc
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    choose U hu hb using fun x : X => (nhds_basis_opens x).exists_antitone_subbasis
    let outside (f : ℕ × ℕ → Set X) (x : X) := ∀ n, x ∉ closure (⋃ m, f (n, m))
    let pick (f : ℕ × ℕ → Set X) := Classical.epsilon (outside f)
    obtain ⟨B, hB, he, hclose⟩ := small_family ∅ (fun f => U (pick f))
    let point (f : ℕ × ℕ → B) := pick fun i => f i
    refine (mk_le_of_surjective (f := point) ?_).trans (matrix_bound hB)
    intro z
    choose row hdis hmax using fun n => maximal_row he (U z n)
    let f : ℕ × ℕ → B := fun i => row i.1 i.2
    have hz : outside (fun i => f i) z := fun n =>
      disjoint_right.mp ((hdis n).closure_left (hu z n).2) (hu z n).1
    have hp : outside (fun i => f i) (point f) := Classical.epsilon_spec ⟨z, hz⟩
    refine ⟨f, ?_⟩
    by_contra hne
    obtain ⟨V, W, hv, hw, hpv, hzw, hd⟩ := t2_separation hne
    obtain ⟨n, hn⟩ := (hb z).mem_iff.mp (hw.mem_nhds hzw)
    obtain ⟨m, hm⟩ := (hb (point f)).mem_iff.mp
      (Filter.inter_mem (hv.mem_nhds hpv) (isClosed_closure.isOpen_compl.mem_nhds (hp n)))
    apply hmax n _ (hclose f m) (hu (point f) m).2 ⟨_, (hu (point f) m).1⟩
      (hd.mono (hm.trans inter_subset_left) hn)
    exact disjoint_left.mpr fun _ hx hy => (hm hx).2 (subset_closure hy)
