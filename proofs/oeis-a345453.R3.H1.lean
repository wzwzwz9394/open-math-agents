import OMAReductions.R_oeis_a345453_R3

-- Credit: @para1lel

namespace OptimistTransition

open OMA.S_oeis_a345453 (count step)
open Finset

/-- The given iterate is the first one to reach the identity. -/
def AtDepth {m : ℕ} (f : Fin m → Fin m) (k : ℕ) : Prop :=
  IsLeast {j : ℕ | (step^[j]) f = id} k

private def activePositions {n : ℕ} (f : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => f i != i

private theorem idxOf_orderEmb_map {m n : ℕ} (e : Fin m ↪o Fin n)
    (l : List (Fin m)) (i : Fin m) : (l.map e).idxOf (e i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : j = i
    · subst j; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (e.injective.ne h), List.idxOf_cons_ne _ h, ih]

private theorem activePositions_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    activePositions f = (activePositions g).map e := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
  · exact (((List.pairwise_lt_finRange m).filter _).map e
      (fun _ _ h => e.strictMono h)).imp le_of_lt
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (List.nodup_finRange n).filter _
  · exact ((List.nodup_finRange m).filter _).map e.injective
  ext i
  simp only [List.mem_toFinset, List.mem_map, activePositions, List.mem_filter,
    List.mem_finRange, true_and, bne_iff_ne]
  constructor
  · intro hi
    have hmem : i ∈ Set.range e := by
      by_contra h
      exact hi (hout i h)
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, by simpa only [hin, e.injective.ne_iff] using hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact hin j ▸ e.injective.ne hj

/-- An optimist step commutes with increasing relabeling and fixes the complement. -/
theorem step_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    (∀ i, step f (e i) = e (step g i)) ∧ (∀ i ∉ Set.range e, step f i = i) := by
  let A := activePositions g
  have hpositions : ((List.finRange n).filter fun i => f i != i) = A.map e :=
    activePositions_orderEmb e hin hout
  have hsmall : ((List.finRange m).filter fun i => g i != i) = A := rfl
  have hletters : (A.map e).map f = (A.map g).map e := by
    simp only [List.map_map, Function.comp_def, hin]
  constructor
  · intro i
    simp only [step, hpositions, hsmall, List.head?_map]
    cases h : A.head? with
    | none => simpa only [Option.map_none] using hin i
    | some j =>
      simp only [Option.map_some, hin, e.injective.eq_iff, List.length_map,
        idxOf_orderEmb_map, hletters, List.getD_map]
      split <;> rfl
  · intro i hi
    simp only [step, hpositions]
    cases (A.map e).head? <;> simp only [hout i hi, if_true]

private theorem atDepth_orderEmb {m n k : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    AtDepth f k ↔ AtDepth g k := by
  have hiter (j : ℕ) : (∀ i, (step^[j]) f (e i) = e ((step^[j]) g i)) ∧
      (∀ i ∉ Set.range e, (step^[j]) f i = i) := by
    induction j with
    | zero => exact ⟨hin, hout⟩
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using step_orderEmb e ih.1 ih.2
  have hhit (j : ℕ) : (step^[j]) f = id ↔ (step^[j]) g = id := by
    constructor
    · intro h
      funext i
      exact e.injective ((hiter j).1 i |>.symm.trans (congrFun h (e i)))
    · intro h
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        exact ((hiter j).1 a).trans (congrArg e (congrFun h a))
      · exact (hiter j).2 i hi
  have hset : {j : ℕ | (step^[j]) f = id} = {j : ℕ | (step^[j]) g = id} := Set.ext hhit
  unfold AtDepth
  rw [hset]

private def extendSupport {n : ℕ} (s : Finset (Fin n)) (q : Equiv.Perm (Fin s.card)) :
    Equiv.Perm (Fin n) :=
  let e := (s.orderIsoOfFin rfl).toEquiv
  Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)

private theorem extendSupport_apply {n : ℕ} (s : Finset (Fin n))
    (q : Equiv.Perm (Fin s.card)) (i : Fin s.card) :
    extendSupport s q (s.orderEmbOfFin rfl i) = s.orderEmbOfFin rfl (q i) := by
  let e := (s.orderIsoOfFin rfl).toEquiv
  change (Equiv.Perm.ofSubtype ((e.symm.trans q).trans e)) (e i).val = (e (q i)).val
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (e i).2]
  change (e (q (e.symm (e i)))).val = (e (q i)).val
  rw [e.symm_apply_apply]

private theorem extendSupport_of_notMem {n : ℕ} {s : Finset (Fin n)}
    (q : Equiv.Perm (Fin s.card)) {i : Fin n} (hi : i ∉ s) : extendSupport s q i = i :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ hi

/-- Place a permutation on the increasing enumeration of `s` and fix its complement. -/
def expand {m : ℕ} (s : Finset (Fin m)) (p : Equiv.Perm (Fin s.card)) :
    Equiv.Perm (Fin m) := extendSupport s p

theorem expand_apply {m : ℕ} (s : Finset (Fin m)) (p : Equiv.Perm (Fin s.card))
    (i : Fin s.card) : expand s p (s.orderEmbOfFin rfl i) = s.orderEmbOfFin rfl (p i) :=
  extendSupport_apply s p i

theorem expand_apply_of_notMem {m : ℕ} {s : Finset (Fin m)} (p : Equiv.Perm (Fin s.card))
    {i : Fin m} (hi : i ∉ s) : expand s p i = i :=
  extendSupport_of_notMem p hi

theorem atDepth_expand {m k : ℕ} (s : Finset (Fin m)) (p : Equiv.Perm (Fin s.card)) :
    AtDepth (expand s p) k ↔ AtDepth p k := by
  apply atDepth_orderEmb (s.orderEmbOfFin rfl) (expand_apply s p)
  intro i hi
  exact expand_apply_of_notMem p (by
    simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hi)

end OptimistTransition


open scoped BigOperators Classical

namespace OMA.S_oeis_a345453

open OptimistTransition (AtDepth expand expand_apply expand_apply_of_notMem atDepth_expand)
open Finset

/-- Ordered pairs at the indicated depths for which every position is moved by at least one member. -/
noncomputable def pairFull (n i j : ℕ) : ℕ :=
  (univ.filter fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    AtDepth pq.1 i ∧ AtDepth pq.2 j ∧ ∀ x, pq.1 x ≠ x ∨ pq.2 x ≠ x).card

private def jointSupport {n : ℕ} (pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    Finset (Fin n) := pq.1.support ∪ pq.2.support

private def compress {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (h : p.support ⊆ s) : Equiv.Perm (Fin s.card) :=
  let e := (s.orderIsoOfFin rfl).toEquiv
  (e.trans (p.subtypePerm_of_support_le h)).trans e.symm

private theorem expand_compress {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (h : p.support ⊆ s) : expand s (compress s p h) = p := by
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      simpa only [range_orderEmbOfFin, mem_coe] using hx
    rw [expand_apply]
    change ((s.orderIsoOfFin rfl) (compress s p h y)).val = p ((s.orderIsoOfFin rfl y).val)
    simp [compress, Equiv.Perm.subtypePerm_of_support_le, Equiv.Perm.subtypePerm_apply]
  · exact (expand_apply_of_notMem _ hx).trans
      (Equiv.Perm.notMem_support.mp (fun hy => hx (h hy))).symm

private theorem expand_injective {n : ℕ} (s : Finset (Fin n)) : Function.Injective (expand s) := by
  intro p q hpq
  apply Equiv.ext
  intro x
  apply (s.orderEmbOfFin rfl).injective
  simpa only [expand_apply] using congrArg (fun p : Equiv.Perm (Fin n) => p (s.orderEmbOfFin rfl x)) hpq

private theorem jointSupport_expand_iff {n : ℕ} (s : Finset (Fin n))
    (p q : Equiv.Perm (Fin s.card)) :
    jointSupport (expand s p, expand s q) = s ↔ ∀ x, p x ≠ x ∨ q x ≠ x := by
  have hmem (x : Fin s.card) : s.orderEmbOfFin rfl x ∈ jointSupport (expand s p, expand s q) ↔
      p x ≠ x ∨ q x ≠ x := by
    simp only [jointSupport, mem_union, Equiv.Perm.mem_support, expand_apply,
      (s.orderEmbOfFin rfl).injective.ne_iff]
  constructor
  · intro h x
    apply (hmem x).mp
    rw [h]
    exact s.orderEmbOfFin_mem rfl x
  · intro h
    ext x
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin rfl) := by
        simpa only [range_orderEmbOfFin, mem_coe] using hx
      exact iff_of_true ((hmem y).mpr (h y)) hx
    · simp [jointSupport, Equiv.Perm.mem_support, expand_apply_of_notMem _ hx, hx]

private noncomputable def pairSupportEquiv {n : ℕ} (s : Finset (Fin n)) (i j : ℕ) :
    {pq : Equiv.Perm (Fin s.card) × Equiv.Perm (Fin s.card) //
      AtDepth pq.1 i ∧ AtDepth pq.2 j ∧ ∀ x, pq.1 x ≠ x ∨ pq.2 x ≠ x} ≃
    {pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      jointSupport pq = s ∧ AtDepth pq.1 i ∧ AtDepth pq.2 j} := by
  refine Equiv.ofBijective (fun pq => ⟨(expand s pq.val.1, expand s pq.val.2),
    (jointSupport_expand_iff s _ _).mpr pq.property.2.2,
    (atDepth_expand s _).mpr pq.property.1, (atDepth_expand s _).mpr pq.property.2.1⟩)
    ⟨?_, ?_⟩
  · intro a b hab
    have he := congrArg Subtype.val hab
    exact Subtype.ext (Prod.ext
      (expand_injective s (congrArg Prod.fst he)) (expand_injective s (congrArg Prod.snd he)))
  · intro v
    have hp : v.val.1.support ⊆ s := fun x hx => v.property.1 ▸ Finset.mem_union_left _ hx
    have hq : v.val.2.support ⊆ s := fun x hx => v.property.1 ▸ Finset.mem_union_right _ hx
    let p := compress s v.val.1 hp
    let q := compress s v.val.2 hq
    have hep : expand s p = v.val.1 := expand_compress s _ hp
    have heq : expand s q = v.val.2 := expand_compress s _ hq
    have hpi : AtDepth p i := (atDepth_expand s p).mp (hep.symm ▸ v.property.2.1)
    have hqj : AtDepth q j := (atDepth_expand s q).mp (heq.symm ▸ v.property.2.2)
    have hfull : ∀ x, p x ≠ x ∨ q x ≠ x := by
      apply (jointSupport_expand_iff s p q).mp
      rw [hep, heq]
      exact v.property.1
    exact ⟨⟨(p, q), hpi, hqj, hfull⟩, Subtype.ext (Prod.ext hep heq)⟩

private theorem card_pairLevel {n i j : ℕ} (s : Finset (Fin n)) :
    ((univ.filter fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      AtDepth pq.1 i ∧ AtDepth pq.2 j).filter fun pq => jointSupport pq = s).card =
    pairFull s.card i j := by
  have h := Fintype.card_congr (pairSupportEquiv s i j)
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  rw [pairFull, h, Finset.filter_filter]
  congr 1
  exact Finset.filter_congr fun _ _ => and_comm

/-- Decomposing ordered pairs by their joint support gives a binomial transform. -/
theorem product_eq_sum_pairFull (n i j : ℕ) :
    count n i * count n j = ∑ m ∈ range (n + 1), n.choose m * pairFull m i j := by
  let L := univ.filter fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    AtDepth pq.1 i ∧ AtDepth pq.2 j
  calc
    count n i * count n j = L.card := by
      unfold count
      rw [← Finset.card_product]
      congr 1
      ext pq
      constructor
      · intro h
        have hpair := Finset.mem_product.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hpair.1).2, (Finset.mem_filter.mp hpair.2).2⟩
      · intro h
        have hdepth := (Finset.mem_filter.mp h).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdepth.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdepth.2⟩⟩
    _ = ∑ s : Finset (Fin n), (L.filter fun pq => jointSupport pq = s).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    _ = ∑ s : Finset (Fin n), pairFull s.card i j :=
      Finset.sum_congr rfl fun s _ => card_pairLevel s
    _ = ∑ s ∈ (univ : Finset (Fin n)).powerset, pairFull s.card i j := rfl
    _ = _ := by
      simpa [nsmul_eq_mul] using
        (Finset.sum_powerset_apply_card (fun m => pairFull m i j) (x := (univ : Finset (Fin n))))

end OMA.S_oeis_a345453

theorem OMA.solution : OMA.R_oeis_a345453_R3.H1 := by
  intro n i j
  rw [OMA.S_oeis_a345453.product_eq_sum_pairFull]
  apply Finset.sum_congr rfl
  intro m _
  apply congrArg (n.choose m * ·)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro _ _
  rfl
