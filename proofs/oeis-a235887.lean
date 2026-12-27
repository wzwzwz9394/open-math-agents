import OMAStatements.S_oeis_a235887

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/oeis-a235882.lean (row transfer and palette counts)
namespace OMA.S_oeis_a235887

open PowerSeries Finset

/-! ## The window condition, rows and the transfer -/

/-- A row. -/
abbrev Row := Fin 3 → Fin 4

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def blockOK (p q r s : Fin 4) : Prop :=
  medEq (p).val (q).val (r).val (s).val = true

instance (p q r s : Fin 4) : Decidable (blockOK p q r s) := by unfold blockOK; infer_instance

/-- Row s may follow row r: every block between them satisfies blockOK. -/
def follows (r s : Fin 3 → Fin 4) : Prop :=
  ∀ j j' : Fin 3, j'.val = j.val + 1 → blockOK (r j) (r j') (s j) (s j')

instance : DecidableRel follows := fun r s => by unfold follows; infer_instance

/-- Consecutive rows allowed. -/
def valid {m : ℕ} (x : Fin m → Fin 3 → Fin 4) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → follows (x i) (x i')

instance {m : ℕ} : DecidablePred (@valid m) := fun x => by unfold valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def cnt (n : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 3 → Fin 4)).filter valid).card

lemma a_eq (n : ℕ) : a n = cnt n := by
  unfold a cnt
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

/-- The count with first row fixed to r, summed over the remaining n rows. -/
def ways (n : ℕ) (r : Row) : ℕ :=
  ∑ y : Fin n → Row, if valid (Fin.cons r y) then 1 else 0

lemma valid_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) :
    valid (Fin.cons r g : Fin (n + 2) → Row) ↔ follows r (g 0) ∧ valid g := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, hg⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j = 0 := by ext; simp at hij; omega
        subst hj
        simpa using h0
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact hg i j (by simp at hij; omega)

lemma cnt_eq (n : ℕ) : cnt n = ∑ r : Row, ways n r := by
  rw [cnt, card_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma ways_zero (r : Row) : ways 0 r = 1 := by
  simp [ways, valid]

lemma ways_succ (n : ℕ) (r : Row) :
    ways (n + 1) r = ∑ s : Row, if follows r s then ways n s else 0 := by
  unfold ways
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  change (∑ y : Fin n → Row, if valid (Fin.cons r (Fin.cons s y)) then 1 else 0) = _
  simp only [valid_cons, Fin.cons_zero]
  by_cases hr : follows r s
  · rw [if_pos hr]
    exact sum_congr rfl fun y _ => ite_cond_congr (propext ⟨And.right, fun h => ⟨hr, h⟩⟩)
  · simp only [hr, false_and, if_false, sum_const_zero]

/- Each adjacent pair of columns has even multiplicity for every color.
Thus the two rows either agree everywhere or exchange two colors. -/
private def edge (x y : Fin 4) : Finset (Fin 4) := if x = y then ∅ else {x,y}

private theorem block_iff : ∀ p q r s, blockOK p q r s ↔ edge p r = edge q s := by decide

private theorem follows_iff (r s : Row) : follows r s ↔
    ∀ j, edge (r j) (s j) = edge (r 0) (s 0) := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ((block_iff _ _ _ _).1 (h i.castSucc i.succ rfl)).symm.trans ih
  · intro h j j' _
    exact (block_iff _ _ _ _).2 ((h j).trans (h j').symm)

private def palette (r : Row) : Finset (Fin 4) := univ.image r
private def allowed (p : Fin 4) (s : Finset (Fin 4)) : Finset (Fin 4) :=
  univ.filter fun t => ∀ x ∈ s, t = p ∨ x = p ∨ x = t
private def exchange (r : Row) (t : Fin 4) : Row := Equiv.swap (r 0) t ∘ r
private def nextRows (r : Row) : Finset Row := univ.filter (follows r)
private def choices (k : ℕ) := if k = 1 then 4 else if k = 2 then 2 else 1
private def degree (r : Row) := choices (palette r).card

private theorem edge_eq : ∀ x y p t : Fin 4, edge x y = edge p t ↔
    (t = p ∨ x = p ∨ x = t) ∧ Equiv.swap p t x = y := by decide

private theorem nextRows_eq (r : Row) :
    nextRows r = (allowed (r 0) (palette r)).image (exchange r) := by
  ext s
  simp only [nextRows, mem_filter, mem_univ, true_and, follows_iff, edge_eq, mem_image,
    allowed, palette, forall_and]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨s 0,by rintro x ⟨j,rfl⟩; exact h j,funext g⟩
  · rintro ⟨t,h,rfl⟩
    simpa [exchange] using h

private theorem nextRows_card (r : Row) : (nextRows r).card = degree r := by
  have size : ∀ (p : Fin 4) (s : Finset (Fin 4)), p ∈ s →
      (allowed p s).card = choices s.card := by decide
  rw [nextRows_eq, card_image_of_injective]
  · exact size _ _ (mem_image_of_mem r (mem_univ 0))
  · intro t u h
    simpa [exchange] using congrFun h 0

private theorem colors_card_eq {r s : Row} (h : follows r s) :
    (palette s).card = (palette r).card := by
  have hs : s ∈ nextRows r := mem_filter.2 ⟨mem_univ _, h⟩
  rw [nextRows_eq] at hs
  obtain ⟨v, _, rfl⟩ := mem_image.1 hs
  unfold palette exchange
  rw [← image_image, card_image_of_injective _ (Equiv.swap _ _).injective]

private theorem ways_eq (n : ℕ) (r : Row) : ways n r = degree r ^ n := by
  induction n generalizing r with
  | zero => simp [ways_zero]
  | succ n ih =>
    rw [ways_succ, ← sum_filter]
    calc
      _ = ∑ s ∈ nextRows r, degree r ^ n := by
        apply sum_congr rfl
        intro s hs
        have h := colors_card_eq (mem_filter.1 hs).2
        simpa only [degree, h] using ih s
      _ = _ := by rw [sum_const, smul_eq_mul, nextRows_card, pow_succ, Nat.mul_comm]

private def countPalette (s : Finset (Fin 4)) : ℕ :=
  ((univ : Finset Row).filter (fun r => palette r = s)).card

private theorem count_subsets (s : Finset (Fin 4)) :
    ∑ t ∈ s.powerset, countPalette t = s.card ^ 3 := by
  let R : Finset Row := univ.filter (fun r => ∀ j, r j ∈ s)
  have hCard : R.card = s.card ^ 3 := by
    let e : {r : Row // ∀ j, r j ∈ s} ≃ (Fin 3 → ↥s) := Equiv.subtypePiEquivPi
    rw [show R.card = Fintype.card {r : Row // ∀ j, r j ∈ s} from
      (Fintype.card_subtype _).symm, Fintype.card_congr e]
    simp
  have supported (r : Row) : palette r ⊆ s ↔ ∀ j, r j ∈ s := by simp [palette, image_subset_iff]
  have hMaps : (R : Set Row).MapsTo palette s.powerset := fun r hr =>
    mem_powerset.mpr ((supported r).mpr (mem_filter.mp hr).2)
  rw [← hCard, card_eq_sum_card_fiberwise hMaps]
  apply sum_congr rfl
  intro t ht
  unfold countPalette
  congr 1
  ext r
  simp only [R, mem_filter, mem_univ, true_and]
  symm
  apply and_iff_right_of_imp
  intro he
  apply (supported r).mp
  rw [he]
  exact mem_powerset.mp ht

/-- Counts for an exact palette by size. -/
private def surjCounts : ℕ → ℕ
  | 1 => 1
  | 2 => 6
  | 3 => 6
  | 4 => 0
  | _ => 0

private theorem sum_surj : ∀ s : Finset (Fin 4),
    ∑ t ∈ s.powerset, surjCounts t.card = s.card ^ 3 := by decide

private theorem countPalette_eq (s : Finset (Fin 4)) : countPalette s = surjCounts s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : ∑ t ∈ s.powerset.erase s, countPalette t =
        ∑ t ∈ s.powerset.erase s, surjCounts t.card := by
      apply sum_congr rfl
      intro t ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.1 (mem_erase.1 ht).2) (mem_erase.1 ht).1)
    have hs := mem_powerset_self s
    have h₁ := (sum_erase_add _ countPalette hs).trans (count_subsets s)
    have h₂ := (sum_erase_add _ (fun t => surjCounts t.card) hs).trans (sum_surj s)
    omega

private theorem weighted_count (n : ℕ) :
    ∑ s : Finset (Fin 4), surjCounts s.card * choices s.card ^ n = 24 + 36 * 2 ^ n + 4 * 4 ^ n := by
  let size (s : Finset (Fin 4)) : Fin 5 := ⟨s.card, by simpa using Nat.lt_succ_of_le (card_le_univ s)⟩
  have sizes : ∀ k : Fin 5, (univ.filter fun s : Finset (Fin 4) => s.card = k.val).card =
      Nat.choose 4 k.val := by decide
  change (∑ s : Finset (Fin 4), surjCounts (size s).val * choices (size s).val ^ n) = _
  rw [← sum_fiberwise_of_maps_to' (g := size) (t := univ) (fun _ _ => mem_univ _)
    (fun k => surjCounts k.val * choices k.val ^ n)]
  simp only [sum_const, smul_eq_mul, Fin.ext_iff, size, sizes]
  norm_num [Fin.sum_univ_succ, surjCounts, choices, Nat.choose]
  ring

private theorem a_formula (n : ℕ) : a n = 24 + 36 * 2 ^ n + 4 * 4 ^ n := by
  rw [a_eq, cnt_eq]
  simp only [ways_eq, degree]
  rw [← sum_fiberwise_of_maps_to' (g := palette) (t := univ) (fun _ _ => mem_univ _)
    (fun s => choices s.card ^ n)]
  simp only [sum_const, smul_eq_mul]
  change (∑ s : Finset (Fin 4), countPalette s * choices s.card ^ n) = _
  simp only [countPalette_eq]
  exact weighted_count n

end OMA.S_oeis_a235887

open PowerSeries OMA.S_oeis_a235887 in
theorem OMA.solution : type_of% @OMA.S_oeis_a235887.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_formula,pow_add] <;>
      norm_num; ring
  · intro n _
    simp [a_formula]
    ring
