import OMAStatements.S_oeis_a235889

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/oeis-a235882.lean (row transfer and palette counts)
namespace OMA.S_oeis_a235889

open PowerSeries Finset

/-! ## The window condition, rows and the transfer -/

/-- A row. -/
abbrev Row := Fin 5 → Fin 4

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def blockOK (p q r s : Fin 4) : Prop :=
  medEq (p).val (q).val (r).val (s).val = true

instance (p q r s : Fin 4) : Decidable (blockOK p q r s) := by unfold blockOK; infer_instance

/-- Row s may follow row r: every block between them satisfies blockOK. -/
def follows (r s : Fin 5 → Fin 4) : Prop :=
  ∀ j j' : Fin 5, j'.val = j.val + 1 → blockOK (r j) (r j') (s j) (s j')

instance : DecidableRel follows := fun r s => by unfold follows; infer_instance

/-- Consecutive rows allowed. -/
def valid {m : ℕ} (x : Fin m → Fin 5 → Fin 4) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → follows (x i) (x i')

instance {m : ℕ} : DecidablePred (@valid m) := fun x => by unfold valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def ways (n : ℕ) (r : Row) : ℕ :=
  ∑ y : Fin n → Row, if valid (Fin.cons r y) then 1 else 0

lemma valid_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) :
    valid (Fin.cons r g : Fin (n + 2) → Row) ↔ follows r (g 0) ∧ valid g := by
  simp [valid,Fin.forall_fin_succ (n := n+1),Fin.val_eq_zero_iff]

lemma count (n : ℕ) : a n = ∑ r : Row, ways n r := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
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
  by_cases hr : follows r s <;> simp [hr]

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
    ∑ t ∈ s.powerset, countPalette t = s.card ^ 5 := by
  let R : Finset Row := Fintype.piFinset fun _ => s
  have h (r : Row) : r ∈ R ↔ palette r ⊆ s := by simp [R,palette,image_subset_iff]
  have c : R.card = s.card ^ 5 := by simp [R,Fintype.card_piFinset]
  rw [← c,card_eq_sum_card_fiberwise (f := palette) (t := s.powerset)
    (fun r hr => mem_powerset.mpr ((h r).mp hr))]
  refine sum_congr rfl fun t ht => ?_
  unfold countPalette
  congr 1
  ext r
  simp only [mem_filter,h,mem_univ,true_and]
  exact (and_iff_right_of_imp (fun e => e.symm ▸ mem_powerset.mp ht)).symm

private def surjCounts : ℕ → ℕ
  | 1 => 1
  | 2 => 30
  | 3 => 150
  | 4 => 240
  | _ => 0

private theorem sum_surj : ∀ s : Finset (Fin 4),
    ∑ t ∈ s.powerset, surjCounts t.card = s.card ^ 5 := by decide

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
    ∑ s : Finset (Fin 4), surjCounts s.card * choices s.card ^ n = 840 + 180 * 2 ^ n + 4 * 4 ^ n := by
  let size (s : Finset (Fin 4)) : Fin 5 := ⟨s.card, by simpa using Nat.lt_succ_of_le (card_le_univ s)⟩
  have sizes : ∀ k : Fin 5, (univ.filter fun s : Finset (Fin 4) => s.card = k.val).card =
      Nat.choose 4 k.val := by decide
  change (∑ s : Finset (Fin 4), surjCounts (size s).val * choices (size s).val ^ n) = _
  rw [← sum_fiberwise_of_maps_to' (g := size) (t := univ) (fun _ _ => mem_univ _)
    (fun k => surjCounts k.val * choices k.val ^ n)]
  simp only [sum_const, smul_eq_mul, Fin.ext_iff, size, sizes]
  norm_num [Fin.sum_univ_succ, surjCounts, choices, Nat.choose]
  ring

private theorem a_formula (n : ℕ) : a n = 840 + 180 * 2 ^ n + 4 * 4 ^ n := by
  rw [count]
  simp only [ways_eq, degree]
  rw [← sum_fiberwise_of_maps_to' (g := palette) (t := univ) (fun _ _ => mem_univ _)
    (fun s => choices s.card ^ n)]
  simp only [sum_const, smul_eq_mul]
  change (∑ s : Finset (Fin 4), countPalette s * choices s.card ^ n) = _
  simp only [countPalette_eq]
  exact weighted_count n

end OMA.S_oeis_a235889

open PowerSeries OMA.S_oeis_a235889 in
theorem OMA.solution : type_of% @OMA.S_oeis_a235889.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_formula,pow_add] <;>
      norm_num; ring
  · intro n _
    simp [a_formula]
    ring
