import OMAStatements.S_oeis_a250082

-- Credit: @jacklarmer
-- Credit: @Jonwel2
-- Credit: @JasonZhu314
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63f1624d2883b50ffe4dfebd7fe874f4193ac1cf/proofs/oeis-a250082.lean (via LTS Wiki)
-- Source: https://oeis.org/A250082

/-
Count the complement. A strict gap between the second and third order
statistics determines a unique pair S of low positions and its maximum v.
It contributes (2v+1)(n-v)^4 arrays for each S. Summation gives the
empirical polynomial of A250082. The series calculation follows #377491.
-/

open Finset OMA.S_oeis_a250082 PowerSeries

section
variable {n : ℕ} {S T : Finset (Fin 6)} {v w : Fin (n+1)} {x : Fin 6 → Fin (n+1)}

private def block (S : Finset (Fin 6)) (v : Fin (n+1)) :=
  Fintype.piFinset (fun i => if i ∈ S then Iic v else Ioi v) \
  Fintype.piFinset (fun i => if i ∈ S then Iio v else Ioi v)

private theorem mem_block : x ∈ block S v ↔
    (∀ i ∈ S, x i ≤ v) ∧ (∃ i ∈ S, x i = v) ∧ ∀ i ∉ S, v < x i := by
  have box (A : Finset (Fin (n+1))) :
      x ∈ Fintype.piFinset (fun i => if i ∈ S then A else Ioi v) ↔
      (∀ i ∈ S, x i ∈ A) ∧ ∀ i ∉ S, v < x i := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
    · rintro ⟨l, r⟩ i
      by_cases hi : i ∈ S
      · simpa [hi] using l i hi
      · simpa [hi] using r i hi
  simp only [block, mem_sdiff, box, mem_Iic, mem_Iio]
  constructor
  · rintro ⟨⟨l, r⟩, g⟩
    refine ⟨l, ?_, r⟩
    by_contra! ne
    exact g ⟨fun i hi => lt_of_le_of_ne (l i hi) (ne i hi), r⟩
  · rintro ⟨l, ⟨i, hi, e⟩, r⟩
    exact ⟨⟨l, r⟩, fun g => (ne_of_lt (g.1 i hi)) e⟩

private theorem unique_gap (hs : S.card = 2) (ht : T.card = 2) (h : x ∈ block S v)
    (l : ∀ i ∈ T, x i ≤ w) (e : ∃ i ∈ T, x i = w) (r : ∀ i ∉ T, w ≤ x i) :
    S = T ∧ v = w := by
  obtain ⟨a, ⟨i, hi, ei⟩, b⟩ := mem_block.mp h
  have st : S = T := by
    rcases lt_or_ge v w with d|d
    · refine eq_of_subset_of_card_le (fun j hj => Classical.byContradiction fun hj' => ?_) (by omega)
      exact (not_lt_of_ge (r j hj')) ((a j hj).trans_lt d)
    · refine (eq_of_subset_of_card_le (fun j hj => Classical.byContradiction fun hj' => ?_) (by omega)).symm
      exact (not_lt_of_ge ((l j hj).trans d)) (b j hj')
  subst T
  obtain ⟨j, hj, ej⟩ := e
  exact ⟨rfl, le_antisymm (ei ▸ l i hi) (ej ▸ a j hj)⟩

private theorem bad : ¬ good x = true ↔ ∃ S : Finset (Fin 6), S.card = 2 ∧
    ∃ v, x ∈ block S v := by
  simp only [good, decide_eq_true_iff, Nat.lt_one_iff, forall_eq, zero_add,
    OMA.S_oeis_a250082.get, dif_pos (Fin.isLt _), Fin.eta, mem_powersetCard, subset_univ, true_and]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := (univ : Finset (Fin 6)).exists_min_image x univ_nonempty
    obtain ⟨j, hj, hj'⟩ := (univ.erase i).exists_min_image x
      (card_pos.mp (by simp))
    have ne := (mem_erase.mp hj).1
    have size : ({i,j} : Finset (Fin 6)).card = 2 := by simp [ne.symm]
    have low (k) (hk : k ∈ ({i,j} : Finset (Fin 6))) : x k ≤ x j := by
      simp at hk
      rcases hk with rfl|rfl
      · exact hi _ (mem_univ _)
      · exact le_rfl
    have high (k) (hk : k ∉ ({i,j} : Finset (Fin 6))) : x j ≤ x k :=
      hj' k (mem_erase.mpr ⟨fun e => hk (by simp [e]), mem_univ _⟩)
    refine ⟨_, size, x j, mem_block.mpr ⟨low, ⟨j, by simp, rfl⟩, fun k hk => ?_⟩⟩
    exact lt_of_le_of_ne (high k hk) fun e => h ⟨_, size, x j, (x j).isLt,
      fun t ht => low t ht, ⟨j, by simp, rfl⟩, fun t ht => high t ht, k, hk, congrArg Fin.val e.symm⟩
  · rintro ⟨S, hs, v, hv⟩ ⟨T, ht, u, hu, l, ⟨i, hi, ei⟩, r, j, hj, ej⟩
    obtain ⟨rfl, e⟩ := unique_gap hs ht hv (w := ⟨u,hu⟩) (fun t h => l t h)
      ⟨i, hi, Fin.ext ei⟩ (fun t h => r t h)
    exact (ne_of_gt ((mem_block.mp hv).2.2 j hj)) ((Fin.ext ej : x j = ⟨u,hu⟩).trans e.symm)

private theorem count_block (hs : S.card = 2) (v : Fin (n+1)) :
    ((block S v).card : ℚ) = (2 * (v.val : ℚ) + 1) * ((n : ℚ) - v.val)^4 := by
  let box (A : Finset (Fin (n+1))) :=
    Fintype.piFinset (fun i : Fin 6 => if i ∈ S then A else Ioi v)
  have sub : box (Iio v) ⊆ box (Iic v) := by
    intro x hx
    simp only [box, Fintype.mem_piFinset] at hx ⊢
    intro i
    by_cases hi : i ∈ S
    · simpa [hi] using (show x i < v by simpa [hi] using hx i).le
    · simpa [hi] using hx i
  have size (A) : (box A).card = A.card ^ 2 * (n - v.val)^4 := by
    dsimp only [box]
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl S]
    rw [prod_congr (rfl : S = S) (g := fun _ => A.card) (fun i hi => by simp [hi]),
      prod_congr (rfl : Sᶜ = Sᶜ) (g := fun _ => n - v.val) (fun i hi => by
        simp [mem_compl.mp hi, Fin.card_Ioi])]
    simp [card_compl, hs]
  change (((box (Iic v) \ box (Iio v)).card : ℕ) : ℚ) = _
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), size, size,
    Fin.card_Iic, Fin.card_Iio]
  push_cast [Nat.cast_sub (Nat.le_of_lt_succ v.isLt)]
  ring

private theorem count (n : ℕ) :
    (a n : ℚ) + 15 * ∑ v : Fin (n+1), (2 * (v.val : ℚ) + 1) * ((n : ℚ) - v.val)^4 =
      ((n : ℚ) + 1)^6 := by
  classical
  let P := (univ : Finset (Fin 6)).powersetCard 2
  let J := P ×ˢ (univ : Finset (Fin (n+1)))
  let B := fun z : Finset (Fin 6) × Fin (n+1) => block z.1 z.2
  have eq : (univ.filter (fun x : Fin 6 → Fin (n+1) => ¬good x = true)) = J.biUnion B := by
    ext x
    simp only [mem_filter, mem_univ, true_and, bad]
    simp [J, P, B, mem_powersetCard]
  have dis : (J : Set _).PairwiseDisjoint B := by
    rintro ⟨S,v⟩ hS ⟨T,w⟩ hT ne
    simp [J, P, mem_powersetCard] at hS hT
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨l, e, r⟩ := mem_block.mp hy
    obtain ⟨rfl, rfl⟩ := unique_gap hS hT hx l e (fun i h => (r i h).le)
    exact ne rfl
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6 → Fin (n+1))))
    (fun x => good x = true)
  rw [eq, card_biUnion dis, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have q := congrArg (Nat.cast : ℕ → ℚ) h
  rw [Nat.cast_add, Nat.cast_sum, sum_product] at q
  have e : ∀ S ∈ P, ∀ v : Fin (n+1), ((block S v).card : ℚ) =
      (2 * (v.val : ℚ) + 1) * ((n : ℚ) - v.val)^4 :=
    fun S hS => count_block (mem_powersetCard.mp hS).2
  have cp : P.card = 15 := by
    simp only [P, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have z : (∑ S ∈ P, ∑ v : Fin (n+1), ((block S v).card : ℚ)) =
      15 * ∑ v : Fin (n+1), (2 * (v.val : ℚ) + 1) * ((n : ℚ) - v.val)^4 := by
    rw [sum_congr rfl (fun S hS => sum_congr rfl (fun v _ => e S hS v))]
    simp [cp]
  dsimp only [B] at q
  rw [z] at q
  simpa [a] using q

end

set_option maxHeartbeats 1000000 in
private theorem polynomial (n : ℕ) :
    (a n : ℚ) = 3 * (n:ℚ)^5 + 10 * (n:ℚ)^4 + 15 * (n:ℚ)^3 +
      27/2 * (n:ℚ)^2 + 13/2 * (n:ℚ) + 1 := by
  let D (t : ℚ) := (2 * (n:ℚ) + 1) * t*(t+1)*(2*t+1)*(3*t^2+3*t-1)/30 -
    t^2*(t+1)^2*(2*t^2+2*t-1)/6
  have h (m : ℕ) : ∑ i ∈ range m, (2 * (i:ℚ) + 1) * ((n:ℚ) - i)^4 =
      D n - D ((n:ℚ) - m) := by
    induction m with
    | zero => rw [sum_range_zero, Nat.cast_zero, sub_zero, sub_self]
    | succ m ih => rw [sum_range_succ, ih]; dsimp [D]; push_cast; ring
  have e := h (n+1)
  rw [← Fin.sum_univ_eq_sum_range] at e
  have eq := count n
  rw [e] at eq
  dsimp [D] at eq
  push_cast at eq
  linear_combination eq

private theorem a_rec (m : ℕ) : (a (m + 7) : ℚ) = 6 * a (m + 6) - 15 * a (m + 5) +
    20 * a (m + 4) - 15 * a (m + 3) + 6 * a (m + 2) - a (m + 1) := by
  simp only [polynomial]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (X ^ 6 - 6 * X ^ 5 + 15 * X ^ 4 - 20 * X ^ 3 + 15 * X ^ 2 - 6 * X + 1) = -X ^ 6 + 6 * X ^ 5 - X ^ 4 + 157 * X ^ 3 + 150 * X ^ 2 + 49 * X := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (PowerSeries.mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, map_neg, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X]
  by_cases h : n < 7
  · interval_cases n <;> norm_num [polynomial]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    simp [a_rec m]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a250082.main := by
  refine ⟨?_, ?_⟩
  · linear_combination gf
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact a_rec m
