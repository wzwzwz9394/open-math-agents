import OMAStatements.S_oeis_a228464

namespace OMA.S_oeis_a228464

open PowerSeries



/-- The largest array whose maxima of three adjacent elements are at most Y: entry j is the
minimum of the Y i over the windows i that contain j. -/
def XS {n : ℕ} (Y : Fin 7 → Fin n) : Fin 9 → Fin n := ![Y 0, min (Y 0) (Y 1), min (Y 0) (min (Y 1) (Y 2)), min (Y 1) (min (Y 2) (Y 3)), min (Y 2) (min (Y 3) (Y 4)), min (Y 3) (min (Y 4) (Y 5)), min (Y 4) (min (Y 5) (Y 6)), min (Y 5) (Y 6), Y 6]

/-- y is a maxima array: each y i is at most every y a over the windows a containing one of the
positions i, i+1, i+2 (written out; the conditions for i = 0 and i = 6 always hold). -/
def good (y : Fin 7 → ℕ) : Prop :=
  (y 1 ≤ y 0 ∨ (y 1 ≤ y 2 ∧ y 1 ≤ y 3)) ∧
    ((y 2 ≤ y 0 ∧ y 2 ≤ y 1) ∨ (y 2 ≤ y 1 ∧ y 2 ≤ y 3) ∨ (y 2 ≤ y 3 ∧ y 2 ≤ y 4)) ∧
    ((y 3 ≤ y 1 ∧ y 3 ≤ y 2) ∨ (y 3 ≤ y 2 ∧ y 3 ≤ y 4) ∨ (y 3 ≤ y 4 ∧ y 3 ≤ y 5)) ∧
    ((y 4 ≤ y 2 ∧ y 4 ≤ y 3) ∨ (y 4 ≤ y 3 ∧ y 4 ≤ y 5) ∨ (y 4 ≤ y 5 ∧ y 4 ≤ y 6)) ∧
    ((y 5 ≤ y 3 ∧ y 5 ≤ y 4) ∨ y 5 ≤ y 6)

instance : DecidablePred good := fun x => by unfold good; infer_instance

/-- The count of the arrays with property `good`. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun y : Fin 7 → Fin (n + 1) => good (fun i => (y i : ℕ)))).card

set_option maxHeartbeats 1800000 in
lemma mem_iff {n : ℕ} (y : Fin 7 → Fin (n + 1)) :
    (∃ x : Fin 9 → Fin (n + 1), maxima x = y) ↔ good (fun i => (y i : ℕ)) := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [good,maxima]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num <;> omega
  · intro hg
    refine ⟨XS y,?_⟩
    funext i
    apply Fin.ext
    simp only [good] at hg
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [maxima,XS] <;>
      simp only [le_antisymm_iff,max_le_iff,le_min_iff,min_le_iff,le_max_iff] <;> omega

lemma a_eq_b : a = b := by
  funext n
  unfold a b
  rw [Finset.filter_congr (fun y _ => mem_iff y)]

section Patterns

variable {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]

/-- The number of surjective patterns g : Fin k → Fin j with the property. -/
def pc (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : Fin k → Fin j => Function.Surjective g ∧ P (fun i => (g i : ℕ)))).card

variable {P}

/-- The arrays with image S correspond to the surjective patterns onto Fin S.card. -/
theorem fiber_card (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i)))
    {n : ℕ} (S : Finset (Fin (n + 1))) :
    ((Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).filter
      (fun x => Finset.univ.image x = S)).card = pc P S.card := by
  symm
  unfold pc
  apply Finset.card_bij (fun g _ => fun i => S.orderEmbOfFin rfl (g i))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨hs, hp⟩ := hg
    refine ⟨?_, ?_⟩
    · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
        (Fin.valOrderEmb S.card) g
      simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply] at h
      exact h.2 hp
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (g i)
      · intro hy
        have hy' : y ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hy
        obtain ⟨j, hj⟩ := hy'
        obtain ⟨i, hi⟩ := hs j
        exact ⟨i, by rw [hi, hj]⟩
  · intro g₁ _ g₂ _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hp, himg⟩ := hx
    have hmem : ∀ i, x i ∈ S := fun i => by
      rw [← himg]
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hx_eq : ∀ i, S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = x i := by
      intro i
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro j
        have hj : S.orderEmbOfFin rfl j ∈ Finset.univ.image x := by
          rw [himg]
          exact Finset.orderEmbOfFin_mem S rfl j
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := hj
        refine ⟨i, ?_⟩
        apply (S.orderEmbOfFin rfl).injective
        show S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = S.orderEmbOfFin rfl j
        rw [hx_eq]
        exact hi
      · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
          (Fin.valOrderEmb S.card) (fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩)
        simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply, hx_eq] at h
        exact h.1 hp
    · funext i
      exact hx_eq i

/-- The count of arrays as a sum over pattern sizes. -/
theorem count_eq (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i))) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).card =
      ∑ j ∈ Finset.range (k + 1), (n + 1).choose j * pc P j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin k → Fin (n + 1) => Finset.univ.image x)
    (t := Finset.univ) (by intro x _; simp)]
  refine (Finset.sum_congr rfl (fun S _ => fiber_card hP S)).trans ?_
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := pc P)]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hz : ∀ j, k < j → pc P j = 0 := by
    intro j hj
    unfold pc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨hs, -⟩
    have := Fintype.card_le_of_surjective g hs
    simp only [Fintype.card_fin] at this
    omega
  have e1 : ∑ m ∈ Finset.range (n + 1 + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have e2 : ∑ m ∈ Finset.range (k + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [hz m (by omega), mul_zero]
  rw [e1, e2]

end Patterns

lemma hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin 7 → Fin m),
    good (fun i => e₁ (g i)) ↔ good (fun i => e₂ (g i)) := by
  intro m e₁ e₂ g
  simp only [good, OrderEmbedding.le_iff_le]

lemma expand (n : ℕ) :
    b n = ∑ j ∈ Finset.range 8, (n+1).choose j * pc good j := count_eq hP n

def W5 (a b c d e : ℕ) : Bool :=
  (decide (c ≤ a) && decide (c ≤ b)) || (decide (c ≤ b) && decide (c ≤ d)) ||
    (decide (c ≤ d) && decide (c ≤ e))

/-- The test of `good` on the first four entries (center b). -/
def S5 (a b c d : ℕ) : Bool := decide (b ≤ a) || (decide (b ≤ c) && decide (b ≤ d))

/-- The test of `good` on the last four entries (center c). -/
def E5 (a b c d : ℕ) : Bool := (decide (c ≤ a) && decide (c ≤ b)) || decide (c ≤ d)

def D (N : ℕ) : ℕ → Fin N → Fin N → Fin N → Fin N → ℕ
  | 0,a,b,c,d => if E5 a b c d then 1 else 0
  | n+1,a,b,c,d => ∑ v : Fin N, if W5 a b c d v then D N n b c d v else 0

def T (N : ℕ) : ℕ :=
  ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
    if S5 a b c d then D N 3 a b c d else 0

set_option maxHeartbeats 1500000 in
lemma countT (n : ℕ) : b n = T (n+1) := by
  have r (P : Prop) [Decidable P] (f : Fin (n+1) → ℕ) :
      (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
    by_cases h : P <;> simp [h]
  rw [b,Finset.card_filter,T]
  simp only [D,r]
  iterate 7
    rw [← (Fin.consEquiv fun _ => Fin (n+1)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Fintype.sum_unique]
  simp [good,Fin.consEquiv,S5,W5,E5,← ite_and,or_assoc]
  rfl

private def bt : Fin 7 → ℕ := ![1, 44, 383, 1821, 6254, 17487, 42386]

lemma bv (k : Fin 7) : b k = bt k := by
  rw [countT]
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 950000 in
lemma samples (p : ℕ → ℕ) (p0 : p 0 = 0) (u : ℕ → ℕ)
    (exp : ∀ n : ℕ, u n = ∑ j ∈ Finset.range 8, (n+1).choose j * p j)
    (h : ∀ k : Fin 7, u k = bt k) :
    u 1 = 44 ∧ u 2 = 383 ∧ u 3 = 1821 ∧ u 4 = 6254 ∧ u 5 = 17487 ∧ u 6 = 42386 ∧ u 7 = 92430 ∧ u 8 = 185727 := by
  have h0 : u 0 = 1 := h 0
  have h1 : u 1 = 44 := h 1
  have h2 : u 2 = 383 := h 2
  have h3 : u 3 = 1821 := h 3
  have h4 : u 4 = 6254 := h 4
  have h5 : u 5 = 17487 := h 5
  have h6 : u 6 = 42386 := h 6
  simp only [exp,Finset.sum_range_succ,Finset.sum_range_zero] at h0 h1 h2 h3 h4 h5 h6 ⊢
  norm_num [Nat.choose] at h0 h1 h2 h3 h4 h5 h6 ⊢
  omega

lemma values : a 1 = 44 ∧ a 2 = 383 ∧ a 3 = 1821 ∧ a 4 = 6254 ∧ a 5 = 17487 ∧ a 6 = 42386 ∧ a 7 = 92430 ∧ a 8 = 185727 := by
  rw [a_eq_b]
  exact samples (pc good) (by decide +kernel) b expand bv

set_option maxHeartbeats 2200000 in
theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨q,rfl⟩ : ∃ q, n=q+9 := ⟨n-9,by omega⟩
  rw [a_eq_b]
  simp only [Nat.reduceSubDiff,expand,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
    X * (44 + 31 * X - 11 * X ^ 2 - 54 * X ^ 3 + 75 * X ^ 4 - 28 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8⟩ := values
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [v1,v2,v3,v4,v5,v6,v7,v8,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_mul_C,coeff_X,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  have h := recurrence (m+9) (by omega)
  simp only [Nat.reduceSubDiff] at h
  linear_combination h

end OMA.S_oeis_a228464

theorem OMA.solution : type_of% @OMA.S_oeis_a228464.main :=
  ⟨OMA.S_oeis_a228464.recurrence, OMA.S_oeis_a228464.gf⟩
