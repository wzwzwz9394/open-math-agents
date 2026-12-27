import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R2

-- Step Erdos1.erdos_1.variants.least_N_9.R2.H1.R2.H2
-- Credit: @damred

open Finset Erdos1

/- The 420 nearest integers to t/2 minimize the sum of squared doubled
   deviations.  Subtracting 420^2 makes it enough to compare the signs
   of the terms on either side of the cutoff. -/
private lemma e1_progression (b : ℤ) (n : ℕ) :
    3 * (∑ j ∈ range n, (2 * (j : ℤ) + b)^2) =
      2 * (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) +
        6 * b * (n : ℤ) * ((n : ℤ) - 1) + 3 * b^2 * (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

-- Normalize only the scalar formula, leaving the summand unchanged.
private lemma e1_numeric (S b : ℤ) (hb : b = -418 ∨ b = -419)
    (h : 3 * S =
      2 * ((420 : ℕ) : ℤ) * (((420 : ℕ) : ℤ) - 1) * (2 * ((420 : ℕ) : ℤ) - 1) +
        6 * b * ((420 : ℕ) : ℤ) * (((420 : ℕ) : ℤ) - 1) + 3 * b^2 * ((420 : ℕ) : ℤ)) :
    24695860 ≤ S := by
  rcases hb with e | e <;> rw [e] at h <;> norm_num at h <;> omega

private lemma e1_pack (P : Finset ℤ) (hp : P.card = 420) (t : ℤ) :
    24695860 ≤ ∑ x ∈ P, (2*x - t)^2 := by
  let c (j : ℕ) : ℤ := t / 2 + j - 209
  let I := (range 420).image c
  have ci : Function.Injective c := by
    intro i j e
    unfold c at e
    omega
  have hi : I.card = 420 := by
    rw [show I = (range 420).image c from rfl, card_image_of_injective _ ci, card_range]
  have mem (x : ℤ) : x ∈ I ↔ t / 2 - 209 ≤ x ∧ x ≤ t / 2 + 210 := by
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hj
      unfold c
      omega
    · intro h
      refine mem_image.mpr ⟨(x - t / 2 + 209).toNat, mem_range.mpr ?_, ?_⟩
      · omega
      · unfold c
        omega
  let f (x : ℤ) := (2*x - t)^2 - 420^2
  have inside (x : ℤ) (h : x ∈ I) : f x ≤ 0 := by
    have := (mem x).mp h
    have hp : 0 ≤ 420 + (2*x - t) := by omega
    have hm : 0 ≤ 420 - (2*x - t) := by omega
    unfold f
    nlinarith only [mul_nonneg hp hm]
  have outside (x : ℤ) (h : x ∉ I) : 0 ≤ f x := by
    rw [mem] at h
    have alt : 420 ≤ 2*x - t ∨ 2*x - t ≤ -420 := by omega
    unfold f
    rcases alt with a | a
    · nlinarith only [a, sq_nonneg (2*x - t - 420)]
    · nlinarith only [a, sq_nonneg (2*x - t + 420)]
  have l : ∑ x ∈ I, f x ≤ ∑ x ∈ I ∪ P, f x :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ hx => outside x hx)
  have r : ∑ x ∈ P, -f x ≤ ∑ x ∈ I ∪ P, -f x :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (by
      intro x hx h
      exact neg_nonneg.mpr (inside x ((mem_union.mp hx).resolve_right h)))
  rw [sum_neg_distrib, sum_neg_distrib, neg_le_neg_iff] at r
  have cmp := l.trans r
  simp only [f, sum_sub_distrib, sum_const, hi, hp, nsmul_eq_mul] at cmp
  have hnear : 24695860 ≤ ∑ x ∈ I, (2*x - t)^2 := by
    change 24695860 ≤ ∑ x ∈ (range 420).image c, (2*x - t)^2
    rw [sum_image ci.injOn]
    let b := 2 * (t / 2) - t - 418
    have eq (j : ℕ) : 2 * c j - t = 2 * (j : ℤ) + b := by unfold c b; ring
    simp_rw [eq]
    have h := e1_progression b 420
    have alt : b = -418 ∨ b = -419 := by unfold b; omega
    exact e1_numeric _ b alt h
  exact hnear.trans ((sub_le_sub_iff_right _).mp cmp)

private def e1_layers (A : Finset ℕ) :=
  A.powersetCard 3 ∪ A.powersetCard 4 ∪ A.powersetCard 5 ∪ A.powersetCard 6

private lemma e1_sub {A S : Finset ℕ} (h : S ∈ e1_layers A) : S ⊆ A := by
  simp only [e1_layers, mem_union, mem_powersetCard] at h
  rcases h with ((⟨a,_⟩ | ⟨a,_⟩) | ⟨a,_⟩) | ⟨a,_⟩ <;> exact a

private lemma e1_count {A : Finset ℕ} (ha : A.card = 9)
    (D : Finset ℕ) (hd : D ⊆ A) (hl : D.card ≤ 2) :
    ((e1_layers A).filter (D ⊆ ·)).card =
    (9 - D.card).choose (3 - D.card) + (9 - D.card).choose (4 - D.card) +
    (9 - D.card).choose (5 - D.card) + (9 - D.card).choose (6 - D.card) := by
  unfold e1_layers
  simp only [filter_union]
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · rw [card_filter_powersetCard_subset D A 3 hd (by omega),
        card_filter_powersetCard_subset D A 4 hd (by omega),
        card_filter_powersetCard_subset D A 5 hd (by omega),
        card_filter_powersetCard_subset D A 6 hd (by omega), ha]
  all_goals
    rw [disjoint_left]
    intro S h k
    simp only [mem_union, mem_filter, mem_powersetCard] at h k
    omega

private lemma e1_size {A : Finset ℕ} (ha : A.card = 9) :
    (e1_layers A).card = 420 := by
  have hc := e1_count ha ∅ (empty_subset _) (by simp)
  simp only [card_empty, empty_subset, filter_true] at hc
  exact hc.trans (by decide)

private def e1_sign (S : Finset ℕ) (a : ℕ) : ℤ :=
  if a ∈ S then (a : ℤ) else -(a : ℤ)

/- Each coordinate occurs 210 times. Each pair of distinct coordinates
   occurs 98 times, so its signed inner product has factor 420 - 840 + 392. -/
private lemma e1_cross {A : Finset ℕ} (ha : A.card = 9)
    (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
    (∑ S ∈ e1_layers A, e1_sign S x * e1_sign S y) =
      (if y = x then 448 * (x : ℤ)^2 else 0) - 28 * (x : ℤ) * y := by
  have single (a : ℕ) (hm : a ∈ A) :
      ((e1_layers A).filter ({a} ⊆ ·)).card = 210 := by
    have hc := e1_count ha {a} (singleton_subset_iff.mpr hm) (by simp)
    rw [card_singleton] at hc
    exact hc.trans (by decide)
  by_cases e : y = x
  · subst y
    have sq (S : Finset ℕ) : e1_sign S x * e1_sign S x = (x : ℤ)^2 := by
      unfold e1_sign
      split <;> ring
    rw [if_pos rfl]
    simp_rw [sq]
    rw [sum_const, e1_size ha, nsmul_eq_mul]
    norm_num
    <;> ring
  have pair : ((e1_layers A).filter ({x,y} ⊆ ·)).card = 98 := by
    have hc := e1_count ha {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [card_pair (Ne.symm e)])
    rw [card_pair (Ne.symm e)] at hc
    exact hc.trans (by decide)
  have f (S : Finset ℕ) :
      e1_sign S x * e1_sign S y =
      (if ({x,y} : Finset ℕ) ⊆ S then 4 * (x : ℤ) * y else 0) -
      (if ({x} : Finset ℕ) ⊆ S then 2 * (x : ℤ) * y else 0) -
      (if ({y} : Finset ℕ) ⊆ S then 2 * (x : ℤ) * y else 0) + (x : ℤ) * y := by
    by_cases h : x ∈ S <;> by_cases k : y ∈ S <;> simp [e1_sign, Finset.insert_subset_iff, h, k] <;> ring
  simp_rw [f]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← sum_filter, ← sum_filter, ← sum_filter, if_neg e]
  simp only [sum_const, pair, single x hx, single y hy, e1_size ha, nsmul_eq_mul]
  norm_num
  <;> ring

private lemma e1_moment {A : Finset ℕ} (ha : A.card = 9) :
    (∑ S ∈ e1_layers A, (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ))^2) =
    448 * (∑ a ∈ A, (a : ℤ)^2) - 28 * ((A.sum id : ℕ) : ℤ)^2 := by
  have sign (S : Finset ℕ) (hs : S ∈ e1_layers A) :
      2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ) = ∑ a ∈ A, e1_sign S a := by
    have eg (a : ℕ) : e1_sign S a = 2 * (if a ∈ S then (a : ℤ) else 0) - a := by
      unfold e1_sign
      split <;> ring
    have uf : A.filter (· ∈ S) = S := by
      ext a
      rw [mem_filter, and_iff_right_of_imp (fun h => e1_sub hs h)]
    simp_rw [eg]
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter, uf]
    simp
  calc
    _ = ∑ S ∈ e1_layers A, ∑ x ∈ A, ∑ y ∈ A, e1_sign S x * e1_sign S y := by
          refine sum_congr rfl ?_
          intro S hs
          rw [sign S hs, sq, sum_mul]
          simp_rw [mul_sum]
    _ = ∑ x ∈ A, (448 * (x : ℤ)^2 - 28 * (x : ℤ) * ((A.sum id : ℕ) : ℤ)) := by
          rw [sum_comm]
          refine sum_congr rfl ?_
          intro x hx
          rw [sum_comm]
          calc
            _ = ∑ y ∈ A, ((if y = x then 448 * (x : ℤ)^2 else 0) - 28 * (x : ℤ) * y) :=
              sum_congr rfl (fun y hy => e1_cross ha x hx y hy)
            _ = _ := by
              rw [sum_sub_distrib, ← mul_sum]
              simp [hx]
    _ = _ := by
          rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
          simp [sq, mul_assoc]

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R2.H2 := by
  intro A h ha
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (e1_layers A : Set (Finset ℕ)) := by
    intro S hs T ht e
    have eq : S.sum id = T.sum id := Int.ofNat_injective e
    exact congrArg Subtype.val
      (@h.2 ⟨S, mem_powerset.mpr (e1_sub hs)⟩ ⟨T, mem_powerset.mpr (e1_sub ht)⟩ eq)
  have hp := e1_pack ((e1_layers A).image (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)))
    ((card_image_of_injOn inj).trans (e1_size ha)) ((A.sum id : ℕ) : ℤ)
  rw [sum_image inj, e1_moment ha] at hp
  have goal : 881995 + ((A.sum id : ℕ) : ℤ)^2 ≤ 16 * ∑ a ∈ A, (a : ℤ)^2 := by
    linarith only [hp]
  exact_mod_cast goal
