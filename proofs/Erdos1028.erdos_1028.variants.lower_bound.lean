import FormalConjectures.ErdosProblems.«1028»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34f69d9876fcc6a82b0a5b63904e9734ea2af910/proofs/Erdos1028.erdos_1028.variants.lower_bound.lean (via LTS Wiki)
-- Source: https://erdosproblems.ai/wiki/library/discrepancy/erdos_1963_ramsey_es_van_der_waerden_tetelevel (Theorem II)

/-
For every vertex after the first five, choose three of the first five
sending edges of the same colour to it. Among the ten possible triples,
some triple is chosen at least three times when n ≥ 26. The sum of its
three signs is always odd and has magnitude three on these three vertices.

As in the previous proof, split the remaining vertices by sign and
compare induced sums with and without the triple. Taking the difference
cancels the unknown signed sum on the triple itself.
-/

open Filter Finset

private def s (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ X.filter (x < ·), f x y

theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.lower_bound := by
  refine eventually_atTop.2 ⟨26, fun n hn => ?_⟩
  have hne : {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)}.Nonempty :=
    ⟨(Icc 1 n).powerset.sup fun X => (Erdos1028.imbalance (fun _ _ => 1) X).toNat,
      fun _ _ => 1, fun _ _ => Or.inl rfl, fun X hX => (Int.self_le_toNat _).trans
        (Nat.cast_le.2 (le_sup (f := fun X => (Erdos1028.imbalance (fun _ _ => 1) X).toNat) (mem_powerset.2 hX)))⟩
  obtain ⟨f, hf, hm⟩ := Nat.sInf_mem hne
  let W := Icc 1 (5 : ℕ)
  let U := Icc 6 n
  have col (x : ℕ) : ∃ R ∈ W.powersetCard 3, |∑ y ∈ R, f y x| = 3 := by
    obtain ⟨z, hz, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := W) (t := {(1:ℤ), -1}) (f := fun y => f y x) (n := 2)
      (fun y _ => by simpa using hf y x) (by decide)
    obtain ⟨R, hR, hc⟩ := exists_subset_card_eq h
    refine ⟨R, mem_powersetCard.2 ⟨hR.trans (filter_subset ..), hc⟩, ?_⟩
    rw [sum_congr rfl fun y hy => (mem_filter.1 (hR hy)).2, sum_const, hc]
    simp at hz
    rcases hz with rfl | rfl <;> norm_num
  choose C hC hc using col
  obtain ⟨R, hR, hF⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := U) (n := 2) (fun x _ => hC x) (by
      rw [card_powersetCard, show W.card = 5 by decide, show Nat.choose 5 3 = 10 by decide]
      simp [U]; omega)
  obtain ⟨hRW, hr⟩ := mem_powersetCard.1 hR
  let e (x : ℕ) := ∑ r ∈ R, f r x
  have low : (n : ℤ) ≤ ∑ x ∈ U, |e x| := by
    have H (x : ℕ) (_ : x ∈ U) : (1:ℤ) + (if C x = R then 2 else 0) ≤ |e x| := by
      split
      · next h => simpa [e, h] using (hc x).ge
      · obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.1 hr
        simp only [e, he, sum_insert (by simp [hab, hac] : a ∉ ({b,c} : Finset ℕ)),
          sum_insert (by simp [hbc] : b ∉ ({c} : Finset ℕ)), sum_singleton]
        rw [abs_eq_max_neg]
        have := hf a x
        have := hf b x
        have := hf c x
        omega
    have hh := sum_le_sum H
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const] at hh
    simp [U] at hF hh ⊢
    omega
  have bnd (T : Finset ℕ) (hT : T ⊆ U) :
      |s f R + ∑ x ∈ T, e x| ≤ 2 * (Erdos1028.H n : ℤ) := by
    have hlt : ∀ a ∈ R, ∀ b ∈ T, a < b := fun a ha b hb =>
      lt_of_le_of_lt (mem_Icc.1 (hRW ha)).2 (mem_Icc.1 (hT hb)).1
    have hd : Disjoint R T := disjoint_left.2 fun x h g => (hlt x h x g).false
    have hu : s f (R ∪ T) = s f R + (∑ x ∈ T, e x) + s f T := by
      unfold e s
      rw [sum_union hd, sum_comm (s := T) (t := R), ← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro a ha
        rw [filter_union, filter_true_of_mem (hlt a ha), sum_union (hd.mono_left (filter_subset ..))]
      · apply sum_congr rfl
        intro b hb
        rw [filter_union, filter_false_of_mem (fun a ha => (hlt a ha b hb).not_gt), empty_union]
    have ht : T ⊆ Icc 1 n := hT.trans (Icc_subset_Icc (by decide) le_rfl)
    rw [← add_sub_cancel_right (s f R + ∑ x ∈ T, e x) (s f T), ← hu]
    refine (abs_sub ..).trans ?_
    rw [two_mul]
    exact add_le_add (hm _ (union_subset (hRW.trans (Icc_subset_Icc le_rfl (by omega))) ht)) (hm _ ht)
  have hsplit : ∑ x ∈ U, |e x| = ∑ x ∈ U.filter (0 < e ·), e x - ∑ x ∈ U.filter (¬ 0 < e ·), e x := by
    rw [← sum_filter_add_sum_filter_not U (0 < e ·), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x hx => abs_of_pos (mem_filter.1 hx).2
    · exact sum_congr rfl fun x hx => abs_of_nonpos (not_lt.1 (mem_filter.1 hx).2)
  have bp := abs_le.1 (bnd (U.filter (0 < e ·)) (filter_subset _ _))
  have bm := abs_le.1 (bnd (U.filter (¬ 0 < e ·)) (filter_subset _ _))
  have hnat : (n : ℝ) ≤ 4 * (Erdos1028.H n : ℝ) := by exact_mod_cast (by linarith : (n : ℤ) ≤ 4 * Erdos1028.H n)
  linarith
