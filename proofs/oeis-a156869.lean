import OMAStatements.S_oeis_a156869

open Nat Finset Multiset Function Set
open OMA.S_oeis_a156869

private def egyptSolutions (n : ℕ) (q : ℚ) : Set (Multiset ℕ) :=
  {s | s.card = n ∧ (∀ x ∈ s, 0 < x) ∧ (s.map (fun x : ℕ => (1 : ℚ) / x)).sum = q}

/-- A solution of length `n+1` has a least denominator at most `(n+1)/q`.
Removing it leaves one of finitely many shorter solution sets. -/
private lemma egypt_rat_finite (n : ℕ) (q : ℚ) : (egyptSolutions n q).Finite := by
  classical
  induction n generalizing q with
  | zero =>
    refine (finite_singleton (0 : Multiset ℕ)).subset ?_
    intro s hs
    exact card_eq_zero.mp hs.1
  | succ n ih =>
    let sizes := Finset.range (⌊((n + 1 : ℕ) : ℚ) / q⌋₊ + 1)
    let extend (d : ℕ) := Multiset.cons d '' egyptSolutions n (q - 1 / d)
    have hf : (⋃ d ∈ (sizes : Set ℕ), extend d).Finite :=
      sizes.finite_toSet.biUnion fun d _ => (ih (q - 1 / d)).image (Multiset.cons d)
    refine hf.subset ?_
    rintro s ⟨hcard, hpos, hsum⟩
    obtain ⟨d, hd, hmin⟩ := exists_min_image id
      (card_pos.mp (show 0 < s.card by omega))
    have hdpos : (0 : ℚ) < d := by exact_mod_cast hpos d hd
    have hbound := (s.map (fun x : ℕ => (1 : ℚ) / x)).sum_le_card_nsmul (1 / d) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact one_div_le_one_div_of_le hdpos (by exact_mod_cast hmin x hx))
    simp only [hsum, Multiset.card_map, hcard, nsmul_eq_mul, mul_one_div] at hbound
    obtain ⟨t, rfl⟩ := exists_cons_of_mem hd
    simp only [Multiset.map_cons, Multiset.sum_cons] at hsum
    have hnonneg : 0 ≤ (t.map (fun x : ℕ => (1 : ℚ) / x)).sum := by
      apply Multiset.sum_nonneg
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_map.mp hy
      positivity
    have hq : 0 < q := by linarith [one_div_pos.mpr hdpos]
    have hsize : d ∈ sizes := by
      apply Finset.mem_range.mpr
      apply lt_succ_of_le
      apply le_floor
      apply (le_div_iff₀ hq).mpr
      simpa [mul_comm] using (le_div_iff₀ hdpos).mp hbound
    refine mem_iUnion₂.mpr ⟨d, hsize, t, ?_, rfl⟩
    refine ⟨by simpa using hcard, fun x hx => hpos x (mem_cons_of_mem hx), ?_⟩
    linarith

private lemma egypt_ones {n m : ℕ} {s : Multiset ℕ}
    (hs : s ∈ seqs (2*n+m) (n+m)) : m ≤ s.count 1 := by
  obtain ⟨hcard, hpos, hsum⟩ := hs
  let t := s.filter (fun x => x ≠ 1)
  have split : replicate (s.count 1) 1 + t = s := by
    simpa only [t, Multiset.filter_eq'] using s.filter_add_not (· = 1)
  have bound := (t.map (fun x : ℕ => (1 : ℚ) / x)).sum_le_card_nsmul (1 / 2) (by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨hxS, hx1⟩ := mem_filter.mp hx
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 2 ≤ x by have := hpos x hxS; omega))
  rw [← split, card_add, card_replicate] at hcard
  rw [← split, Multiset.map_add, sum_add, map_replicate, sum_replicate] at hsum
  simp only [nsmul_eq_mul, cast_one, div_one, mul_one, Multiset.card_map] at bound hsum
  have hcardQ := congrArg (fun k : ℕ => (k : ℚ)) hcard
  push_cast at hcardQ hsum
  exact_mod_cast (show (m : ℚ) ≤ s.count 1 by linarith)

private lemma egypt_add_iff (a b r : ℕ) (s : Multiset ℕ) :
    s + replicate r 1 ∈ seqs (a+r) (b+r) ↔ s ∈ seqs a b := by
  simp [seqs, mem_add, mem_replicate, or_imp, forall_and,
    map_add, map_replicate, sum_replicate, nsmul_eq_mul]

private lemma egypt_positive
    (n m : ℕ) : T (2*n+m) (n+m) = T (2*n) n := by
  let f (s : Multiset ℕ) := s + replicate m 1
  have image_eq : f '' seqs (2*n) n = seqs (2*n+m) (n+m) := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (egypt_add_iff _ _ _ _).mpr ht
    · intro hs
      have le : replicate m 1 ≤ s := le_count_iff_replicate_le.mp (egypt_ones hs)
      let t := s - replicate m 1
      have he : f t = s := tsub_add_cancel_of_le le
      refine ⟨t, (egypt_add_iff (2*n) n m t).mp ?_, he⟩
      change f t ∈ _
      rwa [he]
  unfold T
  rw [← image_eq]
  exact ncard_image_of_injective _ (fun _ _ h => add_right_cancel h)

private lemma egypt_negative (n r : ℕ)
    (hr : 1 ≤ r) (hrn : r < n) : T (2*n-r) (n-r) ≠ T (2*n) n := by
  let append (s : Multiset ℕ) := s + replicate r 1
  let twos := replicate (2*n) 2
  have member : twos ∈ seqs (2*n) n := by
    refine ⟨card_replicate .., ?_, ?_⟩
    · intro x hx
      have : x = 2 := eq_of_mem_replicate hx
      omega
    · simp [twos, map_replicate, sum_replicate, nsmul_eq_mul]
      ring
  have strict : append '' seqs (2*n-r) (n-r) ⊂ seqs (2*n) n := by
    constructor
    · rintro _ ⟨s, hs, rfl⟩
      simpa [append, Nat.sub_add_cancel (show r ≤ 2*n by omega), Nat.sub_add_cancel hrn.le] using
        (egypt_add_iff _ _ r s).mpr hs
    · intro cover
      obtain ⟨s, _, heq⟩ := cover member
      have hone : 1 ∈ append s := mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by omega,rfl⟩))
      rw [heq] at hone
      have : (1 : ℕ) = 2 := eq_of_mem_replicate hone
      omega
  have smaller := ncard_lt_ncard strict (egypt_rat_finite (2*n) n)
  rw [ncard_image_of_injective _ (fun _ _ h => add_right_cancel h)] at smaller
  exact smaller.ne

theorem OMA.solution : type_of% @OMA.S_oeis_a156869.main := by
  intro n _
  exact ⟨egypt_positive n, egypt_negative n⟩
