import OMAReductions.R_oeis_a065026_R1

-- Reduction oeis-a065026.R1.H1.R2 of step oeis-a065026.R1.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A065026
/-!
# A square-root sieve for the even gap in A065026

Erasing 1 halves the number of subsets needed for products. Each
singleton contributes to both images. This gives the unconditional bound
a(m+2) + m + 1 ≤ 3·2^m and a strict bound for the square of every prefix
product. A representation of D would then require a divisor above √D or
two compatible divisors beyond an explicit index cutoff.

The list and index selection arguments reuse my work in #373193 and
#373306. The two tests here concern divisibility alone. Neither requires
the recurrence, a bound on successive ratios, or a separate finite prefix.
-/

namespace OMA.R_oeis_a065026_R1_H1_R2

open OMA.S_oeis_a065026 Finset

/-- No earlier term is a divisor in the range above the square root. -/
def H1 : Prop :=
  ∀ n : ℕ, 17 < n → Even n →
    let D := a (n-1) + 2 * a (n-4)
    ∀ j : ℕ, 2 ≤ j → j < n → a j ∣ D → a j ^ 2 ≤ D

/-- Two indices beyond the cutoff cannot contribute simultaneously. -/
def H2 : Prop :=
  ∀ n : ℕ, 17 < n → Even n →
    let D := a (n-1) + 2 * a (n-4)
    ∀ i j : ℕ, 2 ≤ i → i < j → j < n → a i * a j ∣ D →
      (9 * 2 ^ (i-2)) ^ (i-1) ≤ D

theorem append (m : ℕ) : terms (m+1) = terms m ++ [a (m+1)] := by
  cases m with
  | zero => simp [a,terms]
  | succ k => simp [a,terms]

lemma unit_mem (m : ℕ) : 1 ∈ (terms (m+1)).toFinset := by
  induction m with
  | zero => simp [terms]
  | succ m ih =>
    rw [append]
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp ih))

theorem greedy (s : Finset ℕ) (h1 : 1 ∈ s) :
    let U := {m : ℕ | 0 < m ∧ ¬ Reachable s m}
    0 < sInf U ∧ ¬ Reachable s (sInf U) ∧ sInf U + s.card ≤ 3 * 2^(s.card-1) := by
  intro U
  let S := s.powerset.image (fun t => ∑ x ∈ t, x)
  let P := s.powerset.image (fun t => ∏ x ∈ t, x)
  have incl {x : ℕ} (h : Reachable s x) : x ∈ S ∪ P := by
    obtain ⟨t,sub,_,hs|hp⟩ := h
    · exact mem_union_left _ (mem_image.mpr ⟨t,mem_powerset.mpr sub,hs⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨t,mem_powerset.mpr sub,hp⟩)
  have z : 0 ∈ S ∪ P :=
    mem_union_left _ (mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),sum_empty⟩)
  have ex : U.Nonempty := by
    let b := (S ∪ P).max' ⟨0,z⟩
    exact ⟨b+1, Nat.succ_pos _, fun h =>
      (Nat.not_succ_le_self b) (le_max' _ _ (incl h))⟩
  obtain ⟨pos,miss⟩ := Nat.sInf_mem ex
  refine ⟨pos,miss,?_⟩
  have sub : range (sInf U) ⊆ S ∪ P := by
    intro x hx
    by_cases h : x = 0
    · exact h.symm ▸ z
    apply incl
    by_contra bad
    exact (mem_range.mp hx).not_ge (Nat.sInf_le (show x ∈ U from ⟨by omega,bad⟩))
  have hs : S.card ≤ 2^s.card := card_image_le.trans_eq (card_powerset s)
  have hp : P.card ≤ 2^(s.card-1) := by
    let P' := (s.erase 1).powerset.image (fun t => ∏ x ∈ t, x)
    have inc : P ⊆ P' := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨t.erase 1,mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp ht)),?_⟩
      by_cases hit : 1 ∈ t
      · simpa using (prod_erase_mul t (fun x => x) hit)
      · rw [erase_eq_of_notMem hit]
    refine (card_le_card inc).trans (card_image_le.trans ?_)
    rw [card_powerset,card_erase_of_mem h1]
  have inter : s ⊆ S ∩ P := by
    intro x hx
    have h : {x} ∈ s.powerset := mem_powerset.mpr (singleton_subset_iff.mpr hx)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,h,by simp⟩,mem_image.mpr ⟨_,h,by simp⟩⟩
  have le := card_le_card sub
  rw [card_range] at le
  have pos := card_pos.mpr (show s.Nonempty from ⟨1,h1⟩)
  rw [show 2^s.card = 2^(s.card-1) * 2 by
    rw [← pow_succ,Nat.sub_add_cancel pos]] at hs
  have both := card_union_add_card_inter S P
  have ov := card_le_card inter
  omega

theorem gap (m : ℕ) :
    0 < a (m+2) ∧ ¬ Reachable (terms (m+1)).toFinset (a (m+2)) := by
  have h := greedy _ (unit_mem m)
  simpa [a,terms] using And.intro h.1 h.2.1

lemma card_terms (m : ℕ) : (terms (m+1)).toFinset.card = m+1 := by
  induction m with
  | zero => simp [terms]
  | succ m ih =>
    have fresh : a (m+2) ∉ (terms (m+1)).toFinset := by
      intro h
      exact (gap m).2 ⟨{_}, singleton_subset_iff.mpr h, singleton_nonempty _, Or.inl (by simp)⟩
    rw [append, List.toFinset_append]
    simp [fresh,ih]

theorem upper (m : ℕ) : a (m+2) + (m+1) ≤ 3 * 2^m := by
  have h := (greedy _ (unit_mem m)).2.2
  rw [card_terms, Nat.add_sub_cancel] at h
  simpa [a,terms] using h

theorem pos (m : ℕ) (h : 0 < m) : 0 < a m := by
  match m with
  | 0 => omega
  | 1 => exact Nat.zero_lt_one
  | k+2 => exact (gap k).1

theorem drop_last (m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms (m+1)).toFinset) :
    t.erase (a (m+1)) ⊆ (terms m).toFinset := by
  intro x hx
  obtain ⟨ne, mem⟩ := mem_erase.mp hx
  have h := ht mem
  rw [append] at h
  simpa [ne] using h

theorem all_terms (m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms m).toFinset) :
    (∏ x ∈ t, x) ≤ ∏ k ∈ range m, a (k+1) := by
  induction m generalizing t with
  | zero =>
    have h : t = ∅ := by simpa [terms] using ht
    simp [h]
  | succ m ih =>
    have prev := ih _ (drop_last m t ht)
    rw [prod_range_succ]
    by_cases last : a (m+1) ∈ t
    · rw [← prod_erase_mul t (fun x => x) last]
      exact Nat.mul_le_mul_right _ prev
    · rw [erase_eq_of_notMem last] at prev
      exact prev.trans (Nat.le_mul_of_pos_right _ (pos _ (by omega)))

/-- Pick the last selected index and shorten the list for the next pick. -/
theorem pick (m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms m).toFinset)
    (big : 1 < ∏ x ∈ t, x) :
    ∃ j, 2 ≤ j ∧ j ≤ m ∧ a j ∈ t ∧ t ⊆ (terms j).toFinset ∧
      t.erase (a j) ⊆ (terms (j-1)).toFinset := by
  induction m with
  | zero => simpa using big.trans_le (all_terms 0 t ht)
  | succ m ih =>
    have sub := drop_last m t ht
    by_cases last : a (m+1) ∈ t
    · have hm : m ≠ 0 := by
        rintro rfl
        have bad := big.trans_le (all_terms 1 t ht)
        simp [a, terms] at bad
      exact ⟨m+1, by omega, le_rfl, last, ht, sub⟩
    · rw [erase_eq_of_notMem last] at sub
      obtain ⟨j, hj, le, rem⟩ := ih sub
      exact ⟨j, hj, by omega, rem⟩

/-- Pair the squared factors at opposite ends of the index range. -/
theorem prefix_sq (i : ℕ) (hi : 2 ≤ i) :
    (∏ k ∈ range i, a (k+1))^2 < (9 * 2 ^ (i-2)) ^ (i-1) := by
  obtain ⟨m,rfl⟩ : ∃ m, i = m+2 := ⟨i-2,by omega⟩
  have le (k : ℕ) : a (k+2) < 3 * 2^k := by have := upper k; omega
  have lt : (∏ k ∈ range (m+1), a (k+2) * a (m-k+2)) <
      ∏ _k ∈ range (m+1), 9 * 2^m := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro k _
      exact Nat.mul_pos (pos _ (by omega)) (pos _ (by omega))
    · intro k hk
      have km : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      calc
        _ < 3 * 2^k * (3 * 2^(m-k)) := Nat.mul_lt_mul_of_lt_of_lt (le _) (le _)
        _ = 9 * 2^m := by
          rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le km]
          rfl
    · exact nonempty_range_iff.mpr (by omega)
  rw [prod_mul_distrib] at lt
  have flip : (∏ k ∈ range (m+1), a (m-k+2)) = ∏ k ∈ range (m+1), a (k+2) :=
    prod_range_reflect (fun k => a (k+2)) (m+1)
  rw [flip,← sq,prod_const,card_range] at lt
  rw [prod_range_succ' (fun k => a (k+1)) (m+1)]
  rw [show a 1 = 1 by rfl,mul_one,show m+2-1 = m+1 by omega,Nat.add_sub_cancel]
  exact lt

theorem main : H1 → H2 → OMA.R_oeis_a065026_R1.H1 := by
  intro h test n hn even t ht _ eq
  let D := a (n-1) + 2 * a (n-4)
  change (∏ x ∈ t, x) = D at eq
  have big : 1 < D := by
    have hp := pos (n-4) (by omega)
    unfold D
    omega
  obtain ⟨j, hj2, hj, mem, _, sub⟩ := pick _ t ht (eq.symm ▸ big)
  let u := t.erase (a j)
  have fac : (∏ x ∈ u, x) * a j = D := (prod_erase_mul t (fun x => x) mem).trans eq
  have small : a j ^ 2 ≤ D := h n hn even j hj2 (by omega) (by
    change a j ∣ D
    rw [← fac]
    exact dvd_mul_left _ _)
  have rem : 1 < ∏ x ∈ u, x := by
    by_contra! le
    have b := Nat.mul_le_mul_right (a j) le
    rw [fac,one_mul] at b
    nlinarith
  obtain ⟨i, hi, ij, mi, su, _⟩ := pick (j-1) u sub rem
  have dvd : a i * a j ∣ D := by
    rw [← fac]
    exact mul_dvd_mul_right (dvd_prod_of_mem (fun x : ℕ => x) mi) _
  have cap : (9 * 2 ^ (i-2)) ^ (i-1) ≤ D := test n hn even i j hi (by omega) (by omega) dvd
  have lt := (Nat.pow_le_pow_left (all_terms i u su) 2).trans_lt ((prefix_sq i hi).trans_le cap)
  have bad : (∏ x ∈ u, x)^2 * (a j)^2 < D * D :=
    (Nat.mul_le_mul_left _ small).trans_lt (Nat.mul_lt_mul_of_pos_right lt (by omega))
  rw [← mul_pow,fac,sq] at bad
  exact (lt_irrefl _ bad)

end OMA.R_oeis_a065026_R1_H1_R2
