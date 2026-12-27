import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1

open OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1
open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set

private def h2Cnt (s : List ℕ) (n : ℕ) : ℕ :=
  s.countP (fun a => decide (1 ≤ a ∧ a ≤ n / 2 ∧ n - a ∈ s))

private def h2BitsOk (q p t : ℕ) (s : List ℕ) : Bool :=
  (List.range' 1 t).all fun j =>
    decide (j ∈ s) == decide ((h2Cnt s j) % 2 = if j = q ∨ j = p then 0 else 1)

private lemma h2_card_eq (s : List ℕ) (hnd : s.Nodup) (n : ℕ) :
    (s.toFinset.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n - a ∈ s.toFinset)).card = h2Cnt s n := by
  unfold h2Cnt
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext a
  simp [List.mem_toFinset]

private lemma h2_exclude_third (q p t n : ℕ) (s : List ℕ)
    (hq : 1 ≤ q) (hqp : q < p)
    (hnd : decide s.Nodup = true)
    (hs : s.all (fun a => decide (0 < a ∧ a ≤ t)) = true)
    (hbits : h2BitsOk q p t s = true)
    (hn : n ≤ 2 * t)
    (h3 : 2 < h2Cnt s n + if n ∈ s then 1 else 0)
    (A : Set ℕ) (h0 : 0 ∈ A) (cap : ∀ m : ℕ, r A m ≤ 2)
    (hE : ∀ i : ℕ, 0 < i → (r A i = 1 ↔ i = q ∨ i = p)) : A.Finite := by
  have hnd' : s.Nodup := of_decide_eq_true hnd
  refine exclude (E := ({q, p} : Finset ℕ)) h0 cap ?_ (s := s.toFinset) ?_ ?_ (Or.inl ⟨n, hn, ?_⟩)
  · intro m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨by omega, (hE _ (by omega)).mpr (by simp)⟩
    · rintro ⟨hm, hr⟩; exact (hE m hm).mp hr
  · intro a ha
    have ha' : a ∈ s := List.mem_toFinset.mp ha
    exact of_decide_eq_true (List.all_eq_true.mp hs a ha')
  · intro j hj1 hjt
    have hj : j ∈ List.range' 1 t := List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩
    have hb := List.all_eq_true.mp hbits j hj
    have heq := beq_iff_eq.mp hb
    rw [h2_card_eq s hnd' j]
    have hmem : j ∈ s.toFinset ↔ j ∈ s := List.mem_toFinset
    have hEmem : j ∈ ({q, p} : Finset ℕ) ↔ j = q ∨ j = p := by simp
    simp only [hmem, hEmem]
    constructor
    · intro hjs
      have : decide (j ∈ s) = true := decide_eq_true hjs
      rw [this] at heq
      exact of_decide_eq_true heq.symm
    · intro hc
      have : decide ((h2Cnt s j) % 2 = if j = q ∨ j = p then 0 else 1) = true := decide_eq_true hc
      rw [this] at heq
      exact of_decide_eq_true heq
  · rw [h2_card_eq s hnd' n]
    have hmem : n ∈ s.toFinset ↔ n ∈ s := List.mem_toFinset
    simp only [hmem]
    exact h3

private lemma h2_exclude_gap (q p t : ℕ) (s : List ℕ)
    (hq : 1 ≤ q) (hqp : q < p)
    (hnd : decide s.Nodup = true)
    (hs : s.all (fun a => decide (0 < a ∧ a ≤ t)) = true)
    (hbits : h2BitsOk q p t s = true)
    (hpt : p ≤ t)
    (hgap : s.all (fun b => decide (2 * b ≤ t)) = true)
    (A : Set ℕ) (h0 : 0 ∈ A) (cap : ∀ m : ℕ, r A m ≤ 2)
    (hE : ∀ i : ℕ, 0 < i → (r A i = 1 ↔ i = q ∨ i = p)) : A.Finite := by
  have hnd' : s.Nodup := of_decide_eq_true hnd
  refine exclude (E := ({q, p} : Finset ℕ)) h0 cap ?_ (t := t) (s := s.toFinset) ?_ ?_ (Or.inr ⟨?_, ?_⟩)
  · intro m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨by omega, (hE _ (by omega)).mpr (by simp)⟩
    · rintro ⟨hm, hr⟩; exact (hE m hm).mp hr
  · intro a ha
    have ha' : a ∈ s := List.mem_toFinset.mp ha
    exact of_decide_eq_true (List.all_eq_true.mp hs a ha')
  · intro j hj1 hjt
    have hj : j ∈ List.range' 1 t := List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩
    have hb := List.all_eq_true.mp hbits j hj
    have heq := beq_iff_eq.mp hb
    rw [h2_card_eq s hnd' j]
    have hmem : j ∈ s.toFinset ↔ j ∈ s := List.mem_toFinset
    have hEmem : j ∈ ({q, p} : Finset ℕ) ↔ j = q ∨ j = p := by simp
    simp only [hmem, hEmem]
    constructor
    · intro hjs
      have : decide (j ∈ s) = true := decide_eq_true hjs
      rw [this] at heq
      exact of_decide_eq_true heq.symm
    · intro hc
      have : decide ((h2Cnt s j) % 2 = if j = q ∨ j = p then 0 else 1) = true := decide_eq_true hc
      rw [this] at heq
      exact of_decide_eq_true heq
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    omega
  · intro b hb
    exact of_decide_eq_true (List.all_eq_true.mp hgap b (List.mem_toFinset.mp hb))

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1.H2 := by
  intro q p hq hqp hp hcop A h0 cap hE
  have hcases : (q, p) ∈ ([(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 7), (2, 9), (3, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (7, 8), (7, 9), (8, 9)] : List (ℕ × ℕ)) := by
    have hq8 : q ≤ 8 := by omega
    interval_cases q <;> interval_cases p <;> simp_all [Nat.Coprime]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcases
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2_exclude_gap 1 2 2 [1] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 3 16 17 [1, 2, 4, 5, 7, 10, 15, 16] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 4 4 4 [1, 2, 3, 4] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 5 11 12 [1, 2, 3, 6, 7, 10, 11] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 6 6 6 [1, 2, 3, 5, 6] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 7 9 10 [1, 2, 3, 5, 8, 9] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 8 8 8 [1, 2, 3, 5, 7, 8] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 1 9 13 14 [1, 2, 3, 5, 7, 12, 13] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 2 3 11 13 [2, 3, 4, 5, 9, 10, 11] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 2 5 15 19 [2, 4, 5, 6, 7, 13, 14, 15] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 2 7 21 25 [2, 4, 6, 7, 9, 10, 15, 18, 21] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 2 9 14 20 [2, 4, 6, 9, 10, 11, 14] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 3 4 9 12 [3, 4, 6, 7, 8, 9] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 3 5 24 27 [3, 5, 6, 8, 9, 10, 17, 19, 23, 24] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 3 7 23 29 [3, 6, 7, 9, 10, 14, 15, 19, 23] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 3 8 21 24 [3, 6, 8, 9, 11, 15, 16, 20, 21] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 4 5 15 20 [4, 5, 8, 9, 10, 12, 15] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 4 7 21 28 [4, 7, 8, 11, 12, 14, 20, 21] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 4 9 28 36 [4, 8, 9, 12, 13, 18, 20, 25, 27, 28] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 5 6 25 30 [5, 6, 10, 11, 12, 15, 18, 25] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 5 7 29 39 [5, 7, 10, 12, 14, 15, 21, 25, 27, 29] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 5 8 31 41 [5, 8, 10, 13, 15, 16, 24, 25, 28, 31] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 5 9 33 43 [5, 9, 10, 14, 15, 18, 25, 27, 29, 33] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 6 7 32 44 [6, 7, 12, 13, 14, 18, 21, 30, 31, 32] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 7 8 37 51 [7, 8, 14, 15, 16, 21, 24, 35, 36, 37] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 7 9 39 53 [7, 9, 14, 16, 18, 21, 27, 35, 37, 39] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
  · exact h2_exclude_third 8 9 42 58 [8, 9, 16, 17, 18, 24, 27, 40, 41, 42] (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by decide) A h0 cap hE
