import OMAReductions.R_oeis_a055180_R1_H2_R2_H1_R1

-- Step oeis-a055180.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a055180.R1.H2.R2.H1.R1
-- Credit: @amp2600
-- H2 := ∀ k b : ℕ, ∃ t ≥ b, (stage (t+k)).count 1 ≤ 2 * (stage t).count 1

open Finset OMA.S_oeis_a055180

private lemma distinctWords (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons y ys =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinctWords _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma segLen (xs : List ℕ) : (nextSegment xs).length = 2 * xs.toFinset.card := by
  have h : xs.eraseDups.toFinset = xs.toFinset := by ext; simp
  have aux (ys : List ℕ) : (ys.flatMap (fun x => [x, xs.count x])).length = 2 * ys.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  rw [nextSegment, aux, ← h, List.toFinset_card_of_nodup (distinctWords _)]

private lemma labels (xs : List ℕ) (a : ℕ) (ha : 0 < a) (hx : xs.length ≤ 4*a^4) :
    (xs ++ nextSegment xs).toFinset.card ≤ xs.toFinset.card + 5*a^2 := by
  let s := xs.toFinset.filter (fun x => a^2 ≤ xs.count x)
  have tot : ∑ x ∈ xs.toFinset, xs.count x = xs.length := by
    simp
  have hs : s.card ≤ 4*a^2 := by
    refine Nat.le_of_mul_le_mul_right (c := a^2) ?_ (Nat.pow_pos ha)
    calc
      s.card * a^2 = ∑ _x ∈ s, a^2 := by simp
      _ ≤ ∑ x ∈ s, xs.count x := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ x ∈ xs.toFinset, xs.count x := sum_le_sum_of_subset (filter_subset _ _)
      _ = xs.length := tot
      _ ≤ 4*a^4 := hx
      _ = 4*a^2*a^2 := by ring
  have sub : (xs ++ nextSegment xs).toFinset ⊆ xs.toFinset ∪ (range (a^2) ∪ s.image (fun x => xs.count x)) := by
    intro y hy
    rcases List.mem_append.mp (List.mem_toFinset.mp hy) with hy|hy
    · exact mem_union_left _ (List.mem_toFinset.mpr hy)
    obtain ⟨x, h, hp⟩ := List.mem_flatMap.mp hy
    have h' := List.mem_toFinset.mpr (List.mem_eraseDups.mp h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · exact mem_union_left _ h'
    apply mem_union_right
    rcases lt_or_ge (xs.count x) (a^2) with hlt|hge
    · exact mem_union_left _ (mem_range.mpr hlt)
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨h',hge⟩,rfl⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans ?_
  rw [card_range]
  have hi : (s.image (fun x => xs.count x)).card ≤ s.card := card_image_le
  omega

private lemma sizes (n : ℕ) :
    (stage n).length ≤ 4*(n+1)^4 ∧ (stage n).toFinset.card ≤ 4*(n+1)^3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [stage, List.length_append, segLen]
    constructor
    · refine (Nat.add_le_add ih.1 (Nat.mul_le_mul_left 2 ih.2)).trans ?_
      ring_nf
      omega
    · refine (labels _ (n+1) (Nat.succ_pos n) ih.1).trans ?_
      refine (Nat.add_le_add_right ih.2 _).trans ?_
      ring_nf
      omega

private lemma smallWindow (f : ℕ → ℕ) (hf : ∀ n, f n ≤ 4*(n+1)^4) (k b : ℕ) :
    ∃ t ≥ b, f (t+k) ≤ 2*f t := by
  by_contra h
  have fast (t : ℕ) (ht : b ≤ t) : 2*f t < f (t+k) :=
    lt_of_not_ge (fun hle => h ⟨t,ht,hle⟩)
  have grow (j : ℕ) : 2^j ≤ f (b+k+j*k) := by
    induction j with
    | zero =>
      rw [zero_mul, add_zero, pow_zero]
      have := fast b (le_refl b)
      omega
    | succ j ih =>
      rw [pow_succ, Nat.succ_mul, ← Nat.add_assoc]
      have := fast (b+k+j*k) (by omega)
      omega
  let c := b + 9*k + 1
  let m := 4*c^4
  have aff : b+k+8*m*k+1 ≤ c*2^m := by
    calc
      _ ≤ c*(m+1) := by unfold c; nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have high : 2^(8*m) ≤ m*2^(4*m) := by
    calc
      _ ≤ f (b+k+8*m*k) := grow _
      _ ≤ 4*(b+k+8*m*k+1)^4 := hf _
      _ ≤ 4*(c*2^m)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aff _)
      _ = m*2^(4*m) := by rw [mul_pow, ← pow_mul, Nat.mul_comm m 4, ← mul_assoc]
  rw [show 8*m = 4*m + 4*m by omega, pow_add] at high
  have low : 4*m < 2^(4*m) := Nat.lt_two_pow_self
  have := Nat.le_of_mul_le_mul_right high (by exact Nat.pow_pos (by decide))
  omega

theorem OMA.solution : OMA.R_oeis_a055180_R1_H2_R2_H1_R1.H2 := by
  exact smallWindow (fun n => (stage n).count 1) (fun n =>
    List.count_le_length.trans (sizes n).1)
