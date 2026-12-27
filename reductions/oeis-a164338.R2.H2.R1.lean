import OMAReductions.R_oeis_a164338_R2

-- Reduction oeis-a164338.R2.H2.R1 of step oeis-a164338.R2.H2
-- Credit: @teamwong111

/-!
# A finite median test for Conway's RATS conjecture

For a sorted decimal word the condition on opposite pairs says that the
interval between each pair of digits contains the specified weak median.
Ties are allowed. Write L for length, S for digit sum and E for |S-3L-1|.

The test needs a single stretch of alternating weak medians 3,6,3,...,6,3.
There is no requirement on how often the length drops, stays flat or grows.
H1 asks for enough net growth compared to the final error E. H2 is a
one-step potential bound until one of two families of digit strings occurs.

For the finite calculation behind H2, keep each of the eight nonmedian
counts capped at two. Pair from both ends. A run of equal pair sums changes
the carry only at its first column. Truncating each mirrored run to three
preserves the capped counts and can only decrease the number of zeros.
A central run needs just its first column. The external graph calculation
gives a maximum gain of four before the indicated families. H2 remains
an explicit hypothesis here.

The digit identities below show that once a median-3 term has digits at
most six, this property persists at every other step of the stretch.
Each pair then preserves length or adds one. A gain multiplies E by four
and a flat pair cannot decrease E. The exceptional families with E zero
are recognized as actual creeper terms.
-/

namespace OMA.R_oeis_a164338_R2_H2_R1

open OMA.S_oeis_a164338

/-- One sufficient stretch in every nonrepeating orbit. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → Function.Injective (fun j : ℕ => (rats^[j]) n) →
    ∃ s k : ℕ,
      let y := fun i : ℕ => (rats^[s + 2 * i]) n
      let D := Nat.digits 10
      let good := fun (a t : ℕ) => 0 < t ∧ (D t).Pairwise (· ≥ ·) ∧
        (∀ d ∈ D t, 0 < d) ∧
        ∀ p ∈ (D t).zip (D t).reverse, (p.1 ≤ a ∨ p.2 ≤ a) ∧ (a ≤ p.1 ∨ a ≤ p.2)
      let L := fun i => (D (y i)).length
      (∀ i, i ≤ k → good 3 (y i)) ∧ (∀ i, i < k → good 6 (rats (y i))) ∧
      4 ^ (L 0 + 4) * max 1 (Nat.dist (D (y k)).sum (3 * L k + 1)) < 4 ^ L k

/-- A bounded potential on individual transitions. The exceptions are
given in little-endian order and involve no iterate of the creeper. -/
def H2 : Prop :=
  ∃ P : ℕ → ℕ → ℕ, (∀ a t, P a t ≤ 4) ∧
    ∀ (a t : ℕ), a = 3 ∨ a = 6 →
      let D := Nat.digits 10
      let good := fun (b u : ℕ) => 0 < u ∧ (D u).Pairwise (· ≥ ·) ∧
        (∀ d ∈ D u, 0 < d) ∧
        ∀ p ∈ (D u).zip (D u).reverse, (p.1 ≤ b ∨ p.2 ≤ b) ∧ (b ≤ p.1 ∨ b ≤ p.2)
      good a t → good (9 - a) (rats t) →
      (D (rats t)).length + P (9 - a) (rats t) ≤ (D t).length + P a t ∨
      (a = 3 ∧
        ((∃ m x z w : ℕ, D t = List.replicate w 6 ++ List.replicate (z + 2) 5 ++
          List.replicate (x + 2) 4 ++ List.replicate m 3 ++ [1]) ∨
         (∃ m x : ℕ, D t = List.replicate x 4 ++ List.replicate m 3 ++ [2, 1] ∧
           (x = 4 → 2 ≤ m))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57f3b4150b88e8d0ff071e60c900357342644085/reductions/oeis-a164338.R2.H2.R3.lean#L57-L150 (via LTS Wiki)
-- Credit: @Cameron-Lyons (creeper lemmas through creeper_term)
lemma digits_middle (a z : List ℕ) (m d : ℕ)
    (ha : ∀ i ∈ a, i < 10) (hz : ∀ i ∈ z, i < 10)
    (hn : z ≠ []) (he : z.getLast hn ≠ 0) (hd : d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (a ++ List.replicate m d ++ z)) =
      a ++ List.replicate m d ++ z := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro i hi
    simp only [List.mem_append, List.mem_replicate] at hi
    rcases hi with (ha' | ⟨_, rfl⟩) | hz'
    · exact ha i ha'
    · exact hd
    · exact hz i hz'
  · intro h
    rw [List.getLast_append_of_ne_nil h hn]
    exact he

lemma repunit (m d : ℕ) :
    Nat.ofDigits 10 (List.replicate m d) =
      d * Nat.ofDigits 10 (List.replicate m 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, ih]
    ring

lemma ten_pow (m : ℕ) :
    10^m = 9 * Nat.ofDigits 10 (List.replicate m 1) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]
    ring

lemma add_sort (a b c : List ℕ)
    (ha : Nat.digits 10 (Nat.ofDigits 10 a) = a)
    (hb : Nat.digits 10 (Nat.ofDigits 10 b) = b)
    (s : Nat.ofDigits 10 a + Nat.ofDigits 10 a.reverse = Nat.ofDigits 10 b)
    (perm : b.Perm c) (ordered : c.Pairwise (· ≥ ·)) :
    rats (Nat.ofDigits 10 a) = Nat.ofDigits 10 c := by
  change Nat.ofDigits 10 ((Nat.digits 10 (Nat.ofDigits 10 a +
    Nat.ofDigits 10 (Nat.digits 10 (Nat.ofDigits 10 a)).reverse)).mergeSort
      (fun x y => decide (y ≤ x))) = _
  rw [ha, s, hb]
  apply congrArg (Nat.ofDigits 10)
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _) ordered
    ((List.mergeSort_perm _ _).trans perm)

lemma creeper_even (m : ℕ) :
    rats (Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) =
      Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (m + 2) 6 ++ [5, 5]) := by
  refine add_sort _ ([5, 6, 7, 7] ++ List.replicate m 6 ++ [7, 7, 6, 5]) _ ?_ ?_ ?_ ?_ ?_
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_replicate, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, pow_add, pow_zero, pow_one]
    norm_num [List.reverse_cons, Nat.ofDigits_cons, repunit m 3, repunit m 6,
      List.replicate_succ, ten_pow]
    ring
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
    split_ifs <;> omega
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]

lemma creeper_odd (m : ℕ) :
    rats (Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (m + 2) 6 ++ [5, 5])) =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 1 + 2) 3 ++ [2, 1]) := by
  refine add_sort _ ([2, 3, 4, 4] ++ List.replicate m 3 ++ [4, 4, 3, 3, 1]) _ ?_ ?_ ?_ ?_ ?_
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_replicate, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, pow_add, pow_zero, pow_one]
    norm_num [List.reverse_cons, Nat.ofDigits_cons, repunit m 3, repunit m 6,
      List.replicate_succ, ten_pow]
    ring
  · rw [List.perm_iff_count]
    intro d
    simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
    split_ifs <;> omega
  · simp [List.pairwise_append, List.pairwise_replicate, List.mem_replicate,
      List.pairwise_cons]

lemma creeper_term (m : ℕ) :
    (rats^[2 * m]) 12334444 =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, add_comm (2 * m), Function.iterate_add_apply, ih]
    change rats (rats _) = _
    rw [creeper_even, creeper_odd]


lemma recognize (y : ℕ)
    (h : (∃ m x z w : ℕ, Nat.digits 10 y = List.replicate w 6 ++ List.replicate (z + 2) 5 ++
          List.replicate (x + 2) 4 ++ List.replicate m 3 ++ [1]) ∨
         (∃ m x : ℕ, Nat.digits 10 y = List.replicate x 4 ++ List.replicate m 3 ++ [2, 1] ∧
           (x = 4 → 2 ≤ m)))
    (avoid : ∀ j : ℕ, y ≠ (rats^[j]) 12334444) :
    (∀ d ∈ Nat.digits 10 y, d ≤ 6) ∧
    1 ≤ Nat.dist (Nat.digits 10 y).sum (3 * (Nat.digits 10 y).length + 1) := by
  rcases h with ⟨m, x, z, w, h⟩ | ⟨m, x, h, hm⟩
  · rw [h]
    constructor
    · intro d hd
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
      omega
    · simp [List.sum_replicate, Nat.dist]
      omega
  · have hx : x ≠ 4 := by
      intro hx
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hm hx)
      apply avoid (2 * r)
      rw [creeper_term, ← Nat.ofDigits_digits 10 y, h, hx, hr, add_comm 2 r]
      rfl
    rw [h]
    constructor
    · intro d hd
      simp [List.mem_replicate] at hd
      omega
    · simp [List.sum_replicate, Nat.dist]
      omega

lemma error_step {L S K T : ℕ} (len : K = L ∨ K = L + 1)
    (sum : T + 9 * L = 4 * S) (B : ℕ)
    (bound : 4 ^ L ≤ 4 ^ B * Nat.dist S (3 * L + 1)) :
    4 ^ K ≤ 4 ^ B * Nat.dist T (3 * K + 1) := by
  rcases len with rfl | rfl
  · apply bound.trans
    apply Nat.mul_le_mul_left
    unfold Nat.dist
    omega
  · have e : Nat.dist T (3 * (L + 1) + 1) = Nat.dist S (3 * L + 1) * 4 := by
      unfold Nat.dist
      omega
    rw [e, ← mul_assoc, pow_succ]
    exact Nat.mul_le_mul_right 4 bound



lemma low_sum_zip (xs ys : List ℕ) (h : xs.length = ys.length) :
    (xs.zipWith (· + ·) ys).sum = xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht : xs.length = ys.length := Nat.succ.inj h
      rw [List.zipWith_cons_cons, List.sum_cons, ih ys ht, List.sum_cons, List.sum_cons]
      omega

lemma low_digits (D : List ℕ) (hb : ∀ d ∈ D, 4 ≤ d ∧ d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 D) = D := by
  apply Nat.digits_ofDigits _ (by decide)
  · exact fun d hd => (hb d hd).2
  · intro h
    have hx := (hb _ (List.getLast_mem h)).1
    omega

lemma low_step (y : ℕ) (_hp : 0 < y) (clean : ∀ d ∈ Nat.digits 10 y, d ≤ 6)
    (med : ∀ p ∈ (Nat.digits 10 y).zip (Nat.digits 10 y).reverse,
      (p.1 ≤ 3 ∨ p.2 ≤ 3) ∧ (3 ≤ p.1 ∨ 3 ≤ p.2))
    (pos : ∀ d ∈ Nat.digits 10 y, 0 < d) :
    (Nat.digits 10 (rats y)).length = (Nat.digits 10 y).length ∧
    (Nat.digits 10 (rats y)).sum = 2 * (Nat.digits 10 y).sum ∧
    ∀ d ∈ Nat.digits 10 (rats y), 4 ≤ d := by
  let D := Nat.digits 10 y
  let T := D.zipWith (· + ·) D.reverse
  let S := T.mergeSort (fun a b => decide (b ≤ a))
  have hpms : S.Perm T := List.mergeSort_perm _ _
  have hl : D.length = D.reverse.length := (List.length_reverse (as := D)).symm
  have hT : ∀ d ∈ T, 4 ≤ d ∧ d < 10 := by
    intro d hd
    change d ∈ D.zipWith (· + ·) D.reverse at hd
    rw [← List.map_uncurry_zip_eq_zipWith] at hd
    obtain ⟨⟨x,z⟩, hmem, he⟩ := List.mem_map.mp hd
    have hm := med _ hmem
    change (x ≤ 3 ∨ z ≤ 3) ∧ (3 ≤ x ∨ 3 ≤ z) at hm
    obtain ⟨hx,hzr⟩ := List.of_mem_zip hmem
    have hz := List.mem_reverse.mp hzr
    have ha := clean x hx
    have hb := clean z hz
    have hc := pos x hx
    have he' := pos z hz
    change x + z = d at he
    omega
  have hS : ∀ d ∈ S, 4 ≤ d ∧ d < 10 := fun d hd => hT d (hpms.subset hd)
  have hv : y + Nat.ofDigits 10 D.reverse = Nat.ofDigits 10 T := by
    have h := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (b := 10) hl
    have hD : Nat.ofDigits 10 D = y := Nat.ofDigits_digits _ _
    rw [hD] at h
    exact h
  have hs : Nat.digits 10 (rats y) = S := by
    change Nat.digits 10 (Nat.ofDigits 10 ((Nat.digits 10 (y + Nat.ofDigits 10 D.reverse)).mergeSort
      (fun a b => decide (b ≤ a)))) = S
    rw [hv, low_digits T hT]
    exact low_digits S hS
  rw [hs, hpms.length_eq, hpms.sum_eq]
  refine ⟨?_, ?_, fun d hd => (hS d hd).1⟩
  · simp [T, D]
  · change (D.zipWith (· + ·) D.reverse).sum = 2 * D.sum
    rw [low_sum_zip D D.reverse hl, List.sum_reverse, two_mul]

lemma high_carry (a b : List ℕ) (hlen : a.length = b.length)
    (h : ∀ p ∈ a.zip b, 10 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 15) :
    let c := Nat.digits 10 (Nat.ofDigits 10 a + Nat.ofDigits 10 b + 1)
    c.length = a.length + 1 ∧ c.sum + 9 * a.length = a.sum + b.sum + 1 ∧
      ∀ d ∈ c, 0 < d ∧ d ≤ 6 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hh : 10 ≤ x + y ∧ x + y ≤ 15 := h (x, y) (by simp)
      obtain ⟨hl, hs, hd⟩ := ih ys hlen (fun p hp => h p (by simp [hp]))
      have he :
          Nat.ofDigits 10 (x :: xs) + Nat.ofDigits 10 (y :: ys) + 1 =
          (x + y - 9) + 10 * (Nat.ofDigits 10 xs + Nat.ofDigits 10 ys + 1) := by
        simp only [Nat.ofDigits_cons]
        omega
      dsimp only
      rw [he, Nat.digits_add 10 (by decide) _ _ (by omega) (Or.inr (by omega))]
      simp only [List.length_cons, List.sum_cons, List.mem_cons]
      refine ⟨by omega, by omega, ?_⟩
      intro d hd'
      rcases hd' with rfl | hd'
      · omega
      · exact hd _ hd'

lemma high_raw (a b : List ℕ) (hne : a ≠ []) (hlen : a.length = b.length)
    (h : ∀ p ∈ a.zip b, 10 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 15) :
    ∃ z : ℕ, ∃ l : List ℕ, Nat.digits 10 (Nat.ofDigits 10 a + Nat.ofDigits 10 b) = z :: l ∧
      l.length = a.length ∧ z + l.sum + 9 * a.length = a.sum + b.sum ∧
      z ≤ 6 ∧ ∀ d ∈ l, 0 < d ∧ d ≤ 6 := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hh : 10 ≤ x + y ∧ x + y ≤ 15 := h (x, y) (by simp)
      obtain ⟨hl, hs, hd⟩ := high_carry xs ys hlen (fun p hp => h p (by simp [hp]))
      have he :
          Nat.ofDigits 10 (x :: xs) + Nat.ofDigits 10 (y :: ys) =
          (x + y - 10) + 10 * (Nat.ofDigits 10 xs + Nat.ofDigits 10 ys + 1) := by
        simp only [Nat.ofDigits_cons]
        omega
      rw [he, Nat.digits_add 10 (by decide) _ _ (by omega) (Or.inr (by omega))]
      refine ⟨_, _, rfl, hl, ?_, by omega, hd⟩
      simp only [List.length_cons, List.sum_cons]
      omega

lemma high_sort (z : ℕ) (l : List ℕ) (hz : z ≤ 6) (hl : ∀ d ∈ l, 0 < d ∧ d ≤ 6) :
    let t := Nat.digits 10 (Nat.ofDigits 10 ((z :: l).mergeSort fun a b => decide (b ≤ a)))
    (t.length = l.length ∨ t.length = l.length + 1) ∧ t.sum = z + l.sum ∧
      ∀ d ∈ t, d ≤ 6 := by
  dsimp only
  by_cases h : z = 0
  · subst z
    let u := l.mergeSort fun a b => decide (b ≤ a)
    have hu : u.Perm l := List.mergeSort_perm _ _
    have hm : ((0 :: l).mergeSort fun a b => decide (b ≤ a)) = u ++ [0] := by
      apply List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _)
      · have hp : u.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
        simp [List.pairwise_append, hp]
      · exact (List.mergeSort_perm _ _).trans
          ((hu.symm.cons 0).trans (List.perm_append_singleton 0 u).symm)
    rw [hm, Nat.ofDigits_append_zero, Nat.digits_ofDigits 10 (by decide) u]
    · exact ⟨Or.inl hu.length_eq, by rw [hu.sum_eq, zero_add],
        fun d hd => (hl d (hu.mem_iff.mp hd)).2⟩
    · intro d hd
      have := hl d (hu.mem_iff.mp hd)
      omega
    · intro hne
      exact (hl _ (hu.mem_iff.mp (List.getLast_mem hne))).1.ne'
  · let u := (z :: l).mergeSort fun a b => decide (b ≤ a)
    have hu : u.Perm (z :: l) := List.mergeSort_perm _ _
    have hp : ∀ d ∈ u, 0 < d ∧ d ≤ 6 := by
      intro d hd
      rcases List.mem_cons.mp (hu.mem_iff.mp hd) with rfl | hm
      · omega
      · exact hl _ hm
    rw [Nat.digits_ofDigits 10 (by decide) u]
    · exact ⟨Or.inr hu.length_eq, hu.sum_eq, fun d hd => (hp _ hd).2⟩
    · intro d hd
      have := hp d hd
      omega
    · intro hne
      exact (hp _ (List.getLast_mem hne)).1.ne'

lemma high_step (x : ℕ) (hp : 0 < x) (clean : ∀ d ∈ Nat.digits 10 x, 4 ≤ d)
    (med : ∀ p ∈ (Nat.digits 10 x).zip (Nat.digits 10 x).reverse,
      (p.1 ≤ 6 ∨ p.2 ≤ 6) ∧ (6 ≤ p.1 ∨ 6 ≤ p.2)) :
    ((Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∨
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length + 1) ∧
    (Nat.digits 10 (rats x)).sum + 9 * (Nat.digits 10 x).length = 2 * (Nat.digits 10 x).sum ∧
    ∀ d ∈ Nat.digits 10 (rats x), d ≤ 6 := by
  have band : ∀ p ∈ (Nat.digits 10 x).zip (Nat.digits 10 x).reverse,
      10 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 15 := by
    rintro ⟨d, e⟩ hm
    have h := med _ hm
    obtain ⟨hd, he⟩ := List.of_mem_zip hm
    have he' := List.mem_reverse.mp he
    have := clean d hd
    have h' := clean e he'
    have h₁ := Nat.digits_lt_base (by decide : 1 < 10) hd
    have h₂ := Nat.digits_lt_base (by decide : 1 < 10) he'
    dsimp only at h ⊢
    omega
  obtain ⟨z, l, he, hl, hs, hz, hd⟩ := high_raw _ _
    (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne') List.length_reverse.symm band
  rw [Nat.ofDigits_digits] at he
  rw [List.sum_reverse] at hs
  unfold rats
  dsimp only
  rw [he]
  obtain ⟨h₁, h₂, h₃⟩ := high_sort z l hz hd
  rw [hl] at h₁
  exact ⟨h₁, by rw [h₂, hs, two_mul], h₃⟩

lemma propagate (y : ℕ) (hp : 0 < y) (pos : ∀ d ∈ Nat.digits 10 y, 0 < d)
    (med : ∀ p ∈ (Nat.digits 10 y).zip (Nat.digits 10 y).reverse,
      (p.1 ≤ 3 ∨ p.2 ≤ 3) ∧ (3 ≤ p.1 ∨ 3 ≤ p.2))
    (hx : 0 < rats y)
    (mx : ∀ p ∈ (Nat.digits 10 (rats y)).zip (Nat.digits 10 (rats y)).reverse,
      (p.1 ≤ 6 ∨ p.2 ≤ 6) ∧ (6 ≤ p.1 ∨ 6 ≤ p.2))
    (B : ℕ) (clean : ∀ d ∈ Nat.digits 10 y, d ≤ 6)
    (bound : 4 ^ (Nat.digits 10 y).length ≤
      4 ^ B * Nat.dist (Nat.digits 10 y).sum (3 * (Nat.digits 10 y).length + 1)) :
    (∀ d ∈ Nat.digits 10 (rats (rats y)), d ≤ 6) ∧
    4 ^ (Nat.digits 10 (rats (rats y))).length ≤
      4 ^ B * Nat.dist (Nat.digits 10 (rats (rats y))).sum
        (3 * (Nat.digits 10 (rats (rats y))).length + 1) := by
  obtain ⟨l, s, c⟩ := low_step y hp clean med pos
  obtain ⟨l', s', c'⟩ := high_step (rats y) hx c mx
  rw [l] at l'
  rw [l, s] at s'
  exact ⟨c', error_step l' (by omega) B bound⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a164338_R2.H2 := by
  intro window cert n hn
  change (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨
    (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)
  by_cases hit : ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444
  · exact Or.inr hit
  left
  by_contra noCycle
  have inj : Function.Injective (fun j : ℕ => (rats^[j]) n) := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · apply False.elim
      exact noCycle ⟨i, j - i, by omega, by rw [show i + (j-i) = j by omega]; exact e.symm⟩
    · exact eq
    · apply False.elim
      exact noCycle ⟨j, i - j, by omega, by rw [show j + (i-j) = i by omega]; exact e⟩
  obtain ⟨s, k, even, odd, growth⟩ := window n hn inj
  obtain ⟨P, small, step⟩ := cert
  let y := fun i : ℕ => (rats^[s + 2 * i]) n
  let D := Nat.digits 10
  let L := fun i => (D (y i)).length
  let E := fun i => Nat.dist (D (y i)).sum (3 * L i + 1)
  let B := L 0 + 4
  have inv : ∀ i, i ≤ k →
      L i + P 3 (y i) ≤ B ∨ ((∀ d ∈ D (y i), d ≤ 6) ∧ 4 ^ L i ≤ 4 ^ B * E i) := by
    intro i hi
    induction i with
    | zero => exact Or.inl (Nat.add_le_add_left (small 3 (y 0)) _)
    | succ i ih =>
      have next : y (i + 1) = rats (rats (y i)) := by
        dsimp [y]
        rw [Nat.mul_succ, ← Nat.add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hy := even i (by omega)
      have hx := odd i hi
      have hz := even (i + 1) hi
      have hz' := hz
      dsimp only [y] at next
      dsimp only at hz'
      rw [next] at hz'
      have carry := propagate (y i) hy.1 hy.2.2.1 hy.2.2.2 hx.1 hx.2.2.2 B
      have forward : (∀ d ∈ D (y i), d ≤ 6) → 4 ^ L i ≤ 4 ^ B * E i →
          (∀ d ∈ D (y (i + 1)), d ≤ 6) ∧ 4 ^ L (i + 1) ≤ 4 ^ B * E (i + 1) := by
        dsimp only [L, E, y]
        rw [next]
        exact carry
      rcases ih (by omega) with cur | ⟨hc, he⟩
      · rcases step 3 (y i) (Or.inl rfl) hy hx with u | ⟨_, shape⟩
        · rcases step 6 (rats (y i)) (Or.inr rfl) hx hz' with v | ⟨bad, _⟩
          · left
            dsimp only [L, y]
            rw [next]
            exact v.trans (u.trans cur)
          · omega
        · have ha : ∀ j, y i ≠ (rats^[j]) 12334444 :=
            fun j hj => hit ⟨s + 2 * i, j, hj⟩
          obtain ⟨hc, he⟩ := recognize (y i) shape ha
          right
          apply forward hc
          exact (Nat.pow_le_pow_right (by decide : 0 < 4) (show L i ≤ B by omega)).trans
            (Nat.le_mul_of_pos_right _ he)
      · exact Or.inr (forward hc he)
  apply (Nat.not_le_of_lt growth)
  change 4 ^ L k ≤ 4 ^ B * max 1 (E k)
  rcases inv k le_rfl with bounded | ⟨_, large⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 4) (show L k ≤ B by omega)).trans
      (Nat.le_mul_of_pos_right _ (le_max_left 1 (E k)))
  · exact large.trans (Nat.mul_le_mul_left _ (le_max_right _ _))

end OMA.R_oeis_a164338_R2_H2_R1
