import OMAStatements.S_oeis_a202455

namespace OMA.S_oeis_a202455

open PowerSeries

/-- The 9 good rows. -/
def R : Fin 9 → Fin 4 → Bool :=
  ![![false, false, false, false],
    ![false, false, false, true],
    ![false, false, true, false],
    ![false, false, true, true],
    ![false, true, false, false],
    ![false, true, false, true],
    ![false, true, true, false],
    ![false, true, true, true],
    ![true, true, true, true]]

lemma rowR : ∀ r : Fin 4 → Bool, windowsOK (List.ofFn r) = true ↔ ∃ c, R c = r := by
  decide +kernel

lemma R_inj : Function.Injective R := by
  decide +kernel

/-- The column condition on four consecutive rows. -/
def step4 (r0 r1 r2 r3 : Fin 4 → Bool) : Bool :=
  decide (∀ j, win (r0 j) (r1 j) (r2 j) ≤ win (r1 j) (r2 j) (r3 j))

/-- The column condition along a list of rows. -/
def chain : List (Fin 4 → Bool) → Bool
  | r0 :: r1 :: r2 :: r3 :: rest => step4 r0 r1 r2 r3 && chain (r1 :: r2 :: r3 :: rest)
  | _ => true

theorem windows_map : ∀ l : List (Fin 4 → Bool),
    (∀ j, windowsOK (l.map fun r => r j) = true) ↔ chain l = true
  | r0 :: r1 :: r2 :: r3 :: rest => by
    have ih := windows_map (r1 :: r2 :: r3 :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [windowsOK, chain, step4, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    rw [← ih]
    constructor
    · intro h
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    · rintro ⟨h1, h2⟩ j
      exact ⟨h1 j, h2 j⟩
  | [] => by simp [windowsOK, chain]
  | [_] => by simp [windowsOK, chain]
  | [_, _] => by simp [windowsOK, chain]
  | [_, _, _] => by simp [windowsOK, chain]

theorem good_iff {r : ℕ} (x : Fin r → Fin 4 → Bool) :
    good x = true ↔ (∀ i, ∃ c, R c = x i) ∧ chain (List.ofFn x) = true := by
  unfold good
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← windows_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (rowR (x i)).1 (h1 i), fun j => ?_⟩
    rw [List.map_ofFn]
    exact h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (rowR (x i)).2 (h1 i), fun j => ?_⟩
    have := h2 j
    rwa [List.map_ofFn] at this

/-- The column condition on codes of rows. -/
def step4C (a b c d : Fin 9) : Bool := step4 (R a) (R b) (R c) (R d)

/-- The column condition along a list of codes. -/
def chainC : List (Fin 9) → Bool
  | a :: b :: c :: d :: rest => step4C a b c d && chainC (b :: c :: d :: rest)
  | _ => true

theorem chain_map : ∀ l : List (Fin 9), chain (l.map R) = chainC l
  | a :: b :: c :: d :: rest => by
    simp only [List.map_cons, chain, chainC, step4C]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, chain_map (b :: c :: d :: rest)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- The count over codes of rows. -/
theorem a_codes (n : ℕ) :
    a n = (Finset.univ.filter fun y : Fin (n + 2) → Fin 9 => chainC (List.ofFn y) = true).card := by
  symm
  unfold a
  apply Finset.card_bij (fun y _ => fun i => R (y i))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [good_iff]
    refine ⟨fun i => ⟨y i, rfl⟩, ?_⟩
    rw [show List.ofFn (fun i => R (y i)) = (List.ofFn y).map R by rw [List.map_ofFn]; rfl, chain_map]
    exact hy
  · intro y₁ _ y₂ _ h
    funext i
    exact R_inj (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [good_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    choose y hy using h1
    refine ⟨y, ?_, funext hy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← chain_map, show (List.ofFn y).map R = List.ofFn x by rw [List.map_ofFn]; exact congrArg _ (funext hy)]
    exact h2

theorem sum_cons (m : ℕ) (f : List (Fin 9) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 9, f (List.ofFn x) = ∑ c : Fin 9, ∑ y : Fin m → Fin 9, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 9).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

/-- The continuations by m rows of the column condition from the rows a, b, c. -/
def G (a b c : Fin 9) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 9, if chainC (a :: b :: c :: List.ofFn y) = true then 1 else 0

theorem G_zero (a b c : Fin 9) : G a b c 0 = 1 := by
  simp [G, chainC]

theorem G_succ (a b c : Fin 9) (m : ℕ) :
    G a b c (m + 1) = ∑ d : Fin 9, if step4C a b c d = true then G b c d m else 0 := by
  unfold G
  rw [sum_cons m (fun l => if chainC (a :: b :: c :: l) = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : step4C a b c d = true
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro y _
    simp only [chainC, hd, Bool.true_and]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro y _
    have hd' := Bool.eq_false_iff.mpr hd
    simp [chainC, hd']

/-- The total count over the first three rows. -/
def T (m : ℕ) : ℕ := ∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9, G a b c m

theorem a_T (m : ℕ) : a (m + 1) = T m := by
  rw [a_codes, Finset.card_filter]
  rw [show m + 1 + 2 = (m + 2) + 1 from rfl, sum_cons (m + 2) (fun l => if chainC l = true then 1 else 0)]
  unfold T G
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_cons (m + 1) (fun l => if chainC (a :: l) = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_cons m (fun l => if chainC (a :: b :: l) = true then 1 else 0)]

/-- A window comparison: the first bit forces the other three. -/
lemma win_le (b0 b1 b2 b3 : Bool) :
    win b0 b1 b2 ≤ win b1 b2 b3 ↔ (b0 = true → b1 = true ∧ b2 = true ∧ b3 = true) := by
  revert b0 b1 b2 b3
  decide

/-- The 1-set of row a lies in that of row b. -/
def subT (a b : Fin 9) : Bool := decide (∀ j, R a j = true → R b j = true)

lemma step4C_eq (a b c d : Fin 9) : step4C a b c d = (subT a b && subT a c && subT a d) := by
  unfold subT
  unfold step4C step4
  simp only [win_le]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2.1⟩, fun j hj => (h j hj).2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ j hj
    exact ⟨h1 j hj, h2 j hj, h3 j hj⟩

/-- Count continuations by keeping just the three rows in the active window. -/
def walk : ℕ → Fin 9 → Fin 9 → Fin 9 → ℕ
  | 0, _, _, _ => 1
  | m+1, a, b, c =>
    if subT a b && subT a c then
      ∑ d, if subT a d then walk m b c d else 0
    else 0

lemma walk_eq (m : ℕ) (a b c : Fin 9) : G a b c m = walk m a b c := by
  induction m generalizing a b c with
  | zero => exact G_zero a b c
  | succ m ih =>
    rw [G_succ, walk]
    by_cases h : (subT a b && subT a c) = true <;> simp [step4C_eq,h,ih]

set_option maxHeartbeats 2500000 in
theorem G_rec (m : ℕ) : ∀ a b c : Fin 9, (G a b c (m + 8) : ℤ) = 5 * G a b c (m + 7) - 10 * G a b c
    (m + 6) + 10 * G a b c (m + 5) - 5 * G a b c (m + 4) + G a b c (m + 3) := by
  induction m with
  | zero =>
    simp only [walk_eq]
    decide +kernel
  | succ m ih =>
    intro a b c
    rw [G_succ a b c (m + 8), G_succ a b c (m + 7), G_succ a b c (m + 6), G_succ a b c (m + 5),
      G_succ a b c (m + 4), G_succ a b c (m + 3)]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs
    · exact ih _ _ _
    · simp

set_option maxHeartbeats 2500000 in
lemma T_vals : T 0 = 729 ∧ T 1 = 1194 ∧ T 2 = 1876 ∧ T 3 = 2835 ∧ T 4 = 4137 ∧ T 5 = 5854 ∧ T 6 =
    8064 ∧ T 7 = 10851 := by
  simp only [T,walk_eq]
  decide +kernel

/-- The order-5 recurrence of T, for all m. -/
theorem T_rec (m : ℕ) : (T (m + 5) : ℤ) = 5 * T (m + 4) - 10 * T (m + 3) + 10 * T (m + 2) - 5 * T
    (m + 1) + T m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := T_vals
    interval_cases m <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    unfold T
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
      (fun c _ => ?_)))
    have h := G_rec k a b c
    rw [show k + 3 + 5 = k + 8 by omega, show k + 3 + 4 = k + 7 by omega, show k + 3 + 3 = k + 6 by
      omega, show k + 3 + 2 = k + 5 by omega, show k + 3 + 1 = k + 4 by omega]
    linarith

end OMA.S_oeis_a202455

open PowerSeries OMA.S_oeis_a202455 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202455.main := by
  have recn (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n -
    3) - 5 * a (n - 4) + a (n - 5) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := T_rec m
    simp only [← a_T] at e
    exact e
  refine ⟨recn, ?_⟩
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk]
  rcases Nat.lt_or_ge n 6 with h|h
  · interval_cases n <;> norm_num [a_T,T_vals]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [coeff_succ_mul_X,coeff_mk,if_neg,if_pos]
    rw [← show m+6-1=m+5 by rfl]
    linear_combination recn (m+6) (by omega)
