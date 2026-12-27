import OMAStatements.S_oeis_a202458

namespace OMA.S_oeis_a202458

open PowerSeries

/-- The 12 good rows. -/
def R : Fin 12 → Fin 7 → Bool :=
  ![![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, true],
    ![false, false, false, false, false, true, false],
    ![false, false, false, false, false, true, true],
    ![false, false, false, false, true, false, false],
    ![false, false, false, false, true, false, true],
    ![false, false, false, false, true, true, false],
    ![false, false, false, false, true, true, true],
    ![false, false, false, true, true, true, true],
    ![false, false, true, true, true, true, true],
    ![false, true, true, true, true, true, true],
    ![true, true, true, true, true, true, true]]

lemma rowR : ∀ r : Fin 7 → Bool, windowsOK (List.ofFn r) = true ↔ ∃ c, R c = r := by
  decide +kernel

lemma R_inj : Function.Injective R := by
  decide +kernel

/-- The column condition on four consecutive rows. -/
def step4 (r0 r1 r2 r3 : Fin 7 → Bool) : Bool :=
  decide (∀ j, win (r0 j) (r1 j) (r2 j) ≤ win (r1 j) (r2 j) (r3 j))

/-- The column condition along a list of rows. -/
def chain : List (Fin 7 → Bool) → Bool
  | r0 :: r1 :: r2 :: r3 :: rest => step4 r0 r1 r2 r3 && chain (r1 :: r2 :: r3 :: rest)
  | _ => true

theorem windows_map : ∀ l : List (Fin 7 → Bool),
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

theorem good_iff {r : ℕ} (x : Fin r → Fin 7 → Bool) :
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
def step4C (a b c d : Fin 12) : Bool := step4 (R a) (R b) (R c) (R d)

/-- The column condition along a list of codes. -/
def chainC : List (Fin 12) → Bool
  | a :: b :: c :: d :: rest => step4C a b c d && chainC (b :: c :: d :: rest)
  | _ => true

theorem chain_map : ∀ l : List (Fin 12), chain (l.map R) = chainC l
  | a :: b :: c :: d :: rest => by
    simp only [List.map_cons, chain, chainC, step4C]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, chain_map (b :: c :: d :: rest)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- The count over codes of rows. -/
theorem a_codes (n : ℕ) :
    a n = (Finset.univ.filter fun y : Fin (n + 2) → Fin 12 => chainC (List.ofFn y) = true).card := by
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

theorem sum_cons (m : ℕ) (f : List (Fin 12) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 12, f (List.ofFn x) = ∑ c : Fin 12, ∑ y : Fin m → Fin 12, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 12).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

/-- A window comparison: the first bit forces the other three. -/
lemma win_le (b0 b1 b2 b3 : Bool) :
    win b0 b1 b2 ≤ win b1 b2 b3 ↔ (b0 = true → b1 = true ∧ b2 = true ∧ b3 = true) := by
  revert b0 b1 b2 b3
  decide

/-- The 1-set of row a lies in that of row b. -/
def subT (a b : Fin 12) : Bool := decide (∀ j, R a j = true → R b j = true)

lemma step4C_eq (a b c d : Fin 12) : step4C a b c d = (subT a b && subT a c && subT a d) := by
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

lemma sub_trans {a b c : Fin 12} (u : subT a b) (v : subT b c) : subT a c := by
  simp only [subT,decide_eq_true_eq] at *
  exact fun j h => v j (u j h)

/-- Once a fourth later row exists, the comparison against the next row
and validity of the tail imply the remaining two comparisons by transitivity. -/
lemma peel (a b c d e : Fin 12) (l : List (Fin 12)) :
    chainC (a :: b :: c :: d :: e :: l) = (subT a b && chainC (b :: c :: d :: e :: l)) := by
  rw [chainC, chainC,step4C_eq,step4C_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true]
  constructor
  · exact fun h => ⟨h.1.1.1,h.2⟩
  · rintro ⟨u,⟨⟨v,w⟩,x⟩,y⟩
    exact ⟨⟨⟨u,sub_trans u v⟩,sub_trans u w⟩,⟨⟨v,w⟩,x⟩,y⟩

/-- For a fixed first row, the last three rows are independent at the base case. -/
def W : ℕ → Fin 12 → ℕ
  | 0, a => (∑ b, if subT a b then 1 else 0)^3
  | m+1, a => ∑ b, if subT a b then W m b else 0

lemma W_step (m : ℕ) (a : Fin 12) :
    W (m+1) a = ∑ b, if subT a b then W m b else 0 := by rw [W]

lemma W_count (m : ℕ) (a : Fin 12) :
    (∑ x : Fin (m+3) → Fin 12, if chainC (a :: List.ofFn x) then 1 else 0) = W m a := by
  induction m generalizing a with
  | zero =>
    rw [sum_cons 2 (fun l => if chainC (a :: l) then 1 else 0), W, pow_succ,pow_two,
      mul_assoc, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [sum_cons 1 (fun l => if chainC (a :: b :: l) then 1 else 0)]
    by_cases u : subT a b
    · rw [if_pos u,one_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [sum_cons 0 (fun l => if chainC (a :: b :: c :: l) then 1 else 0)]
      by_cases v : subT a c <;> simp [chainC,step4C_eq,u,v]
    · simp [List.ofFn_succ,chainC,step4C_eq,u]
  | succ m ih =>
    rw [sum_cons (m+3) (fun l => if chainC (a :: l) then 1 else 0), W]
    apply Finset.sum_congr rfl
    intro b _
    rw [← ih b]
    by_cases u : subT a b
    · rw [if_pos u]
      apply Finset.sum_congr rfl
      intro x _
      simp only [List.ofFn_succ, peel,u,Bool.true_and]
    · simp [List.ofFn_succ,peel,u]

def T : ℕ → ℕ
  | 0 => 1728
  | m+1 => ∑ a, W m a

theorem a_T (m : ℕ) : a (m + 1) = T m := by
  rw [a_codes, Finset.card_filter]
  cases m with
  | zero => simp [T,List.ofFn_succ,chainC]
  | succ m =>
    rw [sum_cons (m+3) (fun l => if chainC l then 1 else 0), T]
    exact Finset.sum_congr rfl (fun a _ => W_count m a)

set_option maxHeartbeats 1800000 in
theorem W_rec (m : ℕ) : ∀ a : Fin 12, (W (m + 8) a : ℤ) = 8 * W (m + 7) a - 28 * W (m + 6) a + 56 * W (m + 5) a - 70 * W (m + 4) a + 56 * W (m + 3) a - 28 * W (m + 2) a + 8 * W (m + 1) a - W m a := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    intro a
    rw [W_step (m + 8) a, W_step (m + 7) a, W_step (m + 6) a, W_step (m + 5) a, W_step (m + 4) a, W_step (m + 3) a, W_step (m + 2) a, W_step (m + 1) a, W_step m a]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs
    · exact ih b
    · simp

set_option maxHeartbeats 1800000 in
lemma T_vals : T 0 = 1728 ∧ T 1 = 4137 ∧ T 2 = 9338 ∧ T 3 = 19614 ∧ T 4 = 38478 ∧ T 5 = 71088 ∧ T 6 = 124740 ∧ T 7 = 209445 ∧ T 8 = 338596 := by decide +kernel

theorem T_rec (m : ℕ) : (T (m + 8) : ℤ) = 8 * T (m + 7) - 28 * T (m + 6) + 56 * T (m + 5) - 70 * T (m + 4) + 56 * T (m + 3) - 28 * T (m + 2) + 8 * T (m + 1) - T m := by
  cases m with
  | zero => simp [T_vals]
  | succ m =>
    simp only [T]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => W_rec m a)

end OMA.S_oeis_a202458

set_option maxHeartbeats 600000 in
open PowerSeries OMA.S_oeis_a202458 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202458.main := by
  have recn (n : ℕ) (hn : 8 < n) : (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n -
    3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := T_rec m
    simp only [← a_T] at e
    exact e
  refine ⟨recn, ?_⟩
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk]
  rcases Nat.lt_or_ge n 9 with h|h
  · have vals : a 1 = 1728 ∧ a 2 = 4137 ∧ a 3 = 9338 ∧ a 4 = 19614 ∧ a 5 = 38478 ∧ a 6 = 71088 ∧ a 7 = 124740 ∧ a 8 = 209445 := by
      simp only [a_T, T_vals, and_self]
    interval_cases n <;> simp [vals]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [coeff_succ_mul_X,coeff_mk,if_neg,if_pos]
    rw [← show m+9-1=m+8 by rfl]
    linear_combination recn (m+9) (by omega)
