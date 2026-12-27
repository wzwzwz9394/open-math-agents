import OMAStatements.S_oeis_a202460

namespace OMA.S_oeis_a202460

open PowerSeries

/-- The 14 good rows. -/
def R : Fin 14 → Fin 9 → Bool :=
  ![![false, false, false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, false, false, true],
    ![false, false, false, false, false, false, false, true, false],
    ![false, false, false, false, false, false, false, true, true],
    ![false, false, false, false, false, false, true, false, false],
    ![false, false, false, false, false, false, true, false, true],
    ![false, false, false, false, false, false, true, true, false],
    ![false, false, false, false, false, false, true, true, true],
    ![false, false, false, false, false, true, true, true, true],
    ![false, false, false, false, true, true, true, true, true],
    ![false, false, false, true, true, true, true, true, true],
    ![false, false, true, true, true, true, true, true, true],
    ![false, true, true, true, true, true, true, true, true],
    ![true, true, true, true, true, true, true, true, true]]

lemma rowR : ∀ r : Fin 9 → Bool, windowsOK (List.ofFn r) = true ↔ ∃ c, R c = r := by
  decide +kernel

lemma R_inj : Function.Injective R := by
  decide +kernel

/-- The column condition on four consecutive rows. -/
def step4 (r0 r1 r2 r3 : Fin 9 → Bool) : Bool :=
  decide (∀ j, win (r0 j) (r1 j) (r2 j) ≤ win (r1 j) (r2 j) (r3 j))

/-- The column condition along a list of rows. -/
def chain : List (Fin 9 → Bool) → Bool
  | r0 :: r1 :: r2 :: r3 :: rest => step4 r0 r1 r2 r3 && chain (r1 :: r2 :: r3 :: rest)
  | _ => true

theorem windows_map : ∀ l : List (Fin 9 → Bool),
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

theorem good_iff {r : ℕ} (x : Fin r → Fin 9 → Bool) :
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
def step4C (a b c d : Fin 14) : Bool := step4 (R a) (R b) (R c) (R d)

/-- The column condition along a list of codes. -/
def chainC : List (Fin 14) → Bool
  | a :: b :: c :: d :: rest => step4C a b c d && chainC (b :: c :: d :: rest)
  | _ => true

theorem chain_map : ∀ l : List (Fin 14), chain (l.map R) = chainC l
  | a :: b :: c :: d :: rest => by
    simp only [List.map_cons, chain, chainC, step4C]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, chain_map (b :: c :: d :: rest)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- The count over codes of rows. -/
theorem a_codes (n : ℕ) :
    a n = (Finset.univ.filter fun y : Fin (n + 2) → Fin 14 => chainC (List.ofFn y) = true).card := by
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

theorem sum_cons (m : ℕ) (f : List (Fin 14) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 14, f (List.ofFn x) = ∑ c : Fin 14, ∑ y : Fin m → Fin 14, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 14).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

/-- A window comparison: the first bit forces the other three. -/
lemma win_le (b0 b1 b2 b3 : Bool) :
    win b0 b1 b2 ≤ win b1 b2 b3 ↔ (b0 = true → b1 = true ∧ b2 = true ∧ b3 = true) := by
  revert b0 b1 b2 b3
  decide

/-- The 1-set of row a lies in that of row b. -/
def subT (a b : Fin 14) : Bool := decide (∀ j, R a j = true → R b j = true)

lemma step4C_eq (a b c d : Fin 14) : step4C a b c d = (subT a b && subT a c && subT a d) := by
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

lemma sub_trans {a b c : Fin 14} (u : subT a b) (v : subT b c) : subT a c := by
  simp only [subT,decide_eq_true_eq] at *
  exact fun j h => v j (u j h)

/-- Once a fourth later row exists, the comparison against the next row
and validity of the tail imply the remaining two comparisons by transitivity. -/
lemma peel (a b c d e : Fin 14) (l : List (Fin 14)) :
    chainC (a :: b :: c :: d :: e :: l) = (subT a b && chainC (b :: c :: d :: e :: l)) := by
  rw [chainC, chainC,step4C_eq,step4C_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true]
  constructor
  · exact fun h => ⟨h.1.1.1,h.2⟩
  · rintro ⟨u,⟨⟨v,w⟩,x⟩,y⟩
    exact ⟨⟨⟨u,sub_trans u v⟩,sub_trans u w⟩,⟨⟨v,w⟩,x⟩,y⟩

/-- For a fixed first row, the last three rows are independent at the base case. -/
def W : ℕ → Fin 14 → ℕ
  | 0, a => (∑ b, if subT a b then 1 else 0)^3
  | m+1, a => ∑ b, if subT a b then W m b else 0

lemma W_step (m : ℕ) (a : Fin 14) :
    W (m+1) a = ∑ b, if subT a b then W m b else 0 := by rw [W]

lemma W_count (m : ℕ) (a : Fin 14) :
    (∑ x : Fin (m+3) → Fin 14, if chainC (a :: List.ofFn x) then 1 else 0) = W m a := by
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
  | 0 => 2744
  | m+1 => ∑ a, W m a

theorem a_T (m : ℕ) : a (m + 1) = T m := by
  rw [a_codes, Finset.card_filter]
  cases m with
  | zero => simp [T,List.ofFn_succ,chainC]
  | succ m =>
    rw [sum_cons (m+3) (fun l => if chainC l then 1 else 0), T]
    exact Finset.sum_congr rfl (fun a _ => W_count m a)

set_option maxHeartbeats 1800000 in
theorem W_rec (m : ℕ) : ∀ a : Fin 14, (W (m + 10) a : ℤ) = 10 * W (m + 9) a - 45 * W (m + 8) a + 120 * W (m + 7) a - 210 * W (m + 6) a + 252 * W (m + 5) a - 210 * W (m + 4) a + 120 * W (m + 3) a - 45 * W (m + 2) a + 10 * W (m + 1) a - W m a := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    intro a
    rw [W_step (m + 10) a, W_step (m + 9) a, W_step (m + 8) a, W_step (m + 7) a, W_step (m + 6) a, W_step (m + 5) a, W_step (m + 4) a, W_step (m + 3) a, W_step (m + 2) a, W_step (m + 1) a, W_step m a]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs
    · exact ih b
    · simp

set_option maxHeartbeats 1800000 in
lemma T_vals : T 0 = 2744 ∧ T 1 = 8064 ∧ T 2 = 21972 ∧ T 3 = 54618 ∧ T 4 = 124740 ∧ T 5 = 264822 ∧ T 6 = 528390 ∧ T 7 = 1000023 ∧ T 8 = 1808746 ∧ T 9 = 3145568 ∧ T 10 = 5286030 := by decide +kernel

theorem T_rec (m : ℕ) : (T (m + 10) : ℤ) = 10 * T (m + 9) - 45 * T (m + 8) + 120 * T (m + 7) - 210 * T (m + 6) + 252 * T (m + 5) - 210 * T (m + 4) + 120 * T (m + 3) - 45 * T (m + 2) + 10 * T (m + 1) - T m := by
  cases m with
  | zero => simp [T_vals]
  | succ m =>
    simp only [T]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => W_rec m a)

end OMA.S_oeis_a202460

set_option maxHeartbeats 600000 in
open PowerSeries OMA.S_oeis_a202460 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202460.main := by
  have recn (n : ℕ) (hn : 10 < n) : (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a
    (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n -
    8) + 10 * a (n - 9) - a (n - 10) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := T_rec m
    simp only [← a_T] at e
    exact e
  refine ⟨recn, ?_⟩
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk]
  rcases Nat.lt_or_ge n 11 with h|h
  · have vals : a 1 = 2744 ∧ a 2 = 8064 ∧ a 3 = 21972 ∧ a 4 = 54618 ∧ a 5 = 124740 ∧ a 6 = 264822 ∧ a 7 = 528390 ∧ a 8 = 1000023 ∧ a 9 = 1808746 ∧ a 10 = 3145568 := by
      simp only [a_T, T_vals, and_self]
    interval_cases n <;> simp [vals]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [coeff_succ_mul_X,coeff_mk,if_neg,if_pos]
    rw [← show m+11-1=m+10 by rfl]
    linear_combination recn (m+11) (by omega)
