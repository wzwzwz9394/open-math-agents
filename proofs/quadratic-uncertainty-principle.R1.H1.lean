import OMAReductions.R_quadratic_uncertainty_principle_R1

-- Credit: @damred
-- Source: https://arxiv.org/abs/2305.10277 (quadratic uncertainty problem)

/-!
For Walsh inversion at the all-ones vector, pair frequencies by translation
in any coordinate where the argument is zero. For the normal form, use the
multiset of variables of each monomial. Its cardinality is at most two,
so only the diagonal case requires the Boolean relation.
-/

namespace OMA.WalshQuadratic

open OMA.S_quadratic_uncertainty_principle MvPolynomial

private abbrev Vec (n : ℕ) := Fin n → ZMod 2
private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

variable {n : ℕ}

private theorem bits (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have hcast := ZMod.natCast_zmod_val a
  have hv : a.val = 0 ∨ a.val = 1 := by omega
  rcases hv with h0 | h1
  · rw [h0, Nat.cast_zero] at hcast
    exact Or.inl hcast.symm
  · rw [h1, Nat.cast_one] at hcast
    exact Or.inr hcast.symm

private theorem two_zero : (1 : ZMod 2) + 1 = 0 := by decide

private theorem flip_sign (t : ZMod 2) : sgn (t + 1) = -sgn t := by
  rcases bits t with h | h <;> rw [h] <;> simp [sgn, two_zero]

private noncomputable def phase (a : Vec n) : Poly n :=
  ∑ i, C (a i) * (X i + 1)

private theorem phase_degree (a : Vec n) : (phase a).totalDegree ≤ 2 := by
  unfold phase
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_X, totalDegree_one]
  decide

private theorem phase_eval (a x : Vec n) :
    eval x (phase a) = ∑ i, a i * (x i + 1) := by
  simp only [phase, map_sum, map_mul, eval_C, map_add, eval_X, map_one]

private theorem cancel (x : Vec n) (i : Fin n) (hi : x i = 0) :
    (∑ a : Vec n, sgn (eval x (phase a))) = 0 := by
  let d : Vec n := fun j => if j = i then 1 else 0
  let e : Vec n ≃ Vec n :=
    { toFun := fun a => a + d
      invFun := fun a => a - d
      left_inv := fun a => add_sub_cancel_right a d
      right_inv := fun a => sub_add_cancel a d }
  have tr (a : Vec n) : sgn (eval x (phase (e a))) = -sgn (eval x (phase a)) := by
    change sgn (eval x (phase (a + d))) = _
    have hd : (∑ j, d j * (x j + 1)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [d, hi]
      · intro j _ hj; simp [d, hj]
      · simp
    simp only [phase_eval, Pi.add_apply, add_mul, Finset.sum_add_distrib, hd, flip_sign]
  have h := e.sum_comp (fun a => sgn (eval x (phase a)))
  simp only [tr, Finset.sum_neg_distrib] at h
  linarith

private theorem vec_card (n : ℕ) : Fintype.card (Vec n) = 2 ^ n := by
  change Fintype.card (Fin n → ZMod 2) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem walsh (x : Vec n) :
    AND x = ∑ a : Vec n, ((1 : ℝ) / 2 ^ n) * sgn (eval x (phase a)) := by
  rw [← Finset.mul_sum]
  by_cases hx : ∀ i, x i = 1
  · have ht (a : Vec n) : sgn (eval x (phase a)) = 1 := by
      have hv : eval x (phase a) = 0 := by
        rw [phase_eval]
        apply Finset.sum_eq_zero
        intro j _
        rw [hx j, two_zero, mul_zero]
      simp [hv, sgn]
    rw [AND, if_pos hx]
    simp only [ht, Finset.sum_const, Finset.card_univ, vec_card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [one_div, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  · rw [AND, if_neg hx]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hx
    rw [cancel x i ((bits (x i)).resolve_right hi), mul_zero]

private theorem walsh_rep (n : ℕ) : Represents n (2 ^ n) := by
  let e : Fin (2 ^ n) ≃ Vec n := (Fintype.equivFinOfCardEq (vec_card n)).symm
  refine ⟨fun _ => 1 / 2 ^ n, fun j => phase (e j), fun j => phase_degree (e j), ?_⟩
  intro x
  exact (walsh x).trans (e.sum_comp (fun a => ((1 : ℝ) / 2 ^ n) * sgn (eval x (phase a)))).symm

private def WalshNormal (p : Poly n) : Prop :=
  ∃ (b : ZMod 2) (L : Vec n) (Q : Fin n → Vec n), ∀ x : Vec n,
    eval x p = b + ∑ i, L i * x i +
      ∑ i, ∑ j, if i < j then Q i j * x i * x j else 0

private theorem normal_C (a : ZMod 2) : WalshNormal (C a : Poly n) := by
  refine ⟨a, fun _ => 0, fun _ _ => 0, ?_⟩
  intro x
  simp

private theorem normal_X (a : ZMod 2) (i : Fin n) : WalshNormal (C a * X i) := by
  refine ⟨0, fun k => if k = i then a else 0, fun _ _ => 0, ?_⟩
  intro x
  simp [ite_mul]

private theorem normal_pair (a : ZMod 2) (i j : Fin n) (h : i < j) :
    WalshNormal (C a * X i * X j) := by
  refine ⟨0, fun _ => 0, fun k l => if k = i ∧ l = j then a else 0, ?_⟩
  intro x
  simp only [map_mul, eval_C, eval_X, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [h]
    · intro l _ hl; simp [hl]
    · simp
  · intro k _ hk; simp [hk]
  · simp

private theorem normal_XX (a : ZMod 2) (i j : Fin n) :
    WalshNormal (C a * X i * X j) := by
  rcases lt_trichotomy i j with h | h | h
  · exact normal_pair a i j h
  · subst j
    obtain ⟨b, L, Q, hL⟩ := normal_X a i
    refine ⟨b, L, Q, ?_⟩
    intro x
    rw [← hL x]
    have sq : x i * x i = x i := by
      rcases bits (x i) with h | h <;> simp [h]
    simp only [map_mul, eval_X, mul_assoc, sq]
  · rw [mul_right_comm]
    exact normal_pair a j i h

private theorem normal_monomial (m : Fin n →₀ ℕ) (a : ZMod 2)
    (h : (m.sum fun _ e => e) ≤ 2) : WalshNormal (monomial m a) := by
  have hc : m.toMultiset.card ≤ 2 := by
    rw [Finsupp.card_toMultiset]
    exact h
  have casesM : m.toMultiset.card = 0 ∨ m.toMultiset.card = 1 ∨ m.toMultiset.card = 2 := by
    omega
  rcases casesM with h0 | h1 | h2
  · have hm := Finsupp.toMultiset_eq_iff.mp (Multiset.card_eq_zero.mp h0)
    rw [hm, Multiset.toFinsupp_zero, ← C_apply]
    exact normal_C a
  · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp h1
    rw [Finsupp.toMultiset_eq_iff.mp hi, Multiset.toFinsupp_singleton, ← C_mul_X_eq_monomial]
    exact normal_X a i
  · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp h2
    have hm : m.toMultiset = ({i} : Multiset (Fin n)) + {j} := by
      rw [Multiset.singleton_add]
      exact hij
    rw [Finsupp.toMultiset_eq_iff.mp hm, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton, monomial_add_single,
      pow_one, ← C_mul_X_eq_monomial]
    exact normal_XX a i j

private theorem normal_add {p q : Poly n} (hp : WalshNormal p) (hq : WalshNormal q) :
    WalshNormal (p + q) := by
  obtain ⟨b, L, Q, h⟩ := hp
  obtain ⟨c, M, R, g⟩ := hq
  refine ⟨b + c, fun i => L i + M i, fun i j => Q i j + R i j, ?_⟩
  intro x
  have distribute (P : Prop) [Decidable P] (u v : ZMod 2) :
      (if P then u + v else 0) = (if P then u else 0) + (if P then v else 0) := by
    by_cases hP : P <;> simp [hP]
  rw [map_add, h x, g x]
  simp only [add_mul, distribute, Finset.sum_add_distrib]
  ac_rfl

private theorem normal_sum {ι : Type} (s : Finset ι) (f : ι → Poly n) :
    (∀ i ∈ s, WalshNormal (f i)) → WalshNormal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    simpa only [map_zero] using (normal_C (n := n) 0)
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi]
    exact normal_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem normal_form (p : Poly n) (h : p.totalDegree ≤ 2) : WalshNormal p := by
  rw [p.as_sum]
  apply normal_sum
  intro m hm
  exact normal_monomial m _ ((le_totalDegree hm).trans h)

private theorem positive_term (c : ℝ) (b l q : ZMod 2) :
    c * sgn (b + l + q) = |c| * sgn ((if 0 ≤ c then b else b + 1) + l + q) := by
  by_cases hc : 0 ≤ c
  · rw [if_pos hc, abs_of_nonneg hc]
  · rw [if_neg hc, abs_of_neg (lt_of_not_ge hc),
      show b + 1 + l + q = b + l + q + 1 by ac_rfl, flip_sign, neg_mul_neg]

end OMA.WalshQuadratic

open OMA.WalshQuadratic

theorem OMA.solution : OMA.R_quadratic_uncertainty_principle_R1.H1 := by
  refine ⟨walsh_rep, ?_⟩
  intro n k hr
  obtain ⟨c, p, hp, hand⟩ := hr
  have h (j : Fin k) := normal_form (p j) (hp j)
  unfold WalshNormal at h
  choose b L Q hform using h
  refine ⟨fun j => |c j|, fun j => if 0 ≤ c j then b j else b j + 1, L, Q,
    fun j => abs_nonneg _, ?_⟩
  intro x
  rw [hand x]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hform j x]
  exact positive_term _ _ _ _
