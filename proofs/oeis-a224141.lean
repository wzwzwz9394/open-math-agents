import OMAStatements.S_oeis_a224141

-- Sum over pairs of initial rows. Prepending a row only needs the first two.
namespace OMAA224141Helpers

open OMA.S_oeis_a224141 Finset

/-- The lines of the array (the states of the transfer matrix are pairs of consecutive lines). -/
abbrev R := Fin 3 → Fin 2

instance (u v w : R) : Decidable (TriOK u v w) := by unfold TriOK; infer_instance

abbrev tri (r s t : R) : Prop := TriOK r s t

instance (u v : R) : Decidable (BlockOK u v) := by unfold BlockOK; infer_instance

abbrev compat (r s : R) : Prop := BlockOK r s

instance (u : R) : Decidable (LineOK u) := by unfold LineOK; infer_instance

abbrev ok (r : R) : Prop := LineOK r

abbrev ini (_r : R) : Prop := True

abbrev Walk2 {n : ℕ} (x : Fin (n + 2) → R) : Prop :=
  (∀ i, ok (x i)) ∧ (∀ i : Fin (n + 1), compat (x i.castSucc) (x i.succ)) ∧
    ∀ i : Fin n, tri (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ)

theorem walk2_cons (n : ℕ) (r : R) (y : Fin (n + 2) → R) :
    Walk2 (Fin.cons r y : Fin (n + 3) → R) ↔ ok r ∧ compat r (y 0) ∧ tri r (y 0) (y 1) ∧ Walk2 y := by

  simp only [Walk2, Fin.forall_fin_succ, Fin.cons_zero, Fin.castSucc_zero,
    ← Fin.succ_castSucc, Fin.cons_succ, Fin.succ_zero_eq_one]
  tauto

theorem good2_iff (n : ℕ) (x : Fin (n + 2) → R) : Good x ↔ Walk2 x ∧ ini (x 0) := by
  unfold Good
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun i => h2 i.castSucc i.succ (by simp),
      fun i => h3 i.castSucc.castSucc i.succ.castSucc i.succ.succ (by simp) (by simp)⟩, trivial⟩
  · rintro ⟨⟨h1, h2, h3⟩, -⟩
    refine ⟨?_, ?_, ?_⟩
    · exact h1
    · intro i j hij
      have hi : (i : ℕ) < n + 1 := by have := j.isLt; omega
      have e1 : (⟨i, hi⟩ : Fin (n + 1)).castSucc = i := Fin.ext rfl
      have e2 : (⟨i, hi⟩ : Fin (n + 1)).succ = j := Fin.ext (by simp [hij])
      have := h2 ⟨i, hi⟩
      rw [e1, e2] at this
      exact this
    · intro i j l hij hjl
      have hi : (i : ℕ) < n := by have := l.isLt; omega
      have e1 : (⟨i, hi⟩ : Fin n).castSucc.castSucc = i := Fin.ext rfl
      have e2 : (⟨i, hi⟩ : Fin n).succ.castSucc = j := Fin.ext (by simp [hij])
      have e3 : (⟨i, hi⟩ : Fin n).succ.succ = l := Fin.ext (by simp [hjl, hij])
      have := h3 ⟨i, hi⟩
      rw [e1, e2, e3] at this
      exact this


def count (n : ℕ) (f : R → R → ℕ) :=
  ∑ x : Fin (n+2) → R, if Walk2 x then f (x 0) (x 1) else 0

def push (f : R → R → ℕ) (u v : R) :=
  ∑ r, if ok r ∧ compat r u ∧ tri r u v then f r u else 0

lemma count_succ (n : ℕ) (f : R → R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+3) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk2 (Fin.cons r x : Fin (n+3) → R) then f r (x 0) else 0) = _
  by_cases h : Walk2 x
  · simp only [walk2_cons, iff_true_intro h, and_true, if_true]
  · simp only [walk2_cons, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a (n+2) = count n (fun _ _ => 1) := by
  have e : {x : Fin (n+2) → R // Good x} ≃ {x : Fin (n+2) → R // Walk2 x} :=
    (Equiv.refl _).subtypeEquiv (fun x => by simp [good2_iff, ini])
  unfold a count
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 2) → ℕ) :
    ∑ v, f v = ∑ x : Fin 2, ∑ w : Fin m → Fin 2, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, f ![x0, x1, x2] := by
  have last (g : (Fin 0 → Fin 2) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2] := by
  funext i
  fin_cases i <;> rfl

-- Equal vectors of prefix counts share a field. Values on invalid pairs are immaterial.
def code (r : R) := ((r 0).val*2 + (r 1).val)*2 + (r 2).val

def field (p b : ℕ) (u v : R) :=
  let j := (0x8000006c0000000000482000600600480480200410241249 >>> (3 * (code u*8 + code v))) % 8
  (p >>> (b*j)) % 2^b

def tab (i : ℕ) : R → R → ℕ :=
  [(fun _ _ => 1), field 0x7888 3, field 0x1548c20 5, field 0x2f404040 6, field 0x593214080 7].getD i (fun _ _ => 0)

abbrev valid (u v : R) := ok u ∧ ok v ∧ compat u v

lemma first {n : ℕ} {x : Fin (n+2) → R} (h : Walk2 x) : valid (x 0) (x 1) :=
  ⟨h.1 0, h.1 1, h.2.1 0⟩

set_option maxHeartbeats 2400000 in
lemma steps : ∀ i < 4, ∀ a b c d e g : Fin 2,
    let u : R := ![a,b,c]
    let v : R := ![d,e,g]
    valid u v →
      (∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2, let r : R := ![x,y,z]
       if ok r ∧ compat r u ∧ tri r u v then tab i r u else 0) = tab (i+1) u v := by decide +kernel

lemma step (i : ℕ) (hi : i < 4) (u v : R) (h : valid u v) : push (tab i) u v = tab (i+1) u v := by
  unfold push
  rw [allRows, eta u, eta v]
  rw [eta u, eta v] at h
  exact steps i hi (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) h

lemma tally (i : ℕ) (hi : i ≤ 4) (n : ℕ) : a (n+2+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+2+i.succ = n+1+2+i by omega, ih (by omega), count_succ]
    unfold count
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs with h
    · exact step i hi _ _ (first h)
    · rfl

lemma rel (u v : R) (hv : valid u v) : tab 4 u v + 6 * tab 2 u v + tab 0 u v = 4 * tab 3 u v + 4 * tab 1 u v := by
  have h : ∀ a b c d e g : Fin 2,
      let u : R := ![a,b,c]
      let v : R := ![d,e,g]
      valid u v → tab 4 u v + 6 * tab 2 u v + tab 0 u v = 4 * tab 3 u v + 4 * tab 1 u v := by decide +kernel
  rw [eta u, eta v] at hv ⊢
  exact h (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) hv

lemma recN (n : ℕ) : a (n + 2 + 4) + 6 * a (n + 2 + 2) + a (n + 2 + 0) = 4 * a (n + 2 + 3) + 4 * a (n + 2 + 1) := by
  rw [tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), tally 0 (by decide)]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · exact rel _ _ (first h)
  · simp

lemma v1 : a 1 = 7 := by
  have e : {x : Fin 1 → R // Good x} ≃ {r : R // ok r} :=
    (Equiv.funUnique (Fin 1) R).subtypeEquiv (fun x => by
      simp [Good, Equiv.funUnique, ok])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, allRows]
  decide +kernel

lemma small (i : ℕ) (hi : i ≤ 4) : a (2+i) =
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, ∑ e : Fin 2, ∑ g : Fin 2,
      if Walk2 ![![a,b,c], ![d,e,g]] then tab i ![a,b,c] ![d,e,g] else 0 := by
  rw [tally i hi 0, count, ← (finTwoArrowEquiv R).symm.sum_comp, Fintype.sum_prod_type]
  simp only [allRows]
  rfl

lemma v2 : a 2 = 22 := (small 0 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 49 := (small 1 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 92 := (small 2 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 155 := (small 3 (by decide)).trans (by decide +kernel)

theorem a_rec : ∀ m : ℕ, 5 ≤ m →
    (a m : ℤ) = 4 * (a (m - 1) : ℤ) - 6 * (a (m - 2) : ℤ) +
      4 * (a (m - 3) : ℤ) - (a (m - 4) : ℤ) := by
  rintro (_|_|_|_|_|_|n) h <;> try omega
  · norm_num [v1, v2, v3, v4, v5]
  have h := recN n
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 2400000 in
theorem closed0 : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = (2 / 3) * (n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 + (13 / 3) * (n : ℚ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 5
    · interval_cases n <;> norm_num [v1, v2, v3, v4]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := a_rec (n+5) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega), ih (n+2) (by omega) (by omega), ih (n+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have den : (1-X : PowerSeries ℚ) ^ 4 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 := by ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp), den]
  ext (_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := a_rec (n+5) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA224141Helpers

open OMA.S_oeis_a224141 OMAA224141Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a224141.main :=
  ⟨a_rec, gf_eq, closed0⟩
