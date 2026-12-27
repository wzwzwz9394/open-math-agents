import OMAStatements.S_oeis_a250762

namespace OMAA250762Helpers
open OMA.S_oeis_a250762 Finset
abbrev R := Fin 8 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := blk a b c e

abbrev Edge (u v : R) : Prop := ∀ i : Fin 7, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  let e : (Fin 8 → Fin (n+1) → Fin 3) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := good)
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [← Fintype.card_subtype, Fintype.card_congr same, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, f ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 3 → ℕ) := f 0 + f 1 + f 2

lemma tot_eq (f : Fin 3 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_three f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  tot (fun x6 => if cell x5 (r 5) x6 (r 6) then
  tot (fun x7 => if cell x6 (r 6) x7 (r 7) then
  f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) ∧ cell x6 (r 6) x7 (r 7) then f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Source: the digit extraction lemma in proofs/oeis-a250819.lean.
theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (L : ℕ) (f : Fin L → ℕ), (∀ q, f q < B) →
    ∀ q : Fin L, (∑ i, f i * B ^ (i : ℕ)) / B ^ (q : ℕ) % B = f q
  | 0, _, _, q => q.elim0
  | L + 1, f, hf, q => by
    rw [Fin.sum_univ_succ]
    have hs : ∑ i : Fin L, f i.succ * B ^ ((i.succ : Fin (L + 1)) : ℕ) =
        B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hs]
    simp only [Fin.val_zero, pow_zero, mul_one]
    refine Fin.cases ?_ (fun q => ?_) q
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (f 0 + B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ)) / B = ∑ i : Fin L, f i.succ * B ^ (i : ℕ) by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]]
      exact digit_sum B hB L (fun i => f i.succ) (fun i => hf i.succ) q


-- The index after each coordinate identifies prefixes giving identical tables on
-- all remaining coordinates. Each final entry packs the counts for lengths 1..3.
def packed (r : R) :=
  let i0 := (0x530430210860760210530430210 >>> (4*(((r 0).val*3+(r 1).val)*3+(r 2).val))) % 16
  let i1 := (0xda0ca0ba0960860760530430210 >>> (4*(i0*3+(r 3).val))) % 16
  let i2 := (0x26f049e08bc10781ca035406280b50126020c0398051808300820 >>> (5*(i1*3+(r 4).val))) % 32
  let i3 := (0xd5419a831505ea0b54147826f049e08bc10781ca035406280b50126020c0398051808300820 >>> (5*(i2*3+(r 5).val))) % 32
  let i4 := (0x2270085c0207007dc01e70075c01b5406950195406150175405950143c04cf0123c044f0103c038a00d28030a00b2802460081801c60050c0103002040 >>> (6*(i3*3+(r 6).val))) % 64
  let i5 := (0x29380a0e02738094e02238078e0183809cb0262c090b0232c084b01c2c054b0202407c901d2406c901624048901a1c06470171c05070101c050501314044500c1403c400d100284008080182003040 >>> (6*(i4*3+(r 7).val))) % 64
  (0x30eb61a5a55231a42685b30478aa3c871446108277b9d446eb380899a620f2f8b61c5c16036af2a86d52510ca689618489182c8821055043f0a1a86c13398e024701b848bc300896c5a0f2a8a81c46120348c23060e83c0b1b870141c098286219048b830090c84412220901c260d038701e060802c0c16060141a09028280e040501806070280c0803010040201 >>> (27 * i5)) % 2^27

def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else (packed r >>> ((i-1)*9)) % 512

abbrev B : ℕ := 3359233
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 3, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 512 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 512 := by
      apply sum_le_sum
      intro t _
      split
      · exact (bound _ _).le
      · simp
    _ < B := by simp [B, R]

lemma pack_push (r : R) : push (pack tab) r = pack (fun i => push (tab i)) r := by
  unfold push pack
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

-- One weighted sum checks all 3 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3,
    transfer (pack tab) ![x0, x1, x2, x3, x4, x5, x6, x7] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  intro x0 x1
  fin_cases x0 <;> fin_cases x1 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 3) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 3 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 3 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 512 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 3) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 3) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, tab i ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 3 r + 3 * tab 1 r = 3 * tab 2 r + tab 0 r := by
  have h : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6, x7]
      tab 3 r + 3 * tab 1 r = 3 * tab 2 r + tab 0 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)

lemma recN (n : ℕ) : a (n + 3) + 3 * a (n + 1) = 3 * a (n + 2) + a n := by
  rw [tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 29012 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 67356 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 121593 := (small 3 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rintro (_|_|_|_|n) h <;> try omega
  have h := recN (n+1)
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X * (29012 - 19680 * X + 6561 * X ^ 2) := by
  have den : (1-X : PowerSeries ℚ) ^ 3 = 1 - 3 * X + 3 * X ^ 2 - X ^ 3 := by ring
  rw [den]
  ext (_|_|_|_|n) <;>
    simp [v1, v2, v3, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+4) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250762Helpers

open OMA.S_oeis_a250762 OMAA250762Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250762.main :=
  ⟨gen, rec0⟩
