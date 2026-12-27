import OMAStatements.S_oeis_a207065
-- Based on the original row decomposition by @Salofe (PR #22156).

/-!
Rows read left to right avoid 001 and 010: exactly fourteen rows of length 5 do. Columns read top
to bottom avoid 001 and 101, that is, a 0 with a row above it is followed by a 0: every row from
the second one on is pointwise below the previous row. So an array is a free valid top row
followed by a pointwise nonincreasing chain of valid rows, and the chains are counted state by
state.
-/

namespace OMA.Helpers

open OMA.S_oeis_a207065 Finset

/-- A row of the array. -/
abbrev Row := Fin 5 → Fin 2

/-- Entry of a row, with a natural index (`0` outside). -/
def rg (v : Row) (j : ℕ) : ℕ := if h : j < 5 then (v ⟨j, h⟩ : ℕ) else 0

/-- The horizontal condition on one row. -/
def HOK (v : Row) : Prop :=
  ∀ j < 3, (rg v j, rg v (j + 1), rg v (j + 2)) ≠ (0, 0, 1) ∧
    (rg v j, rg v (j + 1), rg v (j + 2)) ≠ (0, 1, 0)

instance decHOK (v : Row) : Decidable (HOK v) := by
  unfold HOK
  infer_instance

/-- The pointwise order on rows. -/
def rle (x y : Row) : Prop := ∀ c, x c ≤ y c

instance decRle (x y : Row) : Decidable (rle x y) := by
  unfold rle
  infer_instance

theorem rle_trans {x y z : Row} (h1 : rle x y) (h2 : rle y z) : rle x z :=
  fun c => le_trans (h1 c) (h2 c)

theorem get_eq {r : ℕ} (x : Fin r → Row) (i : ℕ) (hi : i < r) (j : ℕ) :
    OMA.S_oeis_a207065.get x i j = rg (x ⟨i, hi⟩) j := by
  unfold OMA.S_oeis_a207065.get rg
  by_cases hj : j < 5
  · simp [hi, hj]
  · simp [hj]

theorem rg_fin (v : Row) (c : Fin 5) : rg v c.val = (v c : ℕ) := by
  simp [rg, c.isLt]

theorem bit3 : ∀ a b c : Fin 2,
    (((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 0, 1) ∧ ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (1, 0, 1)) ↔ c ≤ b := by
  decide

theorem avoids_iff {r : ℕ} (x : Fin r → Row) :
    avoids x = true ↔ (∀ i : Fin r, HOK (x i)) ∧
      ∀ (i : ℕ) (h : i + 2 < r), rle (x ⟨i + 2, h⟩) (x ⟨i + 1, by omega⟩) := by
  unfold avoids
  rw [decide_eq_true_iff]
  apply and_congr
  · constructor
    · intro h i j hj
      have := h i.val i.isLt j (by omega)
      rwa [get_eq x i.val i.isLt, get_eq x i.val i.isLt, get_eq x i.val i.isLt] at this
    · intro h i hi j hj
      rw [get_eq x i hi, get_eq x i hi, get_eq x i hi]
      exact h ⟨i, hi⟩ j (by omega)
  · constructor
    · intro h i hi c
      have := h i (by omega) c.val c.isLt
      rw [get_eq x i (by omega), get_eq x (i + 1) (by omega), get_eq x (i + 2) hi, rg_fin,
        rg_fin, rg_fin] at this
      exact (bit3 _ _ _).1 this
    · intro h i hi j hj
      rw [get_eq x i (by omega), get_eq x (i + 1) (by omega), get_eq x (i + 2) (by omega)]
      have := (bit3 (x ⟨i, by omega⟩ ⟨j, hj⟩) (x ⟨i + 1, by omega⟩ ⟨j, hj⟩)
        (x ⟨i + 2, by omega⟩ ⟨j, hj⟩)).2 (h i (by omega) ⟨j, hj⟩)
      have e : ∀ v : Row, rg v j = (v ⟨j, hj⟩ : ℕ) := fun v => rg_fin v ⟨j, hj⟩
      rw [e, e, e]
      exact this

/-- A pointwise nonincreasing chain of valid rows. -/
def Chain {m : ℕ} (g : Fin m → Row) : Prop :=
  (∀ i, HOK (g i)) ∧ ∀ (i : ℕ) (h : i + 1 < m), rle (g ⟨i + 1, h⟩) (g ⟨i, by omega⟩)

noncomputable instance decChain {m : ℕ} (g : Fin m → Row) : Decidable (Chain g) :=
  Classical.dec _

theorem avoids_cons {m : ℕ} (p : Row) (g : Fin m → Row) :
    avoids (Fin.cons p g : Fin (m + 1) → Row) = true ↔ HOK p ∧ Chain g := by
  rw [avoids_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h i hi
    have := h i (by omega)
    exact this
  · intro h i hi
    exact h i (by omega)

theorem chain_cons {m : ℕ} (q : Row) (g : Fin (m + 1) → Row) :
    Chain (Fin.cons q g : Fin (m + 2) → Row) ↔ HOK q ∧ rle (g 0) q ∧ Chain g := by
  constructor
  · rintro ⟨hr, hc⟩
    have h0 := hc 0 (by omega)
    refine ⟨hr 0, h0, fun i => hr i.succ, fun i hi => hc (i + 1) (by omega)⟩
  · rintro ⟨hq, hgq, hr, hc⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hq
      · exact hr j
    · cases i with
      | zero => exact hgq
      | succ i => exact hc i (by omega)

theorem chain_one (g : Fin 1 → Row) : Chain g ↔ HOK (g 0) := by
  constructor
  · exact fun h => h.1 0
  · intro h
    refine ⟨fun i => ?_, fun i hi => absurd hi (by omega)⟩
    rw [Subsingleton.elim i 0]
    exact h

/-- Number of chains of `k + 1` rows starting with `q`. -/
noncomputable def E (k : ℕ) (q : Row) : ℕ :=
  ∑ g : Fin k → Row, if Chain (Fin.cons q g : Fin (k + 1) → Row) then 1 else 0

theorem E_zero (q : Row) : E 0 q = if HOK q then 1 else 0 := by
  unfold E
  rw [Fintype.sum_unique]
  exact if_congr (chain_one _) rfl rfl

theorem E_succ (k : ℕ) (q : Row) :
    E (k + 1) q = if HOK q then ∑ q' : Row, (if rle q' q then E k q' else 0) else 0 := by
  unfold E
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun x => if Chain (Fin.cons q (Fin.cons x.1 x.2) : Fin (k + 2) → Row) then 1 else 0)
    (fun g => by simp), Fintype.sum_prod_type]
  by_cases h : HOK q
  · simp only [chain_cons,Fin.cons_zero,h,true_and,if_true]
    exact sum_congr rfl fun p _ => by split_ifs with hp <;> simp [hp]
  · simp [chain_cons,h]

theorem HOK_count : (∑ q : Row, if HOK q then 1 else 0) = 14 := by
  decide

theorem a_eq (m : ℕ) : a (m + 1) = 14 * ((∑ g : Fin m → Row, if Chain g then 1 else 0 : ℕ) : ℤ) := by
  unfold a
  rw [Finset.card_filter, Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun x => if avoids (Fin.cons x.1 x.2 : Fin (m + 1) → Row) = true then 1 else 0)
    (fun A => by simp), Fintype.sum_prod_type]
  have h2 : ∀ (p : Row) (g : Fin m → Row),
      (if avoids (Fin.cons p g : Fin (m + 1) → Row) = true then 1 else 0) =
        (if HOK p then 1 else 0) * (if Chain g then 1 else 0) := by
    intro p g
    rw [ite_zero_mul_ite_zero, one_mul]
    exact if_congr (avoids_cons p g) rfl rfl
  simp only [h2, ← Finset.sum_mul_sum, HOK_count]
  push_cast
  rfl

theorem chain_zero : (∑ g : Fin 0 → Row, if Chain g then 1 else 0) = 1 := by
  rw [Fintype.sum_unique]
  rw [if_pos]
  exact ⟨fun i => i.elim0, fun i hi => absurd hi (by omega)⟩

theorem chain_succ (k : ℕ) : (∑ g : Fin (k + 1) → Row, if Chain g then 1 else 0) = ∑ q : Row, E k q := by
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Row).symm _
    (fun x => if Chain (Fin.cons x.1 x.2 : Fin (k + 1) → Row) then 1 else 0) (fun A => by simp),
    Fintype.sum_prod_type]
  rfl

-- The recursion is linear in the continuation counts. A finite-difference
-- identity verified on the initial vector propagates through every step.
def V : ℕ → Row → ℕ
  | 0,q => if HOK q then 1 else 0
  | k+1,q => ∑ p ∈ univ.filter (fun p => HOK q ∧ rle p q), V k p

theorem EV (k : ℕ) : E k = V k := by
  induction k with
  | zero => exact funext E_zero
  | succ k ih =>
    ext q
    rw [E_succ,ih,V,sum_filter]
    by_cases h : HOK q <;> simp [h]

def Cnt : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ q, V n q

theorem count (n : ℕ) : a (n+1) = 14 * Cnt n := by
  rw [a_eq]
  cases n
  · rw [chain_zero,Cnt]
  · rw [chain_succ,EV,Cnt]

set_option maxHeartbeats 1200000 in
theorem vr (n : ℕ) : ∀ q, V (n+6) q + 15*V (n+4) q + 15*V (n+2) q + V n q =
    6*V (n+5) q + 20*V (n+3) q + 6*V (n+1) q := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro q
    simp only [V,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simpa only [V,mul_sum,← sum_add_distrib] using ih p

theorem cr (n : ℕ) : Cnt (n+6) + 15*Cnt (n+4) + 15*Cnt (n+2) + Cnt n =
    6*Cnt (n+5) + 20*Cnt (n+3) + 6*Cnt (n+1) := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    simp only [Cnt,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => vr n p

theorem init : a 1 = 14 ∧ a 2 = 196 ∧ a 3 = 896 ∧ a 4 = 2688 ∧ a 5 = 6398 ∧ a 6 = 13132 := by
  rw [count 0,count 1,count 2,count 3,count 4,count 5]
  decide +kernel

end OMA.Helpers

open OMA.Helpers OMA.S_oeis_a207065 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a207065.main := by
  have ar (n : ℕ) : (a (n+7) : ℚ) = 6*a (n+6) - 15*a (n+5) + 20*a (n+4) - 15*a (n+3) + 6*a (n+2) - a (n+1) := by
    have h := cr n
    qify at h
    simp only [count,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    linear_combination 14*h
  constructor
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩ := init
    ring_nf
    ext (_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,h0,h1,h2,h3,h4,h5] <;> try norm_num
    linear_combination ar m
  · rintro (_|_|_|_|_|_|_|m) hn <;> try omega
    exact ar m
