import OMAStatements.S_oeis_a184223

namespace OMA.S_oeis_a184223

open PowerSeries Finset


/-! ## The window condition, rows and the transfer -/

/-- A row. -/
abbrev Row := Fin 2 → Fin 4

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def P (p q r s : Fin 4) : Prop :=
  3 < |((p).val + (s).val : ℤ) - ((q).val + (r).val)|

instance (p q r s : Fin 4) : Decidable (P p q r s) := by unfold P; infer_instance

/-- Row s may follow row r: every block between them satisfies P. -/
def rowOK (r s : Fin 2 → Fin 4) : Prop :=
  ∀ j j' : Fin 2, j'.val = j.val + 1 → P (r j) (r j') (s j) (s j')

instance : DecidableRel rowOK := fun r s => by unfold rowOK; infer_instance

/-- Consecutive rows allowed. -/
def Valid {m : ℕ} (x : Fin m → Fin 2 → Fin 4) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → rowOK (x i) (x i')

instance {m : ℕ} : DecidablePred (@Valid m) := fun x => by unfold Valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def cnt (n : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 2 → Fin 4)).filter Valid).card

lemma a_eq (n : ℕ) : a n = cnt n / 2 := by
  unfold a cnt
  congr 1

abbrev R := Row
abbrev Edge := rowOK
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

lemma start (n : ℕ) : cnt n = count n (fun _ => 1) := by
  rw [cnt,card_filter]
  refine sum_congr rfl (fun x _ => ?_)
  have eq : Valid x ↔ Walk x := by
    constructor
    · exact fun h i => h i.castSucc i.succ rfl
    · intro h i j hj
      let u : Fin n := ⟨i.val,by omega⟩
      rw [show i = u.castSucc from rfl,show j = u.succ from Fin.ext hj]
      exact h u
  simp only [eq]

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : cnt (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : cnt i = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r, tab 4 r + 6 * tab 1 r = 3 * tab 3 r + 3 * tab 2 r := by decide +kernel

lemma cnt_rec (k : ℕ) : cnt (k+4) + 6 * cnt (k+1) = 3 * cnt (k+3) + 3 * cnt (k+2) := by
  rw [tally 4, tally 3, tally 2, tally 1]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : cnt 1 = 30 := (small 1).trans (by decide +kernel)
lemma v2 : cnt 2 = 114 := (small 2).trans (by decide +kernel)
lemma v3 : cnt 3 = 360 := (small 3).trans (by decide +kernel)

lemma twice (n : ℕ) (hn : 1 ≤ n) : cnt n = 2*a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> norm_num [a_eq,v1,v2,v3]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
      have g := cnt_rec k
      rw [ih (k+1) (by omega) (by omega), ih (k+2) (by omega) (by omega),
        ih (k+3) (by omega) (by omega)] at g
      rw [a_eq]
      omega

lemma a_rec (m : ℕ) : (a (m+4) : ℤ) = 3*a (m+3) + 3*a (m+2) - 6*a (m+1) := by
  have h := cnt_rec m
  rw [twice _ (by omega),twice _ (by omega),twice _ (by omega),twice _ (by omega)] at h
  omega

end OMA.S_oeis_a184223

open PowerSeries OMA.S_oeis_a184223 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184223.main := by
  constructor
  · rintro (_|_|_|_|k) h <;> try omega
    simpa using a_rec k
  have a1 : a 1 = 15 := by rw [a_eq,v1]
  have a2 : a 2 = 57 := by rw [a_eq,v2]
  have a3 : a 3 = 180 := by rw [a_eq,v3]
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a1,a2,a3] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
