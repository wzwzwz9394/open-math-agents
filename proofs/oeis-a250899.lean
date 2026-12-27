import OMAStatements.S_oeis_a250899

open OMA.S_oeis_a250899 PowerSeries

namespace P250899

abbrev Col := Fin 2 → Fin 3

def ok (c d : Col) : Prop := CellOK ((c 0 : ℕ) : ℤ) ((d 0 : ℕ) : ℤ) ((c 1 : ℕ) : ℤ) ((d 1 : ℕ) : ℤ)

instance (c d : Col) : Decidable (ok c d) := by unfold ok CellOK; infer_instance

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, ok (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

def e (n : ℕ) : {x : Fin 2 → Fin (n + 1) → Fin 3 // ∀ i : Fin 1, ∀ j : Fin n,
    CellOK ((x i.castSucc j.castSucc : ℕ) : ℤ) ((x i.castSucc j.succ : ℕ) : ℤ) ((x i.succ j.castSucc : ℕ) : ℤ) ((x i.succ j.succ : ℕ) : ℤ)} ≃
    {y : Fin (n + 1) → Col // V n y} :=
  Equiv.subtypeEquiv (Equiv.piComm _) (fun x => by
    constructor
    · intro h j
      exact h 0 j
    · intro h i j
      fin_cases i
      exact h j)

theorem card_eq (n : ℕ) : a n = ∑ f : Fin (n + 1) → Col, if V n f then 1 else 0 := by
  rw [a, Nat.card_congr (e n), Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem V_cons (m : ℕ) (r : Col) (y : Fin (m + 1) → Col) :
    V (m + 1) (Fin.cons r y : Fin (m + 2) → Col) ↔ ok r (y 0) ∧ V m y := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Col) → ℕ) :
    ∑ f, F f = ∑ x : Col, ∑ g : Fin n → Col, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ => Col)).sum_comp, Fintype.sum_prod_type]
  rfl

open Finset

def W : ℕ → Col → ℕ
  | 0,_ => 1
  | n+1,r => ∑ s, if ok r s then W n s else 0

lemma value (n : ℕ) : a n = ∑ r, W n r := by
  rw [card_eq,sum_cons]
  refine sum_congr rfl fun r _ => ?_
  induction n generalizing r with
  | zero => simp [V,W]
  | succ n ih =>
    rw [sum_cons,W]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : ok r s <;> simp [V_cons,h,← ih]

-- All nine continuation counts satisfy the same recurrence.
lemma step (n : ℕ) (r : Col) :
    W (n+5) r + 31*W (n+3) r + 40*W (n+1) r =
      9*W (n+4) r + 51*W (n+2) r + 12*W n r := by
  induction n generalizing r with
  | zero =>
    exact (by decide +kernel : ∀ c, W 5 c + 31*W 3 c + 40*W 1 c =
      9*W 4 c + 51*W 2 c + 12*W 0 c) r
  | succ n ih =>
    rw [W,W.eq_2 r (n+4),W.eq_2 r (n+3),W.eq_2 r (n+2),W.eq_2 r (n+1),W.eq_2 r n]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split
    · exact ih s
    · simp

theorem aval (n : ℕ) : (a n : ℚ) = (7 - 2 ^ (4 + n) + 3 ^ (3 + n) + (2 + 2 ^ (3 + n)) * (n : ℚ)) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n<5
    · interval_cases n <;> rw [value] <;> decide +kernel
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    have e : a (m+5)+31*a (m+3)+40*a (m+1) = 9*a (m+4)+51*a (m+2)+12*a m := by
      simp only [value,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun r _ => step m r
    qify at e
    rw [ih (m+4) (by omega),ih (m+3) (by omega),ih (m+2) (by omega),
      ih (m+1) (by omega),ih m (by omega)] at e
    push_cast at e ⊢
    linear_combination e

end P250899

open P250899 in
open PowerSeries in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250899.main := by
  refine ⟨?_, ?_, fun n _ => aval n⟩
  · rintro (_|_|_|_|_|_|k) h <;> try omega
    qify
    simp [aval]
    ring
  · rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ext (_|_|_|_|_|_|m) <;>
      simp [pow_succ,mul_add,mul_sub,add_mul,sub_mul,← mul_assoc,coeff_succ_mul_X,
        coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _),aval] <;> norm_num
    ring
