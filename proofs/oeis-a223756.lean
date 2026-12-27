import OMAStatements.S_oeis_a223756
import Mathlib

-- Credit: @ceejcake
open OMA.S_oeis_a223756 Finset Fin PowerSeries
abbrev N {n} (f : Fin n → Fin 4) := ∀ i j k, i < j → j < k → f j < f i → f k ≤ f j
abbrev O {n} (f : Fin n → Fin 4) := ∀ i j, i < j → f j ≤ f i
abbrev c {n} (v : Fin 4) (y : Fin n → Fin 4) : Fin (n+1) → Fin 4 := cons v y
theorem R {n} (p : (Fin (n+1) → Fin 4) → Prop) [DecidablePred p] : #{x | p x} = ∑ w, #{y | p (c w y)} := by
  simp_rw [card_filter]
  rw [← (consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  rfl
theorem u {n v w} {y : Fin n → Fin 4} : (O (c v (c w y)) ↔ w ≤ v ∧ O (c w y)) ∧ (N (c v (c w y)) ↔ v ≤ w ∧ N (c w y) ∨ w < v ∧ O (c w y)) := by
  simp [forall_fin_succ]
  grind
theorem e (n) (v : Fin 4) : (#{y : Fin n → Fin 4 | O (c v y)} : ℚ) = (![1, n+1, (n+1)*(n+2)/2, (n+1)*(n+2)*(n+3)/6] : Fin 4 → ℚ) v ∧ (#{y : Fin n → Fin 4 | N (c v y)} : ℚ) = (![(n^6+15*n^5+115*n^4+405*n^3+964*n^2+660*n+720)/720, (n+1)*(n^4+9*n^3+46*n^2+64*n+120)/120, (n+1)*(n+2)*(n^2+3*n+12)/24, (n+1)*(n+2)*(n+3)/6] : Fin 4 → ℚ) v := by
  induction n generalizing v with
  | zero => fin_cases v <;> simp <;> grind
  | succ n ih =>
    simp_rw [R, u.1, u.2, filter_or, filter_and]
    fin_cases v <;> simp [sum_univ_succ, ih] <;> grind
theorem S (L : List (Fin 4)) : IsUnimodal L ↔ N L.get := by
  constructor
  · rintro ⟨p, a, b⟩ i j k h l m
    by_cases q : j.val ≤ p
    · exact absurd (a i j h.le q) m.not_ge
    · exact b j k (by omega) l.le
  · intro h
    rcases L with _ | ⟨c, L⟩
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨p, q⟩ := Finite.exists_max (c :: L).get
    exact ⟨p.castSucc, fun i j a b => by grind [h i j p, q i], fun i j a b => by grind [h p i j, q j]⟩
theorem T (n) (x : Fin n → Fin 2 → Fin 4) (d) : (antidiag n x d).length ≤ 2 := by
  rw [antidiag, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  refine (card_le_card_of_injOn (s := {i : Fin n | i.val ≤ d ∧ d - i.val < 2}) (t := range 2) (fun i => d - i.val) ?_ ?_).trans' ?_
  · intro; simp
  · grind [Set.InjOn]
  · apply Eq.le
    simp [card, filter, univ, Fintype.elems]
    congr
    grind
theorem U (n) (x) : valid n x ↔ ∀ j, N fun i => x i j := by
  have (L : List (Fin 4)) (h : L.length ≤ 2) : IsUnimodal L := (S L).2 fun i j k => by grind
  simp [valid, this, row, T, S, col, Fin.forall_iff]
theorem A (n) : a n = #{y : Fin n → Fin 4 | N (c 0 y)}^2 := by
  rw [a, ← Fintype.card_piFinset_const _ 2]
  exact card_equiv (Equiv.piComm _) (by simp [U, forall_fin_succ])
theorem OMA.solution : type_of% @OMA.S_oeis_a223756.main := by
  constructor
  · ring_nf
    ext n
    simp [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C]
    rcases n with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp <;> simp only [A, Nat.cast_pow, (e _ _).2] <;> norm_num
    ring
  · intro n h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    qify
    simp only [A, Nat.cast_pow, (e _ _).2]
    simp
    grind
