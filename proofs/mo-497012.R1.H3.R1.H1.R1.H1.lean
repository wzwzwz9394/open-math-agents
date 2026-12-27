import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open LaurentPolynomial (T)

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H1

private abbrev L := LaurentPolynomial ℤ

open Classical in
private noncomputable def sphericalBar {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) : M.Group →₀ L :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := if IsDominant M xs then
        inverseSimpleTerms x xs true (decide (M.toCoxeterSystem.length x <
          M.toCoxeterSystem.length xs))
      else [(x, 1, 1)]
      terms.foldl (fun acc (y, e, a) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C a * T e)) 0)
    (Finsupp.single 1 1)

open Classical in
private def spherical {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : Prop :=
  c x = 1 ∧
  (∀ y, y ≠ x →
    if IsDominant M y ∧ bruhatLE M y x then
      ∃ p : Polynomial ℤ, c y = T 1 * p.toLaurent
    else c y = 0) ∧
  c = c.sum (fun y p => LaurentPolynomial.invert p •
    sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))

private noncomputable def twist {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : M.Group →₀ L :=
  c.sum fun y p => Finsupp.single y ((-1 : L) ^
    (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert p)

private theorem twist_apply {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x y : M.Group)
    (c : M.Group →₀ L) :
    twist M x c y = (-1 : L) ^
      (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert (c y) := by
  classical
  simp only [twist, Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hy : y ∈ c.support
  · rw [Finset.sum_eq_single_of_mem y hy]
    · simp
    · intro i hi hiy
      exact Finsupp.single_eq_of_ne hiy.symm
  · have hz := Finsupp.notMem_support_iff.mp hy
    rw [hz, map_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    exact Finsupp.single_eq_of_ne (fun he => hy (he.symm ▸ hi))



private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] private theorem other_other (i : Fin 2) : other (other i) = i := by
  fin_cases i <;> decide

private theorem other_ne (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private theorem eq_other_of_ne {i j : Fin 2} (h : j ≠ i) : j = other i := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private def direction (i : Fin 2) : ℤ := if i = 0 then 1 else -1

@[simp] private theorem direction_other (i : Fin 2) : direction (other i) = -direction i := by
  fin_cases i <;> decide

/-- Reflections on the integer indices of the alcoves. -/
private def reflect (i : Fin 2) : Equiv.Perm ℤ where
  toFun z := direction i - z
  invFun z := direction i - z
  left_inv z := by
    change direction i - (direction i - z) = z
    omega
  right_inv z := by
    change direction i - (direction i - z) = z
    omega

variable (M : CoxeterMatrix (Fin 2))

variable (hm : ∀ i j, i ≠ j → M.M i j = 0)

include hm in
private theorem reflectLiftable : CoxeterMatrix.IsLiftable M reflect := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [M.diagonal, pow_one]
    ext z
    change direction i - (direction i - z) = z
    omega
  · rw [hm i j h, pow_zero]

private def action : M.Group →* Equiv.Perm ℤ := M.toCoxeterSystem.lift ⟨reflect, reflectLiftable M hm⟩

@[simp] private theorem action_simple (i : Fin 2) : action M hm (M.toCoxeterSystem.simple i) = reflect i :=
  M.toCoxeterSystem.lift_apply_simple (reflectLiftable M hm) i

@[simp] private theorem act_cons (i : Fin 2) (w : List (Fin 2)) :
    action M hm (M.toCoxeterSystem.wordProd (i :: w)) 0 = direction i - action M hm (M.toCoxeterSystem.wordProd w) 0 := by
  rw [M.toCoxeterSystem.wordProd_cons, map_mul, action_simple]
  rfl

private def alt (i : Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => i :: alt (other i) n

private def next (i : Fin 2) : ℕ → Fin 2
  | 0 => i
  | n + 1 => next (other i) n

@[simp] private theorem alt_length (i : Fin 2) (n : ℕ) : (alt i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [alt, ih]

@[simp] private theorem next_succ (i : Fin 2) (n : ℕ) : next i (n + 1) = other (next i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ih (other i)

private theorem alt_concat (i : Fin 2) (n : ℕ) :
    (alt i n).concat (next i n) = alt i (n + 1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [alt, next, List.concat_cons, ih]

private theorem alt_sublist (i : Fin 2) {m n : ℕ} (h : m ≤ n) :
    (alt i m).Sublist (alt i n) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step h ih =>
    rw [← alt_concat, List.concat_eq_append]
    exact ih.trans (List.sublist_append_left _ _)

@[simp] private theorem act_alt (i : Fin 2) (n : ℕ) :
    action M hm (M.toCoxeterSystem.wordProd (alt i n)) 0 = direction i * (n : ℤ) := by
  induction n generalizing i with
  | zero => simp [alt]
  | succ n ih => simp only [alt, act_cons, ih, direction_other, Nat.cast_succ]; ring

private theorem act_bound (w : List (Fin 2)) :
    (action M hm (M.toCoxeterSystem.wordProd w) 0).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [act_cons, List.length_cons]
    calc
      _ ≤ (direction i).natAbs + (action M hm (M.toCoxeterSystem.wordProd w) 0).natAbs := Int.natAbs_sub_le _ _
      _ ≤ _ := by
        have hi : (direction i).natAbs = 1 := by fin_cases i <;> decide
        omega

include hm in
private theorem alt_reduced (i : Fin 2) (n : ℕ) : M.toCoxeterSystem.IsReduced (alt i n) := by
  apply Nat.le_antisymm (M.toCoxeterSystem.length_wordProd_le _)
  obtain ⟨w, hw, he⟩ := M.toCoxeterSystem.exists_isReduced (M.toCoxeterSystem.wordProd (alt i n))
  rw [he, hw.eq]
  have hb := act_bound M hm w
  rw [← he, act_alt, Int.natAbs_mul, Int.natAbs_natCast] at hb
  have hi : (direction i).natAbs = 1 := by fin_cases i <;> decide
  simpa [hi] using hb

private theorem reduced_cons (i : Fin 2) (w : List (Fin 2)) (h : M.toCoxeterSystem.IsReduced (i :: w)) :
    i :: w = alt i (w.length + 1) := by
  induction w generalizing i with
  | nil => rfl
  | cons j w ih =>
    have htail : M.toCoxeterSystem.IsReduced (j :: w) := h.drop 1
    have hn : j ≠ i := by
      rintro rfl
      have hh := h.eq
      rw [M.toCoxeterSystem.wordProd_cons, M.toCoxeterSystem.wordProd_cons, M.toCoxeterSystem.simple_mul_simple_cancel_left] at hh
      have := M.toCoxeterSystem.length_wordProd_le w
      simp only [List.length_cons] at hh
      omega
    rw [ih j htail, eq_other_of_ne hn, alt_length]
    rfl

private def alcove (n : ℕ) : M.Group := M.toCoxeterSystem.wordProd (alt 0 n)

@[simp] private theorem alcove_zero : alcove M 0 = 1 := rfl

include hm in
@[simp] private theorem length_alcove (n : ℕ) : M.toCoxeterSystem.length (alcove M n) = n := by
  simpa [alcove] using (alt_reduced M hm 0 n).eq

include hm in
private theorem alcove_injective : Function.Injective (alcove M) := by
  intro i j h
  simpa [length_alcove M hm] using congrArg M.toCoxeterSystem.length h

private theorem alcove_mul_next (n : ℕ) :
    alcove M n * M.toCoxeterSystem.simple (next 0 n) = alcove M (n + 1) := by
  rw [alcove, alcove, ← M.toCoxeterSystem.wordProd_concat, alt_concat]

private theorem alcove_mul_prev (n : ℕ) :
    alcove M (n + 1) * M.toCoxeterSystem.simple (next 0 n) = alcove M n := by
  rw [← alcove_mul_next, M.toCoxeterSystem.simple_mul_simple_cancel_right]

include hm in
private theorem choose_word (n : ℕ) :
    Classical.choose (M.toCoxeterSystem.exists_isReduced (alcove M n)) = alt 0 n := by
  obtain ⟨hr, he⟩ := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced (alcove M n))
  generalize hw : Classical.choose (M.toCoxeterSystem.exists_isReduced (alcove M n)) = w at hr he ⊢
  have hl := hr.eq
  rw [← he, length_alcove M hm] at hl
  cases w with
  | nil => simp at hl; simp [hl, alt]
  | cons i w =>
    have hh := reduced_cons M i w hr
    rw [hh, ← List.length_cons, ← hl] at he ⊢
    have ha := congrArg (fun y => action M hm y 0) he
    change action M hm (M.toCoxeterSystem.wordProd (alt 0 n)) 0 = action M hm (M.toCoxeterSystem.wordProd (alt i n)) 0 at ha
    rw [act_alt, act_alt] at ha
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · simp [direction] at ha
        simp at hl
        omega
    simp [hi]


open LaurentPolynomial (T)

include hm in
private theorem dominant_alcove (n : ℕ) : IsDominant M (alcove M n) := by
  intro i hi
  have hei : i = 1 := by
    fin_cases i
    · exact (hi rfl).elim
    · rfl
  subst i
  change M.toCoxeterSystem.length (alcove M n) < M.toCoxeterSystem.length (M.toCoxeterSystem.simple 1 * alcove M n)
  rw [length_alcove M hm]
  have hw : M.toCoxeterSystem.simple 1 * alcove M n = M.toCoxeterSystem.wordProd (alt 1 (n + 1)) := by
    rw [alt, M.toCoxeterSystem.wordProd_cons]
    rfl
  rw [hw, (alt_reduced M hm 1 (n + 1)).eq, alt_length]
  omega

private theorem dominant_index (x : M.Group) (hx : IsDominant M x) :
    x = alcove M (M.toCoxeterSystem.length x) := by
  obtain ⟨w, hw, he⟩ := M.toCoxeterSystem.exists_isReduced x
  rw [he, hw.eq]
  cases w with
  | nil => rfl
  | cons i w =>
    have hi : i = 0 := by
      by_contra hi
      have hl := hx i (fun hv => hi (Fin.ext hv))
      change M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.toCoxeterSystem.simple i * x) at hl
      rw [he, hw.eq, M.toCoxeterSystem.wordProd_cons, M.toCoxeterSystem.simple_mul_simple_cancel_left] at hl
      have := M.toCoxeterSystem.length_wordProd_le w
      simp only [List.length_cons] at hl
      omega
    subst i
    rw [reduced_cons M 0 w hw, alt_length]
    rfl

include hm in
private theorem bruhat_alcove {m n : ℕ} (h : m ≤ n) :
    bruhatLE M (alcove M m) (alcove M n) :=
  ⟨alt 0 m, alt 0 n, alt_sublist 0 h, alt_reduced M hm 0 m, alt_reduced M hm 0 n, rfl, rfl⟩

private noncomputable abbrev v : L := T 1
private noncomputable abbrev vi : L := T (-1)

@[simp] private theorem v_vi : v * vi = 1 := by
  rw [← LaurentPolynomial.T_add]
  simp

@[simp] private theorem vi_v : vi * v = 1 := by
  rw [mul_comm]
  exact v_vi

private noncomputable def e (n : ℕ) : M.Group →₀ L := Finsupp.single (alcove M n) 1

private noncomputable def col : ℕ → M.Group →₀ L
  | 0 => e M 0
  | n + 1 => e M (n + 1) + v • col n

private noncomputable def prev : ℕ → M.Group →₀ L
  | 0 => 0
  | n + 1 => col M n

private theorem col_prev (n : ℕ) : col M n = e M n + v • prev M n := by
  cases n <;> simp [col, prev]

open Classical in
private noncomputable def stepBasis (i : Fin 2) (x : M.Group) : M.Group →₀ L :=
  let y := x * M.toCoxeterSystem.simple i
  if IsDominant M y then
    if M.toCoxeterSystem.length x < M.toCoxeterSystem.length y then Finsupp.single y 1 + v • Finsupp.single x 1 - vi • Finsupp.single x 1
    else Finsupp.single y 1
  else v • Finsupp.single x 1

private noncomputable def step (i : Fin 2) : (M.Group →₀ L) →ₗ[L] (M.Group →₀ L) :=
  Finsupp.linearCombination L (stepBasis M i)

private theorem step_e (i : Fin 2) (n : ℕ) : step M i (e M n) = stepBasis M i (alcove M n) := by
  simp [step, e, Finsupp.linearCombination_single]

include hm in
private theorem step_up (n : ℕ) :
    step M (next 0 n) (e M n) = e M (n + 1) + v • e M n - vi • e M n := by
  classical
  rw [step_e, stepBasis, alcove_mul_next, if_pos (dominant_alcove M hm _), if_pos]
  · rfl
  · rw [length_alcove M hm, length_alcove M hm]
    omega

include hm in
private theorem step_down (n : ℕ) :
    step M (next 0 n) (e M (n + 1)) = e M n := by
  classical
  rw [step_e, stepBasis, alcove_mul_prev, if_pos (dominant_alcove M hm _), if_neg]
  · rfl
  · rw [length_alcove M hm, length_alcove M hm]
    omega

private theorem step_wall : step M (next 0 1) (e M 0) = v • e M 0 := by
  classical
  have hn : ¬ IsDominant M (M.simple 1) := by
    intro h
    have hh := h 1 (by decide)
    change M.toCoxeterSystem.length (M.toCoxeterSystem.simple 1) < M.toCoxeterSystem.length (M.toCoxeterSystem.simple 1 * M.toCoxeterSystem.simple 1) at hh
    rw [M.toCoxeterSystem.simple_mul_simple_self, M.toCoxeterSystem.length_simple,
      M.toCoxeterSystem.length_one] at hh
    omega
  rw [step_e]
  rw [show next 0 1 = 1 from rfl, alcove_zero]
  unfold stepBasis
  simp [hn, e, alcove_zero]

include hm in
private theorem step_col (n : ℕ) :
    step M (next 0 (n + 1)) (col M n) = v • col M n ∧
    step M (next 0 n) (col M n) = col M (n + 1) + prev M n - vi • col M n := by
  induction n with
  | zero =>
    constructor
    · exact step_wall M
    · rw [show col M 0 = e M 0 from rfl, step_up M hm]
      simp [prev, col]
  | succ n ih =>
    obtain ⟨hfix, hup⟩ := ih
    constructor
    · rw [next_succ, next_succ, other_other]
      calc
        _ = e M n + v • step M (next 0 n) (col M n) := by
          rw [col, map_add, map_smul, step_down M hm]
        _ = v • col M (n + 1) := by
          rw [hup]
          simp only [smul_add, smul_sub, smul_smul, v_vi, one_smul]
          have he := col_prev M n
          nth_rw 1 [he]
          abel
    · calc
        _ = step M (next 0 (n + 1)) (e M (n + 1)) + v • step M (next 0 (n + 1)) (col M n) := by
          rw [col, map_add, map_smul]
        _ = _ := by
          rw [step_up M hm, hfix]
          change _ = col M (n + 2) + col M n - vi • col M (n + 1)
          rw [show col M (n + 2) = e M (n + 2) + v • col M (n + 1) from rfl,
            show col M (n + 1) = e M (n + 1) + v • col M n from rfl]
          simp only [smul_add, smul_smul, vi_v, one_smul]
          abel

open Classical in
private theorem step_terms (i : Fin 2) (c : M.Group →₀ L) :
    c.sum (fun x p =>
      let y := x * M.toCoxeterSystem.simple i
      let terms := if IsDominant M y then
        inverseSimpleTerms x y true (decide (M.toCoxeterSystem.length x < M.toCoxeterSystem.length y))
      else [(x, 1, 1)]
      terms.foldl (fun acc (z, t, a) =>
        acc + Finsupp.single z (p * LaurentPolynomial.C a * T t)) 0) = step M i c := by
  classical
  rw [step, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hd : IsDominant M (x * M.simple i)
  · by_cases hi : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple i)
    · simp [-Finsupp.single_mul, stepBasis, hd, hi, inverseSimpleTerms, v, vi,
        sub_eq_add_neg, smul_add, Finsupp.smul_single, smul_eq_mul]
    · simp [-Finsupp.single_mul, stepBasis, hd, hi, inverseSimpleTerms, Finsupp.smul_single, smul_eq_mul]
  · simp [-Finsupp.single_mul, stepBasis, hd, v, Finsupp.smul_single, smul_eq_mul]

private theorem sphericalBar_concat (i : Fin 2) (w : List (Fin 2)) :
    sphericalBar M (w.concat i) = step M i (sphericalBar M w) := by
  classical
  rw [sphericalBar, List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact step_terms M i (sphericalBar M w)

include hm in
private theorem bar_alt (n : ℕ) : sphericalBar M (alt 0 n) = col M n - vi • prev M n := by
  induction n with
  | zero => simp [sphericalBar, alt, e, col, prev]
  | succ n ih =>
    rw [← alt_concat, sphericalBar_concat, ih, map_sub, map_smul,
      (step_col M hm n).2]
    have hprev : step M (next 0 n) (prev M n) = v • prev M n := by
      cases n with
      | zero => simp [prev]
      | succ n => exact (step_col M hm n).1
    rw [hprev, smul_smul, vi_v, one_smul]
    change col M (n + 1) + prev M n - vi • col M n - prev M n =
      col M (n + 1) - vi • col M n
    abel

private noncomputable def barMap : (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p => LaurentPolynomial.invert p •
    sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [add_smul]

private theorem bar_smul (p : L) (c : M.Group →₀ L) :
    barMap M (p • c) = LaurentPolynomial.invert p • barMap M c := by
  change (p • c).sum (fun y a => LaurentPolynomial.invert a •
    sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) =
      LaurentPolynomial.invert p • c.sum (fun y a => LaurentPolynomial.invert a •
        sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))
  rw [Finsupp.sum_smul_index (fun y => by simp)]
  simp only [Finsupp.sum, map_mul, mul_smul, Finset.smul_sum]

include hm in
private theorem bar_e (n : ℕ) : barMap M (e M n) = col M n - vi • prev M n := by
  classical
  simp [barMap, e, Finsupp.sum_single_index, choose_word M hm, bar_alt M hm]

include hm in
private theorem bar_col (n : ℕ) : barMap M (col M n) = col M n := by
  induction n with
  | zero => simpa [col, prev] using bar_e M hm 0
  | succ n ih =>
    nth_rw 1 [col]
    rw [map_add, bar_smul, ih, bar_e M hm, LaurentPolynomial.invert_T]
    change col M (n + 1) - vi • col M n + vi • col M n = _
    exact sub_add_cancel _ _

include hm in
private theorem col_at (n k : ℕ) :
    col M n (alcove M k) = if k ≤ n then T ((n : ℤ) - k) else 0 := by
  classical
  induction n with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp [col, e]
    · rw [col, e, Finsupp.single_eq_of_ne (fun he => hk (alcove_injective M hm he))]
      simp [hk]
  | succ n ih =>
    change (e M (n + 1) + v • col M n) (alcove M k) = _
    by_cases hkn : k = n + 1
    · subst k
      simp [e, ih]
    · rw [Finsupp.add_apply, Finsupp.smul_apply, ih, e,
        Finsupp.single_eq_of_ne (fun he => hkn (alcove_injective M hm he)), zero_add]
      by_cases hk : k ≤ n
      · rw [if_pos hk, if_pos (by omega), smul_eq_mul, ← LaurentPolynomial.T_add]
        congr 1
        omega
      · rw [if_neg hk, if_neg (by omega), smul_zero]

include hm in
private theorem col_dom (n : ℕ) (y : M.Group) (hy : ¬ IsDominant M y) : col M n y = 0 := by
  induction n with
  | zero =>
    apply Finsupp.single_eq_of_ne
    intro he
    exact hy (he.symm ▸ dominant_alcove M hm 0)
  | succ n ih =>
    change (e M (n + 1) + v • col M n) y = 0
    have hz : e M (n + 1) y = 0 :=
      Finsupp.single_eq_of_ne (fun he => hy (he.symm ▸ dominant_alcove M hm (n + 1)))
    simp [hz, ih]

include hm in
private theorem spherical_col (n : ℕ) : spherical M (alcove M n) (col M n) := by
  classical
  refine ⟨by simp [col_at M hm], ?_, ?_⟩
  · intro y hy
    by_cases hd : IsDominant M y
    · rw [dominant_index M y hd] at hy ⊢
      let k := M.toCoxeterSystem.length y
      change alcove M k ≠ alcove M n at hy
      have hk : k ≠ n := fun h => hy (congrArg (alcove M) h)
      by_cases hkn : k ≤ n
      · rw [if_pos ⟨dominant_alcove M hm _, bruhat_alcove M hm hkn⟩, col_at M hm, if_pos hkn]
        refine ⟨Polynomial.X ^ (n - k - 1), ?_⟩
        rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
        congr 1
        omega
      · have hb : ¬ bruhatLE M (alcove M k) (alcove M n) := by
          rintro ⟨u, w, hsub, hu, hw, he, hf⟩
          have hle := hsub.length_le
          rw [← hu.eq, ← hw.eq, he, hf, length_alcove M hm, length_alcove M hm] at hle
          exact hkn hle
        rw [if_neg (fun h => hb h.2), col_at M hm, if_neg hkn]
    · rw [if_neg (fun h => hd h.1)]
      exact col_dom M hm n y hd
  · exact (bar_col M hm n).symm

private noncomputable def twCol (n : ℕ) : M.Group →₀ L :=
  twist M (alcove M n) (col M n)

private theorem twist_e (n : ℕ) : twist M (alcove M n) (e M n) = e M n := by
  classical
  apply Finsupp.ext
  intro y
  rw [twist_apply]
  by_cases he : y = alcove M n
  · subst y
    simp only [e, Finsupp.single_eq_same, map_one, mul_one]
    rw [pow_add, ← pow_two, ← pow_mul]
    simp
  · have hz : e M n y = 0 := Finsupp.single_eq_of_ne he
    rw [hz, map_zero, mul_zero]

include hm in
private theorem twCol_succ (n : ℕ) :
    twCol M (n + 1) = e M (n + 1) - vi • twCol M n := by
  classical
  have he : twist M (alcove M (n + 1)) (e M (n + 1)) = e M (n + 1) := twist_e M _
  apply Finsupp.ext
  intro y
  have hye := congrArg (fun c : M.Group →₀ L => c y) he
  change twist M (alcove M (n + 1)) (e M (n + 1)) y = e M (n + 1) y at hye
  rw [twist_apply] at hye
  simp only [twCol, col, twist_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    smul_eq_mul, map_add, map_mul, mul_add, LaurentPolynomial.invert_T]
  rw [hye, length_alcove M hm, length_alcove M hm]
  rw [show n + 1 + M.toCoxeterSystem.length y = (n + M.toCoxeterSystem.length y) + 1 by omega, pow_succ]
  ring

/-- Each inverse column uses the index itself and its immediate predecessor. -/
private noncomputable def Kcol : ℕ → M.Group →₀ L
  | 0 => e M 0
  | n + 1 => e M (n + 1) + vi • e M n

include hm in
private theorem Kcol_spec (n : ℕ) (y : M.Group) :
    Kcol M n y = 0 ∨ (y = alcove M n ∧ Kcol M n y = 1) ∨
      ∃ m, n = m + 1 ∧ y = alcove M m ∧ Kcol M n y = vi := by
  classical
  cases n with
  | zero =>
    by_cases hy : y = alcove M 0
    · exact .inr (.inl ⟨hy, by simp [Kcol, e, hy]⟩)
    · exact .inl (Finsupp.single_eq_of_ne hy)
  | succ n =>
    have hneq : alcove M (n + 1) ≠ alcove M n :=
      fun h => by have := alcove_injective M hm h; omega
    by_cases hy : y = alcove M (n + 1)
    · exact .inr (.inl ⟨hy, by simp [Kcol, e, hy, Finsupp.single_eq_of_ne hneq]⟩)
    · by_cases hp : y = alcove M n
      · exact .inr (.inr ⟨n, rfl, hp, by simp [Kcol, e, hp, Finsupp.single_eq_of_ne hneq.symm]⟩)
      · exact .inl (by simp [Kcol, e, Finsupp.single_eq_of_ne hy, Finsupp.single_eq_of_ne hp])

include hm in
private theorem Kcol_diag (n : ℕ) : Kcol M n (alcove M n) = 1 := by
  classical
  cases n with
  | zero => simp [Kcol, e]
  | succ n =>
    have hneq : alcove M (n + 1) ≠ alcove M n :=
      fun h => by have := alcove_injective M hm h; omega
    simp [Kcol, e, Finsupp.single_eq_of_ne hneq]

private theorem support_vi : (vi : L).coeff.support ⊆ {-1} := by
  simpa [vi] using LaurentPolynomial.support_C_mul_T (1 : ℤ) (-1)

private theorem support_one : (1 : L).coeff.support ⊆ {0} := by
  simpa using LaurentPolynomial.support_C_mul_T (1 : ℤ) 0

include hm in
private theorem rankOneConclusion :
    ∃ (b : ℕ) (S K : M.Group → M.Group →₀ L),
      (∀ y, IsDominant M y → spherical M y (S y)) ∧
      (∀ y z, IsDominant M y → K y z ≠ 0 → IsDominant M z) ∧
      (∀ z, IsDominant M z → K z z = 1) ∧
      (∀ y z n, n ∈ (K y z).coeff.support → -(b : ℤ) ≤ n) ∧
      (∀ y z, y ≠ z → ∀ n ∈ (K y z).coeff.support, n < 0) ∧
      let A := fun x => twist M x (S x)
      (∀ y, IsDominant M y → Finsupp.linearCombination L A (K y) = Finsupp.single y 1) ∧
      (∀ x, IsDominant M x → Finsupp.linearCombination L K (A x) = Finsupp.single x 1) := by
  classical
  let S (x : M.Group) := col M (M.toCoxeterSystem.length x)
  let K (x : M.Group) := if IsDominant M x then Kcol M (M.toCoxeterSystem.length x) else 0
  let A (x : M.Group) := twist M x (S x)
  have hK (n : ℕ) : K (alcove M n) = Kcol M n := by
    simp [K, dominant_alcove M hm, length_alcove M hm]
  have hA (n : ℕ) : A (alcove M n) = twCol M n := by
    simp [A, S, twCol, length_alcove M hm]
  have hAE (n : ℕ) : Finsupp.linearCombination L A (e M n) = twCol M n := by
    simp [e, Finsupp.linearCombination_single, hA n]
  have hKE (n : ℕ) : Finsupp.linearCombination L K (e M n) = Kcol M n := by
    simp [e, Finsupp.linearCombination_single, hK n]
  have h0 : twCol M 0 = e M 0 := twist_e M 0
  refine ⟨1, S, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨n, rfl⟩ : ∃ n, y = alcove M n := ⟨_, dominant_index M y hy⟩
    simpa [S, length_alcove M hm] using spherical_col M hm n
  · intro y z hy hz
    rw [show K y = Kcol M (M.toCoxeterSystem.length y) from if_pos hy] at hz
    rcases Kcol_spec M hm (M.toCoxeterSystem.length y) z with h | ⟨he, _⟩ | ⟨m, _, he, _⟩
    · exact (hz h).elim
    · exact he.symm ▸ dominant_alcove M hm _
    · exact he.symm ▸ dominant_alcove M hm _
  · intro z hz
    obtain ⟨n, rfl⟩ : ∃ n, z = alcove M n := ⟨_, dominant_index M z hz⟩
    rw [hK]
    exact Kcol_diag M hm n
  · intro y z n hn
    by_cases hy : IsDominant M y
    · rw [show K y = Kcol M (M.toCoxeterSystem.length y) from if_pos hy] at hn
      rcases Kcol_spec M hm (M.toCoxeterSystem.length y) z with h | ⟨_, h⟩ | ⟨m, _, _, h⟩
      · simp [h] at hn
      · rw [h] at hn
        have := Finset.mem_singleton.mp (support_one hn)
        omega
      · rw [h] at hn
        have := Finset.mem_singleton.mp (support_vi hn)
        omega
    · simp [K, hy] at hn
  · intro y z hyz n hn
    by_cases hy : IsDominant M y
    · rw [show K y = Kcol M (M.toCoxeterSystem.length y) from if_pos hy] at hn
      rcases Kcol_spec M hm (M.toCoxeterSystem.length y) z with h | ⟨he, _⟩ | ⟨m, _, _, h⟩
      · simp [h] at hn
      · exact (hyz ((dominant_index M y hy).trans he.symm)).elim
      · rw [h] at hn
        have := Finset.mem_singleton.mp (support_vi hn)
        omega
    · simp [K, hy] at hn
  · intro y hy
    change Finsupp.linearCombination L A (K y) = _
    obtain ⟨n, rfl⟩ : ∃ n, y = alcove M n := ⟨M.toCoxeterSystem.length y, dominant_index M y hy⟩
    rw [hK]
    change Finsupp.linearCombination L A (Kcol M n) = e M n
    cases n with
    | zero => exact (hAE 0).trans h0
    | succ n =>
      rw [Kcol, map_add, map_smul, hAE, hAE, twCol_succ M hm]
      exact sub_add_cancel _ _
  · intro x hx
    change Finsupp.linearCombination L K (A x) = _
    obtain ⟨n, rfl⟩ : ∃ n, x = alcove M n := ⟨M.toCoxeterSystem.length x, dominant_index M x hx⟩
    rw [hA]
    change Finsupp.linearCombination L K (twCol M n) = e M n
    clear hx
    induction n with
    | zero => rw [h0, hKE]; rfl
    | succ n ih =>
      rw [twCol_succ M hm, map_sub, map_smul, hKE, ih, Kcol, add_sub_cancel_right]

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1.H1 := by
  intro M hm
  have hoff (i j : Fin ((AffineType.A 0).rank + 1)) (hne : i ≠ j) : M.M i j = 0 := by
    simp [hm, AffineType.exponent, AffineType.edgeLabel, hne]
  exact OMA.P_mo_497012_R1_H3_R1_H1_R1_H1.rankOneConclusion M hoff
