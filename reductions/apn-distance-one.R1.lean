import OMAStatements.S_apn_distance_one
import Mathlib

/-!
# Structural reduction for APN functions at Hamming distance one

Source: https://link.springer.com/article/10.1007/s12095-026-00908-9
Problem: https://lefttosolve.com/cs/p/apn-distance-one

For `n ≥ 3`, we prove unconditionally:
1. **Sidon / 2-plane characterization**: `IsAPN F` holds iff
   `F x + F y + F z + F (x + y + z) ≠ 0` for all pairwise distinct `x, y, z`.
2. **2-subspace avoidance**: For normalized `H` with `H 0 = 0` and `δ ≠ 0`,
   `Function.update H 0 δ` is APN iff `δ` is omitted from all 2-dimensional
   subspace sums `H a + H b + H (a + b)` (`a, b ≠ 0`, `a ≠ b`).
3. **Complete proof for `n = 3`**: Every APN function on `𝔽₂³` satisfies
   `∑ x, F x = 0`, via a bijection between the seven 2-dimensional subspaces
   and `𝔽₂³ \ {0}`; hence no two APN functions on `𝔽₂³` have Hamming distance 1.
4. **Complete proof for all plateaued APN functions (`n ≥ 3`)**: Using the
   fourth Walsh moment identity, Parseval's identity, and hyperplane character
   orthogonality, no plateaued APN function on `𝔽₂ⁿ` (`n ≥ 3`) has an APN
   function at Hamming distance 1.

This reduces `apn-distance-one` equivalently (with converse proved) to two
disjoint open hypotheses `H1` and `H2` for `n ≥ 4` on normalized non-plateaued
APN functions `H` whose single-point perturbation `update H 0 δ` is also
non-plateaued.
-/

namespace OMA.R_apn_distance_one_R1

open OMA.S_apn_distance_one Finset

/-! ### Section 1: Basic arithmetic and character orthogonality on `𝔽₂ⁿ` -/

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_eq_zero_or_one z).resolve_left hz

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

lemma add_self_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma add_cancel_left_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, add_self_vec, zero_add]

lemma add_cancel_right_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_vec, add_zero]

lemma add_eq_zero_iff_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [add_self_vec, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact add_self_vec x

lemma card_vec (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp

lemma dot_comm {n : ℕ} (a b : Fin n → ZMod 2) : dotProduct a b = dotProduct b a :=
  dotProduct_comm a b

lemma dot_zero_left {n : ℕ} (b : Fin n → ZMod 2) : dotProduct 0 b = 0 :=
  zero_dotProduct b

lemma dot_zero_right {n : ℕ} (a : Fin n → ZMod 2) : dotProduct a 0 = 0 :=
  dotProduct_zero a

lemma dot_add_left {n : ℕ} (a₁ a₂ b : Fin n → ZMod 2) :
    dotProduct (a₁ + a₂) b = dotProduct a₁ b + dotProduct a₂ b :=
  add_dotProduct a₁ a₂ b

lemma dot_add_right {n : ℕ} (a b₁ b₂ : Fin n → ZMod 2) :
    dotProduct a (b₁ + b₂) = dotProduct a b₁ + dotProduct a b₂ :=
  dotProduct_add a b₁ b₂

lemma chi_zero : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := by decide

lemma chi_one : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide

lemma chi_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  fin_cases x <;> fin_cases y <;> decide

lemma exists_dot_eq_one {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    ∃ e : Fin n → ZMod 2, dotProduct e x = 1 := by
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i, hi⟩
  have hxi : x i = 1 := zmod2_eq_one_of_ne_zero hi
  refine ⟨Pi.single i (1 : ZMod 2), ?_⟩
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same, hxi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

lemma sum_chi_dot {n : ℕ} (x : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) =
      if x = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with hx
  · subst hx
    simp
  · rcases exists_dot_eq_one hx with ⟨e, he⟩
    have hshift :
        (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) =
        ∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct (a + e) x).val := by
      exact (Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)).symm
    have hneg :
        (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct (a + e) x).val) =
        -(∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) := by
      rw [← Finset.sum_neg_distrib]
      congr 1
      funext a
      rw [dot_add_left, he, chi_add, chi_one]
      ring
    linarith

lemma card_hyperplane {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ZMod 2} (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)).card = 2 ^ (n - 1) := by
  rcases exists_dot_eq_one hδ with ⟨e, he⟩
  let S0 := Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
  let S1 := Finset.univ.filter (fun b : Fin n → ZMod 2 => ¬ dotProduct b δ = 0)
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun b _ => b + e) ?_ ?_ ?_
    · intro b hb
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [dot_add_left, hb, he, zero_add]
      decide
    · intro b₁ _ b₂ _ h
      have := congrArg (fun u => u + e) h
      simpa [add_cancel_right_vec] using this
    · intro b hb
      refine ⟨b + e, ?_, add_cancel_right_vec b e⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hb1 : dotProduct b δ = 1 := zmod2_eq_one_of_ne_zero hb
      rw [dot_add_left, hb1, he]
      decide
  have hunion : S0.card + S1.card = 2 ^ n := by
    have h := card_filter_add_not (Finset.univ : Finset (Fin n → ZMod 2))
      (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
    rw [Finset.card_univ, card_vec] at h
    exact h
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  change S0.card = 2 ^ (n - 1)
  omega

lemma card_hyperplane_ne {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ZMod 2} (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 1)).card = 2 ^ (n - 1) := by
  have heq : Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 1) =
      Finset.univ.filter (fun b : Fin n → ZMod 2 => ¬ dotProduct b δ = 0) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (dotProduct b δ) with h | h <;> rw [h] <;> decide
  rw [heq]
  have htot := card_filter_add_not (Finset.univ : Finset (Fin n → ZMod 2))
    (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
  have h0 := card_hyperplane hn hδ
  rw [Finset.card_univ, card_vec] at htot
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  omega

lemma sum_hyperplane_chi_dot {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ZMod 2} (hδ : δ ≠ 0)
    (y : Fin n → ZMod 2) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0),
      (-1 : ℤ) ^ (dotProduct b y).val) =
      if y = 0 ∨ y = δ then (2 ^ (n - 1) : ℤ) else 0 := by
  have hdouble :
      2 * (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0),
          (-1 : ℤ) ^ (dotProduct b y).val) =
        (∑ b : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct b y).val) +
        (∑ b : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct b (y + δ)).val) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
    congr 1
    funext b
    rw [dot_add_right, chi_add]
    rcases zmod2_eq_zero_or_one (dotProduct b δ) with h | h <;> rw [h]
    · simp; ring
    · simp [chi_one]
  rw [sum_chi_dot y, sum_chi_dot (y + δ)] at hdouble
  have hyδ : y + δ = 0 ↔ y = δ := add_eq_zero_iff_vec y δ
  have hpow : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  by_cases hy0 : y = 0
  · have hne : y + δ ≠ 0 := by rw [hy0, zero_add]; exact hδ
    rw [if_pos hy0, if_neg hne, add_zero, hpow] at hdouble
    rw [if_pos (Or.inl hy0)]
    linarith
  · by_cases hy1 : y = δ
    · have h0 : y + δ = 0 := by rw [hy1, add_self_vec]
      rw [if_neg hy0, if_pos h0, zero_add, hpow] at hdouble
      rw [if_pos (Or.inr hy1)]
      linarith
    · have hne : y + δ ≠ 0 := mt hyδ.mp hy1
      rw [if_neg hy0, if_neg hne, add_zero] at hdouble
      rw [if_neg (by tauto)]
      linarith

/-! ### Section 2: Sidon / 2-plane and distance-1 characterizations of APN functions -/

lemma isAPN_iff_four_sum_ne_zero {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsAPN F ↔ ∀ x y z : Fin n → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0 := by
  constructor
  · intro hF x y z hxy hxz hyz hsum
    let a : Fin n → ZMod 2 := x + y
    let b : Fin n → ZMod 2 := F x + F y
    have ha : a ≠ 0 := fun h => hxy ((add_eq_zero_iff_vec x y).mp h)
    let w : Fin n → ZMod 2 := x + y + z
    let S := Finset.univ.filter (fun u : Fin n → ZMod 2 => F u + F (u + a) = b)
    have hxS : x ∈ S := by simp [S, a, b, add_cancel_left_vec]
    have hyS : y ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have hya : y + (x + y) = x := by rw [add_comm x y, add_cancel_left_vec]
      rw [hya, add_comm]
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have hza : z + (x + y) = w := by simp [w, add_comm]
      rw [hza]
      have h1 : (F x + F y) + (F z + F w) = 0 := by simpa [w, add_assoc] using hsum
      exact ((add_eq_zero_iff_vec (F x + F y) (F z + F w)).mp h1).symm
    have hwS : w ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have hwa : w + a = z := by
        simp only [w, a]
        rw [add_comm (x + y) z, add_assoc, add_self_vec, add_zero]
      rw [hwa, add_comm]
      have h1 : (F x + F y) + (F z + F w) = 0 := by simpa [w, add_assoc] using hsum
      exact ((add_eq_zero_iff_vec (F x + F y) (F z + F w)).mp h1).symm
    have hxw : x ≠ w := by
      intro h
      have h' := congrArg (fun u => x + u) h
      rw [add_self_vec] at h'
      have h'' : x + w = y + z := by simp only [w]; rw [add_assoc, add_cancel_left_vec]
      rw [h''] at h'
      exact hyz ((add_eq_zero_iff_vec y z).mp h'.symm)
    have hyw : y ≠ w := by
      intro h
      have h' := congrArg (fun u => y + u) h
      rw [add_self_vec] at h'
      have h'' : y + w = x + z := by
        simp only [w]; rw [add_comm x y, add_assoc, add_cancel_left_vec]
      rw [h''] at h'
      exact hxz ((add_eq_zero_iff_vec x z).mp h'.symm)
    have hzw : z ≠ w := by
      intro h
      have h' := congrArg (fun u => u + z) h
      rw [add_self_vec] at h'
      have h'' : w + z = x + y := by simp only [w, add_cancel_right_vec]
      rw [h''] at h'
      exact hxy ((add_eq_zero_iff_vec x y).mp h'.symm)
    have hsub : ({x, y, z, w} : Finset (Fin n → ZMod 2)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({x, y, z, w} : Finset (Fin n → ZMod 2)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzw]
      · simp [hyz, hyw]
      · simp [hxy, hxz, hxw]
    have hle := Finset.card_le_card hsub
    rw [hcard4] at hle
    have hF_ab : S.card = 0 ∨ S.card = 2 := hF a b ha
    rcases hF_ab with h0 | h2 <;> omega
  · intro hfour a b ha
    let S := Finset.univ.filter (fun u : Fin n → ZMod 2 => F u + F (u + a) = b)
    by_cases hne : S.Nonempty
    · right
      rcases hne with ⟨x, hx⟩
      have hx_eq : F x + F (x + a) = b := (Finset.mem_filter.mp hx).2
      have hSeq : S = {x, x + a} := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hzx, hzxa⟩
          have hxxa : x ≠ x + a := by
            intro h
            have := congrArg (fun u => x + u) h
            rw [add_self_vec, add_cancel_left_vec] at this
            exact ha this.symm
          have hsum := hfour x (x + a) z hxxa hzx.symm (Ne.symm hzxa)
          have hxyz : x + (x + a) + z = z + a := by rw [add_cancel_left_vec, add_comm]
          rw [hxyz] at hsum
          have : F x + F (x + a) + F z + F (z + a) = 0 := by
            rw [add_assoc (F x + F (x + a)), hx_eq, hz, add_self_vec]
          exact hsum this
        · rintro (rfl | rfl)
          · exact hx_eq
          · rw [add_cancel_right_vec, add_comm]; exact hx_eq
      change S.card = 2
      rw [hSeq, Finset.card_pair]
      intro h
      have := congrArg (fun u => x + u) h
      rw [add_self_vec, add_cancel_left_vec] at this
      exact ha this.symm
    · left
      change S.card = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]

lemma isAPN_comp_add {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : IsAPN F)
    (x₀ c : Fin n → ZMod 2) : IsAPN (fun x => F (x + x₀) + c) := by
  rw [isAPN_iff_four_sum_ne_zero] at hF ⊢
  intro x y z hxy hxz hyz
  have h1 : x + x₀ ≠ y + x₀ := fun h => hxy (by simpa [add_cancel_right_vec] using congrArg (· + x₀) h)
  have h2 : x + x₀ ≠ z + x₀ := fun h => hxz (by simpa [add_cancel_right_vec] using congrArg (· + x₀) h)
  have h3 : y + x₀ ≠ z + x₀ := fun h => hyz (by simpa [add_cancel_right_vec] using congrArg (· + x₀) h)
  have hsum : (x + x₀) + (y + x₀) + (z + x₀) = (x + y + z) + x₀ := by
    have : x + x₀ + (y + x₀) = x + y := by
      calc x + x₀ + (y + x₀) = (x + y) + (x₀ + x₀) := by abel
        _ = x + y := by rw [add_self_vec, add_zero]
    rw [this]; abel
  have hval :
      (F (x + x₀) + c) + (F (y + x₀) + c) + (F (z + x₀) + c) + (F (x + y + z + x₀) + c) =
        F (x + x₀) + F (y + x₀) + F (z + x₀) + F ((x + x₀) + (y + x₀) + (z + x₀)) := by
    rw [hsum]
    calc (F (x + x₀) + c) + (F (y + x₀) + c) + (F (z + x₀) + c) + (F (x + y + z + x₀) + c)
        = (F (x + x₀) + F (y + x₀) + F (z + x₀) + F (x + y + z + x₀)) + ((c + c) + (c + c)) := by abel
      _ = F (x + x₀) + F (y + x₀) + F (z + x₀) + F (x + y + z + x₀) := by simp [add_self_vec]
  rw [hval]
  exact hF (x + x₀) (y + x₀) (z + x₀) h1 h2 h3

/-- Normalized single-point perturbation characterization via 2-dimensional subspace sums. -/
lemma isAPN_update_zero_iff {n : ℕ} {H : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hH : IsAPN H) (_hH0 : H 0 = 0) {δ : Fin n → ZMod 2} (_hδ : δ ≠ 0) :
    IsAPN (Function.update H 0 δ) ↔
      ∀ a b : Fin n → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b → H a + H b + H (a + b) ≠ δ := by
  let H' := Function.update H 0 δ
  rw [isAPN_iff_four_sum_ne_zero] at hH ⊢
  constructor
  · intro hH' a b ha hb hab hsum
    have h4 := hH' 0 a b ha.symm hb.symm hab
    have hab0 : a + b ≠ 0 := fun h => hab ((add_eq_zero_iff_vec a b).mp h)
    have hzero : H' 0 + H' a + H' b + H' (0 + a + b) = 0 := by
      simp only [H', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb,
        zero_add, Function.update_of_ne hab0]
      rw [add_assoc δ, add_assoc δ, hsum, add_self_vec]
    exact h4 hzero
  · intro havoid x y z hxy hxz hyz
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y ≠ 0 := hxy.symm
      have hz0 : z ≠ 0 := hxz.symm
      have hyz0 : y + z ≠ 0 := fun h => hyz ((add_eq_zero_iff_vec y z).mp h)
      simp only [Function.update_self, Function.update_of_ne hy0, Function.update_of_ne hz0,
        zero_add, Function.update_of_ne hyz0]
      intro h
      apply havoid y z hy0 hz0 hyz
      have h1 : δ + (H y + H z + H (y + z)) = 0 := by simpa [add_assoc] using h
      exact ((add_eq_zero_iff_vec δ (H y + H z + H (y + z))).mp h1).symm
    · by_cases hy0 : y = 0
      · subst hy0
        have hz0 : z ≠ 0 := hyz.symm
        have hxz0 : x + z ≠ 0 := fun h => hxz ((add_eq_zero_iff_vec x z).mp h)
        simp only [Function.update_self, Function.update_of_ne hx0, Function.update_of_ne hz0,
          add_zero, Function.update_of_ne hxz0]
        intro h
        apply havoid x z hx0 hz0 hxz
        have h1 : δ + (H x + H z + H (x + z)) = 0 := by
          calc δ + (H x + H z + H (x + z)) = H x + δ + H z + H (x + z) := by abel
            _ = 0 := h
        exact ((add_eq_zero_iff_vec δ (H x + H z + H (x + z))).mp h1).symm
      · by_cases hz0 : z = 0
        · subst hz0
          have hxy0 : x + y ≠ 0 := fun h => hxy ((add_eq_zero_iff_vec x y).mp h)
          simp only [Function.update_self, Function.update_of_ne hx0, Function.update_of_ne hy0,
            add_zero, Function.update_of_ne hxy0]
          intro h
          apply havoid x y hx0 hy0 hxy
          have h1 : δ + (H x + H y + H (x + y)) = 0 := by
            calc δ + (H x + H y + H (x + y)) = H x + H y + δ + H (x + y) := by abel
              _ = 0 := h
          exact ((add_eq_zero_iff_vec δ (H x + H y + H (x + y))).mp h1).symm
        · by_cases hw0 : x + y + z = 0
          · have hxy_eq_z : x + y = z := by
              have := congrArg (fun u => u + z) hw0
              simpa [add_cancel_right_vec] using this
            simp only [hw0, Function.update_self, Function.update_of_ne hx0,
              Function.update_of_ne hy0, Function.update_of_ne hz0]
            intro h
            apply havoid x y hx0 hy0 hxy
            rw [hxy_eq_z]
            exact (add_eq_zero_iff_vec (H x + H y + H z) δ).mp h
          · simp only [Function.update_of_ne hx0, Function.update_of_ne hy0,
              Function.update_of_ne hz0, Function.update_of_ne hw0]
            exact hH x y z hxy hxz hyz

lemma dist_update_zero {n : ℕ} (H : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    {δ : Fin n → ZMod 2} (hδ : δ ≠ H 0) :
    OMA.S_apn_distance_one.dist H (Function.update H 0 δ) = 1 := by
  unfold OMA.S_apn_distance_one.dist
  have heq : Finset.univ.filter (fun x : Fin n → ZMod 2 => H x ≠ Function.update H 0 δ x) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hx : x = 0
    · subst hx; simp [hδ.symm]
    · simp [hx]
  rw [heq, Finset.card_singleton]

lemma normalize_dist_one {n : ℕ} {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hF : IsAPN F) (hG : IsAPN G) (hne : F ≠ G)
    (hdist : ¬ 1 < OMA.S_apn_distance_one.dist F G) :
    ∃ (x₀ δ : Fin n → ZMod 2), δ ≠ 0 ∧
      let H := fun x => F (x + x₀) + F x₀
      IsAPN H ∧ IsAPN (Function.update H 0 δ) ∧ H 0 = 0 ∧
      (∀ x, G (x + x₀) + F x₀ = Function.update H 0 δ x) := by
  let S := Finset.univ.filter (fun x : Fin n → ZMod 2 => F x ≠ G x)
  have hSpos : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    funext x
    by_contra hfx
    have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩
    rw [h] at this
    exact Finset.notMem_empty x this
  have hScard : S.card = 1 := by
    unfold OMA.S_apn_distance_one.dist at hdist
    change ¬ 1 < S.card at hdist
    omega
  rcases Finset.card_eq_one.mp hScard with ⟨x₀, hx₀⟩
  have hx₀_ne : F x₀ ≠ G x₀ := by
    have : x₀ ∈ S := by rw [hx₀]; exact Finset.mem_singleton_self x₀
    exact (Finset.mem_filter.mp this).2
  let δ : Fin n → ZMod 2 := G x₀ + F x₀
  have hδ : δ ≠ 0 := by
    intro h
    exact hx₀_ne ((add_eq_zero_iff_vec (G x₀) (F x₀)).mp h).symm
  let H : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => F (x + x₀) + F x₀
  have hH0 : H 0 = 0 := by simp [H, add_self_vec]
  have hH_apn : IsAPN H := isAPN_comp_add hF x₀ (F x₀)
  have hG_eq : ∀ x, G (x + x₀) + F x₀ = Function.update H 0 δ x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [δ]
    · rw [Function.update_of_ne hx]
      have hne_x₀ : x + x₀ ≠ x₀ := by
        intro h
        have := congrArg (fun u => u + x₀) h
        rw [add_cancel_right_vec, add_self_vec] at this
        exact hx this
      have hnotS : x + x₀ ∉ S := by
        rw [hx₀, Finset.mem_singleton]; exact hne_x₀
      have hFG : F (x + x₀) = G (x + x₀) := by
        by_contra hneq
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
      simp [H, hFG]
  have hH'_apn : IsAPN (Function.update H 0 δ) := by
    have hG' : IsAPN (fun x => G (x + x₀) + F x₀) := isAPN_comp_add hG x₀ (F x₀)
    have hfun : (fun x => G (x + x₀) + F x₀) = Function.update H 0 δ := funext hG_eq
    rwa [hfun] at hG'
  exact ⟨x₀, δ, hδ, hH_apn, hH'_apn, hH0, hG_eq⟩

/-! ### Section 3: Complete proof for `n = 3` via the seven 2-dimensional subspaces -/

lemma sum_symmDiff_vec {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (A B : Finset (Fin n → ZMod 2)) :
    (∑ x ∈ A, F x) + (∑ x ∈ B, F x) = ∑ x ∈ symmDiff A B, F x := by
  have hA : ∑ x ∈ A, F x = (∑ x ∈ A \ B, F x) + (∑ x ∈ A ∩ B, F x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ x ∈ B, F x = (∑ x ∈ B \ A, F x) + (∑ x ∈ A ∩ B, F x) := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hSD : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hA, hB, hSD, Finset.sum_union hdisj]
  calc (∑ x ∈ A \ B, F x) + (∑ x ∈ A ∩ B, F x) + ((∑ x ∈ B \ A, F x) + (∑ x ∈ A ∩ B, F x))
      = ((∑ x ∈ A \ B, F x) + (∑ x ∈ B \ A, F x)) +
          ((∑ x ∈ A ∩ B, F x) + (∑ x ∈ A ∩ B, F x)) := by abel
    _ = (∑ x ∈ A \ B, F x) + (∑ x ∈ B \ A, F x) := by rw [add_self_vec, add_zero]

lemma plane_of_hyperplane_three {u : Fin 3 → ZMod 2} (hu : u ≠ 0) :
    ∃ a b : Fin 3 → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0) = {0, a, b, a + b} := by
  let W := Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0)
  have hcard : W.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hu
    have heq : W = Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct x u = 0) := by
      ext x; simp [W, dot_comm]
    rw [heq, h]
    norm_num
  have h0 : (0 : Fin 3 → ZMod 2) ∈ W := by simp [W]
  have ha_ex : (W.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0, hcard]; omega
  rcases ha_ex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have haW : a ∈ W := (Finset.mem_erase.mp ha).2
  have hb_ex : ((W.erase 0).erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem h0, hcard]; omega
  rcases hb_ex with ⟨b, hb⟩
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hb' : b ∈ W.erase 0 := (Finset.mem_erase.mp hb).2
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb').1
  have hbW : b ∈ W := (Finset.mem_erase.mp hb').2
  have habW : a + b ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at haW hbW ⊢
    rw [dot_add_right, haW, hbW, zero_add]
  have hab0 : a + b ≠ 0 := fun h => hba.symm ((add_eq_zero_iff_vec a b).mp h)
  have haba : a + b ≠ a := by
    intro h
    have := congrArg (fun v => a + v) h
    rw [add_cancel_left_vec, add_self_vec] at this
    exact hb0 this
  have habb : a + b ≠ b := by
    intro h
    have := congrArg (fun v => v + b) h
    rw [add_cancel_right_vec, add_self_vec] at this
    exact ha0 this
  refine ⟨a, b, ha0, hb0, hba.symm, ?_⟩
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
    · simp [habb.symm]
    · simp [hba.symm, haba.symm]
    · simp [ha0.symm, hb0.symm, hab0.symm]

lemma plane_of_symmDiff_three {u v : Fin 3 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ x y z : Fin 3 → ZMod 2, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      symmDiff (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct u w = 0))
               (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct v w = 0)) =
        {x, y, z, x + y + z} := by
  let Wu := Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct u w = 0)
  let Wv := Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct v w = 0)
  have hcu : Wu.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hu
    have heq : Wu = Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct w u = 0) := by
      ext w; simp [Wu, dot_comm]
    rw [heq, h]
    norm_num
  have hcv : Wv.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hv
    have heq : Wv = Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct w v = 0) := by
      ext w; simp [Wv, dot_comm]
    rw [heq, h]
    norm_num
  have hne_W : Wu ≠ Wv := by
    intro heq
    have huv0 : u + v ≠ 0 := fun h => huv ((add_eq_zero_iff_vec u v).mp h)
    rcases exists_dot_eq_one huv0 with ⟨e, he⟩
    rw [dot_comm, dot_add_left] at he
    have hmem : e ∈ Wu ↔ e ∈ Wv := by rw [heq]
    simp only [Wu, Wv, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases zmod2_eq_zero_or_one (dotProduct u e) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dotProduct v e) with h2 | h2
    · rw [h1, h2] at he; exact absurd he (by decide)
    · have h2' := hmem.mp h1; rw [h2'] at h2; exact absurd h2 (by decide)
    · have h1' := hmem.mpr h2; rw [h1'] at h1; exact absurd h1 (by decide)
    · rw [h1, h2] at he; exact absurd he (by decide)
  have hb_ex : (Wu \ Wv).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne_W (Finset.eq_of_subset_of_card_le h (by omega))
  have hc_ex : (Wv \ Wu).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne_W (Finset.eq_of_subset_of_card_le h (by omega)).symm
  rcases hb_ex with ⟨b, hb⟩
  rcases hc_ex with ⟨c, hc⟩
  have hbu : dotProduct u b = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
  have hbv : dotProduct v b = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h0⟩)
  have hcv_eq : dotProduct v c = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
  have hcu_eq : dotProduct u c = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩)
  have hbij_u : (Wu ∩ Wv).card = (Wu \ Wv).card := by
    refine Finset.card_bij (fun w _ => w + b) ?_ ?_ ?_
    · intro w hw
      have hwu := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
      have hwv := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hwu, hbu, zero_add]
      · intro hmem
        have h0 := (Finset.mem_filter.mp hmem).2
        rw [dot_add_right, hwv, hbv, zero_add] at h0
        exact absurd h0 (by decide)
    · intro w₁ _ w₂ _ h
      have := congrArg (fun t => t + b) h
      simpa [add_cancel_right_vec] using this
    · intro w hw
      refine ⟨w + b, ?_, add_cancel_right_vec w b⟩
      have hwu := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hwv : dotProduct v w = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h0⟩)
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [dot_add_right, hwu, hbu, zero_add]
      · rw [dot_add_right, hwv, hbv]; decide
  have hpart_u : (Wu \ Wv).card + (Wu ∩ Wv).card = Wu.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Wu Wv), Finset.sdiff_union_inter]
  have hpart_v : (Wv \ Wu).card + (Wu ∩ Wv).card = Wv.card := by
    rw [Finset.inter_comm Wu Wv, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Wv Wu),
      Finset.sdiff_union_inter]
  have hinter_card : (Wu ∩ Wv).card = 2 := by omega
  have hsd_card : (symmDiff Wu Wv).card = 4 := by
    have hSD : symmDiff Wu Wv = (Wu \ Wv) ∪ (Wv \ Wu) := rfl
    have hdisj : Disjoint (Wu \ Wv) (Wv \ Wu) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hSD, Finset.card_union_of_disjoint hdisj]
    omega
  have h0in : (0 : Fin 3 → ZMod 2) ∈ Wu ∩ Wv := by simp [Wu, Wv]
  have ha_ex : ((Wu ∩ Wv).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0in, hinter_card]; omega
  rcases ha_ex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have haI : a ∈ Wu ∩ Wv := (Finset.mem_erase.mp ha).2
  have hau : dotProduct u a = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp haI).1).2
  have hav : dotProduct v a = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp haI).2).2
  have hsum_eq : b + (b + a) + c = c + a := by rw [add_cancel_left_vec, add_comm]
  have h1 : b ≠ b + a := by
    intro h
    have := congrArg (fun t => b + t) h
    rw [add_self_vec, add_cancel_left_vec] at this
    exact ha0 this.symm
  have h2 : b ≠ c := by
    intro h; subst h; rw [hbu] at hcu_eq; exact absurd hcu_eq (by decide)
  have h3 : b + a ≠ c := by
    intro h
    have := congrArg (dotProduct u) h
    rw [dot_add_right, hbu, hau, zero_add, hcu_eq] at this
    exact absurd this (by decide)
  have h4 : b ≠ c + a := by
    intro h
    have := congrArg (dotProduct u) h
    rw [hbu, dot_add_right, hcu_eq, hau, add_zero] at this
    exact absurd this (by decide)
  have h5 : b + a ≠ c + a := by
    intro h
    have := congrArg (fun t => t + a) h
    rw [add_cancel_right_vec, add_cancel_right_vec] at this
    exact h2 this
  have h6 : c ≠ c + a := by
    intro h
    have := congrArg (fun t => c + t) h
    rw [add_self_vec, add_cancel_left_vec] at this
    exact ha0 this.symm
  refine ⟨b, b + a, c, h1, h2, h3, ?_⟩
  rw [hsum_eq]
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hSD : symmDiff Wu Wv = (Wu \ Wv) ∪ (Wv \ Wu) := rfl
    rw [hSD]
    rcases hw with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ hb
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hbu, hau, zero_add]
      · intro hm
        have h0 := (Finset.mem_filter.mp hm).2
        rw [dot_add_right, hbv, hav, add_zero] at h0
        exact absurd h0 (by decide)
    · exact Finset.mem_union_right _ hc
    · apply Finset.mem_union_right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hcv_eq, hav, zero_add]
      · intro hm
        have h0 := (Finset.mem_filter.mp hm).2
        rw [dot_add_right, hcu_eq, hau, add_zero] at h0
        exact absurd h0 (by decide)
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hsd_card]
    · simp [h6]
    · simp [h3, h5]
    · simp [h1, h2, h4]

lemma sum_nonzero_three :
    (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y ≠ 0), y) = 0 := by
  have hall : (∑ y : Fin 3 → ZMod 2, y) = 0 := by
    funext i
    rw [Finset.sum_apply]
    let ei : Fin 3 → ZMod 2 := Pi.single i (1 : ZMod 2)
    let S1 := Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y i = 1)
    have hcard1 : S1.card = 4 := by
      have hdot : S1 = Finset.univ.filter (fun y : Fin 3 → ZMod 2 => dotProduct y ei = 1) := by
        ext y
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hd : dotProduct y ei = y i := by
          rw [dotProduct, Finset.sum_eq_single i]
          · simp [ei, Pi.single_eq_same]
          · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hd]
      rw [hdot]
      have hei : ei ≠ 0 := by
        intro h
        have := congrFun h i
        simp [ei, Pi.single_eq_same] at this
      have hc := card_hyperplane_ne (by decide : 1 ≤ 3) hei
      simpa using hc
    have hsum1 : (∑ y : Fin 3 → ZMod 2, y i) = ∑ _y ∈ S1, (1 : ZMod 2) := by
      symm
      rw [Finset.sum_filter]
      congr 1; funext y
      rcases zmod2_eq_zero_or_one (y i) with h | h <;> simp [h]
    rw [hsum1, Finset.sum_const, hcard1]
    change (4 : ℕ) • (1 : ZMod 2) = 0
    decide
  have hsplit : (∑ y : Fin 3 → ZMod 2, y) =
      (0 : Fin 3 → ZMod 2) + ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y ≠ 0), y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2))]
    refine congrArg ((0 : Fin 3 → ZMod 2) + ·) (Finset.sum_congr ?_ (fun _ _ => rfl))
    ext y; simp [Finset.mem_erase]
  rw [hall, zero_add] at hsplit
  exact hsplit.symm

lemma count_hyperplanes_odd_three (x : Fin 3 → ZMod 2) :
    ((Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
      (fun u => dotProduct u x = 0)).card % 2 = 1 := by
  by_cases hx : x = 0
  · subst hx
    have heq : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
        (fun u => dotProduct u 0 = 0) = (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0 := by
      ext u; simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
    decide
  · have hhyp := card_hyperplane (by decide : 1 ≤ 3) hx
    have h0in : (0 : Fin 3 → ZMod 2) ∈
        Finset.univ.filter (fun u : Fin 3 → ZMod 2 => dotProduct u x = 0) := by
      simp
    have heq : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
        (fun u => dotProduct u x = 0) =
        (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => dotProduct u x = 0)).erase 0 := by
      ext u; simp [Finset.mem_erase, and_comm]
    rw [heq, Finset.card_erase_of_mem h0in, hhyp]
    decide

lemma nsmul_vec_eq_of_mod_two_eq_one {n : ℕ} (k : ℕ) (hk : k % 2 = 1) (v : Fin n → ZMod 2) :
    k • v = v := by
  have hdiv : k = 2 * (k / 2) + 1 := by omega
  rw [hdiv, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, add_self_vec, smul_zero, zero_add]

lemma sum_four_ne_zero_of_isAPN {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : IsAPN F)
    {x y z : Fin n → ZMod 2} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ w ∈ ({x, y, z, x + y + z} : Finset (Fin n → ZMod 2)), F w) ≠ 0 := by
  have hxw : x ≠ x + y + z := by
    intro h
    have h' := congrArg (fun u => x + u) h
    rw [add_self_vec] at h'
    have h'' : x + (x + y + z) = y + z := by rw [add_assoc, add_cancel_left_vec]
    rw [h''] at h'
    exact hyz ((add_eq_zero_iff_vec y z).mp h'.symm)
  have hyw : y ≠ x + y + z := by
    intro h
    have h' := congrArg (fun u => y + u) h
    rw [add_self_vec] at h'
    have h'' : y + (x + y + z) = x + z := by
      rw [add_comm x y, add_assoc, add_cancel_left_vec]
    rw [h''] at h'
    exact hxz ((add_eq_zero_iff_vec x z).mp h'.symm)
  have hzw : z ≠ x + y + z := by
    intro h
    have h' := congrArg (fun u => u + z) h
    rw [add_self_vec, add_cancel_right_vec] at h'
    exact hxy ((add_eq_zero_iff_vec x y).mp h'.symm)
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have h4 := (isAPN_iff_four_sum_ne_zero F).mp hF x y z hxy hxz hyz
    simpa [add_assoc] using h4
  · simp [hzw]
  · simp [hyz, hyw]
  · simp [hxy, hxz, hxw]

/-- Every APN function on `𝔽₂³` sums to zero over `𝔽₂³` (hence has algebraic degree `< 3`). -/
theorem sum_eq_zero_of_isAPN_three {F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)} (hF : IsAPN F) :
    (∑ x : Fin 3 → ZMod 2, F x) = 0 := by
  let U : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)
  let W : (Fin 3 → ZMod 2) → Finset (Fin 3 → ZMod 2) :=
    fun u => Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0)
  let s : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun u => ∑ x ∈ W u, F x
  have hs_ne0 : ∀ u ∈ U, s u ∈ U := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    rcases plane_of_hyperplane_three hu0 with ⟨a, b, ha, hb, hab, hW⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∑ x ∈ W u, F x) ≠ 0
    have hW' : W u = {0, a, b, 0 + a + b} := by simpa [zero_add] using hW
    rw [hW']
    exact sum_four_ne_zero_of_isAPN hF ha.symm hb.symm hab
  have hs_inj : Set.InjOn s (U : Set (Fin 3 → ZMod 2)) := by
    intro u hu v hv huv
    by_contra hne
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    rcases plane_of_symmDiff_three hu0 hv0 hne with ⟨x, y, z, hxy, hxz, hyz, hSD⟩
    have hzero : ∑ w ∈ symmDiff (W u) (W v), F w = 0 := by
      rw [← sum_symmDiff_vec F (W u) (W v)]
      change s u + s v = 0
      rw [huv, add_self_vec]
    rw [hSD] at hzero
    exact sum_four_ne_zero_of_isAPN hF hxy hxz hyz hzero
  have himg : U.image s = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      exact hs_ne0 u hu
    · rw [Finset.card_image_of_injOn hs_inj]
  have hsum_s_zero : (∑ u ∈ U, s u) = 0 := by
    have himg_sum := Finset.sum_image (f := id) (g := s) (s := U)
      (fun u hu v hv h => hs_inj hu hv h)
    rw [himg] at himg_sum
    simpa using himg_sum.symm.trans sum_nonzero_three
  have hdouble : (∑ u ∈ U, s u) = ∑ x : Fin 3 → ZMod 2, F x := by
    calc ∑ u ∈ U, ∑ x ∈ W u, F x
        = ∑ u ∈ U, ∑ x : Fin 3 → ZMod 2, if dotProduct u x = 0 then F x else 0 := by
            congr 1; funext u; rw [Finset.sum_filter]
      _ = ∑ x : Fin 3 → ZMod 2, ∑ u ∈ U, if dotProduct u x = 0 then F x else 0 := Finset.sum_comm
      _ = ∑ x : Fin 3 → ZMod 2, (U.filter (fun u => dotProduct u x = 0)).card • F x := by
            congr 1; funext x; rw [← Finset.sum_filter, Finset.sum_const]
      _ = ∑ x : Fin 3 → ZMod 2, F x := by
            congr 1; funext x
            exact nsmul_vec_eq_of_mod_two_eq_one _ (count_hyperplanes_odd_three x) (F x)
  rw [← hdouble, hsum_s_zero]

/-- Complete unconditional proof of `apn-distance-one` for `n = 3`. -/
theorem no_dist_one_three {F G : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)}
    (hF : IsAPN F) (hG : IsAPN G) (hne : F ≠ G) :
    1 < OMA.S_apn_distance_one.dist F G := by
  by_contra hdist
  rcases normalize_dist_one hF hG hne hdist with ⟨x₀, δ, hδ, hH, hH', hH0, _⟩
  let H : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun x => F (x + x₀) + F x₀
  change H 0 = 0 at hH0
  have hsumH : (∑ x : Fin 3 → ZMod 2, H x) = 0 := sum_eq_zero_of_isAPN_three hH
  have hsumH' : (∑ x : Fin 3 → ZMod 2, Function.update H 0 δ x) = 0 := sum_eq_zero_of_isAPN_three hH'
  have hdiff : (∑ x : Fin 3 → ZMod 2, Function.update H 0 δ x) = (∑ x : Fin 3 → ZMod 2, H x) + δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2))]
    have hrest :
        (∑ x ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), Function.update H 0 δ x) =
        ∑ x ∈ Finset.univ.erase (0 : Fin 3 → ZMod 2), H x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact Function.update_of_ne (Finset.mem_erase.mp hx).1 δ H
    rw [hrest, Function.update_self, hH0, zero_add, add_comm]
  rw [hsumH, hsumH', zero_add] at hdiff
  exact hδ hdiff.symm

/-! ### Section 4: Walsh moments and complete proof for all plateaued APN functions -/

lemma sum_walsh {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) =
      (2 ^ n : ℤ) * (-1 : ℤ) ^ (dotProduct b (F 0)).val := by
  rw [Finset.sum_comm]
  calc ∑ x : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val
      = ∑ x : Fin n → ZMod 2,
          (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) * (-1 : ℤ) ^ (dotProduct b (F x)).val := by
          congr 1; funext x
          rw [Finset.sum_mul]
          congr 1; funext a
          exact chi_add (dotProduct a x) (dotProduct b (F x))
    _ = ∑ x : Fin n → ZMod 2,
          (if x = 0 then (2 ^ n : ℤ) else 0) * (-1 : ℤ) ^ (dotProduct b (F x)).val := by
          congr 1; funext x; rw [sum_chi_dot]
    _ = (2 ^ n : ℤ) * (-1 : ℤ) ^ (dotProduct b (F 0)).val := by
          rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ 0) h

lemma sum_walsh_sq {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 2) =
      (2 ^ (2 * n) : ℤ) := by
  have hsq : ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 2 =
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (-1 : ℤ) ^ (dotProduct a (x + y)).val * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    congr 1; funext x
    congr 1; funext y
    rw [chi_add, chi_add, dot_add_right, dot_add_right, chi_add, chi_add]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin n → ZMod 2,
      (∑ a : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (-1 : ℤ) ^ (dotProduct a (x + y)).val * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val) =
        (2 ^ n : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    calc ∑ y : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2,
            (-1 : ℤ) ^ (dotProduct a (x + y)).val * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val
        = ∑ y : Fin n → ZMod 2,
            (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a (x + y)).val) *
              (-1 : ℤ) ^ (dotProduct b (F x + F y)).val := by
            congr 1; funext y; rw [Finset.sum_mul]
      _ = ∑ y : Fin n → ZMod 2,
            (if x + y = 0 then (2 ^ n : ℤ) else 0) * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val := by
            congr 1; funext y; rw [sum_chi_dot]
      _ = (2 ^ n : ℤ) := by
            rw [Finset.sum_eq_single x]
            · simp [add_self_vec]
            · intro y _ hyx
              have hne : x + y ≠ 0 := fun h => hyx ((add_eq_zero_iff_vec x y).mp h).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_add, two_mul]

lemma walsh_zero_right {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (a : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct 0 (F x)).val) =
      if a = 0 then (2 ^ n : ℤ) else 0 := by
  simp only [dot_zero_left, add_zero]
  have : (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) =
      ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct x a).val := by
    congr 1; funext x; rw [dot_comm]
  rw [this, sum_chi_dot]

lemma card_trivial_quadruples (n : ℕ) :
    (Finset.univ.filter
      (fun q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        (q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨
        (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨
        (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1))).card = 3 * (2 ^ n) ^ 2 - 2 * 2 ^ n := by
  let P (x y z w : Fin n → ZMod 2) : Prop :=
    (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z)
  have hsum :
      (Finset.univ.filter
        (fun q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          P q.1 q.2.1 q.2.2.1 q.2.2.2)).card =
        ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          (Finset.univ.filter
            (fun zw : (Fin n → ZMod 2) × (Fin n → ZMod 2) => P x y zw.1 zw.2)).card := by
    rw [Finset.card_filter]
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    congr 1; funext x
    rw [Fintype.sum_prod_type]
  rw [hsum]
  have hinner : ∀ x y : Fin n → ZMod 2,
      (Finset.univ.filter
        (fun zw : (Fin n → ZMod 2) × (Fin n → ZMod 2) => P x y zw.1 zw.2)).card =
        if x = y then 2 ^ n else 2 := by
    intro x y
    split_ifs with hxy
    · subst hxy
      have hset : Finset.univ.filter
          (fun zw : (Fin n → ZMod 2) × (Fin n → ZMod 2) => P x x zw.1 zw.2) =
          Finset.univ.image (fun z : Fin n → ZMod 2 => (z, z)) := by
        ext ⟨z, w⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨z, rfl, rfl⟩
          · exact ⟨x, rfl, rfl⟩
          · exact ⟨x, rfl, rfl⟩
        · rintro ⟨t, rfl, rfl⟩
          exact Or.inl rfl
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
    · have hset : Finset.univ.filter
          (fun zw : (Fin n → ZMod 2) × (Fin n → ZMod 2) => P x y zw.1 zw.2) =
          {(x, y), (y, x)} := by
        ext ⟨z, w⟩
        simp only [P, hxy, false_and, false_or, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        tauto
      rw [hset, Finset.card_pair]
      intro h
      exact hxy (Prod.mk.inj h).1
  simp_rw [hinner]
  have hrow : ∀ x : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2, if x = y then 2 ^ n else 2) = 2 ^ n + 2 * (2 ^ n - 1) := by
    intro x
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hc1 : (Finset.univ.filter (fun y : Fin n → ZMod 2 => x = y)).card = 1 := by
      have : Finset.univ.filter (fun y : Fin n → ZMod 2 => x = y) = {x} := by ext y; simp [eq_comm]
      rw [this, Finset.card_singleton]
    have hc2 : (Finset.univ.filter (fun y : Fin n → ZMod 2 => ¬ x = y)).card = 2 ^ n - 1 := by
      have h := card_filter_add_not (Finset.univ : Finset (Fin n → ZMod 2)) (fun y : Fin n → ZMod 2 => x = y)
      rw [Finset.card_univ, card_vec] at h
      omega
    rw [hc1, hc2, one_smul, smul_eq_mul, mul_comm]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, card_vec, smul_eq_mul]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hle : 2 * (2 ^ n : ℕ) ≤ 3 * (2 ^ n) ^ 2 := by nlinarith [h1]
  zify [h1, hle]
  ring

lemma sum_walsh_four_of_isAPN {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (hF : IsAPN F) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0),
      ∑ a : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 4) =
      (2 ^ (3 * n + 1) : ℤ) * ((2 ^ n : ℤ) - 1) := by
  have hall :
      (∑ b : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 4) =
        (2 ^ (2 * n) : ℤ) * ((3 * (2 ^ n) ^ 2 - 2 * 2 ^ n : ℕ) : ℤ) := by
    have hexp : ∀ a b : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 4 =
        ∑ q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
          (-1 : ℤ) ^ (dotProduct a (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)).val *
          (-1 : ℤ) ^ (dotProduct b (F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2)).val := by
      intro a b
      let f : (Fin n → ZMod 2) → ℤ := fun x => (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val
      have h4 : (∑ x : Fin n → ZMod 2, f x) ^ 4 =
          ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2,
            f x * f y * f z * f w := by
        calc (∑ x : Fin n → ZMod 2, f x) ^ 4
            = (∑ x, f x) * ((∑ y, f y) * ((∑ z, f z) * (∑ w, f w))) := by ring
          _ = ∑ x, f x * ((∑ y, f y) * ((∑ z, f z) * (∑ w, f w))) := by rw [Finset.sum_mul]
          _ = ∑ x, ∑ y, f x * (f y * ((∑ z, f z) * (∑ w, f w))) := by
                congr 1; funext x; rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ x, ∑ y, ∑ z, f x * (f y * (f z * (∑ w, f w))) := by
                congr 1; funext x; congr 1; funext y; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          _ = ∑ x, ∑ y, ∑ z, ∑ w, f x * f y * f z * f w := by
                congr 1; funext x; congr 1; funext y; congr 1; funext z
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                congr 1; funext w; ring
      change (∑ x : Fin n → ZMod 2, f x) ^ 4 = _
      rw [h4]
      rw [Fintype.sum_prod_type]
      congr 1; funext x
      rw [Fintype.sum_prod_type]
      congr 1; funext y
      rw [Fintype.sum_prod_type]
      congr 1; funext z
      congr 1; funext w
      dsimp only [f]
      simp only [dot_add_right, chi_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2,
            ∑ q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
              (-1 : ℤ) ^ (dotProduct a (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)).val *
              (-1 : ℤ) ^ (dotProduct b (F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2)).val
        = ∑ q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
            (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)).val) *
            (∑ b : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct b (F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2)).val) := by
          have hswap : ∀ a : Fin n → ZMod 2,
              (∑ b : Fin n → ZMod 2,
                ∑ q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
                  (-1 : ℤ) ^ (dotProduct a (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)).val *
                  (-1 : ℤ) ^ (dotProduct b (F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2)).val) =
              ∑ q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
                (-1 : ℤ) ^ (dotProduct a (q.1 + q.2.1 + q.2.2.1 + q.2.2.2)).val *
                (∑ b : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct b (F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2)).val) := by
            intro a
            rw [Finset.sum_comm]
            congr 1; funext q
            rw [← Finset.mul_sum]
          simp_rw [hswap]
          rw [Finset.sum_comm]
          congr 1; funext q
          rw [← Finset.sum_mul]
      _ = ∑ q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
            if q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = 0 ∧ F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2 = 0
            then (2 ^ (2 * n) : ℤ) else 0 := by
          congr 1; funext q
          rw [sum_chi_dot, sum_chi_dot]
          by_cases h1 : q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = 0 <;>
          by_cases h2 : F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2 = 0 <;>
          simp [h1, h2, ← pow_add, two_mul]
      _ = (2 ^ (2 * n) : ℤ) *
            ((Finset.univ.filter
              (fun q : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
                q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = 0 ∧
                F q.1 + F q.2.1 + F q.2.2.1 + F q.2.2.2 = 0)).card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = (2 ^ (2 * n) : ℤ) * ((3 * (2 ^ n) ^ 2 - 2 * 2 ^ n : ℕ) : ℤ) := by
          congr 2
          rw [← card_trivial_quadruples n]
          congr 1
          ext ⟨x, y, z, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hxyzw, hFsum⟩
            have hw : w = x + y + z := by
              have := congrArg (fun u => u + w) hxyzw
              simpa [add_cancel_right_vec] using this.symm
            subst hw
            by_cases hxy : x = y
            · left; exact ⟨hxy, by rw [hxy, add_self_vec, zero_add]⟩
            · by_cases hxz : x = z
              · right; left; exact ⟨hxz, by rw [hxz, add_comm z y, add_cancel_right_vec]⟩
              · by_cases hyz : y = z
                · right; right; exact ⟨by rw [hyz, add_assoc, add_self_vec, add_zero], hyz⟩
                · exact absurd hFsum ((isAPN_iff_four_sum_ne_zero F).mp hF x y z hxy hxz hyz)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨by rw [add_self_vec, zero_add, add_self_vec],
                by rw [add_self_vec, zero_add, add_self_vec]⟩
            · exact ⟨by calc x + y + x + y = (x + x) + (y + y) := by abel
                  _ = 0 := by simp [add_self_vec],
                by calc F x + F y + F x + F y = (F x + F x) + (F y + F y) := by abel
                  _ = 0 := by simp [add_self_vec]⟩
            · exact ⟨by calc x + y + y + x = (x + x) + (y + y) := by abel
                  _ = 0 := by simp [add_self_vec],
                by calc F x + F y + F y + F x = (F x + F x) + (F y + F y) := by abel
                  _ = 0 := by simp [add_self_vec]⟩
  have hzero :
      (∑ a : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct 0 (F x)).val) ^ 4) =
        (2 ^ (4 * n) : ℤ) := by
    simp_rw [walsh_zero_right]
    rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · simp only [↓reduceIte, ← pow_mul]
      ring_nf
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hsplit :
      (∑ b : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 4) =
      (∑ a : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct 0 (F x)).val) ^ 4) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0),
        ∑ a : Fin n → ZMod 2,
          (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 4) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; simp [Finset.mem_erase]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hle : 2 * (2 ^ n : ℕ) ≤ 3 * (2 ^ n) ^ 2 := by nlinarith
  have hcast : ((3 * (2 ^ n) ^ 2 - 2 * 2 ^ n : ℕ) : ℤ) =
      3 * ((2 ^ n : ℤ) ^ 2) - 2 * (2 ^ n : ℤ) := by zify [hle]
  rw [hcast] at hall
  have hpow4 : (2 ^ (4 * n) : ℤ) = (2 ^ (2 * n) : ℤ) * (2 ^ n : ℤ) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hpow3 : (2 ^ (3 * n + 1) : ℤ) = 2 * (2 ^ (2 * n) : ℤ) * (2 ^ n : ℤ) := by
    rw [pow_succ, mul_comm _ 2, mul_assoc, ← pow_add]; congr 1; ring
  rw [hpow3]
  linarith [hsplit, hall, hzero, hpow4]

lemma not_sq_eq_pow_two_odd : ∀ m k : ℕ, k ^ 2 ≠ 2 ^ (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    norm_num at hk
    have hk2 : k ≤ 1 := by nlinarith
    interval_cases k <;> omega
  | succ m ih =>
    intro k hk
    have h2dvd : 2 ∣ k ^ 2 := by
      rw [hk, pow_succ]
      exact dvd_mul_left 2 _
    have hk2 : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    rcases hk2 with ⟨j, rfl⟩
    have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [this, pow_add]; ring
    rw [hpow] at hk
    have hj : j ^ 2 = 2 ^ (2 * m + 1) := by nlinarith
    exact ih j hj

/-- No plateaued APN function on `𝔽₂ⁿ` (`n ≥ 3`) admits an APN function at Hamming distance 1. -/
theorem no_dist_one_of_isPlateaued {n : ℕ} (hn : 3 ≤ n)
    {H : (Fin n → ZMod 2) → (Fin n → ZMod 2)} {δ : Fin n → ZMod 2}
    (hH : IsAPN H) (hH' : IsAPN (Function.update H 0 δ))
    (hH0 : H 0 = 0) (hδ : δ ≠ 0)
    (hP : ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = -(lam : ℤ)) :
    False := by
  let H' := Function.update H 0 δ
  let wH (a b : Fin n → ZMod 2) : ℤ :=
    ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val
  let wH' (a b : Fin n → ZMod 2) : ℤ :=
    ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H' x)).val
  have hwalsh_diff : ∀ a b : Fin n → ZMod 2,
      wH' a b = if dotProduct b δ = 0 then wH a b else wH a b - 2 := by
    intro a b
    dsimp only [wH, wH']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
    have hrest :
        (∑ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H' x)).val) =
        ∑ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [H', Function.update_of_ne hx0]
    rw [hrest]
    simp only [H', Function.update_self, hH0, dot_zero_right, zero_add, add_zero]
    rcases zmod2_eq_zero_or_one (dotProduct b δ) with h | h <;> rw [h]
    · simp
    · simp [chi_one]; ring
  classical
  let lam : (Fin n → ZMod 2) → ℕ := fun b =>
    if hb : b ≠ 0 then Classical.choose (hP b hb) else 0
  have hlam : ∀ b : Fin n → ZMod 2, b ≠ 0 → ∀ a : Fin n → ZMod 2,
      wH a b = 0 ∨ wH a b = (lam b : ℤ) ∨ wH a b = -(lam b : ℤ) := by
    intro b hb a
    simp only [lam, dif_pos hb]
    exact Classical.choose_spec (hP b hb) a
  have hlam_cube : ∀ b : Fin n → ZMod 2, b ≠ 0 → ∀ a : Fin n → ZMod 2,
      (wH a b) ^ 3 = (lam b : ℤ) ^ 2 * wH a b := by
    intro b hb a
    rcases hlam b hb a with h | h | h <;> rw [h] <;> ring
  have hlam_four : ∀ b : Fin n → ZMod 2, b ≠ 0 →
      (∑ a : Fin n → ZMod 2, (wH a b) ^ 4) = (lam b : ℤ) ^ 2 * (2 ^ (2 * n) : ℤ) := by
    intro b hb
    have hterm : ∀ a : Fin n → ZMod 2, (wH a b) ^ 4 = (lam b : ℤ) ^ 2 * (wH a b) ^ 2 := by
      intro a
      rcases hlam b hb a with h | h | h <;> rw [h] <;> ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    exact congrArg ((lam b : ℤ) ^ 2 * ·) (sum_walsh_sq H b)
  have hdiff_sum : ∀ b : Fin n → ZMod 2, dotProduct b δ = 1 →
      (∑ a : Fin n → ZMod 2, ((wH' a b) ^ 4 - (wH a b) ^ 4)) =
        8 * (2 ^ n : ℤ) * (3 * (2 ^ n : ℤ) - 2 - (lam b : ℤ) ^ 2) := by
    intro b hb1
    have hb0 : b ≠ 0 := by
      intro h; subst h; rw [dot_zero_left] at hb1; exact absurd hb1 (by decide)
    have hne0 : dotProduct b δ ≠ 0 := by rw [hb1]; decide
    have hexp : ∀ a : Fin n → ZMod 2,
        (wH' a b) ^ 4 - (wH a b) ^ 4 =
          -8 * (lam b : ℤ) ^ 2 * wH a b + 24 * (wH a b) ^ 2 - 32 * wH a b + 16 := by
      intro a
      rw [hwalsh_diff a b, if_neg hne0]
      have hc := hlam_cube b hb0 a
      calc (wH a b - 2) ^ 4 - (wH a b) ^ 4
          = -8 * (wH a b) ^ 3 + 24 * (wH a b) ^ 2 - 32 * wH a b + 16 := by ring
        _ = -8 * (lam b : ℤ) ^ 2 * wH a b + 24 * (wH a b) ^ 2 - 32 * wH a b + 16 := by
            rw [hc]; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsw : (∑ a : Fin n → ZMod 2, wH a b) = (2 ^ n : ℤ) := by
      have := sum_walsh H b
      rw [hH0, dot_zero_right, chi_zero, mul_one] at this
      exact this
    have hsq : (∑ a : Fin n → ZMod 2, (wH a b) ^ 2) = (2 ^ (2 * n) : ℤ) := sum_walsh_sq H b
    have hconst : (∑ _a : Fin n → ZMod 2, (16 : ℤ)) = 16 * (2 ^ n : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_comm]; push_cast; ring
    have hpow2 : (2 ^ (2 * n) : ℤ) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by rw [two_mul, pow_add]
    rw [hsw, hsq, hconst, hpow2]
    ring
  have h4eq :
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0),
        ∑ a : Fin n → ZMod 2, ((wH' a b) ^ 4 - (wH a b) ^ 4)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((sum_walsh_four_of_isAPN H' hH').trans (sum_walsh_four_of_isAPN H hH).symm)
  let B0 := Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0 ∧ dotProduct b δ = 0)
  let B1 := Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 1)
  have hpart : Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0) = B0 ∪ B1 := by
    ext b
    simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hb
      rcases zmod2_eq_zero_or_one (dotProduct b δ) with h | h
      · left; exact ⟨hb, h⟩
      · right; exact h
    · rintro (⟨hb, _⟩ | h1)
      · exact hb
      · intro h; subst h; rw [dot_zero_left] at h1; exact absurd h1 (by decide)
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro b hb0 hb1
    have h0 := (Finset.mem_filter.mp hb0).2.2
    have h1 := (Finset.mem_filter.mp hb1).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hB0_zero :
      (∑ b ∈ B0, ∑ a : Fin n → ZMod 2, ((wH' a b) ^ 4 - (wH a b) ^ 4)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro b hb
    have h0 := (Finset.mem_filter.mp hb).2.2
    refine Finset.sum_eq_zero ?_
    intro a _
    rw [hwalsh_diff a b, if_pos h0, sub_self]
  rw [hpart, Finset.sum_union hdisj, hB0_zero, zero_add] at h4eq
  have hB1_eval :
      (∑ b ∈ B1, ∑ a : Fin n → ZMod 2, ((wH' a b) ^ 4 - (wH a b) ^ 4)) =
        8 * (2 ^ n : ℤ) * (∑ b ∈ B1, (3 * (2 ^ n : ℤ) - 2 - (lam b : ℤ) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b hb
    exact hdiff_sum b (Finset.mem_filter.mp hb).2
  rw [hB1_eval] at h4eq
  have hpos8 : (8 * (2 ^ n : ℤ)) ≠ 0 := by positivity
  have hB1_zero : (∑ b ∈ B1, (3 * (2 ^ n : ℤ) - 2 - (lam b : ℤ) ^ 2)) = 0 :=
    (mul_eq_zero.mp h4eq).resolve_left hpos8
  have hB1_card : B1.card = 2 ^ (n - 1) := card_hyperplane_ne (by omega) hδ
  have hsum_B1 : (∑ b ∈ B1, (lam b : ℤ) ^ 2) = (2 ^ (n - 1) : ℤ) * (3 * (2 ^ n : ℤ) - 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hB1_card, nsmul_eq_mul] at hB1_zero
    push_cast at hB1_zero
    linarith
  have hsum_all :
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0), (lam b : ℤ) ^ 2) =
        (2 ^ (n + 1) : ℤ) * ((2 ^ n : ℤ) - 1) := by
    have htot := sum_walsh_four_of_isAPN H hH
    have hlhs :
        (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0),
          ∑ a : Fin n → ZMod 2, (wH a b) ^ 4) =
          (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0), (lam b : ℤ) ^ 2) *
            (2 ^ (2 * n) : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b hb
      exact hlam_four b (Finset.mem_filter.mp hb).2
    change (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0),
      ∑ a : Fin n → ZMod 2, (wH a b) ^ 4) = _ at htot
    rw [hlhs] at htot
    have hpow : (2 ^ (3 * n + 1) : ℤ) = (2 ^ (n + 1) : ℤ) * (2 ^ (2 * n) : ℤ) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow] at htot
    have hpos : (2 ^ (2 * n) : ℤ) ≠ 0 := by positivity
    have htot' :
        (∑ b ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => b ≠ 0), (lam b : ℤ) ^ 2) *
          (2 ^ (2 * n) : ℤ) =
        ((2 ^ (n + 1) : ℤ) * ((2 ^ n : ℤ) - 1)) * (2 ^ (2 * n) : ℤ) := by
      rw [htot]; ring
    exact mul_right_cancel₀ hpos htot'
  rw [hpart, Finset.sum_union hdisj, hsum_B1] at hsum_all
  have hpow_n : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  have hpow_rel : (2 ^ (n + 1) : ℤ) = 4 * (2 ^ (n - 1) : ℤ) := by
    rw [pow_succ, hpow_n]; ring
  have hsum_B0 : (∑ b ∈ B0, (lam b : ℤ) ^ 2) = (2 ^ n : ℤ) * ((2 ^ (n - 1) : ℤ) - 1) := by
    have h1 : (∑ b ∈ B0, (lam b : ℤ) ^ 2) =
        (2 ^ (n + 1) : ℤ) * ((2 ^ n : ℤ) - 1) - (2 ^ (n - 1) : ℤ) * (3 * (2 ^ n : ℤ) - 2) := by
      linarith
    rw [h1, hpow_rel, hpow_n]
    ring
  have hlam_ge : ∀ b : Fin n → ZMod 2, b ≠ 0 → (2 ^ n : ℤ) ≤ (lam b : ℤ) ^ 2 := by
    intro b hb
    have hle : (∑ a : Fin n → ZMod 2, (wH a b) ^ 2) ≤ ∑ _a : Fin n → ZMod 2, (lam b : ℤ) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro a _
      rcases hlam b hb a with h | h | h
      · rw [h]; positivity
      · rw [h]
      · rw [h]; nlinarith
    have hsq : (∑ a : Fin n → ZMod 2, (wH a b) ^ 2) = (2 ^ (2 * n) : ℤ) := sum_walsh_sq H b
    rw [hsq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul] at hle
    have hpow2 : (2 ^ (2 * n) : ℤ) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by rw [two_mul, pow_add]
    rw [hpow2] at hle
    have hpos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
    push_cast at hle
    nlinarith
  have hB0_card : B0.card = 2 ^ (n - 1) - 1 := by
    have hhyp := card_hyperplane (by omega : 1 ≤ n) hδ
    have h0in : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0) := by
      simp
    have hB0_eq : B0 = (Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)).erase 0 := by
      ext b; simp [B0, Finset.mem_erase, and_comm]
    rw [hB0_eq, Finset.card_erase_of_mem h0in, hhyp]
  have hB0_ge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hB0_eq_pow : ∀ b ∈ B0, (lam b : ℤ) ^ 2 = (2 ^ n : ℤ) := by
    have hsum_eq : (∑ _b ∈ B0, (2 ^ n : ℤ)) = ∑ b ∈ B0, (lam b : ℤ) ^ 2 := by
      rw [hsum_B0, Finset.sum_const, hB0_card, nsmul_eq_mul, mul_comm]
      congr 1
      zify [hB0_ge1]
    intro b hb
    exact ((Finset.sum_eq_sum_iff_of_le (fun x hx => hlam_ge x (Finset.mem_filter.mp hx).2.1)).mp
      hsum_eq b hb).symm
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : 2 ≤ m := by omega
    have hlam_eq_powm : ∀ b ∈ B0, lam b = 2 ^ m := by
      intro b hb
      have hsq := hB0_eq_pow b hb
      have hnat : (lam b) ^ 2 = (2 ^ m) ^ 2 := by
        have h1 : ((lam b) ^ 2 : ℤ) = ((2 ^ m) ^ 2 : ℤ) := by
          rw [hsq, hm, pow_add, sq]
        exact_mod_cast h1
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hnat
    have hwalsh0_pm : ∀ b ∈ B0, wH 0 b = (2 ^ m : ℤ) ∨ wH 0 b = -(2 ^ m : ℤ) := by
      intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2.1
      have hsq_all : ∀ a : Fin n → ZMod 2, (wH a b) ^ 2 = (2 ^ n : ℤ) := by
        have hle : ∀ a ∈ (Finset.univ : Finset (Fin n → ZMod 2)), (wH a b) ^ 2 ≤ (2 ^ n : ℤ) := by
          intro a _
          rw [← hB0_eq_pow b hb]
          rcases hlam b hb0 a with h | h | h
          · rw [h]; positivity
          · rw [h]
          · rw [h]; nlinarith
        have hsum_sq : (∑ a : Fin n → ZMod 2, (wH a b) ^ 2) = ∑ _a : Fin n → ZMod 2, (2 ^ n : ℤ) := by
          have hs := sum_walsh_sq H b
          rw [hs, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, two_mul, pow_add]
          push_cast; ring
        intro a
        exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_sq a (Finset.mem_univ a)
      have h0sq := hsq_all 0
      rcases hlam b hb0 0 with h | h | h
      · rw [h] at h0sq
        have : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
        linarith
      · left; rw [h, hlam_eq_powm b hb]; push_cast; rfl
      · right; rw [h, hlam_eq_powm b hb]; push_cast; rfl
    let Hyp := Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
    let S : ℤ := ∑ b ∈ Hyp, wH 0 b
    have hdvd1 : (2 ^ (m + 1) : ℤ) ∣ S := by
      have hS1 : S = (2 ^ (n - 1) : ℤ) *
          ((Finset.univ.filter (fun x : Fin n → ZMod 2 => H x = 0 ∨ H x = δ)).card : ℤ) := by
        dsimp only [S, wH]
        rw [Finset.sum_comm]
        calc ∑ x : Fin n → ZMod 2, ∑ b ∈ Hyp, (-1 : ℤ) ^ (dotProduct 0 x + dotProduct b (H x)).val
            = ∑ x : Fin n → ZMod 2, ∑ b ∈ Hyp, (-1 : ℤ) ^ (dotProduct b (H x)).val := by
                congr 1; funext x; congr 1; funext b; simp
          _ = ∑ x : Fin n → ZMod 2, if H x = 0 ∨ H x = δ then (2 ^ (n - 1) : ℤ) else 0 := by
                congr 1; funext x; exact sum_hyperplane_chi_dot (by omega) hδ (H x)
          _ = (2 ^ (n - 1) : ℤ) *
                ((Finset.univ.filter (fun x : Fin n → ZMod 2 => H x = 0 ∨ H x = δ)).card : ℤ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hS1]
      have hle : m + 1 ≤ n - 1 := by omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hle) _
    let sgn : (Fin n → ZMod 2) → ℤ := fun b => if wH 0 b = (2 ^ m : ℤ) then 1 else -1
    have hS2 : S = (2 ^ m : ℤ) * ((2 ^ m : ℤ) + ∑ b ∈ B0, sgn b) := by
      have h0mem : (0 : Fin n → ZMod 2) ∈ Hyp := by simp [Hyp]
      have hB0_eq : B0 = Hyp.erase 0 := by ext b; simp [B0, Hyp, Finset.mem_erase, and_comm]
      dsimp only [S]
      rw [← Finset.add_sum_erase _ _ h0mem, ← hB0_eq]
      have hw00 : wH 0 0 = (2 ^ n : ℤ) := by
        dsimp only [wH]; rw [walsh_zero_right, if_pos rfl]
      rw [hw00]
      have hterm : ∀ b ∈ B0, wH 0 b = (2 ^ m : ℤ) * sgn b := by
        intro b hb
        rcases hwalsh0_pm b hb with h | h
        · simp [sgn, h]
        · have hne : wH 0 b ≠ (2 ^ m : ℤ) := by
            have hposm0 : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
            rw [h]
            linarith
          simp [sgn, h]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hpow2m : (2 ^ n : ℤ) = (2 ^ m : ℤ) * (2 ^ m : ℤ) := by rw [hm, pow_add]
      rw [hpow2m]; ring
    rw [hS2, pow_succ] at hdvd1
    have hposm : (2 ^ m : ℤ) ≠ 0 := by positivity
    have h2dvd : (2 : ℤ) ∣ (2 ^ m : ℤ) + ∑ b ∈ B0, sgn b :=
      (mul_dvd_mul_iff_left hposm).mp hdvd1
    have h2m : (2 : ℤ) ∣ (2 ^ m : ℤ) := by
      cases m with
      | zero => omega
      | succ k => rw [pow_succ]; exact dvd_mul_left 2 _
    have h2sum : (2 : ℤ) ∣ ∑ b ∈ B0, sgn b := (dvd_add_right h2m).mp h2dvd
    have hmod_diff : (2 : ℤ) ∣ (∑ b ∈ B0, sgn b) - (B0.card : ℤ) := by
      have heq : (∑ b ∈ B0, sgn b) - (B0.card : ℤ) = ∑ b ∈ B0, (sgn b - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heq]
      refine Finset.dvd_sum ?_
      intro b _
      dsimp only [sgn]
      split_ifs <;> norm_num
    have h2card : (2 : ℤ) ∣ (B0.card : ℤ) := by
      have := dvd_sub h2sum hmod_diff
      simpa using this
    rw [hB0_card] at h2card
    have h2pow : (2 : ℤ) ∣ (2 ^ (n - 1) : ℤ) := by
      have hpos_nm1 : 1 ≤ n - 1 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
      rw [hk, pow_succ]
      exact dvd_mul_left 2 _
    have hcast : ((2 ^ (n - 1) - 1 : ℕ) : ℤ) = (2 ^ (n - 1) : ℤ) - 1 := by zify [hB0_ge1]
    rw [hcast] at h2card
    have h2one := dvd_sub h2pow h2card
    simp at h2one
  · have hB0_pos : 0 < B0.card := by
      rw [hB0_card]
      have : 4 ≤ 2 ^ (n - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases Finset.card_pos.mp hB0_pos with ⟨b, hb⟩
    have hsq := hB0_eq_pow b hb
    have hnat : (lam b) ^ 2 = 2 ^ (2 * m + 1) := by
      have : ((lam b) ^ 2 : ℤ) = ((2 ^ (2 * m + 1) : ℕ) : ℤ) := by
        rw [hsq, hm]; push_cast; rfl
      exact_mod_cast this
    exact not_sq_eq_pow_two_odd m (lam b) hnat

lemma isPlateaued_comp_add {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hP : ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) = -(lam : ℤ))
    (x₀ c : Fin n → ZMod 2) :
    ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F (x + x₀) + c)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F (x + x₀) + c)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F (x + x₀) + c)).val) = -(lam : ℤ) := by
  intro b hb
  rcases hP b hb with ⟨lam, hlam⟩
  refine ⟨lam, ?_⟩
  intro a
  have hshift :
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F (x + x₀) + c)).val) =
        (-1 : ℤ) ^ (dotProduct a x₀ + dotProduct b c).val *
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) := by
    rw [Finset.mul_sum]
    have hreindex := Fintype.sum_equiv (Equiv.addRight x₀)
      (fun x : Fin n → ZMod 2 => (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F (x + x₀) + c)).val)
      (fun y : Fin n → ZMod 2 => (-1 : ℤ) ^ (dotProduct a (y + x₀) + dotProduct b (F y + c)).val)
      (fun x => by simp [add_cancel_right_vec])
    rw [hreindex]
    congr 1; funext y
    simp only [dot_add_right, chi_add]
    ring
  rw [hshift]
  have hchi : (-1 : ℤ) ^ (dotProduct a x₀ + dotProduct b c).val = 1 ∨
      (-1 : ℤ) ^ (dotProduct a x₀ + dotProduct b c).val = -1 := by
    rcases zmod2_eq_zero_or_one (dotProduct a x₀ + dotProduct b c) with h | h <;> rw [h]
    · left; exact chi_zero
    · right; exact chi_one
  rcases hchi with hc | hc <;> rcases hlam a with h | h | h <;> rw [hc, h]
  · left; ring
  · right; left; ring
  · right; right; ring
  · left; ring
  · right; right; ring
  · right; left; ring

/-! ### Section 5: Equivalent reduction hypotheses and main theorem -/

/-- Remaining open case 1 (`n ≥ 4`, degree `< n` base): no normalized non-plateaued APN function
`H` with `H 0 = 0` and `∑ x, H x = 0`, whose single-point perturbation `update H 0 δ` is also
non-plateaued, can avoid `δ ≠ 0` across all 2-dimensional subspace sums `H a + H b + H (a + b)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (H : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (δ : Fin n → ZMod 2),
    IsAPN H →
    (¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = -(lam : ℤ)) →
    (¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = -(lam : ℤ)) →
    H 0 = 0 → δ ≠ 0 → (∑ x : Fin n → ZMod 2, H x) = 0 →
    ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ H a + H b + H (a + b) = δ

/-- Remaining open case 2 (`n ≥ 4`, simultaneous degree `n`): no normalized non-plateaued APN
function `H` with `H 0 = 0` and `∑ x, H x ∉ {0, δ}`, whose single-point perturbation
`update H 0 δ` is also non-plateaued, can avoid `δ ≠ 0` across all 2-dimensional subspace sums. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (H : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (δ : Fin n → ZMod 2),
    IsAPN H →
    (¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) = -(lam : ℤ)) →
    (¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = -(lam : ℤ)) →
    H 0 = 0 → δ ≠ 0 → (∑ x : Fin n → ZMod 2, H x) ≠ 0 → (∑ x : Fin n → ZMod 2, H x) ≠ δ →
    ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ H a + H b + H (a + b) = δ

theorem main : H1 → H2 → type_of% @OMA.S_apn_distance_one.main := by
  intro h₁ h₂ n hn F G hF hG hne
  by_cases hn3 : n = 3
  · subst hn3
    exact no_dist_one_three hF hG hne
  have hn4 : 4 ≤ n := by omega
  by_contra hdist
  rcases normalize_dist_one hF hG hne hdist with ⟨x₀, δ, hδ, hH, hH', hH0, _⟩
  let H : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => F (x + x₀) + F x₀
  change H 0 = 0 at hH0
  have hnotP_H := fun hP => no_dist_one_of_isPlateaued hn hH hH' hH0 hδ hP
  let K : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => Function.update H 0 δ x + δ
  have hK0 : K 0 = 0 := by simp [K, add_self_vec]
  have hK_apn : IsAPN K := by
    have := isAPN_comp_add hH' 0 δ
    simpa [K] using this
  have hK_upd : Function.update K 0 δ = fun x => H x + δ := by
    funext x
    by_cases hx : x = 0
    · subst hx; simp [hH0]
    · simp [K, Function.update_of_ne hx]
  have hK'_apn : IsAPN (Function.update K 0 δ) := by
    rw [hK_upd]
    have := isAPN_comp_add hH 0 δ
    simpa using this
  have hnotP_H' : ¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update H 0 δ x)).val) = -(lam : ℤ) := by
    intro hP'
    have hP_K := isPlateaued_comp_add hP' 0 δ
    simp only [add_zero] at hP_K
    exact no_dist_one_of_isPlateaued hn hK_apn hK'_apn hK0 hδ hP_K
  have hnotP_K : ¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (K x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (K x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (K x)).val) = -(lam : ℤ) :=
    fun hPK => no_dist_one_of_isPlateaued hn hK_apn hK'_apn hK0 hδ hPK
  have hnotP_K' : ¬ ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update K 0 δ x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update K 0 δ x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (Function.update K 0 δ x)).val) = -(lam : ℤ) := by
    intro hPK'
    rw [hK_upd] at hPK'
    have hP_H := isPlateaued_comp_add hPK' 0 δ
    simp only [add_zero, add_cancel_right_vec] at hP_H
    exact hnotP_H hP_H
  have havoid_H : ∀ a b : Fin n → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b → H a + H b + H (a + b) ≠ δ :=
    (isAPN_update_zero_iff hH hH0 hδ).mp hH'
  by_cases hsum0 : (∑ x : Fin n → ZMod 2, H x) = 0
  · rcases h₁ n hn4 H δ hH hnotP_H hnotP_H' hH0 hδ hsum0 with ⟨a, b, ha, hb, hab, heq⟩
    exact havoid_H a b ha hb hab heq
  · by_cases hsumδ : (∑ x : Fin n → ZMod 2, H x) = δ
    · have hsumH' : (∑ x : Fin n → ZMod 2, Function.update H 0 δ x) = (∑ x : Fin n → ZMod 2, H x) + δ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
        have hrest :
            (∑ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2), Function.update H 0 δ x) =
            ∑ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2), H x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          exact Function.update_of_ne (Finset.mem_erase.mp hx).1 δ H
        rw [hrest, Function.update_self, hH0, zero_add, add_comm]
      have hsumK : (∑ x : Fin n → ZMod 2, K x) = 0 := by
        dsimp only [K]
        rw [Finset.sum_add_distrib, hsumH', hsumδ, add_self_vec, zero_add,
          Finset.sum_const, Finset.card_univ, card_vec]
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          cases n with
          | zero => omega
          | succ k => simp [pow_succ, mul_comm]
        rw [hpow, mul_nsmul, two_nsmul, add_self_vec, smul_zero]
      have havoid_K : ∀ a b : Fin n → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b → K a + K b + K (a + b) ≠ δ :=
        (isAPN_update_zero_iff hK_apn hK0 hδ).mp hK'_apn
      rcases h₁ n hn4 K δ hK_apn hnotP_K hnotP_K' hK0 hδ hsumK with ⟨a, b, ha, hb, hab, heq⟩
      exact havoid_K a b ha hb hab heq
    · rcases h₂ n hn4 H δ hH hnotP_H hnotP_H' hH0 hδ hsum0 hsumδ with ⟨a, b, ha, hb, hab, heq⟩
      exact havoid_H a b ha hb hab heq

/-- No strength is lost: the original conjecture implies both `H1` and `H2`. -/
theorem necessary (h : type_of% @OMA.S_apn_distance_one.main) : H1 ∧ H2 := by
  have common : ∀ n : ℕ, 4 ≤ n → ∀ (H : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (δ : Fin n → ZMod 2),
      IsAPN H → H 0 = 0 → δ ≠ 0 →
      ∃ a b : Fin n → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ H a + H b + H (a + b) = δ := by
    intro n hn H δ hH hH0 hδ
    by_contra havoid
    push Not at havoid
    have hH' : IsAPN (Function.update H 0 δ) :=
      (isAPN_update_zero_iff hH hH0 hδ).mpr havoid
    have hne : H ≠ Function.update H 0 δ := by
      intro heq
      have h0 := congrFun heq 0
      rw [hH0, Function.update_self] at h0
      exact hδ h0.symm
    have hgt := h n (by omega) H (Function.update H 0 δ) hH hH' hne
    have hdist1 : OMA.S_apn_distance_one.dist H (Function.update H 0 δ) = 1 :=
      dist_update_zero H (by rwa [hH0])
    omega
  exact ⟨fun n hn H δ hH _ _ hH0 hδ _ => common n hn H δ hH hH0 hδ,
    fun n hn H δ hH _ _ hH0 hδ _ _ => common n hn H δ hH hH0 hδ⟩

end OMA.R_apn_distance_one_R1
