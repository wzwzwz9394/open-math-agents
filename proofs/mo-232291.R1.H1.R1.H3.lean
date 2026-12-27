import OMAReductions.R_mo_232291_R1_H1_R1
import Mathlib

/-!
# mo-232291.R1.H1.R1.H3 — Walsh row-correlation data existence

Adapted from Yongxi Lin, Yuhao Lei, and Jiayuan Sheng's Lean 4 formalization
`CoolRmal/norm-attainment` (Palomar Archive snapshot `e6dc4905242d`, December 2026):
https://github.com/PalomarArchive/CoolRmal--norm-attainment--e6dc4905242d

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications from upstream (Lean 4.37.0-rc2 -> 4.33.1, module flattening):
- Stripped Lean 4.37 module keywords; added 4 `dite_eq_`/`ite_eq_` compat lemmas.
- Replaced `exp_natCast_mul` with `Real.exp_nat_mul`.
- Added standalone wrapper proving `H3`.
-/

private theorem dite_eq_left {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dif_pos hc
private theorem dite_eq_right {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := dif_neg hc
private theorem ite_eq_left {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : c) :
    ite c t e = t := if_pos hc
private theorem ite_eq_right {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : ¬c) :
    ite c t e = e := if_neg hc
section
noncomputable section
namespace NormAttainment
namespace Walsh
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]
lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [sgn, h11]
lemma sgn_eq_one_or (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn; split_ifs <;> simp
lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases sgn_eq_one_or a with h | h <;> rw [h] <;> norm_num
lemma univ_zmod_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
lemma sum_sgn_mul (b : ZMod 2) : ∑ a : ZMod 2, sgn (b * a) = if b = 0 then 2 else 0 := by
  rw [univ_zmod_two, Finset.sum_pair (by decide)]
  rcases zmod_two_cases b with rfl | rfl <;> simp [one_add_one_eq_two]
def chi {n : ℕ} (b x : Fin n → ZMod 2) : ℝ := ∏ k, sgn (b k * x k)
variable {n : ℕ}
lemma chi_comm (b x : Fin n → ZMod 2) : chi b x = chi x b := by
  simp [chi, mul_comm]
lemma chi_add_left (b b' x : Fin n → ZMod 2) : chi (b + b') x = chi b x * chi b' x := by
  simp only [chi, ← Finset.prod_mul_distrib, Pi.add_apply, add_mul, sgn_add]
lemma chi_add_right (b x x' : Fin n → ZMod 2) : chi b (x + x') = chi b x * chi b x' := by
  rw [chi_comm, chi_add_left, chi_comm x, chi_comm x']
@[simp] lemma chi_zero_left (x : Fin n → ZMod 2) : chi 0 x = 1 := by
  simp [chi]
@[simp] lemma chi_zero_right (b : Fin n → ZMod 2) : chi b 0 = 1 := by
  simp [chi]
lemma chi_mul_self (b x : Fin n → ZMod 2) : chi b x * chi b x = 1 := by
  simp only [chi, ← Finset.prod_mul_distrib, sgn_mul_self, Finset.prod_const_one]
lemma chi_eq_one_or (b x : Fin n → ZMod 2) : chi b x = 1 ∨ chi b x = -1 :=
  mul_self_eq_one_iff.mp (chi_mul_self b x)
lemma abs_chi (b x : Fin n → ZMod 2) : |chi b x| = 1 := by
  rcases chi_eq_one_or b x with h | h <;> rw [h] <;> norm_num
lemma sum_chi (b : Fin n → ZMod 2) : ∑ x, chi b x = if b = 0 then 2 ^ n else 0 := by
  have h : ∑ x, chi b x = ∏ k, ∑ a : ZMod 2, sgn (b k * a) := by
    rw [Fintype.prod_sum]; rfl
  rw [h]
  simp only [sum_sgn_mul]
  split_ifs with hb
  · subst hb; simp
  · obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
      by_contra! h'
      exact hb (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
lemma add_eq_zero_iff_eq (x x' : Fin n → ZMod 2) : x + x' = 0 ↔ x = x' := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, key]
lemma sum_chi_mul_chi (x x' : Fin n → ZMod 2) :
    ∑ b, chi b x * chi b x' = if x = x' then 2 ^ n else 0 := by
  simp only [← chi_add_right]
  simp only [chi_comm _ (x + x'), sum_chi, add_eq_zero_iff_eq]
end Walsh
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
namespace Walsh
open Finset
abbrev Lv (t : ℕ) : Type := Fin (2 * t) → ZMod 2
abbrev Ex : Type := Fin 3 → ZMod 2
abbrev Dx : Type := Fin 2 → ZMod 2
abbrev Row (t : ℕ) : Type := Lv t × Ex
lemma card_lv (t : ℕ) : Fintype.card (Lv t) = 4 ^ t := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]; norm_num
lemma card_ex : Fintype.card Ex = 8 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
lemma card_dx : Fintype.card Dx = 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl
lemma card_row (t : ℕ) : Fintype.card (Row t) = 8 * 4 ^ t := by
  rw [Fintype.card_prod, card_lv, card_ex, mul_comm]
lemma card_lv_dx (t : ℕ) : Fintype.card (Lv t × Dx) = 4 ^ (t + 1) := by
  rw [Fintype.card_prod, card_lv, card_dx, pow_succ]
lemma row_add_eq_zero_iff {t : ℕ} (r r' : Row t) : r + r' = 0 ↔ r = r' := by
  rw [Prod.ext_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    add_eq_zero_iff_eq, add_eq_zero_iff_eq]
def had {t : ℕ} (r s : Row t) : ℝ := chi r.1 s.1 * chi r.2 s.2
variable {t : ℕ}
lemma had_mul_had (r r' s : Row t) : had r s * had r' s = had (r + r') s := by
  simp only [had, Prod.fst_add, Prod.snd_add, chi_add_left]; ring
lemma had_mul_self (r s : Row t) : had r s * had r s = 1 := by
  rw [had_mul_had, (row_add_eq_zero_iff r r).mpr rfl]
  simp [had]
lemma had_eq_one_or (r s : Row t) : had r s = 1 ∨ had r s = -1 :=
  mul_self_eq_one_iff.mp (had_mul_self r s)
lemma sum_had_mul_had (s s' : Row t) :
    ∑ r, had r s * had r s' = if s = s' then 8 * 4 ^ t else 0 := by
  calc ∑ r, had r s * had r s'
      = ∑ x : Lv t, ∑ e : Ex, (chi x s.1 * chi x s'.1) * (chi e s.2 * chi e s'.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [had]; ring
    _ = (∑ x : Lv t, chi x s.1 * chi x s'.1) * ∑ e : Ex, chi e s.2 * chi e s'.2 := by
        rw [Finset.sum_mul_sum]
    _ = _ := by
        rw [sum_chi_mul_chi, sum_chi_mul_chi]
        by_cases h : s = s'
        · subst h
          simp only [ite_true, pow_mul]
          norm_num [mul_comm]
        · have h' : ¬(s.1 = s'.1 ∧ s.2 = s'.2) := fun h' => h (Prod.ext h'.1 h'.2)
          rw [not_and_or] at h'
          rcases h' with h' | h' <;> simp [h, h']
def colp (v : Lv t → Ex) (x : Lv t) : Row t := (x, v x)
def colq (v : Lv t → Ex) (y : Lv t × Dx) : Row t := (y.1, v y.1 + Fin.cons 1 y.2)
lemma colp_injective (v : Lv t → Ex) : Function.Injective (colp v) :=
  fun _ _ h => congrArg Prod.fst h
lemma colq_injective (v : Lv t → Ex) : Function.Injective (colq v) := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ h
  simp only [colq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : (Fin.cons 1 d : Ex) = Fin.cons 1 d' := add_left_cancel h2
  rw [Fin.cons_right_injective (α := fun _ => ZMod 2) 1 h3]
lemma colp_ne_colq (v : Lv t → Ex) (x : Lv t) (y : Lv t × Dx) : colp v x ≠ colq v y := by
  obtain ⟨x', d⟩ := y
  intro h
  simp only [colp, colq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : (Fin.cons 1 d : Ex) = 0 := by
    have := congrArg (· - v x) h2
    simpa using this.symm
  have h4 := congrFun h3 0
  simp at h4
def P (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r : Row t) (x : Lv t) : ℝ :=
  sgn (ε x) * had r (colp v x) / 2 ^ t
def Q (v : Lv t → Ex) (r : Row t) (y : Lv t × Dx) : ℝ :=
  had r (colq v y) / 2 ^ (t + 1)
lemma four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num
lemma P_sq (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r : Row t) (x : Lv t) :
    P v ε r x ^ 2 = 1 / 4 ^ t := by
  have h1 := sgn_mul_self (ε x)
  have h2 := had_mul_self r (colp v x)
  rw [P, four_pow_eq, div_pow, mul_pow, sq, sq, sq, h1, h2]
  ring
lemma Q_sq (v : Lv t → Ex) (r : Row t) (y : Lv t × Dx) :
    Q v r y ^ 2 = 1 / 4 ^ (t + 1) := by
  have h2 := had_mul_self r (colq v y)
  rw [Q, four_pow_eq, div_pow, sq, sq, h2]
lemma sum_P_mul_P (v : Lv t → Ex) (ε : Lv t → ZMod 2) (x x' : Lv t) :
    ∑ r, P v ε r x * P v ε r x' = if x = x' then 8 else 0 := by
  have h : ∀ r, P v ε r x * P v ε r x' =
      sgn (ε x) * sgn (ε x') / 4 ^ t * (had r (colp v x) * had r (colp v x')) := by
    intro r; rw [P, P, four_pow_eq]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had]
  by_cases hx : x = x'
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left rfl, sgn_mul_self]
    field_simp
  · rw [ite_eq_right ((colp_injective v).ne hx), ite_eq_right hx, mul_zero]
lemma sum_Q_mul_Q (v : Lv t → Ex) (y y' : Lv t × Dx) :
    ∑ r, Q v r y * Q v r y' = if y = y' then 2 else 0 := by
  have h : ∀ r, Q v r y * Q v r y' =
      1 / 4 ^ (t + 1) * (had r (colq v y) * had r (colq v y')) := by
    intro r; rw [Q, Q, four_pow_eq]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had]
  by_cases hy : y = y'
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ]
    field_simp
    norm_num
  · rw [ite_eq_right ((colq_injective v).ne hy), ite_eq_right hy, mul_zero]
lemma sum_P_mul_Q (v : Lv t → Ex) (ε : Lv t → ZMod 2) (x : Lv t) (y : Lv t × Dx) :
    ∑ r, P v ε r x * Q v r y = 0 := by
  have h : ∀ r, P v ε r x * Q v r y =
      sgn (ε x) / (2 ^ t * 2 ^ (t + 1)) * (had r (colp v x) * had r (colq v y)) := by
    intro r; rw [P, Q]; ring
  simp only [h, ← Finset.mul_sum, sum_had_mul_had, ite_eq_right (colp_ne_colq v x y), mul_zero]
def rowSum (v : Lv t → Ex) (s : Row t) : ℝ := ∑ x, had s (colp v x)
lemma rowSum_of_snd_eq_zero (v : Lv t → Ex) {s : Row t} (hs : s.2 = 0) (hs' : s ≠ 0) :
    rowSum v s = 0 := by
  have h1 : s.1 ≠ 0 := by
    intro h1; exact hs' (Prod.ext h1 hs)
  simp only [rowSum, had, colp, hs, chi_zero_left, mul_one, sum_chi, ite_eq_right h1]
lemma sum_P_mul_P_row (v : Lv t → Ex) (ε : Lv t → ZMod 2) (r r' : Row t) :
    ∑ x, P v ε r x * P v ε r' x = rowSum v (r + r') / 4 ^ t := by
  have h : ∀ x, P v ε r x * P v ε r' x = had (r + r') (colp v x) / 4 ^ t := by
    intro x
    rw [P, P, four_pow_eq, ← had_mul_had]
    have h1 := sgn_mul_self (ε x)
    field_simp
    linear_combination (had r (colp v x) * had r' (colp v x)) * h1
  simp only [h, ← Finset.sum_div, rowSum]
def dSum (s : Row t) : ℝ := ∑ d : Dx, chi s.2 (Fin.cons 1 d)
lemma abs_dSum_le (s : Row t) : |dSum s| ≤ 4 := by
  calc |dSum s| ≤ ∑ d : Dx, |chi s.2 (Fin.cons 1 d)| := Finset.abs_sum_le_sum_abs _ _
    _ = 4 := by simp [abs_chi]
lemma sum_Q_mul_Q_row (v : Lv t → Ex) (r r' : Row t) :
    ∑ y, Q v r y * Q v r' y = rowSum v (r + r') * dSum (r + r') / 4 ^ (t + 1) := by
  have h : ∀ y, Q v r y * Q v r' y = had (r + r') (colq v y) / 4 ^ (t + 1) := by
    intro y
    rw [Q, Q, four_pow_eq, ← had_mul_had]
    field_simp
  simp only [h, ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type, rowSum, dSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [had, colq, colp, chi_add_right]
  ring
end Walsh
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
namespace Walsh
open Finset Real
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]
lemma sum_exp_mul_eq (g : E → ℝ) (hg : ∀ e, g e = 1 ∨ g e = -1) (hg0 : ∑ e, g e = 0)
    (θ : ℝ) : ∑ e, exp (θ * g e) = Fintype.card E * cosh θ := by
  have h : ∀ e, exp (θ * g e) = cosh θ + g e * sinh θ := by
    intro e
    rcases hg e with h | h <;> rw [h]
    · simp [cosh_add_sinh]
    · rw [mul_neg_one, ← cosh_sub_sinh]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hg0, zero_mul, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
lemma sum_exp_mul_le (g : E → ℝ) (hg : ∀ e, g e = 1 ∨ g e = -1) (hg0 : ∑ e, g e = 0)
    (θ : ℝ) : ∑ e, exp (θ * g e) ≤ Fintype.card E * exp (θ ^ 2 / 2) := by
  rw [sum_exp_mul_eq g hg hg0]
  exact mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq θ) (Nat.cast_nonneg _)
theorem card_upper_tail_le (f : ι → E → ℝ) (hf : ∀ i e, f i e = 1 ∨ f i e = -1)
    (hf0 : ∀ i, ∑ e, f i e = 0) {a : ℝ} (ha : 0 ≤ a) (hι : 0 < Fintype.card ι) :
    ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) ≤
      (Fintype.card E : ℝ) ^ Fintype.card ι * exp (-(a ^ 2 / (2 * Fintype.card ι))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  set θ := a / Fintype.card ι with hθdef
  have hθ : 0 ≤ θ := div_nonneg ha hn.le
  have h1 : ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) ≤
      ∑ v : ι → E, exp (θ * (∑ i, f i (v i) - a)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · rw [Nat.cast_one]
      exact one_le_exp (mul_nonneg hθ (sub_nonneg.mpr h))
    · rw [Nat.cast_zero]
      exact (exp_pos _).le
  have h2 : ∑ v : ι → E, exp (θ * (∑ i, f i (v i) - a)) =
      exp (-(θ * a)) * ∏ i, ∑ e, exp (θ * f i e) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← exp_sum, ← exp_add, mul_sub, Finset.mul_sum]
    ring_nf
  have h3 : ∏ i, ∑ e, exp (θ * f i e) ≤
      ((Fintype.card E : ℝ) * exp (θ ^ 2 / 2)) ^ Fintype.card ι := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro i _
      exact Finset.sum_nonneg fun e _ => (exp_pos _).le
    · intro i _
      exact sum_exp_mul_le (f i) (hf i) (hf0 i) θ
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ exp (-(θ * a)) * ((Fintype.card E : ℝ) * exp (θ ^ 2 / 2)) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = (Fintype.card E : ℝ) ^ Fintype.card ι *
          exp (Fintype.card ι * (θ ^ 2 / 2) + -(θ * a)) := by
        rw [mul_pow, ← Real.exp_nat_mul, exp_add]
        ring
    _ = _ := by
        congr 2
        rw [hθdef]
        field_simp
        ring
theorem card_tail_le (f : ι → E → ℝ) (hf : ∀ i e, f i e = 1 ∨ f i e = -1)
    (hf0 : ∀ i, ∑ e, f i e = 0) {a : ℝ} (ha : 0 ≤ a) (hι : 0 < Fintype.card ι) :
    ((univ.filter fun v : ι → E => a ≤ |∑ i, f i (v i)|).card : ℝ) ≤
      2 * (Fintype.card E : ℝ) ^ Fintype.card ι * exp (-(a ^ 2 / (2 * Fintype.card ι))) := by
  classical
  have hsub : (univ.filter fun v : ι → E => a ≤ |∑ i, f i (v i)|) ⊆
      (univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)) ∪
        (univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i)) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_union, Finset.sum_neg_distrib] at hv ⊢
    rcases le_total 0 (∑ i, f i (v i)) with h | h
    · left; rwa [abs_of_nonneg h] at hv
    · right; rwa [abs_of_nonpos h] at hv
  have h1 := card_upper_tail_le f hf hf0 ha hι
  have h2 := card_upper_tail_le (fun i e => -f i e)
    (fun i e => by rcases hf i e with h | h <;> simp [h])
    (fun i => by simp [Finset.sum_neg_distrib, hf0 i]) ha hι
  calc _ ≤ (((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)) ∪
        (univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i))).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ((univ.filter fun v : ι → E => a ≤ ∑ i, f i (v i)).card : ℝ) +
        ((univ.filter fun v : ι → E => a ≤ ∑ i, (fun i e => -f i e) i (v i)).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by linarith
theorem exists_forall_abs_sum_lt {κ : Type*} [Fintype κ] [Nonempty E] (F : κ → ι → E → ℝ)
    (hF : ∀ k i e, F k i e = 1 ∨ F k i e = -1) (hF0 : ∀ k i, ∑ e, F k i e = 0) {a : ℝ}
    (ha : 0 ≤ a) (hι : 0 < Fintype.card ι)
    (hsmall : 2 * Fintype.card κ * exp (-(a ^ 2 / (2 * Fintype.card ι))) < 1) :
    ∃ v : ι → E, ∀ k, |∑ i, F k i (v i)| < a := by
  classical
  by_contra! h
  have hcover : (univ : Finset (ι → E)) ⊆
      univ.biUnion fun k => univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)| := by
    intro v _
    obtain ⟨k, hk⟩ := h v
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨k, hk⟩
  have hle : ((Fintype.card E : ℝ) ^ Fintype.card ι) ≤
      ∑ k, ((univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)|).card : ℝ) := by
    have := (card_le_card hcover).trans card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fun] at this
    exact_mod_cast this
  have hsum : ∑ k, ((univ.filter fun v : ι → E => a ≤ |∑ i, F k i (v i)|).card : ℝ) ≤
      ∑ _k : κ, 2 * (Fintype.card E : ℝ) ^ Fintype.card ι *
        exp (-(a ^ 2 / (2 * Fintype.card ι))) :=
    Finset.sum_le_sum fun k _ => card_tail_le (F k) (hF k) (hF0 k) ha hι
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) ^ Fintype.card ι := by
    have : 0 < Fintype.card E := Fintype.card_pos
    positivity
  nlinarith
end Walsh
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
namespace Walsh
open Finset Real
def aq (t : ℕ) : ℝ := ((4 : ℝ) ^ t) ^ (1 / 4 : ℝ)
lemma aq_pos (t : ℕ) : 0 < aq t := Real.rpow_pos_of_pos (by positivity) _
lemma aq_pow_four (t : ℕ) : aq t ^ 4 = 4 ^ t := by
  rw [aq, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
lemma aq_sq (t : ℕ) : aq t ^ 2 = 2 ^ t := by
  have h : (aq t ^ 2) ^ 2 = ((2 : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul, aq_pow_four, ← pow_mul, mul_comm, pow_mul]; norm_num
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
lemma rpow_four_pow_neg_quarter (t : ℕ) : ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) = (aq t)⁻¹ :=
  Real.rpow_neg (by positivity) _
lemma aq_succ_le (t : ℕ) : aq (t + 1) ≤ 2 * aq t := by
  have h1 := aq_sq (t + 1)
  have h2 := aq_sq t
  have h3 : aq (t + 1) ^ 2 ≤ (2 * aq t) ^ 2 := by
    rw [mul_pow, h1, h2, pow_succ]
    have : (0 : ℝ) < 2 ^ t := by positivity
    nlinarith
  have h4 := aq_pos t
  exact (pow_le_pow_iff_left₀ (aq_pos _).le (by positivity) two_ne_zero).mp h3
lemma two_pow_ge {t : ℕ} (ht : 16 ≤ t) : (65536 : ℝ) ≤ 2 ^ t :=
  calc (65536 : ℝ) = 2 ^ 16 := by norm_num
    _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
lemma num_row {x : ℝ} (hx : 65536 ≤ x) : 2 * (8 * x ^ 2) * exp (-(x / 8)) < 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp (x := x / 8) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h' : 2 * (8 * x ^ 2) < (x / 8) ^ 3 / 6 := by
    nlinarith [mul_pos (pow_pos hx0 2) (by linarith : (0 : ℝ) < x - 49152)]
  linarith
lemma num_cross {x : ℝ} (hx : 65536 ≤ x) :
    2 * (8 * (4 * x ^ 2) * (8 * x ^ 2)) * exp (-x) < 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp (x := x) hx0.le 5
  have h120 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h120] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h' : 2 * (8 * (4 * x ^ 2) * (8 * x ^ 2)) < x ^ 5 / 120 := by
    nlinarith [mul_pos (pow_pos hx0 4) (by linarith : (0 : ℝ) < x - 61440)]
  linarith
def lam (t : ℕ) : ℝ := aq t ^ 3 / 2
lemma lam_pos (t : ℕ) : 0 < lam t := by
  have := aq_pos t
  unfold lam; positivity
def IsGood {t : ℕ} (v : Lv t → Ex) : Prop := ∀ s : Row t, s.2 ≠ 0 → |rowSum v s| < lam t
lemma exists_isGood {t : ℕ} (ht : 16 ≤ t) : ∃ v : Lv t → Ex, IsGood v := by
  have hκ : (Fintype.card {s : Row t // s.2 ≠ 0} : ℝ) ≤ 8 * 4 ^ t := by
    have := Fintype.card_subtype_le (fun s : Row t => s.2 ≠ 0)
    rw [card_row] at this
    exact_mod_cast this
  have hexp : lam t ^ 2 / (2 * (Fintype.card (Lv t) : ℝ)) = 2 ^ t / 8 := by
    have h3 : lam t ^ 2 = (aq t ^ 2) ^ 3 / 4 := by rw [lam]; ring
    rw [card_lv, h3, aq_sq]
    push_cast
    rw [four_pow_eq]
    field_simp
    ring
  obtain ⟨v, hv⟩ := exists_forall_abs_sum_lt (ι := Lv t) (E := Ex)
    (κ := {s : Row t // s.2 ≠ 0})
    (fun s x e => had s.1 (x, e))
    (fun s x e => had_eq_one_or _ _)
    (fun s x => by
      simp only [had]
      rw [← Finset.mul_sum, sum_chi, ite_eq_right s.2, mul_zero])
    (lam_pos t).le
    (by rw [card_lv]; positivity)
    (by
      rw [hexp]
      calc 2 * (Fintype.card {s : Row t // s.2 ≠ 0} : ℝ) * exp (-(2 ^ t / 8))
          ≤ 2 * (8 * 4 ^ t) * exp (-(2 ^ t / 8)) := by gcongr
        _ = 2 * (8 * ((2 : ℝ) ^ t) ^ 2) * exp (-(2 ^ t / 8)) := by rw [four_pow_eq, sq]
        _ < 1 := num_row (two_pow_ge ht))
  exact ⟨v, fun s hs => hv ⟨s, hs⟩⟩
lemma IsGood.abs_rowSum_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) {r r' : Row t}
    (h : r ≠ r') : |rowSum v (r + r')| ≤ lam t := by
  by_cases hs : (r + r').2 = 0
  · rw [rowSum_of_snd_eq_zero v hs (fun h' => h ((row_add_eq_zero_iff r r').mp h')), abs_zero]
    exact (lam_pos t).le
  · exact (hv _ hs).le
lemma abs_sum_P_mul_P_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) (ε : Lv t → ZMod 2)
    {r r' : Row t} (h : r ≠ r') :
    |∑ x, P v ε r x * P v ε r' x| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) := by
  rw [sum_P_mul_P_row, rpow_four_pow_neg_quarter, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ t), div_le_iff₀ (by positivity), ← aq_pow_four]
  have h1 := hv.abs_rowSum_le h
  have h2 := aq_pos t
  calc |rowSum v (r + r')| ≤ lam t := h1
    _ ≤ aq t ^ 3 := by rw [lam]; linarith [pow_pos h2 3]
    _ = (aq t)⁻¹ * aq t ^ 4 := by field_simp
lemma abs_sum_Q_mul_Q_le {t : ℕ} {v : Lv t → Ex} (hv : IsGood v) {r r' : Row t}
    (h : r ≠ r') :
    |∑ y, Q v r y * Q v r' y| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  rw [sum_Q_mul_Q_row, rpow_four_pow_neg_quarter, abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (t + 1)), div_le_iff₀ (by positivity)]
  have h1 := hv.abs_rowSum_le h
  have h2 := abs_dSum_le (r + r')
  have h3 := aq_succ_le t
  have h4 := aq_pos t
  have h5 := aq_pos (t + 1)
  calc |rowSum v (r + r')| * |dSum (r + r')| ≤ lam t * 4 :=
        mul_le_mul h1 h2 (abs_nonneg _) (lam_pos t).le
    _ ≤ (aq (t + 1))⁻¹ * 4 ^ (t + 1) := by
        rw [pow_succ, ← aq_pow_four, lam, inv_mul_eq_div, le_div_iff₀ h5]
        nlinarith [pow_pos h4 3]
def crossSign {t : ℕ} (v : Lv t → Ex) (v' : Lv (t + 1) → Ex) (φ : Lv (t + 1) → Lv t × Dx)
    (r : Row (t + 1)) (r' : Row t) (y : Lv (t + 1)) : ℝ :=
  had r (colp v' y) * had r' (colq v (φ y))
def IsCrossGood {t : ℕ} (v : Lv t → Ex) (v' : Lv (t + 1) → Ex) (φ : Lv (t + 1) → Lv t × Dx)
    (ε : Lv (t + 1) → ZMod 2) : Prop :=
  ∀ r r', |∑ y, sgn (ε y) * crossSign v v' φ r r' y| < aq (t + 1) ^ 3
lemma exists_isCrossGood {t : ℕ} (ht : 16 ≤ t) (v : Lv t → Ex) (v' : Lv (t + 1) → Ex)
    (φ : Lv (t + 1) → Lv t × Dx) : ∃ ε, IsCrossGood v v' φ ε := by
  have hexp : (aq (t + 1) ^ 3) ^ 2 / (2 * (Fintype.card (Lv (t + 1)) : ℝ)) = 2 ^ t := by
    have h3 : (aq (t + 1) ^ 3) ^ 2 = (aq (t + 1) ^ 2) ^ 3 := by ring
    rw [card_lv, h3, aq_sq]
    push_cast
    rw [four_pow_eq, pow_succ]
    field_simp
    ring
  obtain ⟨ε, hε⟩ := exists_forall_abs_sum_lt (ι := Lv (t + 1)) (E := ZMod 2)
    (κ := Row (t + 1) × Row t)
    (fun k y e => sgn e * crossSign v v' φ k.1 k.2 y)
    (fun k y e => by
      have h1 := had_mul_self k.1 (colp v' y)
      have h2 := had_mul_self k.2 (colq v (φ y))
      have h3 := sgn_mul_self e
      refine mul_self_eq_one_iff.mp ?_
      simp only [crossSign]
      linear_combination
        (had k.1 (colp v' y) * had k.1 (colp v' y) *
          (had k.2 (colq v (φ y)) * had k.2 (colq v (φ y)))) * h3 +
        (had k.2 (colq v (φ y)) * had k.2 (colq v (φ y))) * h1 + h2)
    (fun k y => by
      rw [← Finset.sum_mul, univ_zmod_two, Finset.sum_pair (by decide)]
      simp)
    (a := aq (t + 1) ^ 3) (by have := aq_pos (t + 1); positivity)
    (by rw [card_lv]; positivity)
    (by
      rw [hexp, Fintype.card_prod, card_row, card_row]
      push_cast
      rw [pow_succ, four_pow_eq, ← sq, mul_comm (((2 : ℝ) ^ t) ^ 2) 4]
      exact num_cross (two_pow_ge ht))
  exact ⟨ε, fun r r' => hε (r, r')⟩
lemma abs_sum_P_mul_Q_le {t : ℕ} {v : Lv t → Ex} {v' : Lv (t + 1) → Ex}
    {φ : Lv (t + 1) → Lv t × Dx} {ε : Lv (t + 1) → ZMod 2} (hε : IsCrossGood v v' φ ε)
    (r : Row (t + 1)) (r' : Row t) :
    |∑ y, P v' ε r y * Q v r' (φ y)| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  have h : ∀ y, P v' ε r y * Q v r' (φ y) =
      sgn (ε y) * crossSign v v' φ r r' y / 4 ^ (t + 1) := by
    intro y; rw [P, Q, crossSign, four_pow_eq]; ring
  simp only [h, ← Finset.sum_div]
  rw [rpow_four_pow_neg_quarter, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (t + 1)),
    div_le_iff₀ (by positivity), ← aq_pow_four]
  have h1 := (hε r r').le
  have h2 := aq_pos (t + 1)
  calc _ ≤ aq (t + 1) ^ 3 := h1
    _ = (aq (t + 1))⁻¹ * aq (t + 1) ^ 4 := by field_simp
end Walsh
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
namespace Walsh
def eRow (t : ℕ) : Row t ≃ Fin (8 * 4 ^ t) := Fintype.equivFinOfCardEq (card_row t)
def eLv (t : ℕ) : Lv t ≃ Fin (4 ^ t) := Fintype.equivFinOfCardEq (card_lv t)
def eLvDx (t : ℕ) : Lv t × Dx ≃ Fin (4 ^ (t + 1)) := Fintype.equivFinOfCardEq (card_lv_dx t)
def link (t : ℕ) (y : Lv (t + 1)) : Lv t × Dx := (eLvDx t).symm (eLv (t + 1) y)
abbrev T₀ : ℕ := 16
lemma exists_vSel (t : ℕ) : ∃ v : Lv t → Ex, T₀ ≤ t → IsGood v := by
  by_cases ht : T₀ ≤ t
  · obtain ⟨v, hv⟩ := exists_isGood ht
    exact ⟨v, fun _ => hv⟩
  · exact ⟨0, fun h => absurd h ht⟩
def vSel (t : ℕ) : Lv t → Ex := Classical.choose (exists_vSel t)
lemma isGood_vSel {t : ℕ} (ht : T₀ ≤ t) : IsGood (vSel t) :=
  Classical.choose_spec (exists_vSel t) ht
lemma exists_epsSel (t : ℕ) : ∃ ε : Lv (t + 1) → ZMod 2,
    T₀ ≤ t → IsCrossGood (vSel t) (vSel (t + 1)) (link t) ε := by
  by_cases ht : T₀ ≤ t
  · obtain ⟨ε, hε⟩ := exists_isCrossGood ht (vSel t) (vSel (t + 1)) (link t)
    exact ⟨ε, fun _ => hε⟩
  · exact ⟨0, fun h => absurd h ht⟩
def epsSel : (t : ℕ) → Lv t → ZMod 2
  | 0 => 0
  | t + 1 => Classical.choose (exists_epsSel t)
lemma isCrossGood_epsSel {t : ℕ} (ht : T₀ ≤ t) :
    IsCrossGood (vSel t) (vSel (t + 1)) (link t) (epsSel (t + 1)) :=
  Classical.choose_spec (exists_epsSel t) ht
def pW (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) : ℝ :=
  P (vSel t) (epsSel t) ((eRow t).symm i) ((eLv t).symm c)
def qW (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ (t + 1))) : ℝ :=
  Q (vSel t) ((eRow t).symm i) ((eLvDx t).symm c)
lemma pW_sq (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ t)) : pW t i c ^ 2 = 1 / 4 ^ t :=
  P_sq _ _ _ _
lemma qW_sq (t : ℕ) (i : Fin (8 * 4 ^ t)) (c : Fin (4 ^ (t + 1))) :
    qW t i c ^ 2 = 1 / 4 ^ (t + 1) :=
  Q_sq _ _ _
lemma sum_pW_mul_pW (t : ℕ) (c c' : Fin (4 ^ t)) :
    ∑ i, pW t i c * pW t i c' = if c = c' then 8 else 0 := by
  simp only [pW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => P (vSel t) (epsSel t) r ((eLv t).symm c) *
    P (vSel t) (epsSel t) r ((eLv t).symm c')), sum_P_mul_P]
  simp only [Equiv.apply_eq_iff_eq]
lemma sum_qW_mul_qW (t : ℕ) (c c' : Fin (4 ^ (t + 1))) :
    ∑ i, qW t i c * qW t i c' = if c = c' then 2 else 0 := by
  simp only [qW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => Q (vSel t) r ((eLvDx t).symm c) *
    Q (vSel t) r ((eLvDx t).symm c')), sum_Q_mul_Q]
  simp only [Equiv.apply_eq_iff_eq]
lemma sum_pW_mul_qW (t : ℕ) (c : Fin (4 ^ t)) (c' : Fin (4 ^ (t + 1))) :
    ∑ i, pW t i c * qW t i c' = 0 := by
  simp only [pW, qW]
  rw [Equiv.sum_comp (eRow t).symm (fun r => P (vSel t) (epsSel t) r ((eLv t).symm c) *
    Q (vSel t) r ((eLvDx t).symm c')), sum_P_mul_Q]
lemma abs_sum_pW_mul_pW_le {t : ℕ} (ht : T₀ ≤ t) {i i' : Fin (8 * 4 ^ t)} (h : i ≠ i') :
    |∑ c, pW t i c * pW t i' c| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ)) := by
  simp only [pW]
  rw [Equiv.sum_comp (eLv t).symm (fun x => P (vSel t) (epsSel t) ((eRow t).symm i) x *
    P (vSel t) (epsSel t) ((eRow t).symm i') x)]
  exact abs_sum_P_mul_P_le (isGood_vSel ht) _ ((eRow t).symm.injective.ne h)
lemma abs_sum_qW_mul_qW_le {t : ℕ} (ht : T₀ ≤ t) {i i' : Fin (8 * 4 ^ t)} (h : i ≠ i') :
    |∑ c, qW t i c * qW t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  simp only [qW]
  rw [Equiv.sum_comp (eLvDx t).symm (fun y => Q (vSel t) ((eRow t).symm i) y *
    Q (vSel t) ((eRow t).symm i') y)]
  exact abs_sum_Q_mul_Q_le (isGood_vSel ht) ((eRow t).symm.injective.ne h)
lemma abs_sum_pW_mul_qW_le {t : ℕ} (ht : T₀ ≤ t) (i : Fin (8 * 4 ^ (t + 1)))
    (i' : Fin (8 * 4 ^ t)) :
    |∑ c, pW (t + 1) i c * qW t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ)) := by
  simp only [pW, qW]
  rw [← Equiv.sum_comp (eLv (t + 1))]
  simp only [Equiv.symm_apply_apply]
  exact abs_sum_P_mul_Q_le (φ := link t) (isCrossGood_epsSel ht) _ _
end Walsh
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
structure WalshData (t₀ : ℕ) where
  p : (t : ℕ) → Fin (8 * 4 ^ t) → Fin (4 ^ t) → ℝ
  q : (t : ℕ) → Fin (8 * 4 ^ t) → Fin (4 ^ (t + 1)) → ℝ
  p_sq : ∀ t i c, p t i c ^ 2 = 1 / 4 ^ t
  q_sq : ∀ t i c, q t i c ^ 2 = 1 / 4 ^ (t + 1)
  col_pp : ∀ t c c', ∑ i, p t i c * p t i c' = if c = c' then 8 else 0
  col_qq : ∀ t c c', ∑ i, q t i c * q t i c' = if c = c' then 2 else 0
  col_pq : ∀ t c c', ∑ i, p t i c * q t i c' = 0
  row_pp : ∀ t, t₀ ≤ t → ∀ i i', i ≠ i' →
    |∑ c, p t i c * p t i' c| ≤ ((4 : ℝ) ^ t) ^ (-(1 / 4 : ℝ))
  row_qq : ∀ t, t₀ ≤ t → ∀ i i', i ≠ i' →
    |∑ c, q t i c * q t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ))
  cross : ∀ t, t₀ ≤ t → ∀ i i',
    |∑ c, p (t + 1) i c * q t i' c| ≤ ((4 : ℝ) ^ (t + 1)) ^ (-(1 / 4 : ℝ))
theorem exists_walshData : ∃ T : ℕ, ∀ t₀, T ≤ t₀ → Nonempty (WalshData t₀) :=
  ⟨Walsh.T₀, fun _ ht₀ => ⟨{
    p := Walsh.pW
    q := Walsh.qW
    p_sq := Walsh.pW_sq
    q_sq := Walsh.qW_sq
    col_pp := Walsh.sum_pW_mul_pW
    col_qq := Walsh.sum_qW_mul_qW
    col_pq := Walsh.sum_pW_mul_qW
    row_pp := fun _ ht _ _ h => Walsh.abs_sum_pW_mul_pW_le (ht₀.trans ht) h
    row_qq := fun _ ht _ _ h => Walsh.abs_sum_qW_mul_qW_le (ht₀.trans ht) h
    cross := fun _ ht i i' => Walsh.abs_sum_pW_mul_qW_le (ht₀.trans ht) i i' }⟩⟩
end NormAttainment
end

theorem OMA.solution : OMA.R_mo_232291_R1_H1_R1.H3 := by
  obtain ⟨T, hT⟩ := NormAttainment.exists_walshData
  refine ⟨T, fun t₀ ht₀ => ?_⟩
  obtain ⟨W⟩ := hT t₀ ht₀
  exact ⟨W.p, W.q, W.p_sq, W.q_sq, W.col_pp, W.col_qq, W.col_pq, W.row_pp, W.row_qq, W.cross⟩
