import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_364543

namespace OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H1

private noncomputable def projection (d x : E) : ℝ := @inner ℝ E _ d x

open Classical in
private noncomputable def below (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => projection d x < t

open Classical in
private noncomputable def above (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => t ≤ projection d x

open Classical in
private noncomputable def negativeCrossing (S : Finset E) (w : E → E → ℝ) (d : E) (t : ℝ) :
    Finset (E × E) :=
  ((below S d t) ×ˢ (above S d t)).filter fun p => w p.1 p.2 < 0

private def balanced (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0

open Classical in
private noncomputable def edgeCount (γ : List E) (x y : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum

private noncomputable def stress (γ : List E) (m : E → E → ℕ) : E → E → ℝ :=
  fun u v => (m u v : ℝ) - (edgeCount γ u v : ℝ)

open Classical in
private noncomputable def positiveFlux (S : Finset E) (w : E → E → ℝ) (d : E) (t : ℝ) : ℝ :=
  ∑ p ∈ (below S d t) ×ˢ (above S d t),
    max 0 (w p.1 p.2) * projection d (direction p.1 p.2)

open Classical in
private def projectedBudget (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ (d : E) (t : ℝ), ‖d‖ = 1 →
    let C := (below S d t) ×ˢ (above S d t)
    positiveFlux S w d t ≤ (negativeCrossing S w d t).card ∧
    ((∑ p ∈ C, w p.1 p.2) ≠ 0 →
      1 ≤ ∑ p ∈ C, |w p.1 p.2| * (1 - projection d (direction p.1 p.2)))

private lemma direction_norm_eq_one {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma direction_swap (a b : E) : direction b a = -direction a b := by
  simp only [direction]
  rw [← neg_sub b a, norm_neg, smul_neg]


private lemma dir_norm_le (x y : E) : ‖direction x y‖ ≤ 1 := by
  by_cases h : x = y
  · subst y
    simp [direction]
  · exact le_of_eq (direction_norm_eq_one h)

private lemma edgeCount_symm (l : List E) (x y : E) : edgeCount l x y = edgeCount l y x := by
  classical
  simp only [edgeCount]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h : (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)
  · have h' : (p.1 = y ∧ p.2 = x) ∨ (p.1 = x ∧ p.2 = y) := h.symm
    simp [h, h']
  · have h' : ¬ ((p.1 = y ∧ p.2 = x) ∨ (p.1 = x ∧ p.2 = y)) := fun hc => h hc.symm
    simp [h, h']

private lemma edgeCount_cons_cons (a b : E) (l : List E) (x y : E) :
    edgeCount (a :: b :: l) x y =
      (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0) + edgeCount (b :: l) x y := by
  classical
  simp only [edgeCount, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

private lemma mem_of_mem_zip_tail {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.zip l.tail) : p.1 ∈ l ∧ p.2 ∈ l := by
  have h1 := List.of_mem_zip hp
  exact ⟨h1.1, List.mem_of_mem_tail h1.2⟩

private lemma edgeCount_eq_zero_of_not_mem {l : List E} {x y : E} (hx : x ∉ l) :
    edgeCount l x y = 0 := by
  classical
  simp only [edgeCount]
  apply List.sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  have hm := mem_of_mem_zip_tail hp
  have h1 : p.1 ≠ x := fun h => hx (h ▸ hm.1)
  have h2 : p.2 ≠ x := fun h => hx (h ▸ hm.2)
  simp [h1, h2]

private lemma edgeCount_le_one_of_nodup {l : List E} (hnd : l.Nodup) (x y : E) :
    edgeCount l x y ≤ 1 := by
  classical
  induction l with
  | nil => simp [edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeCount]
    | cons b tl =>
      have hnd1 := List.nodup_cons.mp hnd
      have ha_not : a ∉ b :: tl := hnd1.1
      have hih := ih hnd1.2
      rw [edgeCount_cons_cons]
      by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      · rw [if_pos h]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [edgeCount_eq_zero_of_not_mem ha_not]
        · rw [edgeCount_symm, edgeCount_eq_zero_of_not_mem ha_not]
      · rw [if_neg h, zero_add]
        exact hih

theorem bound_flux (S : Finset E) (w : E → E → ℝ)
    (hw_sym : ∀ x y, w x y = w y x) (hw_min : ∀ x y, -1 ≤ w x y)
    (hw_int : ∀ x y, ∃ k : ℤ, w x y = (k : ℝ))
    (hbalance : balanced S w) : projectedBudget S w := by
  classical
  intro d t hd
  let A := below S d t
  let B := above S d t
  let C := A ×ˢ B
  let score : E × E → ℝ := fun p => projection d (direction p.1 p.2)
  let flux : E → E → ℝ := fun a b => w a b * score (a, b)
  let charge : E × E → ℝ := fun p => if w p.1 p.2 < 0 then 1 else 0
  have hskew : ∀ a b, flux a b = -flux b a := by
    intro a b
    simp only [flux, score, projection]
    rw [hw_sym a b, direction_swap a b, inner_neg_right, mul_neg, neg_neg]
  have hrow : ∀ y ∈ B, ∑ x ∈ S, flux x y = 0 := by
    intro y hy
    have h := congrArg (projection d) (hbalance y (Finset.mem_filter.mp hy).1)
    simpa only [projection, inner_sum, inner_smul_right, inner_zero_right, flux, score] using h
  have hsplit : ∀ y, (∑ x ∈ A, flux x y) + (∑ x ∈ B, flux x y) =
      ∑ x ∈ S, flux x y := by
    intro y
    have hcomp : B = S.filter (fun x => ¬ projection d x < t) := by
      ext x
      simp [B, above, not_lt]
    rw [hcomp]
    exact Finset.sum_filter_add_sum_filter_not S (fun x => projection d x < t) (fun x => flux x y)
  have hcancel : ∑ y ∈ B, ∑ x ∈ B, flux x y = 0 := by
    let q : ℝ := ∑ y ∈ B, ∑ x ∈ B, flux x y
    have hq : q = -q := by
      dsimp only [q]
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      exact hskew y x
    change q = 0
    linarith
  have hzero : ∑ p ∈ C, flux p.1 p.2 = 0 := by
    dsimp only [C]
    rw [Finset.sum_product, Finset.sum_comm]
    have h := Finset.sum_congr (rfl : B = B)
      (fun y hy => (hsplit y).trans (hrow y hy))
    rw [Finset.sum_add_distrib, hcancel, add_zero, Finset.sum_const_zero] at h
    exact h
  have hscore : ∀ p ∈ C, 0 ≤ score p ∧ score p ≤ 1 := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have hlt := (Finset.mem_filter.mp ha).2
    have hle := (Finset.mem_filter.mp hb).2
    constructor
    · simp only [score, projection, direction, inner_smul_right, inner_sub_right]
      apply mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      dsimp only [projection] at hlt hle
      linarith
    · calc
        score p ≤ ‖d‖ * ‖direction p.1 p.2‖ := real_inner_le_norm _ _
        _ ≤ 1 := by rw [hd, one_mul]; exact dir_norm_le _ _
  have hterm (p : E × E) (hp : p ∈ C) :
      max 0 (w p.1 p.2) * score p ≤ flux p.1 p.2 + charge p := by
    obtain ⟨_, hhi⟩ := hscore p hp
    by_cases hn : w p.1 p.2 < 0
    · have hlo : -1 ≤ w p.1 p.2 * score p := calc
        -1 ≤ w p.1 p.2 := hw_min _ _
        _ = w p.1 p.2 * 1 := (mul_one _).symm
        _ ≤ w p.1 p.2 * score p := mul_le_mul_of_nonpos_left hhi hn.le
      simp only [max_eq_left hn.le, zero_mul, flux, charge, if_pos hn]
      linarith
    · simp [max_eq_right (le_of_not_gt hn), flux, charge, hn]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, hzero, zero_add] at hsum
  have hcharge : (∑ p ∈ C, charge p) = ((negativeCrossing S w d t).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [negativeCrossing, C, A, B]
  rw [hcharge] at hsum
  refine ⟨hsum, ?_⟩
  change (∑ p ∈ C, w p.1 p.2) ≠ 0 →
    1 ≤ ∑ p ∈ C, |w p.1 p.2| * (1 - score p)
  intro hne
  choose k hk using hw_int
  let total : ℤ := ∑ p ∈ C, k p.1 p.2
  have hcast : (total : ℝ) = ∑ p ∈ C, w p.1 p.2 := by
    simp only [total, Int.cast_sum, ← hk]
  have htotal_ne : total ≠ 0 := by
    intro h0
    exact hne (by rw [← hcast, h0, Int.cast_zero])
  have hint : (1 : ℤ) ≤ |total| := by
    by_cases hnn : 0 ≤ total
    · rw [abs_of_nonneg hnn]
      omega
    · rw [abs_of_neg (lt_of_not_ge hnn)]
      omega
  have hreal : (1 : ℝ) ≤ |(total : ℝ)| := by exact_mod_cast hint
  have hdefect : (∑ p ∈ C, w p.1 p.2 * (1 - score p)) = (total : ℝ) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    change (∑ p ∈ C, w p.1 p.2) - (∑ p ∈ C, flux p.1 p.2) = (total : ℝ)
    rw [hzero, sub_zero]
    exact hcast.symm
  calc
    1 ≤ |∑ p ∈ C, w p.1 p.2 * (1 - score p)| := by rw [hdefect]; exact hreal
    _ ≤ ∑ p ∈ C, |w p.1 p.2 * (1 - score p)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ C, |w p.1 p.2| * (1 - score p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hscore p hp).2)]

open Classical in
theorem matrix_budget : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1.H1 := by
  intro γ m hgen hsym hbal
  apply bound_flux γ.toFinset (stress γ m) _ _ _ hbal
  · intro x y
    simp only [stress, hsym x y, edgeCount_symm γ x y]
  · intro x y
    have hc : (edgeCount γ x y : ℝ) ≤ 1 := by
      exact_mod_cast edgeCount_le_one_of_nodup hgen.1 x y
    have hm : 0 ≤ (m x y : ℝ) := Nat.cast_nonneg _
    dsimp only [stress]
    linarith
  · intro x y
    exact ⟨(m x y : ℤ) - (edgeCount γ x y : ℤ), by simp [stress]⟩

end OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H1.matrix_budget
