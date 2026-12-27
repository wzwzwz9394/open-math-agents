import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1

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

private def strictCutBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℝ,
    projection (direction u v) u < t → t ≤ projection (direction u v) v →
    0 < w u v → w u v < (negativeCrossing S w (direction u v) t).card

private def strictCutStatement : Prop :=
  ∀ (γ : List E) (w : E → E → ℝ), IsGeneric γ →
    (∀ x y, w x y = w y x) → (∀ x y, -1 ≤ w x y) →
    balanced γ.toFinset w → strictCutBound γ.toFinset w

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

private lemma smul_direction {a b : E} (h : a ≠ b) : ‖b - a‖ • direction a b = b - a := by
  have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  simp only [direction, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma collinear_of_sub_eq_smul {a b c : E} {k : ℝ}
    (hk : c - a = k • (b - a)) : Collinear ℝ ({a, b, c} : Set E) := by
  rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set E) by simp)]
  refine ⟨b - a, ?_⟩
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨k, ?_⟩
    rw [vadd_eq_add, ← hk]
    abel

private lemma coplanar_of_sub_eq_smul {a b c d : E} {k : ℝ}
    (hk : d - c = k • (b - a)) : Coplanar ℝ ({a, b, c, d} : Set E) := by
  classical
  rw [coplanar_iff_finrank_le_two]
  let U := Submodule.span ℝ ({b - a, c - a} : Set E)
  have hb : b - a ∈ U := Submodule.subset_span (by simp)
  have hc : c - a ∈ U := Submodule.subset_span (by simp)
  have hd : d - a ∈ U := by
    rw [show d - a = (d - c) + (c - a) by abel, hk]
    exact U.add_mem (U.smul_mem k hb) hc
  have hs : vectorSpan ℝ ({a, b, c, d} : Set E) ≤ U := by
    rw [vectorSpan_def, Submodule.span_le]
    intro v hv
    rcases Set.mem_vsub.mp hv with ⟨p, hp, q, hq, rfl⟩
    have hmem : ∀ x ∈ ({a, b, c, d} : Set E), x - a ∈ U := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · exact hb
      · exact hc
      · exact hd
    have heq : p -ᵥ q = (p - a) - (q - a) := by simp [vsub_eq_sub]
    rw [heq]
    exact U.sub_mem (hmem p hp) (hmem q hq)
  calc
    Module.finrank ℝ (vectorSpan ℝ ({a, b, c, d} : Set E))
        ≤ Module.finrank ℝ U := Submodule.finrank_mono hs
    _ ≤ (({b - a, c - a} : Finset E) : Set E).toFinset.card := by
      change Module.finrank ℝ (Submodule.span ℝ ({b - a, c - a} : Set E)) ≤ _
      rw [show ({b - a, c - a} : Set E) = ↑({b - a, c - a} : Finset E) by simp]
      exact finrank_span_le_card (R := ℝ) (({b - a, c - a} : Finset E) : Set E)
    _ ≤ 2 := by simpa using (Finset.card_le_two (a := b - a) (b := c - a))

private lemma direction_eq_pair {γ : List E} (hg : IsGeneric γ)
    {a b c d : E} (ha : a ∈ γ) (hb : b ∈ γ) (hc : c ∈ γ) (hd : d ∈ γ)
    (hab : a ≠ b) (hcd : c ≠ d) (had : a ≠ d) (hbc : b ≠ c)
    (heq : direction c d = direction a b) : (c, d) = (a, b) := by
  let k := ‖d - c‖ * ‖b - a‖⁻¹
  have hk : d - c = k • (b - a) := by
    rw [← smul_direction hcd, heq]
    simp only [k, direction, smul_smul]
  by_cases hac : a = c
  · subst c
    by_cases hbd : b = d
    · subst d
      rfl
    · exact False.elim (hg.2.1 a ha b hb d hd hab had hbd (collinear_of_sub_eq_smul hk))
  · by_cases hbd : b = d
    · subst d
      have hk' : c - b = k • (a - b) := by
        calc
          c - b = -(b - c) := by abel
          _ = -(k • (b - a)) := by rw [hk]
          _ = k • (a - b) := by rw [← smul_neg, neg_sub]
      exact False.elim (hg.2.1 b hb a ha c hc hab.symm hbc hac (collinear_of_sub_eq_smul hk'))
    · exact False.elim
        (hg.2.2 a ha b hb c hc d hd hab hac had hbc hbd hcd (coplanar_of_sub_eq_smul hk))

theorem strict_cut : strictCutStatement := by
  classical
  intro γ w hgen hw_sym hw_min hbalance u hu v hv t hut htv hpos
  let S := γ.toFinset
  have huv : u ≠ v := by
    intro h
    subst v
    linarith
  let d := direction u v
  let A := below S d t
  let B := above S d t
  let C := A ×ˢ B
  let score : E × E → ℝ := fun p => projection d (direction p.1 p.2)
  let flux : E → E → ℝ := fun a b => w a b * score (a, b)
  let charge : E × E → ℝ := fun p => if w p.1 p.2 < 0 then 1 else 0
  have hd : ‖d‖ = 1 := direction_norm_eq_one huv
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, hut⟩
  have hvB : v ∈ B := Finset.mem_filter.mpr ⟨hv, htv⟩
  have huvC : (u, v) ∈ C := Finset.mem_product.mpr ⟨huA, hvB⟩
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
  have hterm : ∀ p ∈ C, -charge p ≤ flux p.1 p.2 := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := hscore p hp
    change -(if w p.1 p.2 < 0 then 1 else 0) ≤ w p.1 p.2 * score p
    split_ifs with hn
    · calc
        (-1 : ℝ) ≤ w p.1 p.2 := hw_min _ _
        _ = w p.1 p.2 * 1 := (mul_one _).symm
        _ ≤ w p.1 p.2 * score p := mul_le_mul_of_nonpos_left hhi (le_of_lt hn)
    · simpa using mul_nonneg (le_of_not_gt hn) hlo

  have hself : flux u v = w u v := by
    change w u v * @inner ℝ E _ d d = w u v
    rw [real_inner_self_eq_norm_sq, hd, one_pow, mul_one]
  rw [← Finset.add_sum_erase _ _ huvC, hself] at hzero
  have hweak := Finset.sum_le_sum
    (fun p hp => hterm p (Finset.mem_erase.mp hp).2 :
      ∀ p ∈ C.erase (u, v), -charge p ≤ flux p.1 p.2)
  rw [Finset.sum_neg_distrib] at hweak
  have hfilter : (C.erase (u, v)).filter (fun p : E × E => w p.1 p.2 < 0) =
      negativeCrossing S w d t := by
    ext p
    simp only [negativeCrossing, C, Finset.mem_filter, Finset.mem_erase, and_assoc]
    constructor
    · rintro ⟨_, hp, hn⟩
      exact ⟨hp, hn⟩
    · rintro ⟨hp, hn⟩
      refine ⟨?_, hp, hn⟩
      rintro rfl
      linarith
  have hcharge : (∑ p ∈ C.erase (u, v), charge p) =
      ((negativeCrossing S w d t).card : ℝ) := by
    rw [← Finset.sum_filter, hfilter]
    simp
  rw [hcharge] at hweak
  have hnon : (negativeCrossing S w d t).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have he : (negativeCrossing S w d t).card = 0 := by omega
    simp only [he, Nat.cast_zero] at hweak
    linarith
  obtain ⟨p, hp⟩ := hnon
  rw [← hfilter] at hp
  obtain ⟨hpE, hpneg⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpne, hpC⟩ := Finset.mem_erase.mp hpE
  obtain ⟨⟨hpS, hpt⟩, ⟨hqS, hqt⟩⟩ :=
    (Finset.mem_product.mp hpC).imp Finset.mem_filter.mp Finset.mem_filter.mp
  have hscore_lt : score p < 1 := by
    apply lt_of_le_of_ne (hscore p hpC).2
    intro heq
    have hpq : p.1 ≠ p.2 := by
      intro h
      rw [h] at hpt
      exact (not_lt_of_ge hqt) hpt
    have hunit := direction_norm_eq_one hpq
    have hsq := norm_sub_sq_real d (direction p.1 p.2)
    change @inner ℝ E _ d (direction p.1 p.2) = 1 at heq
    rw [hd, hunit, heq] at hsq
    have hnorm0 : ‖d - direction p.1 p.2‖ = 0 := by
      nlinarith [norm_nonneg (d - direction p.1 p.2)]
    have hdeq := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have huv' : u ≠ p.2 := by
      intro h
      have he := congrArg (projection d) h
      have hlt : projection d u < t := hut
      exact (not_lt_of_ge hqt) (he ▸ hlt)
    have hvu' : v ≠ p.1 := by
      intro h
      have he := congrArg (projection d) h
      have hle : t ≤ projection d v := htv
      exact (not_lt_of_ge (he ▸ hle)) hpt
    obtain ⟨x,y⟩ := p
    exact hpne (direction_eq_pair hgen (List.mem_toFinset.mp hu)
      (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hpS) (List.mem_toFinset.mp hqS)
      huv hpq huv' hvu' hdeq.symm)
  have hstrict : -charge p < flux p.1 p.2 := by
    change -(if w p.1 p.2 < 0 then 1 else 0) < w p.1 p.2 * score p
    rw [if_pos hpneg]
    calc
      (-1 : ℝ) ≤ w p.1 p.2 := hw_min _ _
      _ = w p.1 p.2 * 1 := (mul_one _).symm
      _ < w p.1 p.2 * score p := mul_lt_mul_of_neg_left hscore_lt hpneg
  have hsum := Finset.sum_lt_sum
    (fun r hr => hterm r (Finset.mem_erase.mp hr).2 :
      ∀ r ∈ C.erase (u, v), -charge r ≤ flux r.1 r.2)
    ⟨p, hpE, hstrict⟩
  rw [Finset.sum_neg_distrib, hcharge] at hsum
  change w u v < ((negativeCrossing S w d t).card : ℝ)
  linarith

end OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1.H1 := OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1.strict_cut
