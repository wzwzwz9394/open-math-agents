import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1
open Polynomial Finset

private theorem isPrimitive_of_eval_one_eq_one (W : Polynomial ℤ) (h1 : W.eval 1 = 1) :
    W.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hev := congrArg (fun p : Polynomial ℤ => p.eval 1) hq
  simp only [Polynomial.eval_mul, Polynomial.eval_C, h1] at hev
  exact isUnit_of_dvd_one ⟨q.eval 1, hev⟩

private theorem isPrimitive_linear_of_coprime (a b : ℤ) (hcop : Nat.Coprime a.natAbs b.natAbs) :
    (C b * X - C a : Polynomial ℤ).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hc1 := congrArg (fun p : Polynomial ℤ => p.coeff 1) hq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc1
  simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, mul_one, sub_zero] at hc1
  have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc0
  simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, mul_zero, zero_sub] at hc0
  have hdvd_b : r.natAbs ∣ b.natAbs := by
    refine ⟨(q.coeff 1).natAbs, ?_⟩
    rw [← Int.natAbs_mul, ← hc1]
  have hdvd_a : r.natAbs ∣ a.natAbs := by
    refine ⟨(q.coeff 0).natAbs, ?_⟩
    have ha : a = -(r * q.coeff 0) := by omega
    rw [ha, Int.natAbs_neg, Int.natAbs_mul]
  have hdvd1 : r.natAbs ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd_a hdvd_b
  have habs1 : r.natAbs = 1 := Nat.dvd_one.mp hdvd1
  exact Int.isUnit_iff_natAbs_eq.mpr habs1

private theorem isPrimitive_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, (f i).IsPrimitive) : (∏ i ∈ s, f i).IsPrimitive := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Polynomial.isPrimitive_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem list_prod_eq_fin_prod {R : Type*} [CommMonoid R] (l : List R) (m : ℕ)
    (hl : l.length = m) :
    l.prod = ∏ i : Fin m, l.get ⟨i.1, by omega⟩ := by
  subst hl
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, Fin.prod_univ_succ]
    exact congrArg (a * ·) ih

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  open Polynomial Finset OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
  intro m W hWdeg hW1 hWsplit
  let WQ : Polynomial ℚ := W.map (Int.castRingHom ℚ)
  have hW_ne : W ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hW1; norm_num at hW1
  have hWQ_deg : WQ.natDegree = m := by
    dsimp [WQ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hWdeg]
  have hcard : WQ.roots.card = m := by
    rw [← hWsplit.natDegree_eq_card_roots, hWQ_deg]
  have hprod : WQ = C WQ.leadingCoeff * (WQ.roots.map fun r => X - C r).prod :=
    hWsplit.eq_prod_roots
  let l : List ℚ := WQ.roots.toList
  have hl_len : l.length = m := by
    dsimp [l]
    rw [Multiset.length_toList, hcard]
  let r : Fin m → ℚ := fun i => l.get ⟨i.1, by omega⟩
  let a : Fin m → ℤ := fun i => (r i).num
  let b : Fin m → ℤ := fun i => ((r i).den : ℤ)
  have hb_pos : ∀ i : Fin m, 0 < b i := fun i => Int.natCast_pos.mpr (Nat.pos_of_ne_zero (r i).den_nz)
  have hb_ne : ∀ i : Fin m, b i ≠ 0 := fun i => ne_of_gt (hb_pos i)
  let Q : Polynomial ℤ := ∏ i : Fin m, (C (b i) * X - C (a i))
  have hQ_map : Q.map (Int.castRingHom ℚ) =
      C ((∏ i : Fin m, b i : ℤ) : ℚ) * (WQ.roots.map fun q => X - C q).prod := by
    dsimp [Q]
    rw [Polynomial.map_prod]
    have hfac : ∀ i : Fin m,
        (C (b i) * X - C (a i)).map (Int.castRingHom ℚ) = C (b i : ℚ) * (X - C (r i)) := by
      intro i
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Int.coe_castRingHom]
      rw [mul_sub, ← map_mul]
      congr 1
      dsimp [a, b]
      have hmul : ((r i).den : ℚ) * r i = ((r i).num : ℚ) := by
        have hden : ((r i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r i).den_nz
        calc
          ((r i).den : ℚ) * r i = ((r i).den : ℚ) * (((r i).num : ℚ) / ((r i).den : ℚ)) := by
            rw [Rat.num_div_den]
          _ = ((r i).num : ℚ) := mul_div_cancel₀ _ hden
      exact congrArg C hmul.symm
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, ← map_prod]
    congr 1
    · push_cast; rfl
    · have hms : (WQ.roots.map fun q => X - C q).prod = (l.map fun q => X - C q).prod := by
        dsimp [l]
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rw [hms, list_prod_eq_fin_prod (l.map fun q => X - C q) m (by simp [hl_len])]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [r]
  let D : ℤ := ∏ i : Fin m, b i
  let L : ℤ := W.leadingCoeff
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_ne i
  have hL_eq : (L : ℚ) = WQ.leadingCoeff := by
    dsimp [L, WQ]
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.coeff_map]
    simp
  have hrel : C D * W = C L * Q := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
    change C (D : ℚ) * WQ = C (L : ℚ) * Q.map (Int.castRingHom ℚ)
    rw [hQ_map, hL_eq]
    conv_lhs => rw [hprod]
    dsimp [D]
    ring
  have hW_prim : W.IsPrimitive := isPrimitive_of_eval_one_eq_one W hW1
  have hQ_prim : Q.IsPrimitive := by
    refine isPrimitive_prod Finset.univ _ fun i _ => ?_
    apply isPrimitive_linear_of_coprime
    dsimp [a, b]
    simpa [Int.natAbs_natCast] using (r i).reduced
  have hcont := congrArg Polynomial.content hrel
  rw [Polynomial.content_C_mul, Polynomial.content_C_mul, hW_prim.content_eq_one,
    hQ_prim.content_eq_one, mul_one, mul_one] at hcont
  have hDL_abs : D.natAbs = L.natAbs := by
    have h1' : normalize D = (D.natAbs : ℤ) := by rw [← Int.abs_eq_normalize, Int.abs_eq_natAbs]
    have h2' : normalize L = (L.natAbs : ℤ) := by rw [← Int.abs_eq_normalize, Int.abs_eq_natAbs]
    rw [h1', h2'] at hcont
    exact Int.ofNat.inj hcont
  have hDL : L = D ∨ L = -D := by
    rcases Int.natAbs_eq_natAbs_iff.mp hDL_abs.symm with h | h
    · left; exact h
    · right; exact h
  have hCD_ne : (C D : Polynomial ℤ) ≠ 0 := Polynomial.C_ne_zero.mpr hD_ne
  obtain ⟨ε, hε_eq, hWQ⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ W = C ε * Q := by
    rcases hDL with hL | hL
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [map_one, one_mul]
      rw [hL] at hrel
      exact mul_left_cancel₀ hCD_ne hrel
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hL] at hrel
      have hrel' : C D * W = C D * (C (-1 : ℤ) * Q) := by
        rw [← mul_assoc, ← map_mul]
        simpa [mul_neg_one] using hrel
      exact mul_left_cancel₀ hCD_ne hrel'
  have hdiff_unit : ∀ i : Fin m, b i - a i = 1 ∨ b i - a i = -1 := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 1) hWQ
    rw [hW1, Polynomial.eval_mul, Polynomial.eval_C] at hev
    dsimp [Q] at hev
    rw [Polynomial.eval_prod] at hev
    have hterm : ∀ i : Fin m, (C (b i) * X - C (a i)).eval 1 = b i - a i := fun i => by simp
    rw [Finset.prod_congr rfl fun i _ => hterm i] at hev
    intro i
    have hdvd : (b i - a i) ∣ 1 := by
      have h1' : (b i - a i) ∣ ∏ j : Fin m, (b j - a j) :=
        Finset.dvd_prod_of_mem (fun j => b j - a j) (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := h1'
      refine ⟨ε * k, ?_⟩
      rw [hk] at hev
      linarith
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  let y : Fin m → ℤ := fun i => if b i - a i = 1 then -b i else b i
  let δ : Fin m → ℤ := fun i => if b i - a i = 1 then 1 else -1
  have hfac_y : ∀ i : Fin m,
      (C (b i) * X - C (a i) : Polynomial ℤ) = C (δ i) * (C (y i + 1) - C (y i) * X) := by
    intro i
    dsimp [y, δ]
    rcases hdiff_unit i with h1' | hm1'
    · simp only [if_pos h1']
      have ha_eq : a i = b i - 1 := by omega
      rw [ha_eq]
      simp only [map_one, one_mul, map_sub, map_add, map_neg]
      ring
    · have hne : ¬ (b i - a i = 1) := by omega
      simp only [if_neg hne]
      have ha_eq : a i = b i + 1 := by omega
      rw [ha_eq]
      simp only [map_neg, map_one, map_add]
      ring
  have hW_y : W = C (ε * ∏ i : Fin m, δ i) * ∏ i : Fin m, (C (y i + 1) - C (y i) * X) := by
    rw [hWQ]
    dsimp [Q]
    rw [Finset.prod_congr rfl fun i _ => hfac_y i, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← map_mul]
  have hsign1 : ε * ∏ i : Fin m, δ i = 1 := by
    have hev := congrArg (fun p : Polynomial ℤ => p.eval 1) hW_y
    rw [hW1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
    have hprod1 : (∏ i : Fin m, (C (y i + 1) - C (y i) * X : Polynomial ℤ).eval 1) = 1 :=
      Finset.prod_eq_one fun i _ => by simp
    rw [hprod1, mul_one] at hev
    exact hev.symm
  refine ⟨y, ?_⟩
  rw [hW_y, hsign1, map_one, one_mul]
