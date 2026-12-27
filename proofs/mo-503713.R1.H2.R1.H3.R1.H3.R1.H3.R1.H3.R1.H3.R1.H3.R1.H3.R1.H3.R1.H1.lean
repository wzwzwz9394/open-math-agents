import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1
open Polynomial Finset

noncomputable def uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

theorem coeff_uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) (k : ℕ) :
    (uRevP d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  dsimp [uRevP]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hle
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

theorem natDegree_uRevP_le {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) :
    (uRevP d p).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff_uRevP, if_neg (by omega)]

theorem uRevP_C_mul {R : Type*} [CommRing R] (d : ℕ) (a : R) (p : Polynomial R) :
    uRevP d (C a * p) = C a * uRevP d p := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_C_mul]
  split_ifs <;> ring

theorem uRevP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (p : Polynomial R) :
    (uRevP d p).map f = uRevP d (p.map f) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_uRevP]
  split_ifs <;> simp

theorem uRevP_mul {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (p q : Polynomial R)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    uRevP (d₁ + d₂) (p * q) = uRevP d₁ p * uRevP d₂ q := by
  ext k
  by_cases hle : k ≤ d₁ + d₂
  · rw [coeff_uRevP, if_pos hle, Polynomial.coeff_mul, Polynomial.coeff_mul]
    let sL := (Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - k)).filter
      (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂)
    let sR := (Finset.HasAntidiagonal.antidiagonal k).filter
      (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂)
    have hL :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂ - k), p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ sL, p.coeff x.1 * q.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [sL, Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp0 : p.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hp0, zero_mul]
      · have hq0 : q.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hq0, mul_zero]
    have hR :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
            (uRevP d₁ p).coeff x.1 * (uRevP d₂ q).coeff x.2 =
          ∑ x ∈ sR, (uRevP d₁ p).coeff x.1 * (uRevP d₂ q).coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [sR, Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp0 : (uRevP d₁ p).coeff x.1 = 0 := by rw [coeff_uRevP, if_neg (by omega)]
        rw [hp0, zero_mul]
      · have hq0 : (uRevP d₂ q).coeff x.2 = 0 := by rw [coeff_uRevP, if_neg (by omega)]
        rw [hq0, mul_zero]
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => (d₁ - x.1, d₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [sL, sR, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [sL, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro y hy
      simp only [sL, sR, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
      refine ⟨(d₁ - y.1, d₂ - y.2), ⟨by omega, by omega, by omega⟩, ?_⟩
      ext <;> simp <;> omega
    · intro x hx
      simp only [sL, Finset.mem_filter] at hx
      rw [coeff_uRevP, if_pos (by omega), coeff_uRevP, if_pos (by omega)]
      congr 2 <;> omega
  · rw [coeff_uRevP, if_neg hle]
    have hdeg : (uRevP d₁ p * uRevP d₂ q).natDegree ≤ d₁ + d₂ := by
      calc
        (uRevP d₁ p * uRevP d₂ q).natDegree
            ≤ (uRevP d₁ p).natDegree + (uRevP d₂ q).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d₁ + d₂ := Nat.add_le_add (natDegree_uRevP_le d₁ p) (natDegree_uRevP_le d₂ q)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem uRevP_eval_one {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R)
    (hp : p.natDegree ≤ d) :
    (uRevP d p).eval 1 = p.eval 1 := by
  have hdu : (uRevP d p).natDegree < d + 1 := Nat.lt_succ_of_le (natDegree_uRevP_le d p)
  have hdp : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  rw [Polynomial.eval_eq_sum_range' hdu, Polynomial.eval_eq_sum_range' hdp]
  simp only [one_pow, mul_one]
  have h1 : ∑ k ∈ Finset.range (d + 1), (uRevP d p).coeff k =
      ∑ k ∈ Finset.range (d + 1), p.coeff (d - k) :=
    Finset.sum_congr rfl fun k hk => by
      rw [coeff_uRevP, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [h1]
  simpa [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun j => p.coeff j) (d + 1))

theorem uRevP_eval_neg_one {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R)
    (hp : p.natDegree ≤ d) :
    (uRevP d p).eval (-1) = (-1 : R) ^ d * p.eval (-1) := by
  have hdu : (uRevP d p).natDegree < d + 1 := Nat.lt_succ_of_le (natDegree_uRevP_le d p)
  have hdp : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  rw [Polynomial.eval_eq_sum_range' hdu, Polynomial.eval_eq_sum_range' hdp, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (d + 1), (uRevP d p).coeff k * (-1 : R) ^ k =
      ∑ k ∈ Finset.range (d + 1), p.coeff (d - k) * (-1 : R) ^ k :=
    Finset.sum_congr rfl fun k hk => by
      rw [coeff_uRevP, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (d + 1), p.coeff (d - k) * (-1 : R) ^ k =
      ∑ k ∈ Finset.range (d + 1), (-1 : R) ^ d * (p.coeff (d - k) * (-1 : R) ^ (d - k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : R) ^ d * (-1 : R) ^ (d - k) = (-1 : R) ^ k := by
      rw [← pow_add, show d + (d - k) = 2 * (d - k) + k by omega, pow_add, pow_mul]
      norm_num
    calc
      p.coeff (d - k) * (-1 : R) ^ k
          = p.coeff (d - k) * ((-1 : R) ^ d * (-1 : R) ^ (d - k)) := by rw [hpow]
      _ = (-1 : R) ^ d * (p.coeff (d - k) * (-1 : R) ^ (d - k)) := by ring
  rw [h2]
  simpa [Nat.add_sub_cancel] using
    (Finset.sum_range_reflect (fun j => (-1 : R) ^ d * (p.coeff j * (-1 : R) ^ j)) (d + 1))

theorem uRevP_splits_of_splits_Q (m : ℕ) (g : Polynomial ℚ)
    (hg_deg : g.natDegree = m) (hg_ev0 : g.eval 0 ≠ 0) (hg_split : g.Splits) :
    (uRevP m g).Splits := by
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hg_ev0
    exact hg_ev0 rfl
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let c : ℚ := g.leadingCoeff
  let h : Polynomial ℚ := C c⁻¹ * g
  have hh_monic : h.Monic := by
    dsimp [h, c]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc_ne
  have hh_deg : h.natDegree = m := by
    dsimp [h, c]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hg_deg]
  have hh_split : h.Splits := (Polynomial.Splits.C c⁻¹).mul hg_split
  have hh_ev0 : h.eval 0 ≠ 0 := by
    dsimp [h, c]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (inv_ne_zero hlc_ne) hg_ev0
  have hcard : h.roots.card = m := by
    rw [← hh_split.natDegree_eq_card_roots, hh_deg]
  have hprod : h = (h.roots.map fun r => X - C r).prod :=
    hh_split.eq_prod_roots_of_monic hh_monic
  have hms_deg : ∀ t : Multiset ℚ, (t.map fun r => X - C r).prod.natDegree ≤ t.card := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b u ihu =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      calc
        ((X - C b : Polynomial ℚ) * (u.map fun r => X - C r).prod).natDegree
            ≤ (X - C b : Polynomial ℚ).natDegree + (u.map fun r => X - C r).prod.natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 1 + u.card := Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C]) ihu
        _ = u.card + 1 := by omega
  have hrev_ms : ∀ s : Multiset ℚ,
      uRevP s.card (s.map fun r => X - C r).prod = (s.map fun r => 1 - C r * X).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [uRevP]
    | cons a s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.prod_cons, Multiset.prod_cons, add_comm,
        uRevP_mul 1 s.card (X - C a) (s.map fun r => X - C r).prod
          (by rw [Polynomial.natDegree_X_sub_C]) (hms_deg s), ih]
      congr 1
      ext k
      rw [coeff_uRevP]
      rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
  have hg_eq : g = C c * h := by
    dsimp [h]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
  have hrev_eq : uRevP m h = (h.roots.map fun r => 1 - C r * X).prod := by
    calc
      uRevP m h = uRevP h.roots.card h := by rw [hcard]
      _ = uRevP h.roots.card (h.roots.map fun r => X - C r).prod :=
            congrArg (uRevP h.roots.card) hprod
      _ = (h.roots.map fun r => 1 - C r * X).prod := hrev_ms h.roots
  rw [hg_eq, uRevP_C_mul, hrev_eq]
  refine (Polynomial.Splits.C c).mul (Polynomial.Splits.multisetProd fun p hp => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
  have hr0 : r ≠ 0 := by
    intro h0
    have hrt : h.IsRoot r := (Polynomial.mem_roots hh_monic.ne_zero).mp hr
    rw [h0] at hrt
    exact hh_ev0 hrt
  have hlin : (1 - C r * X : Polynomial ℚ) = C (-r) * (X - C r⁻¹) := by
    rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr0]
    simp only [map_neg, map_one]
    ring
  rw [hlin]
  exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  open Polynomial
    OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
  intro m g hg_deg hg_ev0 hg_cm hg_split
  change (uRevP m g).Monic ∧
    (uRevP m g).natDegree = m ∧
    ((uRevP m g).map (Int.castRingHom ℚ)).Splits ∧
    (uRevP m g).eval 0 = g.coeff m ∧
    (uRevP m g).eval 1 = g.eval 1 ∧
    (uRevP m g).eval (-1) = (-1 : ℤ) ^ m * g.eval (-1)
  have hf_cm : (uRevP m g).coeff m = 1 := by
    rw [coeff_uRevP, if_pos (le_refl m), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      hg_ev0]
  have hf_deg : (uRevP m g).natDegree = m :=
    le_antisymm (natDegree_uRevP_le m g)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hf_cm]; norm_num))
  have hf_monic : (uRevP m g).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, hf_cm]
  have hg_deg_eq : g.natDegree = m :=
    le_antisymm hg_deg (Polynomial.le_natDegree_of_ne_zero hg_cm)
  have hgQ_deg : (g.map (Int.castRingHom ℚ)).natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hg_deg_eq]
  have hgQ_ev0 : (g.map (Int.castRingHom ℚ)).eval 0 ≠ 0 := by
    rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    simpa [hg_ev0]
  have hf_split : ((uRevP m g).map (Int.castRingHom ℚ)).Splits := by
    rw [uRevP_map]
    exact uRevP_splits_of_splits_Q m (g.map (Int.castRingHom ℚ)) hgQ_deg hgQ_ev0 hg_split
  have hf_ev0 : (uRevP m g).eval 0 = g.coeff m := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_uRevP, if_pos (Nat.zero_le m), Nat.sub_zero]
  exact ⟨hf_monic, hf_deg, hf_split, hf_ev0,
    uRevP_eval_one m g hg_deg, uRevP_eval_neg_one m g hg_deg⟩
