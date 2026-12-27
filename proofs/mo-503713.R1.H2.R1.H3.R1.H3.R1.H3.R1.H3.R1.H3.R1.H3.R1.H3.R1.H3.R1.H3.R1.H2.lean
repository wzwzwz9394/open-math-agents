import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
open Polynomial Finset

private noncomputable def phiP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * X ^ j * (1 - X) ^ (d - j)

private noncomputable def psiP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * X ^ k * (1 + X) ^ (d - k)

private noncomputable def homP (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * X ^ (2 * j) * (1 - X ^ 2) ^ (d - j)

private theorem finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private theorem homP_eq_expand_phiP (d : ℕ) (p : Polynomial ℤ) :
    homP d p = Polynomial.expand ℤ 2 (phiP d p) := by
  rw [Polynomial.expand_eq_comp_X_pow]
  dsimp [homP, phiP]
  rw [finsetSum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  rw [← pow_mul, Nat.mul_comm 2 j]

private theorem natDegree_psiP_le (d : ℕ) (p : Polynomial ℤ) :
    (psiP d p).natDegree ≤ d := by
  dsimp [psiP]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1p : (1 + X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  calc
    (C (p.coeff k) * X ^ k * (1 + X) ^ (d - k)).natDegree
        ≤ (C (p.coeff k) * X ^ k).natDegree + ((1 + X : Polynomial ℤ) ^ (d - k)).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ (C (p.coeff k)).natDegree + (X ^ k : Polynomial ℤ).natDegree +
          (d - k) * (1 + X : Polynomial ℤ).natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ 0 + k + (d - k) * 1 := by
          simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left (d - k) h1p) _
    _ = d := by omega

private theorem phiP_add (d : ℕ) (p q : Polynomial ℤ) :
    phiP d (p + q) = phiP d p + phiP d q := by
  dsimp [phiP]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add, map_add]; ring

private theorem phiP_C_mul (d : ℕ) (a : ℤ) (p : Polynomial ℤ) :
    phiP d (C a * p) = C a * phiP d p := by
  dsimp [phiP]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]; ring

private theorem phiP_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℤ) :
    phiP d (∑ i ∈ s, f i) = ∑ i ∈ s, phiP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, phiP_add, ih]

private theorem phiP_X_pow (d k : ℕ) (hk : k ≤ d) :
    phiP d (X ^ k) = X ^ k * (1 - X) ^ (d - k) := by
  dsimp [phiP]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_X_pow, if_neg hbk, map_zero, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem phiP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    phiP (d₁ + d₂) (p * q) = phiP d₁ p * phiP d₂ q := by
  have hp' : p = ∑ i ∈ Finset.range (d₁ + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' : q = ∑ j ∈ Finset.range (d₂ + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp', hq', Finset.sum_mul_sum]
  rw [phiP_sum]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1),
      phiP (d₁ + d₂)
          (∑ j ∈ Finset.range (d₂ + 1), (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (C (p.coeff i) * X ^ i * (1 - X) ^ (d₁ - i)) *
        (C (q.coeff j) * X ^ j * (1 - X) ^ (d₂ - j)) := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [phiP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
        C (p.coeff i * q.coeff j) * X ^ (i + j) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, phiP_C_mul, phiP_X_pow (d₁ + d₂) (i + j) (by omega),
      map_mul, pow_add, show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul_sum]
  rfl

private theorem psiP_add (d : ℕ) (p q : Polynomial ℤ) :
    psiP d (p + q) = psiP d p + psiP d q := by
  dsimp [psiP]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add, map_add]; ring

private theorem psiP_C_mul (d : ℕ) (a : ℤ) (p : Polynomial ℤ) :
    psiP d (C a * p) = C a * psiP d p := by
  dsimp [psiP]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]; ring

private theorem psiP_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℤ) :
    psiP d (∑ i ∈ s, f i) = ∑ i ∈ s, psiP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psiP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, psiP_add, ih]

private theorem psiP_X_pow (d k : ℕ) (hk : k ≤ d) :
    psiP d (X ^ k) = X ^ k * (1 + X) ^ (d - k) := by
  dsimp [psiP]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_X_pow, if_neg hbk, map_zero, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem psiP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    psiP (d₁ + d₂) (p * q) = psiP d₁ p * psiP d₂ q := by
  have hp' : p = ∑ i ∈ Finset.range (d₁ + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' : q = ∑ j ∈ Finset.range (d₂ + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp', hq', Finset.sum_mul_sum]
  rw [psiP_sum]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1),
      psiP (d₁ + d₂)
          (∑ j ∈ Finset.range (d₂ + 1), (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (C (p.coeff i) * X ^ i * (1 + X) ^ (d₁ - i)) *
        (C (q.coeff j) * X ^ j * (1 + X) ^ (d₂ - j)) := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [psiP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
        C (p.coeff i * q.coeff j) * X ^ (i + j) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, psiP_C_mul, psiP_X_pow (d₁ + d₂) (i + j) (by omega),
      map_mul, pow_add, show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul_sum]
  rfl

private theorem phiP_psiP (d : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ d) :
    phiP d (psiP d p) = p := by
  have hpow : ∀ (m : ℕ) (q : Polynomial ℤ), q.natDegree ≤ 1 →
      phiP m (q ^ m) = (phiP 1 q) ^ m := by
    intro m q hq
    induction m with
    | zero => simp [phiP]
    | succ m ih =>
      have hqm : (q ^ m).natDegree ≤ m :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m hq).trans (by omega))
      rw [pow_succ, pow_succ, phiP_mul m 1 (q ^ m) q hqm hq, ih]
  have h1p : phiP 1 (1 + X : Polynomial ℤ) = 1 := by
    dsimp [phiP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      add_zero, zero_add, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self, map_one]
    ring
  have hdeg1p : (1 + X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  dsimp [psiP]
  rw [phiP_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      phiP d (C (p.coeff k) * X ^ k * (1 + X) ^ (d - k)) = C (p.coeff k) * X ^ k := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, phiP_C_mul]
    have hsplit : d = k + (d - k) := by omega
    have hd2 : ((1 + X : Polynomial ℤ) ^ (d - k)).natDegree ≤ d - k :=
      Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d - k) hdeg1p).trans (by omega))
    have hpm := phiP_mul k (d - k) (X ^ k) ((1 + X) ^ (d - k)) (by simp) hd2
    rw [← hsplit] at hpm
    rw [hpm, phiP_X_pow k k (le_refl k), Nat.sub_self, pow_zero, mul_one,
      hpow (d - k) (1 + X) hdeg1p, h1p, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem psiP_phiP (d : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ d) :
    psiP d (phiP d p) = p := by
  have hpow : ∀ (m : ℕ) (q : Polynomial ℤ), q.natDegree ≤ 1 →
      psiP m (q ^ m) = (psiP 1 q) ^ m := by
    intro m q hq
    induction m with
    | zero => simp [psiP]
    | succ m ih =>
      have hqm : (q ^ m).natDegree ≤ m :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m hq).trans (by omega))
      rw [pow_succ, pow_succ, psiP_mul m 1 (q ^ m) q hqm hq, ih]
  have h1m : psiP 1 (1 - X : Polynomial ℤ) = 1 := by
    dsimp [psiP]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      sub_zero, zero_sub, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self, map_one, map_neg]
    ring
  have hdeg1m : (1 - X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  dsimp [phiP]
  rw [psiP_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      psiP d (C (p.coeff j) * X ^ j * (1 - X) ^ (d - j)) = C (p.coeff j) * X ^ j := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, psiP_C_mul]
    have hsplit : d = j + (d - j) := by omega
    have hd2 : ((1 - X : Polynomial ℤ) ^ (d - j)).natDegree ≤ d - j :=
      Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d - j) hdeg1m).trans (by omega))
    have hpm := psiP_mul j (d - j) (X ^ j) ((1 - X) ^ (d - j)) (by simp) hd2
    rw [← hsplit] at hpm
    rw [hpm, psiP_X_pow j j (le_refl j), Nat.sub_self, pow_zero, mul_one,
      hpow (d - j) (1 - X) hdeg1m, h1m, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem homP_injective (d : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (h : homP d p = homP d q) : p = q := by
  rw [homP_eq_expand_phiP, homP_eq_expand_phiP] at h
  have hphi := Polynomial.expand_injective (by decide : 0 < 2) h
  have hpsi := congrArg (psiP d) hphi
  rw [psiP_phiP d p hp, psiP_phiP d q hq] at hpsi
  exact hpsi

private theorem homP_sub (d : ℕ) (p q : Polynomial ℤ) :
    homP d (p - q) = homP d p - homP d q := by
  dsimp [homP]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_sub, map_sub]; ring

private theorem homP_mul (d₁ d₂ : ℕ) (p q : Polynomial ℤ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    homP (d₁ + d₂) (p * q) = homP d₁ p * homP d₂ q := by
  rw [homP_eq_expand_phiP, homP_eq_expand_phiP, homP_eq_expand_phiP,
    phiP_mul d₁ d₂ p q hp hq, map_mul]

private theorem homP_X_pow (d k : ℕ) (hk : k ≤ d) :
    homP d (X ^ k) = X ^ (2 * k) * (1 - X ^ 2) ^ (d - k) := by
  dsimp [homP]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_X_pow, if_neg hbk, map_zero, zero_mul, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem homP_comp_neg (d : ℕ) (p : Polynomial ℤ) :
    (homP d p).comp (-X) = homP d p := by
  dsimp [homP]
  rw [finsetSum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp, neg_sq]
  have heven : (-X : Polynomial ℤ) ^ (2 * j) = X ^ (2 * j) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [heven]

private theorem even_odd_decomp (g : Polynomial ℤ) (m : ℕ) (hm : 0 < m) (hg : g.natDegree ≤ m) :
    let E : Polynomial ℤ := Polynomial.contract 2 g
    let O : Polynomial ℤ := Polynomial.contract 2 g.divX
    E.natDegree ≤ m / 2 ∧ O.natDegree ≤ (m - 1) / 2 ∧
    Polynomial.expand ℤ 2 E + X * Polynomial.expand ℤ 2 O = g := by
  let E : Polynomial ℤ := Polynomial.contract 2 g
  let O : Polynomial ℤ := Polynomial.contract 2 g.divX
  refine ⟨?_, ?_, ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_contract (by decide : 2 ≠ 0)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_contract (by decide : 2 ≠ 0), Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · ext d
    rw [Polynomial.coeff_add]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
    · have hX0 : (X * Polynomial.expand ℤ 2 O).coeff (2 * j) = 0 := by
        cases j with
        | zero => simp
        | succ k =>
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Polynomial.coeff_X_mul,
            Polynomial.coeff_expand (by decide : 0 < 2), if_neg (by omega)]
      rw [hX0, add_zero, Polynomial.coeff_expand_mul' (by decide : 0 < 2),
        Polynomial.coeff_contract (by decide : 2 ≠ 0), Nat.mul_comm]
    · rw [Polynomial.coeff_expand (by decide : 0 < 2), if_neg (by omega), zero_add,
        Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide : 0 < 2),
        Polynomial.coeff_contract (by decide : 2 ≠ 0), Nat.mul_comm, Polynomial.coeff_divX]

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  open Polynomial Finset OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2 in
  intro n hn g_N g_R hgN_deg hgR_deg hsym
  obtain ⟨hEN_deg, hON_deg, hgN_eq⟩ := even_odd_decomp g_N n hn hgN_deg
  obtain ⟨hER_deg, hOR_deg, hgR_eq⟩ := even_odd_decomp g_R (n + 1) (by omega) hgR_deg
  have hOR_deg' : (Polynomial.contract 2 g_R.divX).natDegree ≤ n / 2 := by
    simpa [Nat.add_sub_cancel] using hOR_deg
  let E_N : Polynomial ℤ := Polynomial.contract 2 g_N
  let O_N : Polynomial ℤ := Polynomial.contract 2 g_N.divX
  let E_R : Polynomial ℤ := Polynomial.contract 2 g_R
  let O_R : Polynomial ℤ := Polynomial.contract 2 g_R.divX
  let P1 : Polynomial ℤ := psiP (n / 2) E_N
  let P2 : Polynomial ℤ := psiP ((n - 1) / 2) O_N
  let Q2 : Polynomial ℤ := psiP ((n + 1) / 2) E_R
  let Q1 : Polynomial ℤ := psiP (n / 2) O_R
  have hP1_deg : P1.natDegree ≤ n / 2 := natDegree_psiP_le (n / 2) E_N
  have hP2_deg : P2.natDegree ≤ (n - 1) / 2 := natDegree_psiP_le ((n - 1) / 2) O_N
  have hQ1_deg : Q1.natDegree ≤ n / 2 := natDegree_psiP_le (n / 2) O_R
  have hQ2_deg : Q2.natDegree ≤ (n + 1) / 2 := natDegree_psiP_le ((n + 1) / 2) E_R
  have hhom_P1 : homP (n / 2) P1 = Polynomial.expand ℤ 2 E_N := by
    rw [homP_eq_expand_phiP, phiP_psiP (n / 2) E_N hEN_deg]
  have hhom_P2 : homP ((n - 1) / 2) P2 = Polynomial.expand ℤ 2 O_N := by
    rw [homP_eq_expand_phiP, phiP_psiP ((n - 1) / 2) O_N hON_deg]
  have hhom_Q2 : homP ((n + 1) / 2) Q2 = Polynomial.expand ℤ 2 E_R := by
    rw [homP_eq_expand_phiP, phiP_psiP ((n + 1) / 2) E_R hER_deg]
  have hhom_Q1 : homP (n / 2) Q1 = Polynomial.expand ℤ 2 O_R := by
    rw [homP_eq_expand_phiP, phiP_psiP (n / 2) O_R hOR_deg']
  have hrecN : homP (n / 2) P1 + X * homP ((n - 1) / 2) P2 = g_N := by
    rw [hhom_P1, hhom_P2]; exact hgN_eq
  have hrecR : homP ((n + 1) / 2) Q2 + X * homP (n / 2) Q1 = g_R := by
    rw [hhom_Q2, hhom_Q1]; exact hgR_eq
  have hgN_neg : g_N.comp (-X) = homP (n / 2) P1 - X * homP ((n - 1) / 2) P2 := by
    rw [← hrecN, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
      homP_comp_neg, homP_comp_neg]
    ring
  have hgR_neg : g_R.comp (-X) = homP ((n + 1) / 2) Q2 - X * homP (n / 2) Q1 := by
    rw [← hrecR, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
      homP_comp_neg, homP_comp_neg]
    ring
  have h2eq : (2 : Polynomial ℤ) * (homP (n / 2) P1 * homP ((n + 1) / 2) Q2 -
      X ^ 2 * (homP ((n - 1) / 2) P2 * homP (n / 2) Q1)) = 2 * (1 - X ^ 2) ^ n := by
    rw [← hsym, hgN_neg, hgR_neg]
    conv_rhs => rw [← hrecN, ← hrecR]
    ring
  have hhom_det : homP (n / 2) P1 * homP ((n + 1) / 2) Q2 -
      X ^ 2 * (homP ((n - 1) / 2) P2 * homP (n / 2) Q1) = (1 - X ^ 2) ^ n :=
    mul_left_cancel₀ (by norm_num : (2 : Polynomial ℤ) ≠ 0) h2eq
  have hdet_eq : homP n (P1 * Q2 - X * P2 * Q1) = homP n 1 := by
    have h1' : homP n (P1 * Q2) = homP (n / 2) P1 * homP ((n + 1) / 2) Q2 := by
      conv_lhs => rw [show n = n / 2 + (n + 1) / 2 by omega]
      exact homP_mul (n / 2) ((n + 1) / 2) P1 Q2 hP1_deg hQ2_deg
    have h2' : homP n (X * P2 * Q1) = X ^ 2 * (homP ((n - 1) / 2) P2 * homP (n / 2) Q1) := by
      have hP2Q1_deg : (P2 * Q1).natDegree ≤ (n - 1) / 2 + n / 2 :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP2_deg hQ1_deg)
      conv_lhs => rw [mul_assoc, show n = 1 + ((n - 1) / 2 + n / 2) by omega]
      rw [homP_mul 1 ((n - 1) / 2 + n / 2) X (P2 * Q1) (by simp) hP2Q1_deg,
        homP_mul ((n - 1) / 2) (n / 2) P2 Q1 hP2_deg hQ1_deg]
      have hX1 : homP 1 (X : Polynomial ℤ) = X ^ 2 := by
        simpa using homP_X_pow 1 1 (le_refl 1)
      rw [hX1]
    have h3' : homP n (1 : Polynomial ℤ) = (1 - X ^ 2) ^ n := by
      simpa using homP_X_pow n 0 (Nat.zero_le n)
    rw [homP_sub, h1', h2', hhom_det, h3']
  have hdet_deg : (P1 * Q2 - X * P2 * Q1).natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · have h1' : (X * P2).natDegree ≤ 1 + (n - 1) / 2 :=
        Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (by simp : (X : Polynomial ℤ).natDegree ≤ 1) hP2_deg)
      exact Polynomial.natDegree_mul_le.trans (by omega)
  have hdet : P1 * Q2 - X * P2 * Q1 = 1 :=
    homP_injective n (P1 * Q2 - X * P2 * Q1) 1 hdet_deg (by simp) hdet_eq
  exact ⟨P1, P2, Q1, Q2, hP1_deg, hP2_deg, hQ1_deg, hQ2_deg, hdet, hrecN, hrecR⟩
