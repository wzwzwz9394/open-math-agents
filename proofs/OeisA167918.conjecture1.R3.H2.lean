import OMAReductions.R_OeisA167918_conjecture1_R3

-- Step OeisA167918.conjecture1.R3.H2: hypothesis H2 of reduction OeisA167918.conjecture1.R3
-- Credit: @ebastos
-- Selberg sieve weight definitions and diagonalization are adapted from
-- Arend Mellendijk's formalization in PrimeNumberTheoremAnd (Apache 2.0),
-- as ported in proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean.

/-!
Complete self-contained proof of OeisA167918.conjecture1.R3.H2.
Selberg sieve weight definitions and diagonalization are adapted from
Arend Mellendijk's formalization in PrimeNumberTheoremAnd (Apache 2.0),
as ported in proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean.
-/

namespace OMA.A167918H2

section SelbergCore
noncomputable section

open scoped BigOperators Classical ArithmeticFunction ArithmeticFunction.Moebius
open Finset Nat ArithmeticFunction BoundingSieve

private theorem sum_over_dvd_ite {α : Type*} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 := by
  rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

private theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) = if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw [mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [← h] at hd; exact hl (dvd_of_mem_divisors hd)

private theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ)
    (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  rw [← moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw [ite_and, ← sum_filter, filter_comm]

private def selbergBoundingSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ divisors s.prodPrimes,
    if (l : ℝ) ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0

private theorem selbergBoundingSum_pos (s : SelbergSieve) : 0 < selbergBoundingSum s := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    exact BoundingSieve.selbergTerms_pos hl.1.1
  · refine ⟨1, mem_filter.mpr ⟨one_mem_divisors.mpr BoundingSieve.prodPrimes_ne_zero, ?_⟩⟩
    simpa using s.one_le_level

private def selbergWeights (s : SelbergSieve) : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d * (μ d : ℝ) * (selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes,
        if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
          s.toBoundingSieve.selbergTerms m else 0
  else 0

private theorem selbergWeights_eq_zero_of_not_dvd (s : SelbergSieve) {d : ℕ}
    (hd : ¬ d ∣ s.prodPrimes) : selbergWeights s d = 0 := by
  rw [selbergWeights, if_neg hd]

private theorem selbergWeights_eq_zero (s : SelbergSieve) (d : ℕ) (hd : ¬ (d : ℝ) ^ 2 ≤ s.level) :
    selbergWeights s d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right]
    apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg]
    intro hyp
    have hle : (d : ℝ) ^ 2 ≤ ((d * m : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_mul_of_pos_right d (Nat.pos_of_mem_divisors hm)) 2
    linarith [hyp.1]
  · rfl

private theorem selbergWeights_mul_mu_nonneg (s : SelbergSieve) (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ selbergWeights s d * (μ d : ℝ) := by
  dsimp only [selbergWeights]
  rw [if_pos hdP]
  have heq :
      (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d * (μ d : ℝ) * (selbergBoundingSum s)⁻¹ *
        (∑ m ∈ divisors s.prodPrimes,
          if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
            s.toBoundingSieve.selbergTerms m else 0) * (μ d : ℝ) =
      ((μ d : ℝ) ^ 2 * (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d *
        (selbergBoundingSum s)⁻¹) *
        (∑ m ∈ divisors s.prodPrimes,
          if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
            s.toBoundingSieve.selbergTerms m else 0) := by ring
  rw [heq]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_) ?_) ?_
  · exact inv_nonneg.mpr (le_of_lt (BoundingSieve.nu_pos_of_dvd_prodPrimes hdP))
  · exact le_of_lt (BoundingSieve.selbergTerms_pos hdP)
  · exact inv_nonneg.mpr (le_of_lt (selbergBoundingSum_pos s))
  · refine sum_nonneg fun m hm => ?_
    split_ifs
    · exact le_of_lt (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm))
    · exact le_rfl

private theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
    ∑ l ∈ n.divisors, f l = ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · intro m _
      rw [if_neg]
      intro hm
      exact hkn ((Nat.dvd_mul_right k m).trans hm)
    · intro l hl
      exact h l (dvd_of_mem_divisors hl) (fun hkl => hkn (hkl.trans (dvd_of_mem_divisors hl)))
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l = k * m then f l else 0)
  · refine sum_congr rfl fun l hl => ?_
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero]
      intro m _; rw [ite_id]
    rw [sum_eq_single (l / k)]
    · rw [if_pos (Nat.mul_div_cancel' hkl).symm]
    · intro m _ hmlk
      rw [if_neg]
      intro hlkm
      apply hmlk
      rw [hlkm, mul_comm, Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn))]
    · intro hnot
      exfalso
      apply hnot
      rw [mem_divisors]
      exact ⟨(Nat.div_dvd_of_dvd hkl).trans (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      exact mem_divisors.mpr ⟨hdvd, hn⟩
    · apply sum_eq_zero; intro l hl
      rw [if_neg]
      rintro rfl
      exact hdvd (mem_divisors.mp hl).1

private theorem selbergWeights_eq_dvds_sum (s : SelbergSieve) (d : ℕ) :
    s.nu d * selbergWeights s d =
      (selbergBoundingSum s)⁻¹ * (μ d : ℝ) *
        ∑ l ∈ divisors s.prodPrimes,
          if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s h_dvd, sum_eq_zero]
    · ring
    intro l hl
    rw [if_neg]
    intro h
    exact h_dvd (h.1.trans (dvd_of_mem_divisors hl))
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  symm
  rw [sum_mul_subst d s.prodPrimes]
  · refine sum_congr rfl fun m hm => ?_
    rw [mul_ite_zero, ← ite_and, mul_ite_zero, mul_ite_zero]
    refine if_ctx_congr ?_ ?_ (fun _ => rfl)
    · rw [coprime_comm]
      constructor
      · intro h
        exact ⟨h.2.2, coprime_of_squarefree_mul (s.prodPrimes_squarefree.squarefree_of_dvd h.1)⟩
      · intro h
        exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      have hmul : s.toBoundingSieve.selbergTerms (d * m) =
          s.toBoundingSieve.selbergTerms d * s.toBoundingSieve.selbergTerms m :=
        BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime (coprime_comm.mp h.2)
      rw [hmul]
      have hnu : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero h_dvd
      field_simp [hnu]
  · intro l _ hdl
    rw [if_neg, mul_zero]
    intro h; exact hdl h.1

private theorem selbergWeights_diagonalisation (s : SelbergSieve) (l : ℕ)
    (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ^ 2 ≤ s.level then
        s.toBoundingSieve.selbergTerms l * (μ l : ℝ) * (selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ (k : ℝ) ^ 2 ≤ s.level then
            s.toBoundingSieve.selbergTerms k * (selbergBoundingSum s)⁻¹ * (μ d : ℝ) else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      refine if_ctx_congr Iff.rfl (fun _ => by ring) (fun _ => rfl)
    _ = ∑ k ∈ divisors s.prodPrimes, if (k : ℝ) ^ 2 ≤ s.level then
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
            s.toBoundingSieve.selbergTerms k * (selbergBoundingSum s)⁻¹ else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ← ite_and]
      refine if_ctx_congr (by tauto) (fun _ => by ring) (fun _ => rfl)
    _ = if (l : ℝ) ^ 2 ≤ s.level then
          s.toBoundingSieve.selbergTerms l * (μ l : ℝ) * (selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l
        (fun _ => if (l : ℝ) ^ 2 ≤ s.level then
          s.toBoundingSieve.selbergTerms l * (μ l : ℝ) * (selbergBoundingSum s)⁻¹ else 0) hl]
      refine sum_congr rfl fun k hk => ?_
      rw [moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l k (dvd_of_mem_divisors hk),
        ← ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      refine if_ctx_congr ?_ ?_ (fun _ => rfl)
      · rw [and_comm, eq_comm]
        exact and_congr_right fun heq => by rw [heq]
      · intro h; rw [h.1]; ring

private def selbergMuPlus (s : SelbergSieve) : ℕ → ℝ :=
  BoundingSieve.lambdaSquared (selbergWeights s)

private theorem weight_one_of_selberg (s : SelbergSieve) : selbergWeights s 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left,
    BoundingSieve.selbergTerms_isMultiplicative.map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, one_mul, coprime_one_right_eq_true, and_true]
  exact inv_mul_cancel₀ (ne_of_gt (selbergBoundingSum_pos s))

private theorem selberg_bound_simple_mainSum (s : SelbergSieve) :
    s.toBoundingSieve.mainSum (selbergMuPlus s) = (selbergBoundingSum s)⁻¹ := by
  rw [selbergMuPlus, BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  trans (∑ l ∈ divisors s.prodPrimes,
      if (l : ℝ) ^ 2 ≤ s.level then
        s.toBoundingSieve.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2 else 0)
  · refine sum_congr rfl fun l hl => ?_
    rw [selbergWeights_diagonalisation s l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    refine if_congr Iff.rfl ?_ rfl
    have hsq : ((μ l : ℝ) ^ 2) = 1 := by
      norm_cast
      exact moebius_sq_eq_one_of_squarefree (BoundingSieve.squarefree_of_mem_divisors_prodPrimes hl)
    have hpos : s.toBoundingSieve.selbergTerms l ≠ 0 :=
      ne_of_gt (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hl))
    calc
      (s.toBoundingSieve.selbergTerms l)⁻¹ *
          (s.toBoundingSieve.selbergTerms l * (μ l : ℝ) * (selbergBoundingSum s)⁻¹) ^ 2
        = ((s.toBoundingSieve.selbergTerms l)⁻¹ * s.toBoundingSieve.selbergTerms l) *
            s.toBoundingSieve.selbergTerms l * (μ l : ℝ) ^ 2 * ((selbergBoundingSum s)⁻¹) ^ 2 := by
          ring
      _ = s.toBoundingSieve.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2 := by
          rw [inv_mul_cancel₀ hpos, hsq]; ring
  · have hsum : (∑ l ∈ divisors s.prodPrimes,
        if (l : ℝ) ^ 2 ≤ s.level then
          s.toBoundingSieve.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2 else 0) =
        selbergBoundingSum s * ((selbergBoundingSum s)⁻¹) ^ 2 := by
      dsimp only [selbergBoundingSum]
      rw [sum_mul]
      refine sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [hsum, sq, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (selbergBoundingSum_pos s)), one_mul]

private theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : m.Coprime d)
    (hk : k ≠ 0) : k = d.gcd (k * m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := ⟨k, by rw [mul_comm]; exact hr⟩
  symm
  rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  exact hmd.coprime_dvd_right hrdvd

private theorem selberg_helper (s : SelbergSieve) {k m d : ℕ} (hkd : k ∣ d)
    (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level ↔
    ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d := by
  constructor
  · intro h
    refine ⟨h.2.2, ?_⟩
    obtain ⟨r, hr⟩ := hkd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ hk0] at h
    rw [hr, coprime_comm]
    exact Nat.Coprime.mul_left
      (coprime_of_squarefree_mul (s.prodPrimes_squarefree.squarefree_of_dvd h.1)) h.2.1
  · intro h
    refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (coprime_comm.mp (h.2.coprime_dvd_right hkd))
      (dvd_of_mem_divisors hk) (dvd_of_mem_divisors hm), ?_, h.1⟩
    exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk)

private theorem selbergBoundingSum_ge (s : SelbergSieve) {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    selbergBoundingSum s ≥ selbergWeights s d * (μ d : ℝ) * selbergBoundingSum s := by
  calc
    selbergBoundingSum s =
        ∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes,
          if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0 := by
      dsimp only [selbergBoundingSum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp_rw [ite_and]
      rw [sum_ite_eq_of_mem']
      exact mem_divisors.mpr ⟨(Nat.gcd_dvd_left d l).trans hdP, BoundingSieve.prodPrimes_ne_zero⟩
    _ = ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.toBoundingSieve.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                  s.toBoundingSieve.selbergTerms m else 0
          else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [mul_sum]
      split_ifs with hkd
      swap
      · apply sum_eq_zero; intro l _
        rw [if_neg]
        intro h; exact hkd (h.1 ▸ Nat.gcd_dvd_left d l)
      rw [sum_mul_subst k s.prodPrimes]
      · refine sum_congr rfl fun m hm => ?_
        rw [mul_ite_zero, ← ite_and]
        refine if_ctx_congr ?_ ?_ (fun _ => rfl)
        · exact selberg_helper s hkd hk hm
        · intro h
          exact BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (coprime_comm.mp (h.2.coprime_dvd_right hkd))
      · intro l _ hkl
        rw [if_neg]
        intro h; exact hkl (h.1 ▸ Nat.gcd_dvd_right d l)
    _ ≥ ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.toBoundingSieve.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                  s.toBoundingSieve.selbergTerms m else 0
          else 0 := by
      refine sum_le_sum fun k _ => ?_
      split_ifs with hkd
      swap
      · exact le_rfl
      refine mul_le_mul_of_nonneg_left ?_
        (le_of_lt (BoundingSieve.selbergTerms_pos (hkd.trans hdP)))
      refine sum_le_sum fun m hm => ?_
      split_ifs with h h' h'
      · exact le_rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        have hkd_le : k ≤ d := Nat.le_of_dvd
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero hdP)) hkd
        have hsq : ((k * m : ℕ) : ℝ) ^ 2 ≤ ((d * m : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right m hkd_le) 2
        exact hsq.trans h.1
      · exact le_of_lt (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm))
      · exact le_rfl
    _ = selbergWeights s d * (μ d : ℝ) * selbergBoundingSum s := by
      have hfactor :
          (∑ k ∈ divisors s.prodPrimes,
            if k ∣ d then
              s.toBoundingSieve.selbergTerms k *
                ∑ m ∈ divisors s.prodPrimes,
                  if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                    s.toBoundingSieve.selbergTerms m else 0
            else 0) =
          (∑ k ∈ divisors s.prodPrimes, if k ∣ d then s.toBoundingSieve.selbergTerms k else 0) *
            (∑ m ∈ divisors s.prodPrimes,
              if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                s.toBoundingSieve.selbergTerms m else 0) := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hfactor, BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
      have hsq : ((μ d : ℝ) ^ 2) = 1 := by
        norm_cast
        exact moebius_sq_eq_one_of_squarefree (s.prodPrimes_squarefree.squarefree_of_dvd hdP)
      have hS0 : selbergBoundingSum s ≠ 0 := ne_of_gt (selbergBoundingSum_pos s)
      dsimp only [selbergWeights]
      rw [if_pos hdP]
      calc
        s.toBoundingSieve.selbergTerms d * (s.nu d)⁻¹ *
            (∑ m ∈ divisors s.prodPrimes,
              if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                s.toBoundingSieve.selbergTerms m else 0)
          = (selbergBoundingSum s * (selbergBoundingSum s)⁻¹) * (μ d : ℝ) ^ 2 *
              (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d *
              (∑ m ∈ divisors s.prodPrimes,
                if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                  s.toBoundingSieve.selbergTerms m else 0) := by
            rw [mul_inv_cancel₀ hS0, hsq]; ring
        _ = _ := by ring

private theorem selberg_bound_weights (s : SelbergSieve) (d : ℕ) :
    |selbergWeights s d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s hdP, abs_zero]; exact zero_le_one
  have hge := selbergBoundingSum_ge s hdP
  have hle1 : selbergWeights s d * (μ d : ℝ) ≤ 1 := by
    refine le_of_mul_le_mul_of_pos_right ?_ (selbergBoundingSum_pos s)
    rwa [one_mul]
  have habs : |selbergWeights s d| = selbergWeights s d * (μ d : ℝ) := by
    rw [← abs_of_nonneg (selbergWeights_mul_mu_nonneg s d hdP), abs_mul, ← Int.cast_abs,
      abs_moebius_eq_one_of_squarefree (s.prodPrimes_squarefree.squarefree_of_dvd hdP),
      Int.cast_one, mul_one]
  linarith

private theorem prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h_dvd => ?_
  by_cases hps : p ∈ s
  · rw [← Finset.mul_prod_erase s (fun x => x) hps, mul_dvd_mul_iff_left hp.ne_zero] at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 ((Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2).symm
  · have hpd : p ∣ ∏ q ∈ s, q := (dvd_mul_right p p).trans h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd hpd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (h q hq.1)).mp hq.2
    exact hps (heq ▸ hq.1)

private theorem sum_lambda_abs (P : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d|) ≤
      (∑ d ∈ P.divisors, |w d|) ^ 2 := by
  let term (a b d : ℕ) := if d = a.lcm b then |w a| * |w b| else 0
  calc
    _ ≤ ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, term a b d := by
      refine sum_le_sum fun d _ => ?_
      unfold BoundingSieve.lambdaSquared
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      by_cases he : d = a.lcm b <;> simp [term, he, abs_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors, term a b d := by
      refine sum_congr rfl fun d hd => ?_
      have h := mem_divisors.mp hd
      have hiff (a b : ℕ) : (a ∣ d ∧ b ∣ d ∧ d = a.lcm b) ↔ d = a.lcm b :=
        ⟨fun x => x.2.2, fun x => ⟨x ▸ Nat.dvd_lcm_left a b, x ▸ Nat.dvd_lcm_right a b, x⟩⟩
      simp_rw [← Nat.divisors_filter_dvd_of_dvd h.2 h.1, sum_filter, term, ite_sum_zero,
        ← ite_and, hiff]
    _ = (∑ d ∈ P.divisors, |w d|) ^ 2 := by
      rw [sum_comm, sq, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun b hb => ?_
      have hl : a.lcm b ∈ P.divisors :=
        mem_divisors.mpr ⟨Nat.lcm_dvd (dvd_of_mem_divisors ha) (dvd_of_mem_divisors hb),
          (mem_divisors.mp hb).2⟩
      simp [term, hl, mul_comm]

private theorem selbergMuPlus_eq_zero_of_gt_sq (s : SelbergSieve) (z : ℕ)
    (hl : s.level = (z : ℝ) ^ 2) {d : ℕ} (hd : z ^ 2 < d) :
    selbergMuPlus s d = 0 := by
  unfold selbergMuPlus BoundingSieve.lambdaSquared
  refine sum_eq_zero fun d1 hd1 => sum_eq_zero fun d2 hd2 => ?_
  split_ifs with heq
  · have hmul : z ^ 2 < d1 * d2 := lt_of_lt_of_le hd
      (heq ▸ Nat.lcm_le_mul (Nat.pos_of_mem_divisors hd1) (Nat.pos_of_mem_divisors hd2))
    by_cases h1 : z < d1
    · rw [selbergWeights_eq_zero s d1 (by rw [hl, sq_le_sq₀ (by positivity) (by positivity)]; exact_mod_cast not_le.mpr h1), zero_mul]
    · have h2 : z < d2 := by
        by_contra h2
        have hle : d1 * d2 ≤ z ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (not_lt.mp h1) (not_lt.mp h2)
        omega
      rw [selbergWeights_eq_zero s d2 (by rw [hl, sq_le_sq₀ (by positivity) (by positivity)]; exact_mod_cast not_le.mpr h2), mul_zero]
  · rfl

private theorem selberg_upper_bound_linear (s : SelbergSieve) (z : ℕ)
    (hl : s.level = (z : ℝ) ^ 2)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |s.toBoundingSieve.rem d| ≤ (d : ℝ)) :
    s.toBoundingSieve.siftedSum ≤ s.totalMass * (selbergBoundingSum s)⁻¹ + (z : ℝ) ^ 4 := by
  have hub : BoundingSieve.IsUpperMoebius (selbergMuPlus s) :=
    BoundingSieve.upperMoebius_lambdaSquared (selbergWeights s) (weight_one_of_selberg s)
  have hmain := s.toBoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (selbergMuPlus s) hub
  rw [selberg_bound_simple_mainSum s] at hmain
  have hw : (∑ d ∈ s.prodPrimes.divisors, |selbergWeights s d|) ≤ (z : ℝ) := by
    let D := s.prodPrimes.divisors
    have he : (∑ d ∈ D, |selbergWeights s d|) = ∑ d ∈ D.filter (· ≤ z), |selbergWeights s d| := by
      refine (sum_subset (filter_subset _ _) fun d hd hnot => ?_).symm
      have hdz : z < d := by simpa [hd] using hnot
      rw [selbergWeights_eq_zero s d
        (by rw [hl, sq_le_sq₀ (by positivity) (by positivity)]; exact_mod_cast not_le.mpr hdz),
        abs_zero]
    change (∑ d ∈ D, |selbergWeights s d|) ≤ (z : ℝ)
    rw [he]
    calc
      _ ≤ ∑ _ ∈ D.filter (· ≤ z), (1 : ℝ) := sum_le_sum fun d _ => selberg_bound_weights s d
      _ ≤ ∑ _ ∈ Icc 1 z, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (fun d hd => by
        obtain ⟨hd, hle⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hle⟩) (fun _ _ _ => zero_le_one)
      _ = (z : ℝ) := by simp
  have herr : s.toBoundingSieve.errSum (selbergMuPlus s) ≤ (z : ℝ) ^ 4 := by
    calc
      s.toBoundingSieve.errSum (selbergMuPlus s)
        ≤ ∑ d ∈ s.prodPrimes.divisors, |selbergMuPlus s d| * (z : ℝ) ^ 2 := by
          unfold BoundingSieve.errSum
          refine sum_le_sum fun d hd => ?_
          by_cases hle : d ≤ z ^ 2
          · refine mul_le_mul_of_nonneg_left ((hr d hd).trans ?_) (abs_nonneg _)
            exact_mod_cast hle
          · rw [selbergMuPlus_eq_zero_of_gt_sq s z hl (not_le.mp hle), abs_zero, zero_mul, zero_mul]
      _ = (∑ d ∈ s.prodPrimes.divisors, |selbergMuPlus s d|) * (z : ℝ) ^ 2 := by
          rw [sum_mul]
      _ ≤ (∑ d ∈ s.prodPrimes.divisors, |selbergWeights s d|) ^ 2 * (z : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (sum_lambda_abs s.prodPrimes (selbergWeights s)) (sq_nonneg _)
      _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hw 2) (sq_nonneg _)
      _ = (z : ℝ) ^ 4 := by ring
  linarith

private theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
    Finset.filter (fun x => d ∣ x) (Finset.Ioc a b) =
      Finset.image (fun x => x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hdvd⟩
    refine ⟨n / d, ⟨Nat.div_lt_div_of_lt_of_dvd hdvd han, Nat.div_le_div_right hnb⟩,
      Nat.div_mul_cancel hdvd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)).mp ha,
      Nat.mul_le_of_le_div d r b ha'⟩, Nat.dvd_mul_left d r⟩

private theorem card_Ioc_filter_dvd (d a b : ℕ) (hd : d ≠ 0) :
    (Finset.filter (fun x => d ∣ x) (Finset.Ioc a b)).card = b / d - a / d := by
  rw [Ioc_filter_dvd_eq d a b hd, Finset.card_image_of_injective _ (mul_left_injective₀ hd),
    Nat.card_Ioc]

end
end SelbergCore

section CRTRemainder
noncomputable section

open scoped BigOperators Classical
open Finset Nat

private theorem card_Ico_mod_eq_rem (X d : ℕ) (hd : 0 < d) (r : ZMod d) :
    |(((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) = r)).card : ℝ) -
      (X : ℝ) / (d : ℝ)| ≤ 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  let r0 : ℕ := r.val
  have hr0 : r0 < d := ZMod.val_lt r
  let sh : ℕ := d - r0
  have hsh : 1 ≤ sh := by omega
  let u : ℕ := X + sh - 1
  have hcard : ((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) = r)).card =
      ((Finset.Ioc u (u + X)).filter (fun n : ℕ => d ∣ n)).card := by
    refine Finset.card_bij (fun m _ => m + sh) ?_ ?_ ?_
    · intro m hm
      rw [mem_filter, mem_Ico] at hm
      rw [mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hmod : m % d = r0 := by
        have hval := congrArg ZMod.val hm.2
        simpa [ZMod.val_natCast, r0] using hval
      refine ⟨m / d + 1, ?_⟩
      have hdiv := Nat.div_add_mod m d
      rw [Nat.mul_add, mul_one]
      omega
    · intro m1 _ m2 _ h; omega
    · intro n hn
      rw [mem_filter, mem_Ioc] at hn
      refine ⟨n - sh, ?_, by omega⟩
      rw [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      apply ZMod.val_injective d
      rw [ZMod.val_natCast]
      obtain ⟨q, hq⟩ := hn.2
      have hm_eq : n - sh + sh = d * q := by omega
      have hmod : (n - sh + d) % d = r0 := by
        have : n - sh + d = d * q + r0 := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
      rwa [Nat.add_mod_right] at hmod
  rw [hcard, card_Ioc_filter_dvd d u (u + X) hd.ne',
    Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right u X))]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hf (a : ℕ) : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d < ((a / d : ℕ) : ℝ) + 1 := by
    have hdiv : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast Nat.div_add_mod a d
    have hlt : ((a % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt a hd
    have hnn : (0 : ℝ) ≤ ((a % d : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hdR, div_lt_iff₀ hdR]
    constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := hf (u + X)
  obtain ⟨h3, h4⟩ := hf u
  rw [Nat.cast_add, add_div] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private def badRes (c : Fin 5 → ℕ) (b : Fin 5 → ℤ) (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  Finset.univ.filter fun r : ZMod d =>
    ∏ i : Fin 5, ((c i : ZMod d) * r + (b i : ZMod d)) = 0

private theorem card_badRes_prime (c : Fin 5 → ℕ) (b : Fin 5 → ℤ) {Q p : ℕ}
    (h30 : 30 ∣ Q) (hp : p.Prime) (hpQ : ¬ p ∣ Q)
    (hc : ∀ i : Fin 5, c i = 1 ∨ c i = 2)
    (hdet : ∀ i j : Fin 5, i ≠ j → ∀ q : ℕ, q.Prime → ¬ q ∣ Q →
      ¬ ((q : ℤ) ∣ (c i : ℤ) * b j - (c j : ℤ) * b i)) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (badRes c b p).card = 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp7 : 7 ≤ p := by
    have h2 : p ≠ 2 := fun h => hpQ (h ▸ (by decide : 2 ∣ 30).trans h30)
    have h3 : p ≠ 3 := fun h => hpQ (h ▸ (by decide : 3 ∣ 30).trans h30)
    have h5 : p ≠ 5 := fun h => hpQ (h ▸ (by decide : 5 ∣ 30).trans h30)
    have hge2 := hp.two_le
    by_contra hlt
    interval_cases p
    · exact h2 rfl
    · exact h3 rfl
    · exact absurd hp (by decide)
    · exact h5 rfl
    · exact absurd hp (by decide)
  have hc_ne : ∀ i : Fin 5, (c i : ZMod p) ≠ 0 := by
    intro i h0
    have hdvd : p ∣ c i := (ZMod.natCast_eq_zero_iff (c i) p).mp h0
    rcases hc i with h1 | h2
    · rw [h1] at hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · rw [h2] at hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let root : Fin 5 → ZMod p := fun i => -(b i : ZMod p) * (c i : ZMod p)⁻¹
  have hset : badRes c b p = Finset.univ.image root := by
    ext r
    simp only [badRes, mem_filter, mem_univ, true_and, mem_image, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hci := hc_ne i
      dsimp only [root]
      have h1 : (c i : ZMod p) * r = -(b i : ZMod p) := eq_neg_of_add_eq_zero_left hi
      calc
        -(b i : ZMod p) * (c i : ZMod p)⁻¹ = ((c i : ZMod p) * r) * (c i : ZMod p)⁻¹ := by rw [h1]
        _ = r := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hci, one_mul]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      dsimp only [root]
      have hci := hc_ne i
      calc
        (c i : ZMod p) * (-(b i : ZMod p) * (c i : ZMod p)⁻¹) + (b i : ZMod p)
          = -((c i : ZMod p) * (c i : ZMod p)⁻¹) * (b i : ZMod p) + (b i : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hci]; ring
  have hinj : Function.Injective root := by
    intro i j hij
    by_contra hne
    have hci := hc_ne i
    have hcj := hc_ne j
    have hmul : (c i : ZMod p) * (c j : ZMod p) * (root i - root j) = 0 := by
      rw [hij, sub_self, mul_zero]
    have hsimp : (c i : ZMod p) * (c j : ZMod p) * (root i - root j) =
        (((c i : ℤ) * b j - (c j : ℤ) * b i : ℤ) : ZMod p) := by
      dsimp only [root]
      push_cast
      have h1 : (c i : ZMod p) * (c j : ZMod p) * (-(b i : ZMod p) * (c i : ZMod p)⁻¹) =
          -((c j : ZMod p) * (b i : ZMod p)) := by
        calc
          _ = -((c i : ZMod p) * (c i : ZMod p)⁻¹) * ((c j : ZMod p) * (b i : ZMod p)) := by ring
          _ = -((c j : ZMod p) * (b i : ZMod p)) := by rw [mul_inv_cancel₀ hci]; ring
      have h2 : (c i : ZMod p) * (c j : ZMod p) * (-(b j : ZMod p) * (c j : ZMod p)⁻¹) =
          -((c i : ZMod p) * (b j : ZMod p)) := by
        calc
          _ = -((c j : ZMod p) * (c j : ZMod p)⁻¹) * ((c i : ZMod p) * (b j : ZMod p)) := by ring
          _ = -((c i : ZMod p) * (b j : ZMod p)) := by rw [mul_inv_cancel₀ hcj]; ring
      rw [mul_sub, h1, h2]
      ring
    rw [hsimp] at hmul
    exact hdet i j hne p hp hpQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmul)
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private theorem card_badRes_mul_of_coprime (c : Fin 5 → ℕ) (b : Fin 5 → ℤ) {m n : ℕ}
    [NeZero m] [NeZero n] (hcop : m.Coprime n) :
    letI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    (badRes c b (m * n)).card = (badRes c b m).card * (badRes c b n).card := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    rw [badRes, mem_filter] at hr
    rw [mem_product, badRes, badRes, mem_filter, mem_filter]
    have hmap := congrArg e hr.2
    rw [map_zero, map_prod] at hmap
    have h1 := congrArg Prod.fst hmap
    have h2 := congrArg Prod.snd hmap
    simp only [Prod.fst_prod, Prod.snd_prod, Prod.fst_zero, Prod.snd_zero,
      map_add, map_mul, map_natCast, map_intCast] at h1 h2
    exact ⟨⟨mem_univ _, h1⟩, ⟨mem_univ _, h2⟩⟩
  · intro r1 _ r2 _ h; exact e.injective h
  · intro x hx
    rw [mem_product, badRes, badRes, mem_filter, mem_filter] at hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    rw [badRes, mem_filter]
    refine ⟨mem_univ _, e.injective ?_⟩
    rw [map_zero, map_prod]
    ext
    · simp only [Prod.fst_prod, Prod.fst_zero, map_add, map_mul, map_natCast, map_intCast,
        e.apply_symm_apply]
      exact hx.1.2
    · simp only [Prod.snd_prod, Prod.snd_zero, map_add, map_mul, map_natCast, map_intCast,
        e.apply_symm_apply]
      exact hx.2.2

private theorem card_badRes_of_squarefree (c : Fin 5 → ℕ) (b : Fin 5 → ℤ) {Q : ℕ}
    (h30 : 30 ∣ Q) (hc : ∀ i : Fin 5, c i = 1 ∨ c i = 2)
    (hdet : ∀ i j : Fin 5, i ≠ j → ∀ q : ℕ, q.Prime → ¬ q ∣ Q →
      ¬ ((q : ℤ) ∣ (c i : ℤ) * b j - (c j : ℤ) * b i)) :
    ∀ d : ℕ, (hd : d ≠ 0) → Squarefree d → (∀ p ∈ d.primeFactors, ¬ p ∣ Q) →
      letI : NeZero d := ⟨hd⟩
      (badRes c b d).card = 5 ^ d.primeFactors.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hsq hQ
    have : NeZero d := ⟨hd⟩
    by_cases hd1 : d = 1
    · subst hd1
      have : badRes c b 1 = Finset.univ := by
        ext r; simp [badRes, Subsingleton.elim _ (0 : ZMod 1)]
      rw [this, Finset.card_univ, ZMod.card 1]
      simp
    · let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpQ : ¬ p ∣ Q := hQ p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩)
      let d' := d / p
      have hmul : p * d' = d := Nat.mul_div_cancel' hpd
      have hd'0 : d' ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hd hmul.symm
      have hcop : p.Coprime d' := coprime_of_squarefree_mul (hmul.symm ▸ hsq)
      have hsq' : Squarefree d' := hsq.squarefree_of_dvd (hmul ▸ dvd_mul_left d' p)
      have hlt : d' < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd) hp.one_lt
      have hQ' : ∀ q ∈ d'.primeFactors, ¬ q ∣ Q := fun q hq =>
        hQ q (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
          (Nat.mem_primeFactors.mp hq).2.1.trans (hmul ▸ dvd_mul_left d' p), hd⟩)
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero d' := ⟨hd'0⟩
      have hcard_mul := card_badRes_mul_of_coprime c b hcop
      have hcard_p := card_badRes_prime c b h30 hp hpQ hc hdet
      have hcard_d' := ih d' hlt hd'0 hsq' hQ'
      have hpf : d.primeFactors.card = d'.primeFactors.card + 1 := by
        rw [← hmul, hcop.primeFactors_mul,
          Finset.card_union_of_disjoint hcop.disjoint_primeFactors, hp.primeFactors,
          Finset.card_singleton, add_comm]
      have hcast : ∀ {a₁ a₂ : ℕ} [NeZero a₁] [NeZero a₂], a₁ = a₂ →
          (badRes c b a₁).card = (badRes c b a₂).card := by
        rintro a₁ a₂ _ _ rfl; rfl
      have : NeZero (p * d') := ⟨mul_ne_zero hp.ne_zero hd'0⟩
      rw [hpf, pow_succ', ← hcard_d', ← hcard_p, hcast hmul.symm]
      exact hcard_mul

end
end CRTRemainder

section HarmonicAndAvg
noncomputable section

open scoped BigOperators Classical
open Finset Nat

private def invPhiRatio (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)

private theorem invPhiRatio_factor_ge_one {p : ℕ} (hp : p.Prime) :
    1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [one_le_div (by linarith)]
  linarith

private theorem invPhiRatio_factor_le_two {p : ℕ} (hp : p.Prime) :
    (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem invPhiRatio_ge_one (n : ℕ) : 1 ≤ invPhiRatio n := by
  unfold invPhiRatio
  exact Finset.one_le_prod fun p hp => invPhiRatio_factor_ge_one (Nat.prime_of_mem_primeFactors hp)

private theorem invPhiRatio_pos (n : ℕ) : 0 < invPhiRatio n :=
  lt_of_lt_of_le zero_lt_one (invPhiRatio_ge_one n)

private theorem prod_subset_le_of_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) {f : α → ℝ} (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx)))
    (Finset.one_le_prod fun x hx => hf x (sdiff_subset hx))

private theorem invPhiRatio_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    invPhiRatio (a * b) ≤ invPhiRatio a * invPhiRatio b := by
  unfold invPhiRatio
  rw [Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors (b.primeFactors \ a.primeFactors) := disjoint_sdiff
  rw [← union_sdiff_self_eq_union, prod_union hdisj]
  refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (Finset.one_le_prod fun p hp =>
    invPhiRatio_factor_ge_one (Nat.prime_of_mem_primeFactors hp)))
  exact prod_subset_le_of_one_le sdiff_subset fun p hp =>
    invPhiRatio_factor_ge_one (Nat.prime_of_mem_primeFactors hp)

private theorem invPhiRatio_fin_prod_le {n : ℕ} (g : Fin n → ℕ) (hg : ∀ i, g i ≠ 0) :
    invPhiRatio (∏ i : Fin n, g i) ≤ ∏ i : Fin n, invPhiRatio (g i) := by
  induction n with
  | zero => simp [invPhiRatio]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hprod0 : (∏ i : Fin n, g i.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hg i.succ
    refine (invPhiRatio_mul_le (hg 0) hprod0).trans ?_
    exact mul_le_mul_of_nonneg_left (ih (fun i => g i.succ) (fun i => hg i.succ))
      (invPhiRatio_pos (g 0)).le

private theorem prod_eight_pow5_le_sum_pow40 (f : Fin 8 → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i : Fin 8, f i) ^ 5 ≤ ∑ i : Fin 8, (f i) ^ 40 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hprod : ∏ i : Fin 8, f i ≤ (f k) ^ 8 := by
    calc
      ∏ i : Fin 8, f i ≤ ∏ _i : Fin 8, f k :=
        Finset.prod_le_prod (fun i _ => hf i) (fun i _ => hk i (mem_univ i))
      _ = (f k) ^ 8 := by simp
  have hpow : (∏ i : Fin 8, f i) ^ 5 ≤ (f k) ^ 40 := by
    calc
      (∏ i : Fin 8, f i) ^ 5 ≤ ((f k) ^ 8) ^ 5 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hf i) hprod 5
      _ = (f k) ^ 40 := by ring
  exact hpow.trans (Finset.single_le_sum (fun i _ => pow_nonneg (hf i) 40) (mem_univ k))

private theorem harmonic_two_pow_ge (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by
      ext n
      simp only [mem_Icc, mem_union, mem_Ioc]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Ioc (2 ^ k) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤
        ∑ n ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
      calc
        (1 : ℝ) / 2 = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
          push_cast [pow_succ]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          field_simp [hpos.ne']
        _ = ∑ _n ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc]
          have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
          rw [hsub, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_Ioc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            exact_mod_cast (by omega : 0 < n)
          exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast hn.2)
    push_cast
    linarith

private theorem geom_sum_inv_prime_le (p y : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.range (y + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  let r : ℝ := (1 : ℝ) / (p : ℝ)
  have h1mr : 1 - r = ((p : ℝ) - 1) / (p : ℝ) := by
    dsimp only [r]; field_simp [hp0.ne']
  have h1mr_pos : 0 < 1 - r := by rw [h1mr]; exact div_pos hp1 hp0
  have hmul : (∑ e ∈ Finset.range (y + 1), r ^ e) * (1 - r) = 1 - r ^ (y + 1) := by
    have h := geom_sum_mul r (y + 1)
    linarith
  have hle1 : (∑ e ∈ Finset.range (y + 1), r ^ e) * (1 - r) ≤ 1 := by
    rw [hmul]
    have : 0 ≤ r ^ (y + 1) := by positivity
    linarith
  have hle : ∑ e ∈ Finset.range (y + 1), r ^ e ≤ 1 / (1 - r) := (le_div_iff₀ h1mr_pos).mpr hle1
  refine hle.trans_eq ?_
  rw [h1mr, one_div_div]

private theorem prime_pow_factorization_prod_dvd (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) :
    (∏ p ∈ S, p ^ (n.factorization p)) ∣ n := by
  have hsub : (S ∩ n.primeFactors) ⊆ n.primeFactors := inter_subset_right
  have heq : ∏ p ∈ S, p ^ (n.factorization p) =
      ∏ p ∈ S ∩ n.primeFactors, p ^ (n.factorization p) := by
    symm
    refine Finset.prod_subset inter_subset_left fun p hp hnot => ?_
    have hnot_pf : p ∉ n.primeFactors := fun h => hnot (mem_inter.mpr ⟨hp, h⟩)
    have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [h0, pow_zero]
  rw [heq]
  have hfull : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hfull]
  exact Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors
    (fun p => p ^ (n.factorization p)) hsub

private theorem factorization_lt_succ_of_le {n p y : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) (hny : n ≤ y) :
    n.factorization p < y + 1 := by
  have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_left hp.two_le _
  have h3 : p ^ (n.factorization p) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
  omega

private theorem harmonic_coprime_ge (Q y : ℕ) (hQ : Q ≠ 0) :
    (invPhiRatio Q)⁻¹ * (∑ n ∈ Finset.Icc (1 : ℕ) y, (1 : ℝ) / (n : ℝ)) ≤
      ∑ a ∈ (Finset.Icc (1 : ℕ) y).filter (fun a => a.Coprime Q), (1 : ℝ) / (a : ℝ) := by
  let Sy := (Finset.Icc (1 : ℕ) y).filter (fun a => a.Coprime Q)
  suffices hmul : ∑ n ∈ Finset.Icc (1 : ℕ) y, (1 : ℝ) / (n : ℝ) ≤
      invPhiRatio Q * ∑ a ∈ Sy, (1 : ℝ) / (a : ℝ) by
    have hpos := invPhiRatio_pos Q
    calc
      (invPhiRatio Q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) y, (1 : ℝ) / (n : ℝ)
        ≤ (invPhiRatio Q)⁻¹ * (invPhiRatio Q * ∑ a ∈ Sy, (1 : ℝ) / (a : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hpos))
      _ = ∑ a ∈ Sy, (1 : ℝ) / (a : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hprod_le : (∏ p : Q.primeFactors, ∑ e ∈ Finset.range (y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e) ≤
      invPhiRatio Q := by
    unfold invPhiRatio
    rw [← Finset.prod_coe_sort Q.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun e _ => by positivity)
      fun p _ => geom_sum_inv_prime_le p.1 y (Nat.prime_of_mem_primeFactors p.2)
  have hprod_mul :
      (∏ p : Q.primeFactors, ∑ e ∈ Finset.range (y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e) *
        (∑ a ∈ Sy, (1 : ℝ) / (a : ℝ)) ≤ invPhiRatio Q * ∑ a ∈ Sy, (1 : ℝ) / (a : ℝ) :=
    mul_le_mul_of_nonneg_right hprod_le (Finset.sum_nonneg fun _ _ => by positivity)
  refine le_trans ?_ hprod_mul
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let Fset := Fintype.piFinset (fun _ : Q.primeFactors => Finset.range (y + 1))
  let T := Fset ×ˢ Sy
  have hrhs :
      (∑ f ∈ Fset, ∑ a ∈ Sy,
        (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p)) * ((1 : ℝ) / (a : ℝ))) =
      ∑ x ∈ T, (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (x.1 p)) * ((1 : ℝ) / (x.2 : ℝ)) := by
    rw [Finset.sum_product]
  rw [hrhs]
  let bfun (n : ℕ) : ℕ := ∏ p ∈ Q.primeFactors, p ^ (n.factorization p)
  let phi (n : ℕ) : (Q.primeFactors → ℕ) × ℕ :=
    (fun p => n.factorization p.1, n / bfun n)
  have hbfun_dvd : ∀ n ∈ Finset.Icc (1 : ℕ) y, bfun n ∣ n := fun n hn =>
    prime_pow_factorization_prod_dvd n (by rw [mem_Icc] at hn; omega) Q.primeFactors
  have hmaps : ∀ n ∈ Finset.Icc (1 : ℕ) y, phi n ∈ T := by
    intro n hn
    rw [mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hdvd := hbfun_dvd n (mem_Icc.mpr hn)
    have hbmul : bfun n * (n / bfun n) = n := Nat.mul_div_cancel' hdvd
    have hb0 : bfun n ≠ 0 := fun h => by rw [h, zero_mul] at hbmul; exact hn0 hbmul.symm
    have ha0 : n / bfun n ≠ 0 := fun h => by rw [h, mul_zero] at hbmul; exact hn0 hbmul.symm
    rw [mem_product]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro p
      rw [mem_range]
      exact factorization_lt_succ_of_le (Nat.prime_of_mem_primeFactors p.2) hn0 hn.2
    · rw [mem_filter, mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero ha0, (Nat.div_le_self n (bfun n)).trans hn.2⟩, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let q := ((n / bfun n).gcd Q).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqa : q ∣ n / bfun n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hqQ : q ∣ Q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hqmem : q ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqQ, hQ⟩
      have hqpow : q ^ (n.factorization q) ∣ bfun n :=
        Finset.dvd_prod_of_mem (fun p => p ^ (n.factorization p)) hqmem
      have hqfac_b : n.factorization q ≤ (bfun n).factorization q :=
        (hq.pow_dvd_iff_le_factorization hb0).mp hqpow
      have hqfac_a : 1 ≤ (n / bfun n).factorization q :=
        hq.factorization_pos_of_dvd ha0 hqa
      have hadd : n.factorization q = (bfun n).factorization q + (n / bfun n).factorization q := by
        conv_lhs => rw [← hbmul]
        rw [Nat.factorization_mul hb0 ha0, Finsupp.add_apply]
      omega
  have hinj : Set.InjOn phi (Finset.Icc (1 : ℕ) y : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 : bfun n1 * (n1 / bfun n1) = n1 := Nat.mul_div_cancel' (hbfun_dvd n1 hn1)
    have h2 : bfun n2 * (n2 / bfun n2) = n2 := Nat.mul_div_cancel' (hbfun_dvd n2 hn2)
    have hfst : ∀ p : Q.primeFactors, n1.factorization p.1 = n2.factorization p.1 :=
      fun p => congrFun (congrArg Prod.fst heq) p
    have hsnd : n1 / bfun n1 = n2 / bfun n2 := congrArg Prod.snd heq
    have hb_eq : bfun n1 = bfun n2 := by
      dsimp only [bfun]
      rw [← Finset.prod_coe_sort Q.primeFactors (fun p => p ^ (n1.factorization p)),
        ← Finset.prod_coe_sort Q.primeFactors (fun p => p ^ (n2.factorization p))]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [hfst p]
    rw [← h1, ← h2, hsnd, hb_eq]
  have hval : ∀ n ∈ Finset.Icc (1 : ℕ) y,
      (1 : ℝ) / (n : ℝ) =
        (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ ((phi n).1 p)) *
          ((1 : ℝ) / ((phi n).2 : ℝ)) := by
    intro n hn
    have hmul : bfun n * (n / bfun n) = n := Nat.mul_div_cancel' (hbfun_dvd n hn)
    have hprod : (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (n.factorization p.1)) =
        (1 : ℝ) / (bfun n : ℝ) := by
      dsimp only [bfun]
      rw [← Finset.prod_coe_sort Q.primeFactors (fun p => p ^ (n.factorization p)),
        Nat.cast_prod, one_div]
      simp_rw [one_div, inv_pow, ← Finset.prod_inv_distrib, Nat.cast_pow]
    dsimp only [phi]
    rw [hprod, one_div_mul_one_div, ← Nat.cast_mul, hmul]
  calc
    ∑ n ∈ Finset.Icc (1 : ℕ) y, (1 : ℝ) / (n : ℝ)
      = ∑ n ∈ Finset.Icc (1 : ℕ) y,
          (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ ((phi n).1 p)) *
            ((1 : ℝ) / ((phi n).2 : ℝ)) := Finset.sum_congr rfl hval
    _ = ∑ x ∈ (Finset.Icc (1 : ℕ) y).image phi,
          (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (x.1 p)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ T,
          (∏ p : Q.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (x.1 p)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => ?_
        · intro x hx
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
          exact hmaps n hn
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

private theorem prime_fifth_bound {p : ℕ} (hp7 : 7 ≤ p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 5 - 1 ≤ (5 : ℝ) / ((p : ℝ) - 5) := by
  have hp : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h5 : (0 : ℝ) < (p : ℝ) - 5 := by linarith
  rw [div_pow, sub_le_iff_le_add]
  rw [div_le_iff₀ (by positivity)]
  have hmul : (((5 : ℝ) / ((p : ℝ) - 5) + 1) * ((p : ℝ) - 1) ^ 5) * ((p : ℝ) - 5) -
      (p : ℝ) ^ 5 * ((p : ℝ) - 5) =
      10 * ((p : ℝ) - 1) ^ 4 + 30 * ((p : ℝ) - 1) ^ 3 + 35 * ((p : ℝ) - 1) ^ 2 +
        19 * ((p : ℝ) - 1) + 4 := by
    field_simp [h5.ne']
    ring
  have hpos : (0 : ℝ) ≤ 10 * ((p : ℝ) - 1) ^ 4 + 30 * ((p : ℝ) - 1) ^ 3 +
      35 * ((p : ℝ) - 1) ^ 2 + 19 * ((p : ℝ) - 1) + 4 := by positivity
  nlinarith

private theorem coprime_harmonic_pow5_le_selberg (Q y z : ℕ) (h30 : 30 ∣ Q) (hyz : y ^ 5 ≤ z) :
    (∑ a ∈ (Finset.Icc (1 : ℕ) y).filter (fun a => a.Coprime Q), (1 : ℝ) / (a : ℝ)) ^ 5 ≤
      ∑ l ∈ (Finset.Icc (1 : ℕ) z).filter (fun l => Squarefree l ∧ l.Coprime Q),
        ∏ p ∈ l.primeFactors, (5 : ℝ) / ((p : ℝ) - 5) := by
  let Sy := (Finset.Icc (1 : ℕ) y).filter (fun a => a.Coprime Q)
  let V := Fintype.piFinset (fun _ : Fin 5 => Sy)
  let Lset := (Finset.Icc (1 : ℕ) z).filter (fun l => Squarefree l ∧ l.Coprime Q)
  let radv (v : Fin 5 → ℕ) : ℕ := ∏ p ∈ (∏ i : Fin 5, v i).primeFactors, p
  have hpow : (∑ a ∈ Sy, (1 : ℝ) / (a : ℝ)) ^ 5 =
      ∑ v ∈ V, ∏ i : Fin 5, (1 : ℝ) / (v i : ℝ) := by
    have h1 : (∑ a ∈ Sy, (1 : ℝ) / (a : ℝ)) ^ 5 =
        ∏ _i : Fin 5, ∑ a ∈ Sy, (1 : ℝ) / (a : ℝ) := by simp
    rw [h1, Finset.prod_univ_sum]
  rw [hpow]
  have hmaps_rad : ∀ v ∈ V, radv v ∈ Lset := by
    intro v hv
    rw [Fintype.mem_piFinset] at hv
    have hv_pos : ∀ i : Fin 5, 1 ≤ v i ∧ v i ≤ y ∧ (v i).Coprime Q := fun i => by
      have hi := hv i
      rw [mem_filter, mem_Icc] at hi
      exact ⟨hi.1.1, hi.1.2, hi.2⟩
    let P := ∏ i : Fin 5, v i
    have hP_pos : 1 ≤ P := Finset.one_le_prod' fun i _ => (hv_pos i).1
    have hP_le : P ≤ z := by
      calc
        P ≤ ∏ _i : Fin 5, y := Finset.prod_le_prod' fun i _ => (hv_pos i).2.1
        _ = y ^ 5 := by simp
        _ ≤ z := hyz
    have hrad_dvd : radv v ∣ P := Nat.prod_primeFactors_dvd P
    have hrad_pos : 1 ≤ radv v := Nat.pos_of_dvd_of_pos hrad_dvd (by omega)
    have hrad_le : radv v ≤ z := (Nat.le_of_dvd (by omega) hrad_dvd).trans hP_le
    have hrad_sq : Squarefree (radv v) :=
      prodDistinctPrimes_squarefree P.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    have hP_cop : P.Coprime Q := Nat.Coprime.prod_left fun i _ => (hv_pos i).2.2
    have hrad_cop : (radv v).Coprime Q := hP_cop.coprime_dvd_left hrad_dvd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sq, hrad_cop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_rad]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [mem_filter, mem_Icc] at hl
  have hl0 : l ≠ 0 := by omega
  have hl_sq : Squarefree l := hl.2.1
  have hl_cop : l.Coprime Q := hl.2.2
  have hp7 : ∀ p ∈ l.primeFactors, 7 ≤ p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpl : p ∣ l := Nat.dvd_of_mem_primeFactors hp
    have hpQ : ¬ p ∣ Q := fun h => by
      have hg : p ∣ l.gcd Q := Nat.dvd_gcd hpl h
      rw [hl_cop.gcd_eq_one] at hg
      exact hpr.not_dvd_one hg
    have h2 : p ≠ 2 := fun h => hpQ (h ▸ (by decide : 2 ∣ 30).trans h30)
    have h3 : p ≠ 3 := fun h => hpQ (h ▸ (by decide : 3 ∣ 30).trans h30)
    have h5 : p ≠ 5 := fun h => hpQ (h ▸ (by decide : 5 ∣ 30).trans h30)
    have hge2 := hpr.two_le
    by_contra hlt
    interval_cases p
    · exact h2 rfl
    · exact h3 rfl
    · exact absurd hpr (by decide)
    · exact h5 rfl
    · exact absurd hpr (by decide)
  let E := (Fintype.piFinset (fun _ : Fin 5 => Finset.range (y + 1))).erase (fun _ => 0)
  have hE_sum : ∀ p : l.primeFactors,
      ∑ e ∈ E, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (e i) ≤ (5 : ℝ) / ((p.1 : ℝ) - 5) := by
    intro p
    have h0mem : (fun _ : Fin 5 => (0 : ℕ)) ∈
        Fintype.piFinset (fun _ : Fin 5 => Finset.range (y + 1)) := by
      rw [Fintype.mem_piFinset]; intro _; simp
    have hsum_eq : ∑ e ∈ E, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (e i) =
        (∑ k ∈ Finset.range (y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k) ^ 5 - 1 := by
      dsimp only [E]
      rw [Finset.sum_erase_eq_sub h0mem]
      have hfull :
          (∑ e ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (y + 1)),
            ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (e i)) =
          (∑ k ∈ Finset.range (y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k) ^ 5 := by
        rw [← Finset.prod_univ_sum]; simp
      rw [hfull]; simp
    rw [hsum_eq]
    have hgeom := geom_sum_inv_prime_le p.1 y (Nat.prime_of_mem_primeFactors p.2)
    have hpow_le : (∑ k ∈ Finset.range (y + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ k) ^ 5 ≤
        ((p.1 : ℝ) / ((p.1 : ℝ) - 1)) ^ 5 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom 5
    exact (sub_le_sub_right hpow_le 1).trans (prime_fifth_bound (hp7 p.1 p.2))
  have hprod_le :
      (∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (e i)) ≤
        ∏ p ∈ l.primeFactors, (5 : ℝ) / ((p : ℝ) - 5) := by
    rw [← Finset.prod_coe_sort l.primeFactors (fun p => (5 : ℝ) / ((p : ℝ) - 5))]
    exact Finset.prod_le_prod
      (fun p _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      (fun p _ => hE_sum p)
  refine le_trans ?_ hprod_le
  rw [Finset.prod_univ_sum]
  let Fset := Fintype.piFinset (fun _ : l.primeFactors => E)
  let psi (v : Fin 5 → ℕ) : l.primeFactors → (Fin 5 → ℕ) :=
    fun p i => (v i).factorization p.1
  let Fib := V.filter (fun v => radv v = l)
  have hpf_eq : ∀ v ∈ Fib, (∏ i : Fin 5, v i).primeFactors = l.primeFactors := by
    intro v hv
    rw [mem_filter] at hv
    have hrad : radv v = l := hv.2
    have hP0 : (∏ i : Fin 5, v i) ≠ 0 := by
      have hv' := (Fintype.mem_piFinset.mp hv.1)
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hi := hv' i; rw [mem_filter, mem_Icc] at hi; omega
    have hpf_rad : (radv v).primeFactors = (∏ i : Fin 5, v i).primeFactors := by
      dsimp only [radv]
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq.1)).mp hq.2
        exact heq ▸ Nat.mem_primeFactors.mp hq.1
      · rintro ⟨hp, hdvd, _⟩
        refine ⟨hp, Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hP0⟩),
          Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero⟩
    rw [← hrad, hpf_rad]
  have hmaps : ∀ v ∈ Fib, psi v ∈ Fset := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro p
    rw [mem_erase]
    have hvV := Fintype.mem_piFinset.mp (mem_filter.mp hv).1
    refine ⟨?_, ?_⟩
    · intro hzero
      have hpmem : p.1 ∈ (∏ i : Fin 5, v i).primeFactors := by
        rw [hpf_eq v hv]; exact p.2
      have hpr := Nat.prime_of_mem_primeFactors hpmem
      have hdvd := Nat.dvd_of_mem_primeFactors hpmem
      obtain ⟨i, _, hdi⟩ := hpr.prime.exists_mem_finset_dvd hdvd
      have hvi0 : v i ≠ 0 := by
        have hi := hvV i; rw [mem_filter, mem_Icc] at hi; omega
      have hpos : 0 < (v i).factorization p.1 := hpr.factorization_pos_of_dvd hvi0 hdi
      have h0 : (v i).factorization p.1 = 0 := congrFun hzero i
      omega
    · rw [Fintype.mem_piFinset]
      intro i
      rw [mem_range]
      have hi := hvV i; rw [mem_filter, mem_Icc] at hi
      exact factorization_lt_succ_of_le (Nat.prime_of_mem_primeFactors p.2) (by omega) hi.1.2
  have hrecon : ∀ v ∈ Fib, ∀ i : Fin 5,
      v i = ∏ p : l.primeFactors, p.1 ^ ((v i).factorization p.1) := by
    intro v hv i
    have hvV := Fintype.mem_piFinset.mp (mem_filter.mp hv).1
    have hi := hvV i; rw [mem_filter, mem_Icc] at hi
    have hvi0 : v i ≠ 0 := by omega
    have hsub : (v i).primeFactors ⊆ l.primeFactors := by
      rw [← hpf_eq v hv]
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpi := Nat.dvd_of_mem_primeFactors hp
      have hP0 : (∏ j : Fin 5, v j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
        have hj := hvV j; rw [mem_filter, mem_Icc] at hj; omega
      exact Nat.mem_primeFactors.mpr ⟨hpr, hpi.trans (Finset.dvd_prod_of_mem v (mem_univ i)), hP0⟩
    rw [Finset.prod_coe_sort l.primeFactors (fun p => p ^ ((v i).factorization p))]
    symm
    calc
      ∏ p ∈ l.primeFactors, p ^ ((v i).factorization p)
        = ∏ p ∈ (v i).primeFactors, p ^ ((v i).factorization p) := by
          symm
          refine Finset.prod_subset hsub fun p _ hnot => ?_
          have h0 : (v i).factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          rw [h0, pow_zero]
      _ = v i := by
          simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hvi0
  have hinj : Set.InjOn psi (Fib : Set (Fin 5 → ℕ)) := by
    intro v1 hv1 v2 hv2 heq
    funext i
    rw [hrecon v1 hv1 i, hrecon v2 hv2 i]
    refine Finset.prod_congr rfl fun p _ => ?_
    have h := congrFun (congrFun heq p) i
    dsimp only [psi] at h
    rw [h]
  have hval : ∀ v ∈ Fib,
      (∏ i : Fin 5, (1 : ℝ) / (v i : ℝ)) =
        ∏ p : l.primeFactors, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (psi v p i) := by
    intro v hv
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_lhs => rw [hrecon v hv i]
    rw [Nat.cast_prod, one_div]
    simp_rw [one_div, inv_pow, ← Finset.prod_inv_distrib, Nat.cast_pow, psi]
  calc
    ∑ v ∈ Fib, ∏ i : Fin 5, (1 : ℝ) / (v i : ℝ)
      = ∑ v ∈ Fib, ∏ p : l.primeFactors, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (psi v p i) :=
        Finset.sum_congr rfl hval
    _ = ∑ f ∈ Fib.image psi,
          ∏ p : l.primeFactors, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p i) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ f ∈ Fset,
          ∏ p : l.primeFactors, ∏ i : Fin 5, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
        intro f hf
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hf
        exact hmaps v hv

private theorem bernoulli_pow40_prime {p : ℕ} (hp : 321 ≤ p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 40 ≤ 1 + 160 / (p : ℝ) := by
  have hpR : (321 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  let x : ℝ := 1 / ((p : ℝ) - 1)
  have hx0 : 0 ≤ x := div_nonneg zero_le_one (le_of_lt hp1)
  have h40x : 40 * x ≤ 1 / 2 := by
    dsimp only [x]
    rw [mul_one_div, div_le_div_iff₀ hp1 (by norm_num)]
    linarith
  have h1mx_pos : 0 < 1 - 40 * x := by linarith
  have hbern : 1 - 40 * x ≤ (1 - x) ^ 40 := by
    have h := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) 40
    push_cast at h
    have h1 : (1 : ℝ) + -x = 1 - x := by ring
    rw [h1] at h
    linarith
  have hprod_le : ((1 + x) * (1 - x)) ^ 40 ≤ 1 := by
    have h1 : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
    rw [h1]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hmul : (1 + x) ^ 40 * (1 - 40 * x) ≤ 1 := by
    calc
      (1 + x) ^ 40 * (1 - 40 * x) ≤ (1 + x) ^ 40 * (1 - x) ^ 40 :=
        mul_le_mul_of_nonneg_left hbern (by positivity)
      _ = ((1 + x) * (1 - x)) ^ 40 := (mul_pow _ _ 40).symm
      _ ≤ 1 := hprod_le
  have h1px : (p : ℝ) / ((p : ℝ) - 1) = 1 + x := by
    dsimp only [x]
    field_simp [hp1.ne']
    ring
  rw [h1px]
  have hinv : (1 + x) ^ 40 ≤ 1 / (1 - 40 * x) := (le_div_iff₀ h1mx_pos).mpr hmul
  refine hinv.trans ?_
  rw [div_le_iff₀ h1mx_pos]
  dsimp only [x]
  have hdiff : (1 + 160 / (p : ℝ)) * (1 - 40 * (1 / ((p : ℝ) - 1))) - 1 =
      (120 * (p : ℝ) - 6560) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hp0.ne', hp1.ne']
    ring
  have hnum : (0 : ℝ) ≤ (120 * (p : ℝ) - 6560) / ((p : ℝ) * ((p : ℝ) - 1)) :=
    div_nonneg (by linarith) (mul_pos hp0 hp1).le
  linarith

private theorem telescope_prod_le_two (M : ℕ) :
    ∏ n ∈ Finset.Icc 321 M, (1 + 160 / (n : ℝ) ^ 2) ≤ 2 := by
  have hbound : ∀ m : ℕ, 320 ≤ m →
      (∏ n ∈ Finset.Icc 321 m, (1 + 160 / (n : ℝ) ^ 2)) * (1 + 320 / (m : ℝ)) ≤ 2 := by
    intro m hm
    refine Nat.le_induction ?_ ?_ m hm
    · have hemp : Finset.Icc 321 320 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty]; norm_num
    · intro k hk ih
      have hIcc : Finset.Icc 321 (k + 1) = insert (k + 1) (Finset.Icc 321 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 321 k := by simp
      rw [hIcc, Finset.prod_insert hnot]
      have hstep : (1 + 160 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 + 320 / ((k + 1 : ℕ) : ℝ)) ≤
          1 + 320 / (k : ℝ) := by
        have hkR : (320 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        push_cast
        have hdiff : (1 + 320 / (k : ℝ)) -
            (1 + 160 / ((k : ℝ) + 1) ^ 2) * (1 + 320 / ((k : ℝ) + 1)) =
            (160 * (k : ℝ) * ((k : ℝ) - 317) + 320) / ((k : ℝ) * ((k : ℝ) + 1) ^ 3) := by
          field_simp [hk0.ne', hk1.ne']
          ring
        have hnum : (0 : ℝ) ≤ 160 * (k : ℝ) * ((k : ℝ) - 317) + 320 := by
          have : (0 : ℝ) ≤ (k : ℝ) - 317 := by linarith
          positivity
        have hdiv : (0 : ℝ) ≤
            (160 * (k : ℝ) * ((k : ℝ) - 317) + 320) / ((k : ℝ) * ((k : ℝ) + 1) ^ 3) :=
          div_nonneg hnum (mul_pos hk0 (pow_pos hk1 3)).le
        linarith
      have hprod_nn : 0 ≤ ∏ n ∈ Finset.Icc 321 k, (1 + 160 / (n : ℝ) ^ 2) :=
        Finset.prod_nonneg fun _ _ => by positivity
      calc
        (1 + 160 / ((k + 1 : ℕ) : ℝ) ^ 2) *
            (∏ n ∈ Finset.Icc 321 k, (1 + 160 / (n : ℝ) ^ 2)) *
            (1 + 320 / ((k + 1 : ℕ) : ℝ))
          = (∏ n ∈ Finset.Icc 321 k, (1 + 160 / (n : ℝ) ^ 2)) *
            ((1 + 160 / ((k + 1 : ℕ) : ℝ) ^ 2) * (1 + 320 / ((k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (∏ n ∈ Finset.Icc 321 k, (1 + 160 / (n : ℝ) ^ 2)) * (1 + 320 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep hprod_nn
        _ ≤ 2 := ih
  by_cases hM : M < 321
  · have hemp : Finset.Icc 321 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.prod_empty]; norm_num
  · have hM' : 320 ≤ M := by omega
    have h1 : (1 : ℝ) ≤ 1 + 320 / (M : ℝ) := by
      have : (0 : ℝ) ≤ 320 / (M : ℝ) := by positivity
      linarith
    have hnn : 0 ≤ ∏ n ∈ Finset.Icc 321 M, (1 + 160 / (n : ℝ) ^ 2) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc
      ∏ n ∈ Finset.Icc 321 M, (1 + 160 / (n : ℝ) ^ 2)
        ≤ (∏ n ∈ Finset.Icc 321 M, (1 + 160 / (n : ℝ) ^ 2)) * (1 + 320 / (M : ℝ)) :=
          le_mul_of_one_le_right hnn h1
      _ ≤ 2 := hbound M hM'

private theorem invPhiRatio_pow40_avg_of_small (C : ℝ) (hCpos : 0 < C)
    (hCsmall : ∀ m : ℕ, ∏ p ∈ m.primeFactors.filter (· ≤ 320), ((p : ℝ) / ((p : ℝ) - 1)) ^ 40 ≤ C)
    (M : ℕ) :
    ∑ m ∈ Finset.Icc (1 : ℕ) M, (invPhiRatio m) ^ 40 ≤ (2 * C) * (M : ℝ) := by
  let Pbig := (Finset.Icc 321 M).filter Nat.Prime
  have hm_le : ∀ m ∈ Finset.Icc (1 : ℕ) M,
      (invPhiRatio m) ^ 40 ≤
        C * ∑ s ∈ Pbig.powerset,
          if (∏ p ∈ s, p) ∣ m then ∏ p ∈ s, (160 : ℝ) / (p : ℝ) else 0 := by
    intro m hm
    rw [mem_Icc] at hm
    unfold invPhiRatio
    rw [← Finset.prod_pow]
    have hsplit : m.primeFactors =
        m.primeFactors.filter (· ≤ 320) ∪ m.primeFactors.filter (320 < ·) := by
      ext p; simp only [mem_union, mem_filter]
      by_cases h : p ≤ 320
      · have h' : ¬ 320 < p := by omega
        simp [h, h']
      · have h' : 320 < p := by omega
        simp [h, h']
    have hdisj : Disjoint (m.primeFactors.filter (· ≤ 320)) (m.primeFactors.filter (320 < ·)) := by
      rw [Finset.disjoint_left]; intro p h1 h2; rw [mem_filter] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hbig : (∏ p ∈ m.primeFactors.filter (320 < ·), ((p : ℝ) / ((p : ℝ) - 1)) ^ 40) ≤
        ∑ s ∈ Pbig.powerset, if (∏ p ∈ s, p) ∣ m then ∏ p ∈ s, (160 : ℝ) / (p : ℝ) else 0 := by
      have h1 : (∏ p ∈ m.primeFactors.filter (320 < ·), ((p : ℝ) / ((p : ℝ) - 1)) ^ 40) ≤
          ∏ p ∈ m.primeFactors.filter (320 < ·), (1 + 160 / (p : ℝ)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
          exact pow_nonneg (le_trans zero_le_one (invPhiRatio_factor_ge_one hpr)) 40
        · exact bernoulli_pow40_prime (by have := (mem_filter.mp hp).2; omega)
      refine h1.trans ?_
      rw [Finset.prod_one_add]
      have hsub : (m.primeFactors.filter (320 < ·)).powerset ⊆ Pbig.powerset := by
        refine Finset.powerset_mono.mpr fun p hp => ?_
        rw [mem_filter] at hp ⊢
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        have hpm := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp.1)
        have hp320 : 320 < p := hp.2
        exact ⟨mem_Icc.mpr ⟨by omega, hpm.trans hm.2⟩, hpr⟩
      have hdvd_of_mem : ∀ s ∈ (m.primeFactors.filter (320 < ·)).powerset, (∏ p ∈ s, p) ∣ m := by
        intro s hs
        have hs' : s ⊆ m.primeFactors := (mem_powerset.mp hs).trans (filter_subset _ _)
        exact (Finset.prod_dvd_prod_of_subset _ _ _ hs').trans (Nat.prod_primeFactors_dvd m)
      calc
        ∑ s ∈ (m.primeFactors.filter (320 < ·)).powerset, ∏ p ∈ s, (160 : ℝ) / (p : ℝ)
          = ∑ s ∈ (m.primeFactors.filter (320 < ·)).powerset,
              if (∏ p ∈ s, p) ∣ m then ∏ p ∈ s, (160 : ℝ) / (p : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s hs => (if_pos (hdvd_of_mem s hs)).symm
        _ ≤ ∑ s ∈ Pbig.powerset,
              if (∏ p ∈ s, p) ∣ m then ∏ p ∈ s, (160 : ℝ) / (p : ℝ) else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => ?_
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => by positivity
            · exact le_rfl
    exact mul_le_mul (hCsmall m) hbig
      (Finset.prod_nonneg fun p hp =>
        pow_nonneg (le_trans zero_le_one (invPhiRatio_factor_ge_one (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))) 40)
      hCpos.le
  have hCM_nn : 0 ≤ C * (M : ℝ) := mul_nonneg hCpos.le (Nat.cast_nonneg M)
  calc
    ∑ m ∈ Finset.Icc (1 : ℕ) M, (invPhiRatio m) ^ 40
      ≤ ∑ m ∈ Finset.Icc (1 : ℕ) M,
          C * ∑ s ∈ Pbig.powerset,
            if (∏ p ∈ s, p) ∣ m then ∏ p ∈ s, (160 : ℝ) / (p : ℝ) else 0 :=
        Finset.sum_le_sum hm_le
    _ = C * ∑ s ∈ Pbig.powerset,
          ((Finset.Icc (1 : ℕ) M).filter (fun m => (∏ p ∈ s, p) ∣ m)).card *
            ∏ p ∈ s, (160 : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine congrArg (C * ·) (Finset.sum_congr rfl fun s _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * ∑ s ∈ Pbig.powerset,
          ((M : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) * ∏ p ∈ s, (160 : ℝ) / (p : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hCpos.le
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        let D := ∏ p ∈ s, p
        have hD_pos : 0 < D := Finset.prod_pos fun p hp =>
          (mem_filter.mp (mem_powerset.mp hs hp)).2.pos
        have hcard : ((Finset.Icc (1 : ℕ) M).filter (fun m => D ∣ m)).card ≤ M / D := by
          have heq : (Finset.Icc (1 : ℕ) M).filter (fun m => D ∣ m) =
              (Finset.Icc (1 : ℕ) (M / D)).image (fun k => k * D) := by
            ext m
            simp only [mem_filter, mem_Icc, mem_image]
            constructor
            · rintro ⟨⟨hm1, hmM⟩, k, rfl⟩
              refine ⟨k, ⟨?_, ?_⟩, mul_comm k D⟩
              · by_contra hk0
                have : k = 0 := by omega
                subst this; simp at hm1
              · exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hmM)
            · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
              exact ⟨⟨Nat.mul_pos (by omega) hD_pos,
                Nat.mul_le_of_le_div D k M hkM⟩, dvd_mul_left D k⟩
          rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ hD_pos.ne'), Nat.card_Icc]
          exact le_of_eq (Nat.add_sub_cancel (M / D) 1)
        calc
          (((Finset.Icc (1 : ℕ) M).filter (fun m => D ∣ m)).card : ℝ) ≤ ((M / D : ℕ) : ℝ) := by
            exact_mod_cast hcard
          _ ≤ (M : ℝ) / (D : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hD_pos)]
            exact_mod_cast Nat.div_mul_le_self M D
    _ = C * (M : ℝ) * ∑ s ∈ Pbig.powerset, ∏ p ∈ s, (160 : ℝ) / (p : ℝ) ^ 2 := by
        rw [mul_assoc]
        refine congrArg (C * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_assoc,
          ← Finset.prod_mul_distrib]
        refine congrArg ((M : ℝ) * ·) (Finset.prod_congr rfl fun p _ => ?_)
        rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    _ = C * (M : ℝ) * ∏ p ∈ Pbig, (1 + 160 / (p : ℝ) ^ 2) := by
        rw [Finset.prod_one_add]
    _ ≤ C * (M : ℝ) * ∏ n ∈ Finset.Icc 321 M, (1 + 160 / (n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hCM_nn
        exact prod_subset_le_of_one_le (filter_subset _ _) fun n _ => by
          have : (0 : ℝ) ≤ 160 / (n : ℝ) ^ 2 := by positivity
          linarith
    _ ≤ C * (M : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (telescope_prod_le_two M) hCM_nn
    _ = (2 * C) * (M : ℝ) := by ring

private theorem invPhiRatio_pow40_avg :
    ∃ C40 : ℝ, 0 < C40 ∧ ∀ M : ℕ,
      ∑ m ∈ Finset.Icc (1 : ℕ) M, (invPhiRatio m) ^ 40 ≤ C40 * (M : ℝ) := by
  have hCsmall : ∀ m : ℕ,
      ∏ p ∈ m.primeFactors.filter (· ≤ 320), ((p : ℝ) / ((p : ℝ) - 1)) ^ 40 ≤
        ((2 : ℝ) ^ 40) ^ 321 := by
    intro m
    have hcard : (m.primeFactors.filter (· ≤ 320)).card ≤ 321 := by
      have hsub : m.primeFactors.filter (· ≤ 320) ⊆ Finset.range 321 := by
        intro p hp; rw [mem_filter] at hp; rw [mem_range]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    calc
      ∏ p ∈ m.primeFactors.filter (· ≤ 320), ((p : ℝ) / ((p : ℝ) - 1)) ^ 40
        ≤ ∏ _p ∈ m.primeFactors.filter (· ≤ 320), (2 : ℝ) ^ 40 := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
            exact pow_nonneg (le_trans zero_le_one (invPhiRatio_factor_ge_one hpr)) 40
          · have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
            exact pow_le_pow_left₀ (le_trans zero_le_one (invPhiRatio_factor_ge_one hpr))
              (invPhiRatio_factor_le_two hpr) 40
      _ = ((2 : ℝ) ^ 40) ^ (m.primeFactors.filter (· ≤ 320)).card := by
          rw [Finset.prod_const]
      _ ≤ ((2 : ℝ) ^ 40) ^ 321 :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hcard
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ 40) ^ 321 := pow_pos (pow_pos (by norm_num) 40) 321
  exact ⟨2 * (((2 : ℝ) ^ 40) ^ 321), mul_pos (by norm_num) hpos,
    invPhiRatio_pow40_avg_of_small _ hpos hCsmall⟩

end
end HarmonicAndAvg

section FiveFormSieve
noncomputable section

open scoped BigOperators Classical ArithmeticFunction
open Finset Nat BoundingSieve

private theorem pow_five_le_pow32 (k : ℕ) (hk : 10 ≤ k) : (28 * k) ^ 5 ≤ 32 ^ k := by
  refine Nat.le_induction (by decide) ?_ k hk
  intro m hm ih
  have hle : 28 * (m + 1) ≤ 2 * (28 * m) := by omega
  calc
    (28 * (m + 1)) ^ 5 ≤ (2 * (28 * m)) ^ 5 := Nat.pow_le_pow_left hle 5
    _ = 32 * (28 * m) ^ 5 := by ring
    _ ≤ 32 * 32 ^ m := Nat.mul_le_mul_left 32 ih
    _ = 32 ^ (m + 1) := by rw [pow_succ']

private theorem t_pow5_mul_z_pow4_le (t : ℕ) (ht : 250 ≤ t) :
    t ^ 5 * ((2 ^ (t / 25)) ^ 5) ^ 4 ≤ 2 ^ t := by
  let k := t / 25
  have hk : 10 ≤ k := by omega
  have ht_le : t ≤ 28 * k := by omega
  have h25k : 25 * k ≤ t := Nat.mul_div_le t 25
  have h1 : t ^ 5 ≤ 32 ^ k := (Nat.pow_le_pow_left ht_le 5).trans (pow_five_le_pow32 k hk)
  have h32 : 32 ^ k = 2 ^ (5 * k) := by
    rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul]
  have hz4 : ((2 ^ k) ^ 5) ^ 4 = 2 ^ (20 * k) := by
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  calc
    t ^ 5 * ((2 ^ k) ^ 5) ^ 4 ≤ 2 ^ (5 * k) * 2 ^ (20 * k) := by
      rw [← h32, ← hz4]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (25 * k) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h25k

private def nuFive : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (5 : ℝ) ^ d.primeFactors.card / (d : ℝ)
  map_zero' := by simp

private theorem nuFive_isMultiplicative : nuFive.IsMultiplicative := by
  refine ⟨by simp [nuFive], fun {a b} hcop => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [nuFive]
  by_cases hb : b = 0
  · subst hb; simp [nuFive]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [nuFive, ArithmeticFunction.coe_mk, if_neg hab, if_neg ha, if_neg hb]
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
    pow_add, Nat.cast_mul]
  ring

private theorem five_form_sieve_bound (t : ℕ) (ht : 250 ≤ t)
    (c : Fin 5 → ℕ) (b : Fin 5 → ℤ) (Q : ℕ) (hQ0 : Q ≠ 0) (h30 : 30 ∣ Q)
    (hc : ∀ i : Fin 5, c i = 1 ∨ c i = 2)
    (hdet : ∀ i j : Fin 5, i ≠ j → ∀ q : ℕ, q.Prime → ¬ q ∣ Q →
      ¬ ((q : ℤ) ∣ (c i : ℤ) * b j - (c j : ℤ) * b i))
    (hbig : ∀ m ∈ Finset.Ico (2 ^ t : ℕ) (2 * 2 ^ t), ∀ i : Fin 5,
      (((2 ^ (t / 25)) ^ 5 : ℕ) : ℤ) < (c i : ℤ) * (m : ℤ) + b i) :
    let S := (Finset.Ico (2 ^ t : ℕ) (2 * 2 ^ t)).filter fun m : ℕ =>
      ∀ i : Fin 5, Nat.Prime (((c i : ℤ) * (m : ℤ) + b i).toNat)
    ((t : ℝ) ^ 5) * (S.card : ℝ) ≤
      ((56 : ℝ) ^ 5 + 1) * (invPhiRatio Q) ^ 5 * ((2 ^ t : ℕ) : ℝ) := by
  intro S
  let X : ℕ := 2 ^ t
  let k : ℕ := t / 25
  let y : ℕ := 2 ^ k
  let z : ℕ := y ^ 5
  have hk10 : 10 ≤ k := by omega
  have ht_le : t ≤ 28 * k := by omega
  have hz_pos : 1 ≤ z := one_le_pow₀ Nat.one_le_two_pow
  let L (i : Fin 5) (m : ℕ) : ℕ := ((c i : ℤ) * (m : ℤ) + b i).toNat
  let F (m : ℕ) : ℕ := ∏ i : Fin 5, L i m
  have hL_cast : ∀ m ∈ Finset.Ico X (2 * X), ∀ i : Fin 5,
      (L i m : ℤ) = (c i : ℤ) * (m : ℤ) + b i := fun m hm i =>
    Int.toNat_of_nonneg (by have := hbig m hm i; omega)
  have hL_gt_z : ∀ m ∈ Finset.Ico X (2 * X), ∀ i : Fin 5, z < L i m := fun m hm i => by
    have h1 := hbig m hm i
    have h2 := hL_cast m hm i
    dsimp only [z, y, k]
    omega
  have hF_inj : Set.InjOn F (Finset.Ico X (2 * X) : Set ℕ) := by
    have hstrict : ∀ m1 ∈ Finset.Ico X (2 * X), ∀ m2 ∈ Finset.Ico X (2 * X),
        m1 < m2 → F m1 < F m2 := by
      intro m1 hm1 m2 hm2 hlt
      refine Finset.prod_lt_prod_of_nonempty (fun i _ => ?_) (fun i _ => ?_) Finset.univ_nonempty
      · have := hL_gt_z m1 hm1 i; omega
      · have h1 := hL_cast m1 hm1 i
        have h2 := hL_cast m2 hm2 i
        have hci : 1 ≤ c i := by rcases hc i with h | h <;> omega
        have : (L i m1 : ℤ) < (L i m2 : ℤ) := by nlinarith
        omega
    intro m1 hm1 m2 hm2 heq
    rcases lt_trichotomy m1 m2 with h | h | h
    · exact absurd heq (_root_.ne_of_lt (hstrict m1 hm1 m2 hm2 h))
    · exact h
    · exact absurd heq.symm (_root_.ne_of_lt (hstrict m2 hm2 m1 hm1 h))
  let Pset := (Finset.range (z + 1)).filter fun p => p.Prime ∧ ¬ p ∣ Q
  let P := ∏ p ∈ Pset, p
  have hP_sq : Squarefree P :=
    prodDistinctPrimes_squarefree Pset fun p hp => (mem_filter.mp hp).2.1
  have hP_ne0 : P ≠ 0 := hP_sq.ne_zero
  have hprime_dvd_P : ∀ {p : ℕ}, p.Prime → (p ∣ P ↔ p ≤ z ∧ ¬ p ∣ Q) := by
    intro p hp
    constructor
    · intro hdvd
      obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqmem := mem_filter.mp hq.1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqmem.2.1).mp hq.2
      rw [heq]
      exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hqmem.1), hqmem.2.2⟩
    · rintro ⟨hle, hpQ⟩
      exact Finset.dvd_prod_of_mem (fun x => x)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hle), hp, hpQ⟩)
  have hp7_of_dvd_P : ∀ {p : ℕ}, p.Prime → p ∣ P → 7 ≤ p := by
    intro p hp hdvd
    have hpQ : ¬ p ∣ Q := ((hprime_dvd_P hp).mp hdvd).2
    have h2 : p ≠ 2 := fun h => hpQ (h ▸ (by decide : 2 ∣ 30).trans h30)
    have h3 : p ≠ 3 := fun h => hpQ (h ▸ (by decide : 3 ∣ 30).trans h30)
    have h5 : p ≠ 5 := fun h => hpQ (h ▸ (by decide : 5 ∣ 30).trans h30)
    have hge2 := hp.two_le
    by_contra hlt
    interval_cases p
    · exact h2 rfl
    · exact h3 rfl
    · exact absurd hp (by decide)
    · exact h5 rfl
    · exact absurd hp (by decide)
  let s : SelbergSieve :=
    { support := (Finset.Ico X (2 * X)).image F
      prodPrimes := P
      prodPrimes_squarefree := hP_sq
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := (X : ℝ)
      nu := nuFive
      nu_mult := nuFive_isMultiplicative
      nu_pos_of_prime := fun p hp _ => by
        simp only [nuFive, ArithmeticFunction.coe_mk, if_neg hp.ne_zero, hp.primeFactors,
          Finset.card_singleton, pow_one]
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        positivity
      nu_lt_one_of_prime := fun p hp hdvd => by
        simp only [nuFive, ArithmeticFunction.coe_mk, if_neg hp.ne_zero, hp.primeFactors,
          Finset.card_singleton, pow_one]
        have hp7 := hp7_of_dvd_P hp hdvd
        have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
        rw [div_lt_one (by linarith)]
        linarith
      level := (z : ℝ) ^ 2
      one_le_level := one_le_pow₀ (by exact_mod_cast hz_pos) }
  have hS_le_sifted : (S.card : ℝ) ≤ s.toBoundingSieve.siftedSum := by
    have hS_sub : S ⊆ Finset.Ico X (2 * X) := filter_subset _ _
    have hcard_img : (S.image F).card = S.card :=
      Finset.card_image_of_injOn (hF_inj.mono (by exact_mod_cast hS_sub))
    have hsub_sifted : S.image F ⊆ s.support.filter (fun n => P.Coprime n) := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      rw [mem_filter]
      refine ⟨mem_image.mpr ⟨m, hS_sub hm, rfl⟩, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (P.gcd (F m)).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpP : p ∣ P := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hpF : p ∣ F m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hpz : p ≤ z := ((hprime_dvd_P hp).mp hpP).1
      obtain ⟨i, _, hpi⟩ := hp.prime.exists_mem_finset_dvd hpF
      have hLi_prime : (L i m).Prime := (mem_filter.mp hm).2 i
      have heq : p = L i m := (Nat.prime_dvd_prime_iff_eq hp hLi_prime).mp hpi
      have hgt := hL_gt_z m (hS_sub hm) i
      omega
    have hsifted_eq : s.toBoundingSieve.siftedSum =
        ((s.support.filter (fun n => P.Coprime n)).card : ℝ) := by
      dsimp only [BoundingSieve.siftedSum, s]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsifted_eq, ← hcard_img]
    exact_mod_cast Finset.card_le_card hsub_sifted
  have hrem_le : ∀ d ∈ s.prodPrimes.divisors, |s.toBoundingSieve.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hdP : d ∣ P := dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP_ne0 hdP
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hdP
    have hd_Q : ∀ p ∈ d.primeFactors, ¬ p ∣ Q := fun p hp =>
      ((hprime_dvd_P (Nat.prime_of_mem_primeFactors hp)).mp
        ((Nat.dvd_of_mem_primeFactors hp).trans hdP)).2
    have : NeZero d := ⟨hd0⟩
    have hmult_eq : s.toBoundingSieve.multSum d =
        (((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) ∈ badRes c b d)).card : ℝ) := by
      have h1 : s.toBoundingSieve.multSum d = ((s.support.filter (fun n => d ∣ n)).card : ℝ) := by
        dsimp only [BoundingSieve.multSum, s]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      congr 1
      have h2 : s.support.filter (fun n => d ∣ n) =
          ((Finset.Ico X (2 * X)).filter (fun m => d ∣ F m)).image F := by
        dsimp only [s]
        rw [Finset.filter_image]
      rw [h2, Finset.card_image_of_injOn (hF_inj.mono (by exact_mod_cast filter_subset _ _))]
      congr 1
      ext m
      simp only [mem_filter, badRes, mem_univ, true_and]
      refine and_congr_right fun hm => ?_
      have hF_cast : (F m : ℤ) = ∏ i : Fin 5, ((c i : ℤ) * (m : ℤ) + b i) := by
        dsimp only [F]
        rw [Nat.cast_prod]
        exact Finset.prod_congr rfl fun i _ => hL_cast m hm i
      rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hF_cast, Int.cast_prod]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hpart :
        (((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) ∈ badRes c b d)).card : ℝ) =
        ∑ r ∈ badRes c b d,
          (((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) = r)).card : ℝ) := by
      norm_cast
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) ∈ badRes c b d))
        (t := badRes c b d) (g := fun m : ℕ => (m : ZMod d)) (f := fun _ => 1)
        (fun m hm => (mem_filter.mp hm).2)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.card_eq_sum_ones]
      congr 1
      ext m
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hm, _⟩, hmr⟩; exact ⟨hm, hmr⟩
      · rintro ⟨hm, hmr⟩; exact ⟨⟨hm, hmr ▸ hr⟩, hmr⟩
    have hcard_bad := card_badRes_of_squarefree c b h30 hc hdet d hd0 hd_sq hd_Q
    have hnu_mass : s.nu d * s.totalMass = ∑ _r ∈ badRes c b d, (X : ℝ) / (d : ℝ) := by
      dsimp only [s]
      simp only [nuFive, ArithmeticFunction.coe_mk, if_neg hd0]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_bad]
      push_cast
      ring
    have hrem_eq : s.toBoundingSieve.rem d =
        ∑ r ∈ badRes c b d,
          ((((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) = r)).card : ℝ) -
            (X : ℝ) / (d : ℝ)) := by
      rw [BoundingSieve.rem, hmult_eq, hpart, hnu_mass, ← Finset.sum_sub_distrib]
    rw [hrem_eq]
    have h5_le_d : 5 ^ d.primeFactors.card ≤ d := by
      calc
        5 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 5 := by simp
        _ ≤ ∏ p ∈ d.primeFactors, p := by
            refine Finset.prod_le_prod' fun p hp => ?_
            have hp7 := hp7_of_dvd_P (Nat.prime_of_mem_primeFactors hp)
              ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
            omega
        _ = d := Nat.prod_primeFactors_of_squarefree hd_sq
    calc
      |∑ r ∈ badRes c b d,
          ((((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) = r)).card : ℝ) -
            (X : ℝ) / (d : ℝ))|
        ≤ ∑ r ∈ badRes c b d,
            |(((Finset.Ico X (2 * X)).filter (fun m : ℕ => (m : ZMod d) = r)).card : ℝ) -
              (X : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ badRes c b d, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => card_Ico_mod_eq_rem X d hd_pos r
      _ = ((badRes c b d).card : ℝ) := by simp
      _ = ((5 ^ d.primeFactors.card : ℕ) : ℝ) := by rw [hcard_bad]
      _ ≤ (d : ℝ) := by exact_mod_cast h5_le_d
  have hG_ge : ((invPhiRatio Q)⁻¹ * ((t : ℝ) / 56)) ^ 5 ≤ selbergBoundingSum s := by
    have hG_eq : selbergBoundingSum s =
        ∑ l ∈ (Finset.Icc (1 : ℕ) z).filter (fun l => Squarefree l ∧ l.Coprime Q),
          ∏ p ∈ l.primeFactors, (5 : ℝ) / ((p : ℝ) - 5) := by
      dsimp only [selbergBoundingSum, s]
      rw [← Finset.sum_filter]
      have hset : P.divisors.filter (fun l : ℕ => (l : ℝ) ^ 2 ≤ (z : ℝ) ^ 2) =
          (Finset.Icc (1 : ℕ) z).filter (fun l => Squarefree l ∧ l.Coprime Q) := by
        ext l
        simp only [mem_filter, mem_divisors, mem_Icc]
        rw [sq_le_sq₀ (Nat.cast_nonneg l) (Nat.cast_nonneg z), Nat.cast_le]
        constructor
        · rintro ⟨⟨hlP, _⟩, hle⟩
          have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hP_ne0 hlP
          have hlsq : Squarefree l := hP_sq.squarefree_of_dvd hlP
          refine ⟨⟨Nat.pos_of_ne_zero hl0, hle⟩, hlsq, ?_⟩
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          let p := (l.gcd Q).minFac
          have hp : p.Prime := Nat.minFac_prime hne
          have hpl : p ∣ l := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
          have hpQ : p ∣ Q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
          exact ((hprime_dvd_P hp).mp (hpl.trans hlP)).2 hpQ
        · rintro ⟨⟨hl1, hle⟩, hlsq, hlcop⟩
          refine ⟨⟨?_, hP_ne0⟩, hle⟩
          rw [← Nat.prod_primeFactors_of_squarefree hlsq]
          have hsub : l.primeFactors ⊆ Pset := by
            intro p hp
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hpl := Nat.dvd_of_mem_primeFactors hp
            have hple : p ≤ z := (Nat.le_of_dvd (by omega) hpl).trans hle
            have hpQ : ¬ p ∣ Q := fun h => by
              have hg : p ∣ l.gcd Q := Nat.dvd_gcd hpl h
              rw [hlcop.gcd_eq_one] at hg
              exact hpr.not_dvd_one hg
            exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, hpQ⟩
          exact Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hsub
      rw [hset]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [mem_filter, mem_Icc] at hl
      have hl0 : l ≠ 0 := by omega
      have hlsq : Squarefree l := hl.2.1
      rw [BoundingSieve.selbergTerms_apply]
      have hnu_prod : nuFive l = ∏ p ∈ l.primeFactors, (5 : ℝ) / (p : ℝ) := by
        simp only [nuFive, ArithmeticFunction.coe_mk, if_neg hl0]
        rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hlsq]
      dsimp only [s]
      rw [hnu_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp0 : p ≠ 0 := hpr.ne_zero
      have hpQ : ¬ p ∣ Q := fun h => by
        have hg : p ∣ l.gcd Q := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
        rw [hl.2.2.gcd_eq_one] at hg
        exact hpr.not_dvd_one hg
      have hp7 : 7 ≤ p := by
        have h2 : p ≠ 2 := fun h => hpQ (h ▸ (by decide : 2 ∣ 30).trans h30)
        have h3 : p ≠ 3 := fun h => hpQ (h ▸ (by decide : 3 ∣ 30).trans h30)
        have h5 : p ≠ 5 := fun h => hpQ (h ▸ (by decide : 5 ∣ 30).trans h30)
        have hge2 := hpr.two_le
        by_contra hlt
        interval_cases p
        · exact h2 rfl
        · exact h3 rfl
        · exact absurd hpr (by decide)
        · exact h5 rfl
        · exact absurd hpr (by decide)
      simp only [nuFive, ArithmeticFunction.coe_mk, if_neg hp0, hpr.primeFactors,
        Finset.card_singleton, pow_one]
      have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      have hpR0 : (p : ℝ) ≠ 0 := by linarith
      have hpR5 : (p : ℝ) - 5 ≠ 0 := by linarith
      field_simp [hpR0, hpR5]
    rw [hG_eq]
    have hstep1 : (t : ℝ) / 56 ≤ (k : ℝ) / 2 := by
      have : (t : ℝ) ≤ 28 * (k : ℝ) := by exact_mod_cast ht_le
      linarith
    have hstep2 : (invPhiRatio Q)⁻¹ * ((t : ℝ) / 56) ≤
        ∑ a ∈ (Finset.Icc (1 : ℕ) y).filter (fun a => a.Coprime Q), (1 : ℝ) / (a : ℝ) := by
      calc
        (invPhiRatio Q)⁻¹ * ((t : ℝ) / 56)
          ≤ (invPhiRatio Q)⁻¹ * ((k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (invPhiRatio_pos Q).le)
        _ ≤ (invPhiRatio Q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) y, (1 : ℝ) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_two_pow_ge k) (inv_nonneg.mpr (invPhiRatio_pos Q).le)
        _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) y).filter (fun a => a.Coprime Q), (1 : ℝ) / (a : ℝ) :=
            harmonic_coprime_ge Q y hQ0
    have hnn : 0 ≤ (invPhiRatio Q)⁻¹ * ((t : ℝ) / 56) :=
      mul_nonneg (inv_nonneg.mpr (invPhiRatio_pos Q).le) (by positivity)
    exact (pow_le_pow_left₀ hnn hstep2 5).trans
      (coprime_harmonic_pow5_le_selberg Q y z h30 le_rfl)
  have hselberg := selberg_upper_bound_linear s z rfl hrem_le
  have hS_bound : (S.card : ℝ) ≤ (X : ℝ) * (selbergBoundingSum s)⁻¹ + (z : ℝ) ^ 4 :=
    hS_le_sifted.trans hselberg
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hbase_pos : 0 < ((invPhiRatio Q)⁻¹ * ((t : ℝ) / 56)) ^ 5 :=
    pow_pos (mul_pos (inv_pos.mpr (invPhiRatio_pos Q)) (by positivity)) 5
  have hinv_G : (selbergBoundingSum s)⁻¹ ≤ (56 : ℝ) ^ 5 * (invPhiRatio Q) ^ 5 / (t : ℝ) ^ 5 := by
    refine (inv_anti₀ hbase_pos hG_ge).trans_eq ?_
    have hQpos := (invPhiRatio_pos Q).ne'
    field_simp [hQpos, ht_pos.ne']
  have hmain_mul : (t : ℝ) ^ 5 * ((X : ℝ) * (selbergBoundingSum s)⁻¹) ≤
      (56 : ℝ) ^ 5 * (invPhiRatio Q) ^ 5 * (X : ℝ) := by
    calc
      (t : ℝ) ^ 5 * ((X : ℝ) * (selbergBoundingSum s)⁻¹)
        ≤ (t : ℝ) ^ 5 * ((X : ℝ) * ((56 : ℝ) ^ 5 * (invPhiRatio Q) ^ 5 / (t : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_G (Nat.cast_nonneg X)) (by positivity)
      _ = (56 : ℝ) ^ 5 * (invPhiRatio Q) ^ 5 * (X : ℝ) := by
          field_simp [ht_pos.ne']
  have hz4_real : (t : ℝ) ^ 5 * (z : ℝ) ^ 4 ≤ (X : ℝ) := by
    exact_mod_cast t_pow5_mul_z_pow4_le t ht
  have hphi5_ge1 : (1 : ℝ) ≤ (invPhiRatio Q) ^ 5 := one_le_pow₀ (invPhiRatio_ge_one Q)
  have hX_le : (X : ℝ) ≤ (invPhiRatio Q) ^ 5 * (X : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg X) hphi5_ge1
  calc
    ((t : ℝ) ^ 5) * (S.card : ℝ)
      ≤ (t : ℝ) ^ 5 * ((X : ℝ) * (selbergBoundingSum s)⁻¹ + (z : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = (t : ℝ) ^ 5 * ((X : ℝ) * (selbergBoundingSum s)⁻¹) + (t : ℝ) ^ 5 * (z : ℝ) ^ 4 := by ring
    _ ≤ (56 : ℝ) ^ 5 * (invPhiRatio Q) ^ 5 * (X : ℝ) + (X : ℝ) := add_le_add hmain_mul hz4_real
    _ ≤ (56 : ℝ) ^ 5 * (invPhiRatio Q) ^ 5 * (X : ℝ) + (invPhiRatio Q) ^ 5 * (X : ℝ) := by
        linarith
    _ = ((56 : ℝ) ^ 5 + 1) * (invPhiRatio Q) ^ 5 * (X : ℝ) := by ring

end
end FiveFormSieve

section MainAssembly
noncomputable section

open scoped BigOperators Classical
open Finset Nat

private theorem sum_invPhi_pow40_of_fiber_le {α : Type*} [DecidableEq α]
    (S : Finset α) (g : α → ℕ) (M K : ℕ)
    (hmaps : ∀ x ∈ S, g x ∈ Finset.Icc (1 : ℕ) M)
    (hfib : ∀ m ∈ Finset.Icc (1 : ℕ) M, (S.filter (fun x => g x = m)).card ≤ K) :
    ∑ x ∈ S, (invPhiRatio (g x)) ^ 40 ≤
      (K : ℝ) * ∑ m ∈ Finset.Icc (1 : ℕ) M, (invPhiRatio m) ^ 40 := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hconst : ∑ x ∈ S.filter (fun x => g x = m), (invPhiRatio (g x)) ^ 40 =
      ((S.filter (fun x => g x = m)).card : ℝ) * (invPhiRatio m) ^ 40 := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib m hm)
    (pow_nonneg (invPhiRatio_pos m).le 40)

private theorem nat_prime_not_dvd_int_of_not_dvd_natAbs {p : ℕ} {z : ℤ}
    (hnot : ¬ p ∣ z.natAbs) : ¬ ((p : ℤ) ∣ z) := by
  intro hd
  exact hnot (Int.natCast_dvd.mp hd)

private theorem nat_prime_not_dvd_two_mul {p n : ℕ} {z : ℤ} (hp : p.Prime)
    (h2 : ¬ p ∣ 2) (hn : ¬ p ∣ n) (hz : z.natAbs = 2 * n ∨ z.natAbs = 4 * n) :
    ¬ ((p : ℤ) ∣ z) := by
  intro hd
  have hna : p ∣ z.natAbs := Int.natCast_dvd.mp hd
  rcases hz with h | h
  · rw [h] at hna
    rcases hp.dvd_mul.mp hna with h2' | hn'
    · exact h2 h2'
    · exact hn hn'
  · rw [h, show 4 * n = 2 * (2 * n) by ring] at hna
    rcases hp.dvd_mul.mp hna with h2' | h2n'
    · exact h2 h2'
    · rcases hp.dvd_mul.mp h2n' with h2'' | hn'
      · exact h2 h2''
      · exact hn hn'

private theorem two_pow_sub_gt_z (t : ℕ) (ht : 250 ≤ t) :
    ((2 ^ (t / 25)) ^ 5 : ℕ) + t < 2 ^ t := by
  have hk : 5 * (t / 25) + 1 ≤ t := by omega
  have h1 : (2 ^ (t / 25)) ^ 5 = 2 ^ (5 * (t / 25)) := by rw [← pow_mul]; congr 1; ring
  have h2 : 2 ^ (5 * (t / 25)) ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : t < 2 ^ (t - 1) := by
    have hlt := Nat.lt_two_pow_self (n := t - 1)
    have : 2 ^ (t - 1) ≥ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have hlin : ∀ n ≥ 10, n + 1 < 2 ^ n := by
      intro n hn
      refine Nat.le_induction (by decide) ?_ n hn
      intro m hm ih
      rw [pow_succ]; omega
    have := hlin (t - 1) (by omega)
    omega
  have hsplit : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    omega
  omega

private theorem case1_bound (C40 : ℝ) (_hC40_pos : 0 < C40)
    (hC40 : ∀ M : ℕ, ∑ m ∈ Finset.Icc (1 : ℕ) M, (invPhiRatio m) ^ 40 ≤ C40 * (M : ℝ))
    (t H : ℕ) (ht : 250 ≤ t) (_hH1 : 1 ≤ H) (hHt : H ≤ t) :
    let box := (Finset.Ico (2 ^ t) (2 ^ (t + 1))).product
      ((Finset.Icc 1 H).product (Finset.Icc 1 H))
    let good := box.filter fun w : ℕ × ℕ × ℕ =>
      (w.1 - w.2.1).Prime ∧ (w.1 + w.2.1).Prime ∧
      (2 * w.1 - w.2.2).Prime ∧ (2 * w.1 + w.2.2).Prime
    let bad1 := good.filter fun w =>
      ∃ d ∈ Finset.Ioo (w.1 - w.2.1) (w.1 + w.2.1), Nat.Prime d
    ((t : ℝ) ^ 5) * (bad1.card : ℝ) ≤
      (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40)) *
        ((2 ^ t : ℕ) : ℝ) * ((H : ℝ) ^ 3) := by
  intro box good bad1
  let X : ℕ := 2 ^ t
  have hX2 : 2 ^ (t + 1) = 2 * X := by dsimp only [X]; rw [pow_succ']
  let T1 : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 H) ×ˢ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 (2 * H)))).filter
      fun x => x.2.1 % 2 = 1 ∧ x.2.2 < 2 * x.1
  let c1 : Fin 5 → ℕ := ![1, 1, 1, 2, 2]
  let b1 (x : ℕ × ℕ × ℕ) : Fin 5 → ℤ :=
    ![-(x.1 : ℤ), (x.1 : ℤ), (x.2.2 : ℤ) - (x.1 : ℤ), -(x.2.1 : ℤ), (x.2.1 : ℤ)]
  let S1 (x : ℕ × ℕ × ℕ) : Finset ℕ :=
    (Finset.Ico X (2 * X)).filter fun m : ℕ =>
      ∀ i : Fin 5, Nat.Prime (((c1 i : ℤ) * (m : ℤ) + b1 x i).toNat)
  have hbad1_sub : bad1 ⊆ T1.biUnion fun x => (S1 x).image (fun m => (m, x.1, x.2.1)) := by
    intro w hw
    rcases w with ⟨m, u, v⟩
    rw [mem_filter] at hw
    obtain ⟨hgood, d, hd_ioo, hd_prime⟩ := hw
    rw [mem_filter] at hgood
    obtain ⟨hbox, hp1, hp2, hq1, hq2⟩ := hgood
    dsimp only [box] at hbox
    obtain ⟨hm_ico, huv⟩ := Finset.mem_product.mp hbox
    obtain ⟨hu_icc, hv_icc⟩ := Finset.mem_product.mp huv
    rw [hX2, mem_Ico] at hm_ico
    rw [mem_Icc] at hu_icc hv_icc
    rw [mem_Ioo] at hd_ioo
    dsimp only at hm_ico hu_icc hv_icc hd_ioo hp1 hp2 hq1 hq2
    have hz := two_pow_sub_gt_z t ht
    have h2m_gt2 : 2 < 2 * m - v := by omega
    have hv_odd : v % 2 = 1 := by
      rcases hq1.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    let a : ℕ := d - (m - u)
    have ha_bounds : 1 ≤ a ∧ a < 2 * u := by omega
    rw [mem_biUnion]
    refine ⟨(u, v, a), ?_, ?_⟩
    · rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
      dsimp only
      exact ⟨⟨hu_icc, hv_icc, by omega, by omega⟩, hv_odd, ha_bounds.2⟩
    · rw [mem_image]
      refine ⟨m, ?_, rfl⟩
      rw [mem_filter, mem_Ico]
      refine ⟨hm_ico, fun i => ?_⟩
      fin_cases i
      · change Nat.Prime ((1 * (m : ℤ) + -(u : ℤ)).toNat)
        convert hp1 using 2; omega
      · change Nat.Prime ((1 * (m : ℤ) + (u : ℤ)).toNat)
        convert hp2 using 2; omega
      · change Nat.Prime ((1 * (m : ℤ) + ((a : ℤ) - (u : ℤ))).toNat)
        convert hd_prime using 2; omega
      · change Nat.Prime ((2 * (m : ℤ) + -(v : ℤ)).toNat)
        convert hq1 using 2; omega
      · change Nat.Prime ((2 * (m : ℤ) + (v : ℤ)).toNat)
        convert hq2 using 2; omega
  have hcard_bad1 : bad1.card ≤ ∑ x ∈ T1, (S1 x).card := by
    calc
      bad1.card ≤ (T1.biUnion fun x => (S1 x).image (fun m => (m, x.1, x.2.1))).card :=
        Finset.card_le_card hbad1_sub
      _ ≤ ∑ x ∈ T1, ((S1 x).image (fun m => (m, x.1, x.2.1))).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ T1, (S1 x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  let g1 (x : ℕ × ℕ × ℕ) : Fin 8 → ℕ :=
    ![x.1, x.2.1, x.2.2, 2 * x.1 - x.2.2,
      Int.natAbs (2 * (x.1 : ℤ) - (x.2.1 : ℤ)), 2 * x.1 + x.2.1,
      Int.natAbs (2 * ((x.2.2 : ℤ) - (x.1 : ℤ)) + (x.2.1 : ℤ)),
      Int.natAbs (2 * ((x.2.2 : ℤ) - (x.1 : ℤ)) - (x.2.1 : ℤ))]
  have hg1_range : ∀ j : Fin 8, ∀ x ∈ T1, g1 x j ∈ Finset.Icc (1 : ℕ) (3 * H) := by
    intro j x hx
    rcases x with ⟨u, v, a⟩
    rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hx
    dsimp only at hx
    obtain ⟨⟨⟨hu1, huH⟩, ⟨hv1, hvH⟩, ⟨ha1, haH⟩⟩, hvodd, hau⟩ := hx
    rw [mem_Icc]
    fin_cases j <;> simp only [g1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
  have hS1_bound : ∀ x ∈ T1,
      ((t : ℝ) ^ 5) * ((S1 x).card : ℝ) ≤
        (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
          ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 := by
    intro x hx
    have hg_ne0 : ∀ j : Fin 8, g1 x j ≠ 0 := fun j => by
      have := mem_Icc.mp (hg1_range j x hx); omega
    let Qx : ℕ := 30 * ∏ j : Fin 8, g1 x j
    have hQx0 : Qx ≠ 0 := mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr fun j _ => hg_ne0 j)
    have h30 : 30 ∣ Qx := dvd_mul_right 30 _
    have hc1 : ∀ i : Fin 5, c1 i = 1 ∨ c1 i = 2 := by intro i; fin_cases i <;> simp [c1]
    have hdet1 : ∀ i j : Fin 5, i ≠ j → ∀ q : ℕ, q.Prime → ¬ q ∣ Qx →
        ¬ ((q : ℤ) ∣ (c1 i : ℤ) * b1 x j - (c1 j : ℤ) * b1 x i) := by
      intro i j hij q hq hqQ
      have hq2 : ¬ q ∣ 2 := fun h => hqQ (h.trans ((by decide : 2 ∣ 30).trans h30))
      have hqg : ∀ r : Fin 8, ¬ q ∣ g1 x r := fun r hr =>
        hqQ ((hr.trans (Finset.dvd_prod_of_mem (fun s => g1 x s) (mem_univ r))).trans
          (dvd_mul_left _ 30))
      rcases x with ⟨u, v, a⟩
      rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hx
      dsimp only at hx
      obtain ⟨⟨⟨hu1, huH⟩, ⟨hv1, hvH⟩, ⟨ha1, haH⟩⟩, hvodd, hau⟩ := hx
      have h0 := hqg 0; have h1 := hqg 1; have h2 := hqg 2; have h3 := hqg 3
      have h4 := hqg 4; have h5 := hqg 5; have h6 := hqg 6; have h7 := hqg 7
      simp only [g1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        simp only [c1, b1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact nat_prime_not_dvd_two_mul hq hq2 h0 (Or.inl (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h2 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h0 (Or.inl (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h3 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h2 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h3 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h6 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h7 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h6 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h1 (Or.inr (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h7 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h1 (Or.inr (by omega))
    have hbig1 : ∀ m ∈ Finset.Ico (2 ^ t : ℕ) (2 * 2 ^ t), ∀ i : Fin 5,
        (((2 ^ (t / 25)) ^ 5 : ℕ) : ℤ) < (c1 i : ℤ) * (m : ℤ) + b1 x i := by
      intro m hm i
      rw [mem_Ico] at hm
      rcases x with ⟨u, v, a⟩
      rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hx
      dsimp only at hx
      obtain ⟨⟨⟨hu1, huH⟩, ⟨hv1, hvH⟩, ⟨ha1, haH⟩⟩, _, hau⟩ := hx
      have hz := two_pow_sub_gt_z t ht
      fin_cases i <;> simp only [c1, b1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
    have hsieve := five_form_sieve_bound t ht c1 (b1 x) Qx hQx0 h30 hc1 hdet1 hbig1
    have hphi_le : (invPhiRatio Qx) ^ 5 ≤
        (invPhiRatio 30) ^ 5 * ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 := by
      have h1 : invPhiRatio Qx ≤ invPhiRatio 30 * ∏ j : Fin 8, invPhiRatio (g1 x j) := by
        refine (invPhiRatio_mul_le (by decide)
          (Finset.prod_ne_zero_iff.mpr fun j _ => hg_ne0 j)).trans ?_
        exact mul_le_mul_of_nonneg_left (invPhiRatio_fin_prod_le (fun j => g1 x j) hg_ne0)
          (invPhiRatio_pos 30).le
      calc
        (invPhiRatio Qx) ^ 5
          ≤ (invPhiRatio 30 * ∏ j : Fin 8, invPhiRatio (g1 x j)) ^ 5 :=
            pow_le_pow_left₀ (invPhiRatio_pos Qx).le h1 5
        _ = (invPhiRatio 30) ^ 5 * (∏ j : Fin 8, invPhiRatio (g1 x j)) ^ 5 := mul_pow _ _ 5
        _ ≤ (invPhiRatio 30) ^ 5 * ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 :=
            mul_le_mul_of_nonneg_left
              (prod_eight_pow5_le_sum_pow40 (fun j => invPhiRatio (g1 x j))
                (fun j => (invPhiRatio_pos _).le))
              (pow_nonneg (invPhiRatio_pos 30).le 5)
    calc
      ((t : ℝ) ^ 5) * ((S1 x).card : ℝ)
        ≤ ((56 : ℝ) ^ 5 + 1) * (invPhiRatio Qx) ^ 5 * (X : ℝ) := hsieve
      _ ≤ ((56 : ℝ) ^ 5 + 1) *
            ((invPhiRatio 30) ^ 5 * ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hphi_le (by positivity)) (Nat.cast_nonneg X)
      _ = (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
            ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 := by ring
  have hfib1 : ∀ j : Fin 8, ∀ m ∈ Finset.Icc (1 : ℕ) (3 * H),
      (T1.filter (fun x => g1 x j = m)).card ≤ 4 * H ^ 2 := by
    intro j m _
    let B := (Finset.Icc 1 H ×ˢ Finset.Icc 1 (2 * H)) ×ˢ (Finset.univ : Finset Bool)
    have hB_card : B.card = 4 * H ^ 2 := by
      dsimp only [B]
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        Finset.card_univ, Fintype.card_bool]
      have : H + 1 - 1 = H := Nat.add_sub_cancel H 1
      have : 2 * H + 1 - 1 = 2 * H := Nat.add_sub_cancel (2 * H) 1
      nlinarith
    let B2 := Finset.Icc 1 H ×ˢ Finset.Icc 1 H
    have hB2_card : B2.card ≤ 4 * H ^ 2 := by
      dsimp only [B2]
      rw [Finset.card_product, Nat.card_Icc]
      have : H + 1 - 1 = H := Nat.add_sub_cancel H 1
      nlinarith
    fin_cases j
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun x => ((x.2.1, x.2.2), false)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.2.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : u1 = m := hm1
        have hm2' : u2 = m := hm2
        obtain ⟨hp1, _⟩ := Prod.mk.inj heq
        obtain ⟨hv, ha⟩ := Prod.mk.inj hp1
        dsimp only at hv ha
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun x => ((x.1, x.2.2), false)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : v1 = m := hm1
        have hm2' : v2 = m := hm2
        obtain ⟨hp1, _⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        dsimp only at hu ha
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · refine (Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)).trans hB2_card
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product]
        exact ⟨hx.1.1.1, hx.1.1.2.1⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : a1 = m := hm1
        have hm2' : a2 = m := hm2
        obtain ⟨hu, hv⟩ := Prod.mk.inj heq
        dsimp only at hu hv
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · refine (Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)).trans hB2_card
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product]
        exact ⟨hx.1.1.1, hx.1.1.2.1⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨hT1, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨hT2, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hlt1 : a1 < 2 * u1 := (mem_filter.mp hT1).2.2
        have hlt2 : a2 < 2 * u2 := (mem_filter.mp hT2).2.2
        have hm1' : 2 * u1 - a1 = m := hm1
        have hm2' : 2 * u2 - a2 = m := hm2
        obtain ⟨hu, hv⟩ := Prod.mk.inj heq
        dsimp only at hu hv
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn
        (fun x => ((x.1, x.2.2), decide ((2 * (x.1 : ℤ) - (x.2.1 : ℤ)) ≥ 0)))
        (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : Int.natAbs (2 * (u1 : ℤ) - (v1 : ℤ)) = m := hm1
        have hm2' : Int.natAbs (2 * (u2 : ℤ) - (v2 : ℤ)) = m := hm2
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        have hdec : (2 * (u1 : ℤ) - (v1 : ℤ) ≥ 0) ↔ (2 * (u2 : ℤ) - (v2 : ℤ) ≥ 0) :=
          decide_eq_decide.mp hp2
        dsimp only at hu ha
        by_cases hs : 2 * (u1 : ℤ) - (v1 : ℤ) ≥ 0
        · have hs2 : 2 * (u2 : ℤ) - (v2 : ℤ) ≥ 0 := hdec.mp hs
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · have hs2 : ¬ (2 * (u2 : ℤ) - (v2 : ℤ) ≥ 0) := fun h => hs (hdec.mpr h)
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun x => ((x.1, x.2.2), false)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : 2 * u1 + v1 = m := hm1
        have hm2' : 2 * u2 + v2 = m := hm2
        obtain ⟨hp1, _⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        dsimp only at hu ha
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn
        (fun x => ((x.1, x.2.2), decide (2 * ((x.2.2 : ℤ) - (x.1 : ℤ)) + (x.2.1 : ℤ) ≥ 0)))
        (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : Int.natAbs (2 * ((a1 : ℤ) - (u1 : ℤ)) + (v1 : ℤ)) = m := hm1
        have hm2' : Int.natAbs (2 * ((a2 : ℤ) - (u2 : ℤ)) + (v2 : ℤ)) = m := hm2
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        have hdec : (2 * ((a1 : ℤ) - (u1 : ℤ)) + (v1 : ℤ) ≥ 0) ↔
            (2 * ((a2 : ℤ) - (u2 : ℤ)) + (v2 : ℤ) ≥ 0) := decide_eq_decide.mp hp2
        dsimp only at hu ha
        by_cases hs : 2 * ((a1 : ℤ) - (u1 : ℤ)) + (v1 : ℤ) ≥ 0
        · have hs2 : 2 * ((a2 : ℤ) - (u2 : ℤ)) + (v2 : ℤ) ≥ 0 := hdec.mp hs
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · have hs2 : ¬ (2 * ((a2 : ℤ) - (u2 : ℤ)) + (v2 : ℤ) ≥ 0) := fun h => hs (hdec.mpr h)
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn
        (fun x => ((x.1, x.2.2), decide (2 * ((x.2.2 : ℤ) - (x.1 : ℤ)) - (x.2.1 : ℤ) ≥ 0)))
        (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : Int.natAbs (2 * ((a1 : ℤ) - (u1 : ℤ)) - (v1 : ℤ)) = m := hm1
        have hm2' : Int.natAbs (2 * ((a2 : ℤ) - (u2 : ℤ)) - (v2 : ℤ)) = m := hm2
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        have hdec : (2 * ((a1 : ℤ) - (u1 : ℤ)) - (v1 : ℤ) ≥ 0) ↔
            (2 * ((a2 : ℤ) - (u2 : ℤ)) - (v2 : ℤ) ≥ 0) := decide_eq_decide.mp hp2
        dsimp only at hu ha
        by_cases hs : 2 * ((a1 : ℤ) - (u1 : ℤ)) - (v1 : ℤ) ≥ 0
        · have hs2 : 2 * ((a2 : ℤ) - (u2 : ℤ)) - (v2 : ℤ) ≥ 0 := hdec.mp hs
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · have hs2 : ¬ (2 * ((a2 : ℤ) - (u2 : ℤ)) - (v2 : ℤ) ≥ 0) := fun h => hs (hdec.mpr h)
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have hsum_phi :
      ∑ x ∈ T1, ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 ≤ 96 * C40 * ((H : ℝ) ^ 3) := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin 8, ∑ x ∈ T1, (invPhiRatio (g1 x j)) ^ 40
        ≤ ∑ _j : Fin 8, ((4 * H ^ 2 : ℕ) : ℝ) * (C40 * ((3 * H : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (sum_invPhi_pow40_of_fiber_le T1 (fun x => g1 x j) (3 * H) (4 * H ^ 2)
            (hg1_range j) (hfib1 j)).trans ?_
          exact mul_le_mul_of_nonneg_left (hC40 (3 * H)) (Nat.cast_nonneg _)
      _ = 96 * C40 * ((H : ℝ) ^ 3) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hpref_nn : 0 ≤ ((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (invPhiRatio_pos 30).le 5))
      (Nat.cast_nonneg X)
  calc
    ((t : ℝ) ^ 5) * (bad1.card : ℝ)
      ≤ ((t : ℝ) ^ 5) * ((∑ x ∈ T1, (S1 x).card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_bad1) (by positivity)
    _ = ∑ x ∈ T1, ((t : ℝ) ^ 5) * ((S1 x).card : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ x ∈ T1, (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
          ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 := Finset.sum_le_sum hS1_bound
    _ = (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
          ∑ x ∈ T1, ∑ j : Fin 8, (invPhiRatio (g1 x j)) ^ 40 := by rw [← Finset.mul_sum]
    _ ≤ (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) * (96 * C40 * ((H : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum_phi hpref_nn
    _ = (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40)) * (X : ℝ) * ((H : ℝ) ^ 3) := by
        ring

private theorem case2_bound (C40 : ℝ) (_hC40_pos : 0 < C40)
    (hC40 : ∀ M : ℕ, ∑ m ∈ Finset.Icc (1 : ℕ) M, (invPhiRatio m) ^ 40 ≤ C40 * (M : ℝ))
    (t H : ℕ) (ht : 250 ≤ t) (_hH1 : 1 ≤ H) (hHt : H ≤ t) :
    let box := (Finset.Ico (2 ^ t) (2 ^ (t + 1))).product
      ((Finset.Icc 1 H).product (Finset.Icc 1 H))
    let good := box.filter fun w : ℕ × ℕ × ℕ =>
      (w.1 - w.2.1).Prime ∧ (w.1 + w.2.1).Prime ∧
      (2 * w.1 - w.2.2).Prime ∧ (2 * w.1 + w.2.2).Prime
    let bad2 := good.filter fun w =>
      ∃ d ∈ Finset.Ioo (2 * w.1 - w.2.2) (2 * w.1 + w.2.2), Nat.Prime d
    ((t : ℝ) ^ 5) * (bad2.card : ℝ) ≤
      (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40)) *
        ((2 ^ t : ℕ) : ℝ) * ((H : ℝ) ^ 3) := by
  intro box good bad2
  let X : ℕ := 2 ^ t
  have hX2 : 2 ^ (t + 1) = 2 * X := by dsimp only [X]; rw [pow_succ']
  let T2 : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 H) ×ˢ ((Finset.Icc 1 H) ×ˢ (Finset.Icc 1 (2 * H)))).filter
      fun x => x.2.1 % 2 = 1 ∧ x.2.2 % 2 = 0 ∧ x.2.2 < 2 * x.2.1
  let c2 : Fin 5 → ℕ := ![1, 1, 2, 2, 2]
  let b2 (x : ℕ × ℕ × ℕ) : Fin 5 → ℤ :=
    ![-(x.1 : ℤ), (x.1 : ℤ), -(x.2.1 : ℤ), (x.2.1 : ℤ), (x.2.2 : ℤ) - (x.2.1 : ℤ)]
  let S2 (x : ℕ × ℕ × ℕ) : Finset ℕ :=
    (Finset.Ico X (2 * X)).filter fun m : ℕ =>
      ∀ i : Fin 5, Nat.Prime (((c2 i : ℤ) * (m : ℤ) + b2 x i).toNat)
  have hbad2_sub : bad2 ⊆ T2.biUnion fun x => (S2 x).image (fun m => (m, x.1, x.2.1)) := by
    intro w hw
    rcases w with ⟨m, u, v⟩
    rw [mem_filter] at hw
    obtain ⟨hgood, d, hd_ioo, hd_prime⟩ := hw
    rw [mem_filter] at hgood
    obtain ⟨hbox, hp1, hp2, hq1, hq2⟩ := hgood
    dsimp only [box] at hbox
    obtain ⟨hm_ico, huv⟩ := Finset.mem_product.mp hbox
    obtain ⟨hu_icc, hv_icc⟩ := Finset.mem_product.mp huv
    rw [hX2, mem_Ico] at hm_ico
    rw [mem_Icc] at hu_icc hv_icc
    rw [mem_Ioo] at hd_ioo
    dsimp only at hm_ico hu_icc hv_icc hd_ioo hp1 hp2 hq1 hq2
    have hz := two_pow_sub_gt_z t ht
    have h2m_gt2 : 2 < 2 * m - v := by omega
    have hv_odd : v % 2 = 1 := by
      rcases hq1.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    have hd_odd : d % 2 = 1 := by
      rcases hd_prime.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    let a : ℕ := d - (2 * m - v)
    have ha_bounds : 1 ≤ a ∧ a < 2 * v := by omega
    have ha_even : a % 2 = 0 := by omega
    rw [mem_biUnion]
    refine ⟨(u, v, a), ?_, ?_⟩
    · rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
      dsimp only
      exact ⟨⟨hu_icc, hv_icc, by omega, by omega⟩, hv_odd, ha_even, ha_bounds.2⟩
    · rw [mem_image]
      refine ⟨m, ?_, rfl⟩
      rw [mem_filter, mem_Ico]
      refine ⟨hm_ico, fun i => ?_⟩
      fin_cases i
      · change Nat.Prime ((1 * (m : ℤ) + -(u : ℤ)).toNat)
        convert hp1 using 2; omega
      · change Nat.Prime ((1 * (m : ℤ) + (u : ℤ)).toNat)
        convert hp2 using 2; omega
      · change Nat.Prime ((2 * (m : ℤ) + -(v : ℤ)).toNat)
        convert hq1 using 2; omega
      · change Nat.Prime ((2 * (m : ℤ) + (v : ℤ)).toNat)
        convert hq2 using 2; omega
      · change Nat.Prime ((2 * (m : ℤ) + ((a : ℤ) - (v : ℤ))).toNat)
        convert hd_prime using 2; omega
  have hcard_bad2 : bad2.card ≤ ∑ x ∈ T2, (S2 x).card := by
    calc
      bad2.card ≤ (T2.biUnion fun x => (S2 x).image (fun m => (m, x.1, x.2.1))).card :=
        Finset.card_le_card hbad2_sub
      _ ≤ ∑ x ∈ T2, ((S2 x).image (fun m => (m, x.1, x.2.1))).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ T2, (S2 x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  let g2 (x : ℕ × ℕ × ℕ) : Fin 8 → ℕ :=
    ![x.1, x.2.1, x.2.2, 2 * x.2.1 - x.2.2,
      Int.natAbs (2 * (x.1 : ℤ) - (x.2.1 : ℤ)), 2 * x.1 + x.2.1,
      Int.natAbs (2 * (x.1 : ℤ) + ((x.2.2 : ℤ) - (x.2.1 : ℤ))),
      Int.natAbs (2 * (x.1 : ℤ) - ((x.2.2 : ℤ) - (x.2.1 : ℤ)))]
  have hg2_range : ∀ j : Fin 8, ∀ x ∈ T2, g2 x j ∈ Finset.Icc (1 : ℕ) (3 * H) := by
    intro j x hx
    rcases x with ⟨u, v, a⟩
    rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hx
    dsimp only at hx
    obtain ⟨⟨⟨hu1, huH⟩, ⟨hv1, hvH⟩, ⟨ha1, haH⟩⟩, hvodd, haeven, hav⟩ := hx
    rw [mem_Icc]
    fin_cases j <;> simp only [g2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
  have hS2_bound : ∀ x ∈ T2,
      ((t : ℝ) ^ 5) * ((S2 x).card : ℝ) ≤
        (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
          ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 := by
    intro x hx
    have hg_ne0 : ∀ j : Fin 8, g2 x j ≠ 0 := fun j => by
      have := mem_Icc.mp (hg2_range j x hx); omega
    let Qx : ℕ := 30 * ∏ j : Fin 8, g2 x j
    have hQx0 : Qx ≠ 0 := mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr fun j _ => hg_ne0 j)
    have h30 : 30 ∣ Qx := dvd_mul_right 30 _
    have hc2 : ∀ i : Fin 5, c2 i = 1 ∨ c2 i = 2 := by intro i; fin_cases i <;> simp [c2]
    have hdet2 : ∀ i j : Fin 5, i ≠ j → ∀ q : ℕ, q.Prime → ¬ q ∣ Qx →
        ¬ ((q : ℤ) ∣ (c2 i : ℤ) * b2 x j - (c2 j : ℤ) * b2 x i) := by
      intro i j hij q hq hqQ
      have hq2 : ¬ q ∣ 2 := fun h => hqQ (h.trans ((by decide : 2 ∣ 30).trans h30))
      have hqg : ∀ r : Fin 8, ¬ q ∣ g2 x r := fun r hr =>
        hqQ ((hr.trans (Finset.dvd_prod_of_mem (fun s => g2 x s) (mem_univ r))).trans
          (dvd_mul_left _ 30))
      rcases x with ⟨u, v, a⟩
      rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hx
      dsimp only at hx
      obtain ⟨⟨⟨hu1, huH⟩, ⟨hv1, hvH⟩, ⟨ha1, haH⟩⟩, hvodd, haeven, hav⟩ := hx
      have h0 := hqg 0; have h1 := hqg 1; have h2 := hqg 2; have h3 := hqg 3
      have h4 := hqg 4; have h5 := hqg 5; have h6 := hqg 6; have h7 := hqg 7
      simp only [g2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        simp only [c2, b2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact nat_prime_not_dvd_two_mul hq hq2 h0 (Or.inl (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h6 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h0 (Or.inl (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h7 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h1 (Or.inr (by omega))
      · exact nat_prime_not_dvd_two_mul hq hq2 h2 (Or.inl (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h5 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h4 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h1 (Or.inr (by omega))
      · exact nat_prime_not_dvd_two_mul hq hq2 h3 (Or.inl (by omega))
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h6 using 2; omega)
      · exact nat_prime_not_dvd_int_of_not_dvd_natAbs (by convert h7 using 2; omega)
      · exact nat_prime_not_dvd_two_mul hq hq2 h2 (Or.inl (by omega))
      · exact nat_prime_not_dvd_two_mul hq hq2 h3 (Or.inl (by omega))
    have hbig2 : ∀ m ∈ Finset.Ico (2 ^ t : ℕ) (2 * 2 ^ t), ∀ i : Fin 5,
        (((2 ^ (t / 25)) ^ 5 : ℕ) : ℤ) < (c2 i : ℤ) * (m : ℤ) + b2 x i := by
      intro m hm i
      rw [mem_Ico] at hm
      rcases x with ⟨u, v, a⟩
      rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hx
      dsimp only at hx
      obtain ⟨⟨⟨hu1, huH⟩, ⟨hv1, hvH⟩, ⟨ha1, haH⟩⟩, _, _, hav⟩ := hx
      have hz := two_pow_sub_gt_z t ht
      fin_cases i <;> simp only [c2, b2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
    have hsieve := five_form_sieve_bound t ht c2 (b2 x) Qx hQx0 h30 hc2 hdet2 hbig2
    have hphi_le : (invPhiRatio Qx) ^ 5 ≤
        (invPhiRatio 30) ^ 5 * ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 := by
      have h1 : invPhiRatio Qx ≤ invPhiRatio 30 * ∏ j : Fin 8, invPhiRatio (g2 x j) := by
        refine (invPhiRatio_mul_le (by decide)
          (Finset.prod_ne_zero_iff.mpr fun j _ => hg_ne0 j)).trans ?_
        exact mul_le_mul_of_nonneg_left (invPhiRatio_fin_prod_le (fun j => g2 x j) hg_ne0)
          (invPhiRatio_pos 30).le
      calc
        (invPhiRatio Qx) ^ 5
          ≤ (invPhiRatio 30 * ∏ j : Fin 8, invPhiRatio (g2 x j)) ^ 5 :=
            pow_le_pow_left₀ (invPhiRatio_pos Qx).le h1 5
        _ = (invPhiRatio 30) ^ 5 * (∏ j : Fin 8, invPhiRatio (g2 x j)) ^ 5 := mul_pow _ _ 5
        _ ≤ (invPhiRatio 30) ^ 5 * ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 :=
            mul_le_mul_of_nonneg_left
              (prod_eight_pow5_le_sum_pow40 (fun j => invPhiRatio (g2 x j))
                (fun j => (invPhiRatio_pos _).le))
              (pow_nonneg (invPhiRatio_pos 30).le 5)
    calc
      ((t : ℝ) ^ 5) * ((S2 x).card : ℝ)
        ≤ ((56 : ℝ) ^ 5 + 1) * (invPhiRatio Qx) ^ 5 * (X : ℝ) := hsieve
      _ ≤ ((56 : ℝ) ^ 5 + 1) *
            ((invPhiRatio 30) ^ 5 * ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hphi_le (by positivity)) (Nat.cast_nonneg X)
      _ = (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
            ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 := by ring
  have hfib2 : ∀ j : Fin 8, ∀ m ∈ Finset.Icc (1 : ℕ) (3 * H),
      (T2.filter (fun x => g2 x j = m)).card ≤ 4 * H ^ 2 := by
    intro j m _
    let B := (Finset.Icc 1 H ×ˢ Finset.Icc 1 (2 * H)) ×ˢ (Finset.univ : Finset Bool)
    have hB_card : B.card = 4 * H ^ 2 := by
      dsimp only [B]
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        Finset.card_univ, Fintype.card_bool]
      have : H + 1 - 1 = H := Nat.add_sub_cancel H 1
      have : 2 * H + 1 - 1 = 2 * H := Nat.add_sub_cancel (2 * H) 1
      nlinarith
    let B2 := Finset.Icc 1 H ×ˢ Finset.Icc 1 H
    have hB2_card : B2.card ≤ 4 * H ^ 2 := by
      dsimp only [B2]
      rw [Finset.card_product, Nat.card_Icc]
      have : H + 1 - 1 = H := Nat.add_sub_cancel H 1
      nlinarith
    let B3 := (Finset.Icc 1 H ×ˢ Finset.Icc 1 H) ×ˢ (Finset.univ : Finset Bool)
    have hB3_card : B3.card ≤ 4 * H ^ 2 := by
      dsimp only [B3]
      rw [Finset.card_product, Finset.card_product, Nat.card_Icc,
        Finset.card_univ, Fintype.card_bool]
      have : H + 1 - 1 = H := Nat.add_sub_cancel H 1
      nlinarith
    fin_cases j
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun x => ((x.2.1, x.2.2), false)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.2.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : u1 = m := hm1
        have hm2' : u2 = m := hm2
        obtain ⟨hp1, _⟩ := Prod.mk.inj heq
        obtain ⟨hv, ha⟩ := Prod.mk.inj hp1
        dsimp only at hv ha
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun x => ((x.1, x.2.2), false)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : v1 = m := hm1
        have hm2' : v2 = m := hm2
        obtain ⟨hp1, _⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        dsimp only at hu ha
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · refine (Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)).trans hB2_card
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product]
        exact ⟨hx.1.1.1, hx.1.1.2.1⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : a1 = m := hm1
        have hm2' : a2 = m := hm2
        obtain ⟨hu, hv⟩ := Prod.mk.inj heq
        dsimp only at hu hv
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · refine (Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)).trans hB2_card
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product]
        exact ⟨hx.1.1.1, hx.1.1.2.1⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨hT1, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨hT2, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hlt1 : a1 < 2 * v1 := (mem_filter.mp hT1).2.2.2
        have hlt2 : a2 < 2 * v2 := (mem_filter.mp hT2).2.2.2
        have hm1' : 2 * v1 - a1 = m := hm1
        have hm2' : 2 * v2 - a2 = m := hm2
        obtain ⟨hu, hv⟩ := Prod.mk.inj heq
        dsimp only at hu hv
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn
        (fun x => ((x.1, x.2.2), decide ((2 * (x.1 : ℤ) - (x.2.1 : ℤ)) ≥ 0)))
        (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : Int.natAbs (2 * (u1 : ℤ) - (v1 : ℤ)) = m := hm1
        have hm2' : Int.natAbs (2 * (u2 : ℤ) - (v2 : ℤ)) = m := hm2
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        have hdec : (2 * (u1 : ℤ) - (v1 : ℤ) ≥ 0) ↔ (2 * (u2 : ℤ) - (v2 : ℤ) ≥ 0) :=
          decide_eq_decide.mp hp2
        dsimp only at hu ha
        by_cases hs : 2 * (u1 : ℤ) - (v1 : ℤ) ≥ 0
        · have hs2 : 2 * (u2 : ℤ) - (v2 : ℤ) ≥ 0 := hdec.mp hs
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · have hs2 : ¬ (2 * (u2 : ℤ) - (v2 : ℤ) ≥ 0) := fun h => hs (hdec.mpr h)
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · rw [← hB_card]
      refine Finset.card_le_card_of_injOn (fun x => ((x.1, x.2.2), false)) (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 heq => ?_)
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.2⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : 2 * u1 + v1 = m := hm1
        have hm2' : 2 * u2 + v2 = m := hm2
        obtain ⟨hp1, _⟩ := Prod.mk.inj heq
        obtain ⟨hu, ha⟩ := Prod.mk.inj hp1
        dsimp only at hu ha
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · refine (Finset.card_le_card_of_injOn
        (fun x => ((x.1, x.2.1), decide (2 * (x.1 : ℤ) + ((x.2.2 : ℤ) - (x.2.1 : ℤ)) ≥ 0)))
        (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)).trans hB3_card
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.1⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : Int.natAbs (2 * (u1 : ℤ) + ((a1 : ℤ) - (v1 : ℤ))) = m := hm1
        have hm2' : Int.natAbs (2 * (u2 : ℤ) + ((a2 : ℤ) - (v2 : ℤ))) = m := hm2
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨hu, hv⟩ := Prod.mk.inj hp1
        have hdec : (2 * (u1 : ℤ) + ((a1 : ℤ) - (v1 : ℤ)) ≥ 0) ↔
            (2 * (u2 : ℤ) + ((a2 : ℤ) - (v2 : ℤ)) ≥ 0) := decide_eq_decide.mp hp2
        dsimp only at hu hv
        by_cases hs : 2 * (u1 : ℤ) + ((a1 : ℤ) - (v1 : ℤ)) ≥ 0
        · have hs2 : 2 * (u2 : ℤ) + ((a2 : ℤ) - (v2 : ℤ)) ≥ 0 := hdec.mp hs
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · have hs2 : ¬ (2 * (u2 : ℤ) + ((a2 : ℤ) - (v2 : ℤ)) ≥ 0) := fun h => hs (hdec.mpr h)
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · refine (Finset.card_le_card_of_injOn
        (fun x => ((x.1, x.2.1), decide (2 * (x.1 : ℤ) - ((x.2.2 : ℤ) - (x.2.1 : ℤ)) ≥ 0)))
        (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_)).trans hB3_card
      · rcases x with ⟨u, v, a⟩
        rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at hx
        rw [mem_coe, mem_product, mem_product]
        exact ⟨⟨hx.1.1.1, hx.1.1.2.1⟩, mem_univ _⟩
      · rcases x1 with ⟨u1, v1, a1⟩; rcases x2 with ⟨u2, v2, a2⟩
        obtain ⟨_, hm1⟩ := mem_filter.mp (mem_coe.mp hx1)
        obtain ⟨_, hm2⟩ := mem_filter.mp (mem_coe.mp hx2)
        have hm1' : Int.natAbs (2 * (u1 : ℤ) - ((a1 : ℤ) - (v1 : ℤ))) = m := hm1
        have hm2' : Int.natAbs (2 * (u2 : ℤ) - ((a2 : ℤ) - (v2 : ℤ))) = m := hm2
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj heq
        obtain ⟨hu, hv⟩ := Prod.mk.inj hp1
        have hdec : (2 * (u1 : ℤ) - ((a1 : ℤ) - (v1 : ℤ)) ≥ 0) ↔
            (2 * (u2 : ℤ) - ((a2 : ℤ) - (v2 : ℤ)) ≥ 0) := decide_eq_decide.mp hp2
        dsimp only at hu hv
        by_cases hs : 2 * (u1 : ℤ) - ((a1 : ℤ) - (v1 : ℤ)) ≥ 0
        · have hs2 : 2 * (u2 : ℤ) - ((a2 : ℤ) - (v2 : ℤ)) ≥ 0 := hdec.mp hs
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · have hs2 : ¬ (2 * (u2 : ℤ) - ((a2 : ℤ) - (v2 : ℤ)) ≥ 0) := fun h => hs (hdec.mpr h)
          exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have hsum_phi :
      ∑ x ∈ T2, ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 ≤ 96 * C40 * ((H : ℝ) ^ 3) := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin 8, ∑ x ∈ T2, (invPhiRatio (g2 x j)) ^ 40
        ≤ ∑ _j : Fin 8, ((4 * H ^ 2 : ℕ) : ℝ) * (C40 * ((3 * H : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (sum_invPhi_pow40_of_fiber_le T2 (fun x => g2 x j) (3 * H) (4 * H ^ 2)
            (hg2_range j) (hfib2 j)).trans ?_
          exact mul_le_mul_of_nonneg_left (hC40 (3 * H)) (Nat.cast_nonneg _)
      _ = 96 * C40 * ((H : ℝ) ^ 3) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hpref_nn : 0 ≤ ((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (invPhiRatio_pos 30).le 5))
      (Nat.cast_nonneg X)
  calc
    ((t : ℝ) ^ 5) * (bad2.card : ℝ)
      ≤ ((t : ℝ) ^ 5) * ((∑ x ∈ T2, (S2 x).card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_bad2) (by positivity)
    _ = ∑ x ∈ T2, ((t : ℝ) ^ 5) * ((S2 x).card : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ x ∈ T2, (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
          ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 := Finset.sum_le_sum hS2_bound
    _ = (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) *
          ∑ x ∈ T2, ∑ j : Fin 8, (invPhiRatio (g2 x j)) ^ 40 := by rw [← Finset.mul_sum]
    _ ≤ (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (X : ℝ)) * (96 * C40 * ((H : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum_phi hpref_nn
    _ = (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40)) * (X : ℝ) * ((H : ℝ) ^ 3) := by
        ring

theorem target_H2 :
    ∃ C B : ℕ, ∀ t ≥ B, ∀ H ∈ Finset.Icc 1 t,
      let box := (Finset.Ico (2 ^ t) (2 ^ (t + 1))).product
        ((Finset.Icc 1 H).product (Finset.Icc 1 H))
      let good := box.filter fun w : ℕ × ℕ × ℕ =>
        (w.1 - w.2.1).Prime ∧ (w.1 + w.2.1).Prime ∧
        (2 * w.1 - w.2.2).Prime ∧ (2 * w.1 + w.2.2).Prime
      let bad := good.filter fun w =>
        (∃ d ∈ Finset.Ioo (w.1 - w.2.1) (w.1 + w.2.1), Nat.Prime d) ∨
        (∃ d ∈ Finset.Ioo (2 * w.1 - w.2.2) (2 * w.1 + w.2.2), Nat.Prime d)
      t ^ 5 * bad.card ≤ C * 2 ^ t * H ^ 3 := by
  obtain ⟨C40, hC40_pos, hC40⟩ := invPhiRatio_pow40_avg
  let K : ℝ := 2 * (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40))
  obtain ⟨C, hC⟩ := exists_nat_ge K
  refine ⟨C, 250, fun t ht H hH => ?_⟩
  rw [mem_Icc] at hH
  intro box good bad
  let bad1 := good.filter fun w =>
    ∃ d ∈ Finset.Ioo (w.1 - w.2.1) (w.1 + w.2.1), Nat.Prime d
  let bad2 := good.filter fun w =>
    ∃ d ∈ Finset.Ioo (2 * w.1 - w.2.2) (2 * w.1 + w.2.2), Nat.Prime d
  have hsub : bad ⊆ bad1 ∪ bad2 := by
    intro w hw
    rw [mem_filter] at hw
    rcases hw.2 with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hw.1, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw.1, h2⟩)
  have hcard : bad.card ≤ bad1.card + bad2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le bad1 bad2)
  have h1 := case1_bound C40 hC40_pos hC40 t H ht hH.1 hH.2
  have h2 := case2_bound C40 hC40_pos hC40 t H ht hH.1 hH.2
  have hreal : ((t ^ 5 * bad.card : ℕ) : ℝ) ≤ ((C * 2 ^ t * H ^ 3 : ℕ) : ℝ) := by
    push_cast
    calc
      (t : ℝ) ^ 5 * (bad.card : ℝ)
        ≤ (t : ℝ) ^ 5 * ((bad1.card : ℝ) + (bad2.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      _ = (t : ℝ) ^ 5 * (bad1.card : ℝ) + (t : ℝ) ^ 5 * (bad2.card : ℝ) := by ring
      _ ≤ (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40)) *
            ((2 ^ t : ℕ) : ℝ) * ((H : ℝ) ^ 3) +
          (((56 : ℝ) ^ 5 + 1) * (invPhiRatio 30) ^ 5 * (96 * C40)) *
            ((2 ^ t : ℕ) : ℝ) * ((H : ℝ) ^ 3) := add_le_add h1 h2
      _ = K * ((2 : ℝ) ^ t) * ((H : ℝ) ^ 3) := by dsimp only [K]; push_cast; ring
      _ ≤ (C : ℝ) * ((2 : ℝ) ^ t) * ((H : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
  exact_mod_cast hreal

end
end MainAssembly

end OMA.A167918H2

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R3.H2 :=
  OMA.A167918H2.target_H2
