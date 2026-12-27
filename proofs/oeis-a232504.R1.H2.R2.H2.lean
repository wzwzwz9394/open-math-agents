import OMAReductions.R_oeis_a232504_R1_H2_R2

-- Step oeis-a232504.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a232504.R1.H2.R2
-- Credit: @chrisneeley

namespace OMA.Proof_oeis_a232504_R1_H2_R2_H2

private lemma partition_card_mono_succ (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ Fintype.card (Nat.Partition (n + 1)) := by
  refine Fintype.card_le_of_injective
    (fun P : Nat.Partition n =>
      ⟨1 ::ₘ P.parts,
        fun {i} hi => by
          rcases Multiset.mem_cons.mp hi with rfl | h
          · exact Nat.one_pos
          · exact P.parts_pos h,
        by simp [P.parts_sum, add_comm]⟩)
    (fun P₁ P₂ h => by
      have hparts : (1 ::ₘ P₁.parts) = (1 ::ₘ P₂.parts) := congrArg Nat.Partition.parts h
      exact Nat.Partition.ext (Multiset.cons_inj_right 1 |>.mp hparts))

private lemma partition_card_mono : Monotone (fun n => Fintype.card (Nat.Partition n)) :=
  monotone_nat_of_le_succ partition_card_mono_succ

private lemma distincts_card_le_partition_card (m : ℕ) :
    (Nat.Partition.distincts m).card ≤ Fintype.card (Nat.Partition m) :=
  Finset.card_le_univ _

private lemma card_partitions_count_ge_le (n d m : ℕ) (hm : d * m ≤ n) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun P => m ≤ P.parts.count d)).card ≤
      Fintype.card (Nat.Partition (n - d * m)) := by
  have hle : ∀ P : Nat.Partition n, m ≤ P.parts.count d → Multiset.replicate m d ≤ P.parts := by
    intro P hP
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a = d
    · subst ha; simpa using hP
    · simp [Multiset.count_replicate, Ne.symm ha]
  let f : {P : Nat.Partition n // P ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun P => m ≤ P.parts.count d)} →
      Nat.Partition (n - d * m) := fun P =>
    have hP : m ≤ P.1.parts.count d := (Finset.mem_filter.mp P.2).2
    have hrep : Multiset.replicate m d ≤ P.1.parts := hle P.1 hP
    { parts := P.1.parts - Multiset.replicate m d
      parts_pos := fun {i} hi => P.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      parts_sum := by
        have hadd : (P.1.parts - Multiset.replicate m d) + Multiset.replicate m d = P.1.parts :=
          tsub_add_cancel_of_le hrep
        have hsum : (P.1.parts - Multiset.replicate m d).sum + (Multiset.replicate m d).sum = n := by
          rw [← Multiset.sum_add, hadd, P.1.parts_sum]
        have hrep_sum : (Multiset.replicate m d).sum = d * m := by
          simp [mul_comm]
        omega }
  have hf : Function.Injective f := by
    intro P₁ P₂ h
    have hP₁ : Multiset.replicate m d ≤ P₁.1.parts := hle P₁.1 (Finset.mem_filter.mp P₁.2).2
    have hP₂ : Multiset.replicate m d ≤ P₂.1.parts := hle P₂.1 (Finset.mem_filter.mp P₂.2).2
    have hsub : P₁.1.parts - Multiset.replicate m d = P₂.1.parts - Multiset.replicate m d :=
      congrArg Nat.Partition.parts h
    have heq : P₁.1.parts = P₂.1.parts := by
      rw [← tsub_add_cancel_of_le hP₁, ← tsub_add_cancel_of_le hP₂, hsub]
    exact Subtype.ext (Nat.Partition.ext heq)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hcard
  exact hcard

private lemma partition_parts_sum_eq (n : ℕ) (P : Nat.Partition n) :
    n = ∑ d ∈ Finset.Icc 1 n, d * P.parts.count d := by
  have hsub : P.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro d hd
    have hmem : d ∈ P.parts := Multiset.mem_toFinset.mp hd
    refine Finset.mem_Icc.mpr ⟨P.parts_pos hmem, ?_⟩
    have hle := Multiset.le_sum_of_mem hmem
    have hsum := P.parts_sum
    omega
  calc
    n = P.parts.sum := P.parts_sum.symm
    _ = (∑ d ∈ P.parts.toFinset, P.parts.count d • ({d} : Multiset ℕ)).sum := by
      rw [Multiset.toFinset_sum_count_nsmul_eq]
    _ = ∑ d ∈ P.parts.toFinset, P.parts.count d • d := by
      induction P.parts.toFinset using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Multiset.sum_add, ih]
          simp [Multiset.sum_nsmul, smul_eq_mul]
    _ = ∑ d ∈ P.parts.toFinset, d * P.parts.count d := by
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [smul_eq_mul, mul_comm]
    _ = ∑ d ∈ Finset.Icc 1 n, d * P.parts.count d := by
      refine Finset.sum_subset hsub fun d _ hd => ?_
      have h0 : P.parts.count d = 0 := Multiset.count_eq_zero.mpr (by simpa using hd)
      simp [h0]

private lemma count_eq_sum_Icc (c k : ℕ) (hck : c ≤ k) :
    c = ∑ m ∈ Finset.Icc 1 k, if m ≤ c then 1 else 0 := by
  have hfilter : (Finset.Icc 1 k).filter (fun m => m ≤ c) = Finset.Icc 1 c := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_boole, hfilter, Nat.card_Icc]
  simp

private lemma mul_partition_card_le (n : ℕ) :
    n * Fintype.card (Nat.Partition n) ≤
      ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
        d * Fintype.card (Nat.Partition (n - d * m)) := by
  have h1 : n * Fintype.card (Nat.Partition n) =
      ∑ d ∈ Finset.Icc 1 n, d * ∑ P : Nat.Partition n, P.parts.count d := by
    calc
      n * Fintype.card (Nat.Partition n)
          = ∑ _P : Nat.Partition n, n := by simp [mul_comm]
      _ = ∑ P : Nat.Partition n, ∑ d ∈ Finset.Icc 1 n, d * P.parts.count d := by
            refine Finset.sum_congr rfl fun P _ => partition_parts_sum_eq n P
      _ = ∑ d ∈ Finset.Icc 1 n, ∑ P : Nat.Partition n, d * P.parts.count d := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 n, d * ∑ P : Nat.Partition n, P.parts.count d := by
            refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left d ?_
  have hcount : ∑ P : Nat.Partition n, P.parts.count d =
      ∑ m ∈ Finset.Icc 1 (n / d),
        ((Finset.univ : Finset (Nat.Partition n)).filter (fun P => m ≤ P.parts.count d)).card := by
    have hP_le : ∀ P : Nat.Partition n, P.parts.count d ≤ n / d := by
      intro P
      have hmul : d * P.parts.count d ≤ n := by
        have hmem : d ∈ Finset.Icc 1 n := hd
        have hle := Finset.single_le_sum (f := fun x => x * P.parts.count x)
          (fun _ _ => Nat.zero_le _) hmem
        rw [← partition_parts_sum_eq n P] at hle
        exact hle
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hmul)
    calc
      ∑ P : Nat.Partition n, P.parts.count d
          = ∑ P : Nat.Partition n, ∑ m ∈ Finset.Icc 1 (n / d),
              if m ≤ P.parts.count d then 1 else 0 := by
                refine Finset.sum_congr rfl fun P _ => count_eq_sum_Icc _ _ (hP_le P)
      _ = ∑ m ∈ Finset.Icc 1 (n / d), ∑ P : Nat.Partition n,
              if m ≤ P.parts.count d then 1 else 0 := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 (n / d),
              ((Finset.univ : Finset (Nat.Partition n)).filter (fun P => m ≤ P.parts.count d)).card := by
                refine Finset.sum_congr rfl fun m _ => ?_
                simp [Finset.sum_boole]
  rw [hcount]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_le : d * m ≤ n := by
    have hle := (Finset.mem_Icc.mp hm).2
    have := Nat.mul_le_mul_left d hle
    exact le_trans this (Nat.mul_div_le n d)
  exact card_partitions_count_ge_le n d m hm_le

private lemma exp_add_exp_neg_sub_two_ge_sq (y : ℝ) (hy : 0 ≤ y) :
    y ^ 2 ≤ Real.exp y + Real.exp (-y) - 2 := by
  let g : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
  let f : ℝ → ℝ := fun t => Real.exp t + Real.exp (-t) - 2 - t ^ 2
  have hg_deriv : ∀ t, HasDerivAt g (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun x => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hsub := (h1.sub h2).sub h3
    have hring : Real.exp t - -Real.exp (-t) - 2 = Real.exp t + Real.exp (-t) - 2 := by ring
    rwa [hring] at hsub
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t => (hg_deriv t).differentiableAt) ?_
    intro t
    rw [(hg_deriv t).deriv]
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hinv : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    rw [hinv]
    have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ (Real.exp t - 1) ^ 2 / Real.exp t := div_nonneg hsq hpos.le
    have heq : Real.exp t + (Real.exp t)⁻¹ - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
      field_simp [hpos.ne']
      ring
    linarith
  have hf_deriv : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun x : ℝ => (2 : ℝ)) 0 t := hasDerivAt_const t 2
    have h4 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hsub := ((h1.add h2).sub h3).sub h4
    have hring : Real.exp t + -Real.exp (-t) - 0 - 2 * t = g t := by dsimp [g]; ring
    rwa [hring] at hsub
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hf_deriv t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
    have hg0 : g 0 = 0 := by simp [g]
    linarith [hg_mono ht0]
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hfy : f 0 ≤ f y := hf_mono (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp [f] at hfy
  linarith

private lemma sum_geom_Icc (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ d ∈ Finset.Icc 1 n, r ^ d) = r - r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    linarith [ih, show (1 - r) * r ^ (k + 1) = r ^ (k + 1) - r ^ (k + 2) by ring]

private lemma sum_arith_geom_Icc (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d) =
      (∑ d ∈ Finset.Icc 1 n, r ^ d) - (n : ℝ) * r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    push_cast
    linarith [ih, show (1 - r) * (((k : ℝ) + 1) * r ^ (k + 1)) =
      ((k : ℝ) + 1) * r ^ (k + 1) - ((k : ℝ) + 1) * r ^ (k + 2) by ring]

private lemma sum_d_mul_exp_neg_le (y : ℝ) (hy : 0 < y) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * Real.exp (-(d : ℝ) * y) ≤ 1 / y ^ 2 := by
  set r := Real.exp (-y)
  have hr_pos : 0 < r := Real.exp_pos (-y)
  have hr_lt : r < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  have hterm : ∀ d ∈ Finset.Icc 1 n, (d : ℝ) * Real.exp (-(d : ℝ) * y) = (d : ℝ) * r ^ d := by
    intro d _
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  have h1 := sum_arith_geom_Icc r n
  have h2 := sum_geom_Icc r n
  have hpow_nonneg : 0 ≤ r ^ (n + 1) := pow_nonneg hr_pos.le _
  have hbound : (1 - r) ^ 2 * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d) ≤ r := by
    have hmul : (1 - r) ^ 2 * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d) =
        (r - r ^ (n + 1)) - (1 - r) * ((n : ℝ) * r ^ (n + 1)) := by
      calc
        (1 - r) ^ 2 * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d)
            = (1 - r) * ((1 - r) * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d)) := by ring
        _ = (1 - r) * ((∑ d ∈ Finset.Icc 1 n, r ^ d) - (n : ℝ) * r ^ (n + 1)) := by rw [h1]
        _ = (1 - r) * (∑ d ∈ Finset.Icc 1 n, r ^ d) - (1 - r) * ((n : ℝ) * r ^ (n + 1)) := by ring
        _ = (r - r ^ (n + 1)) - (1 - r) * ((n : ℝ) * r ^ (n + 1)) := by rw [h2]
    have hnonneg : 0 ≤ (1 - r) * ((n : ℝ) * r ^ (n + 1)) := by positivity
    linarith
  have hden : (1 - r) ^ 2 / r = Real.exp y + Real.exp (-y) - 2 := by
    have hinv : r⁻¹ = Real.exp y := by simp [r, Real.exp_neg]
    field_simp [hr_pos.ne']
    have hmul1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    dsimp [r]
    nlinarith [hmul1]
  have hsq_le : y ^ 2 ≤ (1 - r) ^ 2 / r := by
    rw [hden]
    exact exp_add_exp_neg_sub_two_ge_sq y hy.le
  have hsq_mul : y ^ 2 * r ≤ (1 - r) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsq_le hr_pos.le
    rwa [div_mul_cancel₀ _ hr_pos.ne'] at this
  have hS_nonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d := by
    refine Finset.sum_nonneg fun d _ => by positivity
  have hfinal : y ^ 2 * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d) ≤ 1 := by
    have hstep := mul_le_mul_of_nonneg_right hsq_mul hS_nonneg
    have hstep2 : y ^ 2 * r * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d) ≤ r := by
      calc
        y ^ 2 * r * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d)
            ≤ (1 - r) ^ 2 * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * r ^ d) := hstep
        _ ≤ r := hbound
    nlinarith [hr_pos]
  rw [le_div_iff₀ (sq_pos_of_pos hy)]
  linarith

private lemma sum_inv_sq_Icc_le_two (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ k =>
    suffices h : ∑ m ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / ((k + 1 : ℕ) : ℝ) by
      have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    induction k with
    | zero => norm_num
    | succ j ih =>
      have hIcc : Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hj2 : (0 : ℝ) < (j + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hj1.ne' hj2.ne']
        rw [div_le_div_iff₀ (sq_pos_of_pos hj2) (mul_pos hj1 hj2)]
        push_cast
        nlinarith
      linarith

private lemma sqrt_sub_le (n t : ℝ) (hn : 0 < n) (ht0 : 0 ≤ t) (htn : t ≤ n) :
    Real.sqrt (n - t) ≤ Real.sqrt n - t / (2 * Real.sqrt n) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsa : 0 ≤ Real.sqrt (n - t) := Real.sqrt_nonneg _
  have hle : Real.sqrt (n - t) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hsq1 : Real.sqrt (n - t) ^ 2 = n - t := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  nlinarith

private lemma partition_card_le_exp (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℝ) ≤ Real.exp ((29 / 10 : ℝ) * Real.sqrt n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · set C : ℝ := 29 / 10
      have hC_pos : 0 < C := by norm_num [C]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hrec : ((n * Fintype.card (Nat.Partition n) : ℕ) : ℝ) ≤
          ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
            (d : ℝ) * (Fintype.card (Nat.Partition (n - d * m)) : ℝ) := by
        exact_mod_cast mul_partition_card_le n
      rw [Nat.cast_mul] at hrec
      have hstep1 :
          ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
            (d : ℝ) * (Fintype.card (Nat.Partition (n - d * m)) : ℝ) ≤
          Real.exp (C * Real.sqrt n) *
            ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
              (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_le : d * m ≤ n := by
          have := Nat.mul_le_mul_left d (Finset.mem_Icc.mp hm).2
          exact le_trans this (Nat.mul_div_le n d)
        have hdm_pos : 0 < d * m := Nat.mul_pos (by omega) (by omega)
        have hlt : n - d * m < n := Nat.sub_lt hn hdm_pos
        have hih := ih (n - d * m) hlt
        have hsqrt : Real.sqrt ((n - d * m : ℕ) : ℝ) ≤
            Real.sqrt n - ((d * m : ℕ) : ℝ) / (2 * Real.sqrt n) := by
          rw [Nat.cast_sub hm_le]
          exact sqrt_sub_le (n : ℝ) ((d * m : ℕ) : ℝ) hn_pos (Nat.cast_nonneg _)
            (by exact_mod_cast hm_le)
        have hexp : Real.exp (C * Real.sqrt ((n - d * m : ℕ) : ℝ)) ≤
            Real.exp (C * Real.sqrt n) *
              Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hsqrt hC_pos.le
          have halg : C * (Real.sqrt n - ((d * m : ℕ) : ℝ) / (2 * Real.sqrt n)) =
              C * Real.sqrt n + -(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n)) := by
            push_cast; ring
          linarith
        have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        calc
          (d : ℝ) * (Fintype.card (Nat.Partition (n - d * m)) : ℝ)
              ≤ (d : ℝ) * Real.exp (C * Real.sqrt ((n - d * m : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hih hd_nonneg
          _ ≤ (d : ℝ) * (Real.exp (C * Real.sqrt n) *
                Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n)))) :=
                mul_le_mul_of_nonneg_left hexp hd_nonneg
          _ = Real.exp (C * Real.sqrt n) *
                ((d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n)))) := by ring
      have hstep2 :
          ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
            (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) ≤
          ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
            (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) := by
        calc
          ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
              (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n)))
              ≤ ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
                  (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) := by
                refine Finset.sum_le_sum fun d _ => ?_
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_right (Nat.div_le_self n d)) ?_
                intro m _ _
                positivity
          _ = ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
                (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) :=
              Finset.sum_comm
      have hstep3 :
          ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
            (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) ≤
          (4 * (n : ℝ) / C ^ 2) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        have hy_pos : 0 < C * (m : ℝ) / (2 * Real.sqrt n) := by positivity
        have hle := sum_d_mul_exp_neg_le (C * (m : ℝ) / (2 * Real.sqrt n)) hy_pos n
        have halg : 1 / (C * (m : ℝ) / (2 * Real.sqrt n)) ^ 2 =
            4 * (n : ℝ) / C ^ 2 * (1 / (m : ℝ) ^ 2) := by
          have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          field_simp [hC_pos.ne', hm_pos.ne', hsn_pos.ne']
          linarith [hsq]
        linarith
      have hstep4 :
          (4 * (n : ℝ) / C ^ 2) * ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hsum2 := sum_inv_sq_Icc_le_two n
        have hcoef : 0 ≤ 4 * (n : ℝ) / C ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsum2 hcoef
        have h8 : (4 * (n : ℝ) / C ^ 2) * 2 ≤ (n : ℝ) := by
          have hC2 : C ^ 2 = 841 / 100 := by norm_num [C]
          rw [hC2]
          linarith
        linarith
      have hfinal : (n : ℝ) * (Fintype.card (Nat.Partition n) : ℝ) ≤
          Real.exp (C * Real.sqrt n) * (n : ℝ) := by
        have hexp_pos : 0 ≤ Real.exp (C * Real.sqrt n) := (Real.exp_pos _).le
        calc
          (n : ℝ) * (Fintype.card (Nat.Partition n) : ℝ)
              ≤ Real.exp (C * Real.sqrt n) *
                  ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d),
                    (d : ℝ) * Real.exp (-(d : ℝ) * (C * (m : ℝ) / (2 * Real.sqrt n))) :=
                le_trans hrec hstep1
          _ ≤ Real.exp (C * Real.sqrt n) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left (le_trans hstep2 (le_trans hstep3 hstep4)) hexp_pos
      nlinarith

end OMA.Proof_oeis_a232504_R1_H2_R2_H2

open OMA.Proof_oeis_a232504_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a232504_R1_H2_R2.H2 := by
  intro n hn xfn k hk
  have hk_le : k ≤ n := le_of_lt (Finset.mem_Ico.mp hk).2
  have hnk_le : n - k ≤ n := Nat.sub_le n k
  have hx_le : xfn k ≤ 2 * Fintype.card (Nat.Partition n) := by
    have h1 : Fintype.card (Nat.Partition k) ≤ Fintype.card (Nat.Partition n) :=
      partition_card_mono hk_le
    have h2 : (Nat.Partition.distincts (n - k)).card ≤ Fintype.card (Nat.Partition n) :=
      le_trans (distincts_card_le_partition_card (n - k)) (partition_card_mono hnk_le)
    dsimp [xfn]
    omega
  by_cases hx0 : xfn k = 0
  · rw [hx0, Nat.cast_zero, Real.log_zero]
    positivity
  · have hx_pos : (0 : ℝ) < (xfn k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
    rw [Real.log_le_iff_le_exp hx_pos]
    have hx_real : (xfn k : ℝ) ≤ 2 * (Fintype.card (Nat.Partition n) : ℝ) := by
      exact_mod_cast hx_le
    have hp := partition_card_le_exp n
    have hsqrt30 : (30 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
      have : (1000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2le : (2 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Real.sqrt n) := by
      have h1 := Real.add_one_le_exp ((1 / 10 : ℝ) * Real.sqrt n)
      linarith
    have hcomb : (2 : ℝ) * Real.exp ((29 / 10 : ℝ) * Real.sqrt n) ≤
        Real.exp (3 * Real.sqrt n) := by
      calc
        (2 : ℝ) * Real.exp ((29 / 10 : ℝ) * Real.sqrt n)
            ≤ Real.exp ((1 / 10 : ℝ) * Real.sqrt n) * Real.exp ((29 / 10 : ℝ) * Real.sqrt n) :=
              mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
        _ = Real.exp ((1 / 10 : ℝ) * Real.sqrt n + (29 / 10 : ℝ) * Real.sqrt n) :=
              (Real.exp_add _ _).symm
        _ = Real.exp (3 * Real.sqrt n) := by congr 1; ring
    linarith
