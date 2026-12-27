import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

private instance (n : ℕ) : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨by
  intro G
  have hEq : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl u v
      rfl
    · intro h
      ext u v
      exact h u v
  rw [hEq]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
    (SimpleGraph.measurable_iff_adj.mp measurable_id u v)
      (MeasurableSet.of_discrete (s := {b : Prop | b ↔ G.Adj u v}))⟩

noncomputable def centered {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if G.Adj i j then 1 else 0) - (p : ℝ)

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : Set.Icc (0 : ℝ) 1),
    let D := (n : ℝ) * (p : ℝ)
    1 ≤ D →
    (∫ G, ∑ i, ((G.degree i : ℝ) - D) ^ (2 * k)
      ∂SimpleGraph.binomialRandom (Fin n) p) ≤ C * n * D ^ k

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : Set.Icc (0 : ℝ) 1),
    let D := (n : ℝ) * (p : ℝ)
    1 ≤ D →
    (∫ G, Matrix.trace (centered p G ^ (2 * k))
      ∂SimpleGraph.binomialRandom (Fin n) p) ≤ C * n * D ^ k

private theorem center_hermitian {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (G : SimpleGraph (Fin n)) :
    (centered p G).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (centered p G)ᵀ = centered p G
  ext i j
  simp only [centered, Matrix.transpose_apply]
  rw [G.adj_comm]

private theorem trace_pow_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (m : ℕ) :
    Matrix.trace (A ^ m) = ∑ i, (hA.eigenvalues i) ^ m := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow]
  simp [RCLike.ofReal_real_eq_id]

private theorem spectral_of_trace {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (h : Matrix.trace (A ^ (2 * k)) ≤ (t ^ 2) ^ k) (z : Fin n → ℝ) :
    ∑ i, (A *ᵥ z) i ^ 2 ≤ t ^ 2 * ∑ j, z j ^ 2 := by
  have hEv (i : Fin n) : |hA.eigenvalues i| ≤ t := by
    have he : (hA.eigenvalues i) ^ (2 * k) ≤ (t ^ 2) ^ k := calc
      _ ≤ ∑ j, (hA.eigenvalues j) ^ (2 * k) :=
        Finset.single_le_sum (fun j _ => by rw [pow_mul]; positivity) (Finset.mem_univ i)
      _ ≤ _ := (trace_pow_real hA _).symm.trans_le h
    rw [pow_mul] at he
    have he' := le_of_pow_le_pow_left₀ hk.ne' (sq_nonneg t) he
    rw [← sq_abs (hA.eigenvalues i)] at he'
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht he'
  have hNorm : ‖A‖ ≤ t := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [pi_norm_le_iff_of_nonneg ht]
    intro i
    simpa [Real.norm_eq_abs] using hEv i
  have hmul := A.l2_opNorm_mulVec (WithLp.toLp 2 z)
  have hmul' := hmul.trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul' 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
  simpa using hsq

private theorem bad_prob {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (f : SimpleGraph (Fin n) → ℝ) (hf : ∀ G, 0 ≤ f G) (t : ℝ) (ht : 0 < t)
    (B : Set (SimpleGraph (Fin n))) (hB : B ⊆ {G | t ≤ f G}) :
    (SimpleGraph.binomialRandom (Fin n) p).real B ≤
      (∫ G, f G ∂SimpleGraph.binomialRandom (Fin n) p) / t := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hB) ht.le).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf) Integrable.of_finite t)

private theorem eventual_bound {κ : ℝ} {k : ℕ} (hexp : 0 < κ * k / 2 - 1)
    (B δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B * (n : ℝ) ^ (1 - κ * k / 2) < δ := by
  have hT : Tendsto (fun n : ℕ => B * (n : ℝ) ^ (1 - κ * k / 2)) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    have he : -(κ * (k : ℝ) / 2 - 1) = 1 - κ * k / 2 := by ring
    simpa only [Function.comp_def, he, mul_zero] using hr.const_mul B
  exact eventually_atTop.mp (hT.eventually (Iio_mem_nhds hδ))

private theorem exp_scale {n : ℕ} {κ : ℝ} (hn : 1 ≤ n)
    (p : Set.Icc (0 : ℝ) 1) (hp : (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ)) :
    (n : ℝ) ^ κ ≤ (n : ℝ) * (p : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn']
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn'.le

private def HTarget : Prop :=
  ∀ (κ δ : ℝ), 0 < κ → 0 < δ → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1, (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    let D := (n : ℝ) * (p : ℝ)
    1 - δ < (SimpleGraph.binomialRandom (Fin n) p).real
      {G | (∀ i, D / 2 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 2 * D) ∧
        ∀ z : Fin n → ℝ,
          (∑ i, (∑ j, ((if G.Adj i j then (1 : ℝ) else 0) - (p : ℝ)) * z j) ^ 2) ≤
            D ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2}

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → HTarget := by
  intro hDeg hTrace κ δ hκ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / κ)
  have hkr : (0 : ℝ) < k := (div_pos (by norm_num) hκ).trans hk
  have hkp : 0 < k := by exact_mod_cast hkr
  have hexp : 0 < κ * k / 2 - 1 := by
    have hh := (div_lt_iff₀ hκ).mp hk
    linarith [mul_comm (k : ℝ) κ]
  obtain ⟨C₁, hC₁, hm₁⟩ := hDeg k hkp
  obtain ⟨C₂, hC₂, hm₂⟩ := hTrace k hkp
  let B : ℝ := (C₁ + C₂) * 4 ^ k
  obtain ⟨N, hN⟩ := eventual_bound hexp B δ hδ
  refine ⟨max N 1, fun n hn p hp => ?_⟩
  have hnNat : 1 ≤ n := (le_max_right _ _).trans hn
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnReal
  let D := (n : ℝ) * (p : ℝ)
  have hpD : (n : ℝ) ^ κ ≤ D := exp_scale hnNat p hp
  have hD : 1 ≤ D := (Real.one_le_rpow hnReal hκ.le).trans hpD
  have hDp : 0 < D := zero_lt_one.trans_le hD
  let f₁ (G : SimpleGraph (Fin n)) := ∑ i, ((G.degree i : ℝ) - D) ^ (2 * k)
  let f₂ (G : SimpleGraph (Fin n)) := Matrix.trace (centered p G ^ (2 * k))
  let t := D ^ (3 / 4 : ℝ)
  let a := (t ^ 2) ^ k / (4 : ℝ) ^ k
  have htp : 0 < t := Real.rpow_pos_of_pos hDp _
  have hap : 0 < a := by dsimp [a]; positivity
  have hf₁ G : 0 ≤ f₁ G := by
    apply Finset.sum_nonneg
    intro i _
    rw [pow_mul]
    positivity
  have hf₂ G : 0 ≤ f₂ G := by
    dsimp [f₂]
    rw [trace_pow_real (center_hermitian p G)]
    apply Finset.sum_nonneg
    intro i _
    rw [pow_mul]
    positivity
  have htSq : t ^ 2 = D ^ (3 / 2 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDp.le]
    norm_num
  have ha₁ : a ≤ (D / 2) ^ (2 * k) := by
    dsimp [a]
    rw [htSq, pow_mul, div_pow, ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr
    have he : (3 / 2 : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hD he
  have ha₂ : a ≤ (t ^ 2) ^ k :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  let A : Set (SimpleGraph (Fin n)) :=
    {G | (∀ i, D / 2 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 2 * D) ∧
      ∀ z : Fin n → ℝ, (∑ i, (centered p G *ᵥ z) i ^ 2) ≤ D ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2}
  have hBad : Aᶜ ⊆ {G | a ≤ f₁ G + f₂ G} := by
    intro G hG
    change a ≤ f₁ G + f₂ G
    by_contra! h
    have ha' : f₁ G < a := by linarith [hf₂ G]
    have ha'' : f₂ G < a := by linarith [hf₁ G]
    apply hG
    constructor
    · intro i
      have hterm : ((G.degree i : ℝ) - D) ^ (2 * k) ≤ f₁ G :=
        Finset.single_le_sum (f := fun j => ((G.degree j : ℝ) - D) ^ (2 * k))
          (fun j _ => by rw [pow_mul]; positivity) (Finset.mem_univ i)
      have hlt := (hterm.trans_lt ha').trans_le ha₁
      rw [pow_mul, ← sq_abs ((G.degree i : ℝ) - D), ← pow_mul] at hlt
      have hle : |(G.degree i : ℝ) - D| ≤ D / 2 :=
        le_of_pow_le_pow_left₀ (by omega : 2 * k ≠ 0) (by positivity) hlt.le
      rw [abs_le] at hle
      constructor <;> linarith
    · intro z
      rw [← htSq]
      exact spectral_of_trace (center_hermitian p G) hkp htp.le (ha''.le.trans ha₂) z
  let μ := SimpleGraph.binomialRandom (Fin n) p
  have hm : μ.real Aᶜ ≤ ((C₁ + C₂) * n * D ^ k) / a := calc
    _ ≤ (∫ G, f₁ G + f₂ G ∂μ) / a :=
      bad_prob p (fun G => f₁ G + f₂ G) (fun G => add_nonneg (hf₁ G) (hf₂ G)) a hap _ hBad
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hap.le
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      have h₁ : (∫ G, f₁ G ∂μ) ≤ C₁ * n * D ^ k := hm₁ n p hD
      have h₂ : (∫ G, f₂ G ∂μ) ≤ C₂ * n * D ^ k := hm₂ n p hD
      nlinarith only [h₁, h₂]
  have hRatio : ((C₁ + C₂) * n * D ^ k) / a = B * ((n : ℝ) / D ^ ((k : ℝ) / 2)) := by
    have hpow : (t ^ 2) ^ k = D ^ k * D ^ ((k : ℝ) / 2) := by
      rw [htSq, ← Real.rpow_mul_natCast hDp.le, ← Real.rpow_natCast (n := k),
        ← Real.rpow_add hDp]
      congr 1
      ring
    dsimp only [a, B]
    rw [hpow]
    field_simp [hDp.ne']
  have hUniform : (n : ℝ) / D ^ ((k : ℝ) / 2) ≤ (n : ℝ) ^ (1 - κ * k / 2) := calc
    _ ≤ (n : ℝ) / ((n : ℝ) ^ κ) ^ ((k : ℝ) / 2) :=
      div_le_div_of_nonneg_left hnPos.le (by positivity)
        (Real.rpow_le_rpow (by positivity) hpD (by positivity))
    _ = _ := by
      rw [← Real.rpow_mul hnPos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hnPos]
      congr 1
      ring
  have hSmall : μ.real Aᶜ < δ := by
    rw [hRatio] at hm
    exact hm.trans_lt ((mul_le_mul_of_nonneg_left hUniform (by dsimp [B]; positivity)).trans_lt
      (hN n ((le_max_left _ _).trans hn)))
  have hCompl := measureReal_add_measureReal_compl (μ := μ) (s := A) MeasurableSet.of_discrete
  rw [probReal_univ] at hCompl
  change 1 - δ < μ.real A
  linarith

private noncomputable def edgeBit {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (e : Sym2 (Fin n)) :
    Measure Prop :=
  toNNReal p • Measure.dirac (¬ e.IsDiag) + toNNReal (σ p) • Measure.dirac False

private instance edgeBit_probability {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (e : Sym2 (Fin n)) :
    IsProbabilityMeasure (edgeBit p e) := ⟨by
  simp [edgeBit]⟩

private noncomputable def bitValue {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (e : Sym2 (Fin n))
    (b : Prop) : ℝ :=
  (if b ∧ ¬ e.IsDiag then 1 else 0) - (p : ℝ)

private noncomputable def centeredEdge {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  (if e ∈ G.edgeSet then 1 else 0) - (p : ℝ)

private theorem moment_formula {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (r : Sym2 (Fin n) → ℕ) :
    (∫ G, ∏ e : Sym2 (Fin n), centeredEdge p G e ^ r e
      ∂SimpleGraph.binomialRandom (Fin n) p) =
    ∏ e : Sym2 (Fin n),
      (∫ b, bitValue p e b ^ r e ∂edgeBit p e) := by
  classical
  let f : (Sym2 (Fin n) → Prop) → SimpleGraph (Fin n) :=
    fun b => SimpleGraph.fromEdgeSet {e | b e}
  have hSet : Measurable (fun b : Sym2 (Fin n) → Prop => {e | b e}) :=
    MeasurableEquiv.setOfPred.measurable
  have hmap : SimpleGraph.binomialRandom (Fin n) p =
      (Measure.pi (edgeBit p)).map f := by
    rw [SimpleGraph.binomialRandom_eq_map, setBernoulli_eq_map, Measure.infinitePi_eq_pi,
      Measure.map_map SimpleGraph.measurable_fromEdgeSet hSet]
    simp only [f, Function.comp_def, Set.mem_compl_iff, Sym2.mem_diagSet]
    rfl
  have hval (b : Sym2 (Fin n) → Prop) (e : Sym2 (Fin n)) :
      centeredEdge p (f b) e = bitValue p e (b e) := by
    simp [centeredEdge, bitValue, f, SimpleGraph.edgeSet_fromEdgeSet]
  rw [hmap, integral_map]
  · simp_rw [hval]
    exact integral_fintype_prod_eq_prod (fun e b => bitValue p e b ^ r e)
  · exact (SimpleGraph.measurable_fromEdgeSet.comp MeasurableEquiv.setOfPred.measurable).aemeasurable
  · exact AEStronglyMeasurable.of_discrete

private theorem moment_eval {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (e : Sym2 (Fin n)) (m : ℕ) :
    (∫ b, bitValue p e b ^ m ∂edgeBit p e) =
      if e.IsDiag then (-(p : ℝ)) ^ m
      else (p : ℝ) * (1 - (p : ℝ)) ^ m + (1 - (p : ℝ)) * (-(p : ℝ)) ^ m := by
  unfold edgeBit
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
  change (p : ℝ) * bitValue p e (¬ e.IsDiag) ^ m +
    (σ p : ℝ) * bitValue p e False ^ m = _
  rw [coe_symm_eq]
  by_cases h : e.IsDiag
  · simp [h, bitValue]
    ring
  · simp [h, bitValue]

private theorem moment_bound {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (e : Sym2 (Fin n)) (m : ℕ) :
    |∫ b, bitValue p e b ^ m ∂edgeBit p e| ≤
      if 0 < m ∧ ¬ e.IsDiag then (p : ℝ) else 1 := by
  rw [moment_eval]
  have hp := p.2.1
  have hp1 := p.2.2
  by_cases hd : e.IsDiag
  · simp only [hd, if_true, not_true_eq_false, and_false, if_false, abs_pow, abs_neg,
      abs_of_nonneg hp]
    exact pow_le_one₀ hp hp1
  · by_cases hm : 0 < m
    · by_cases hm1 : m = 1
      · subst m
        simp [hd]
        ring_nf
        simpa using hp
      have hm2 : 2 ≤ m := by omega
      simp only [hd, hm, not_false_eq_true, and_self, if_true, if_false]
      calc
        _ ≤ |(p : ℝ) * (1 - (p : ℝ)) ^ m| + |(1 - (p : ℝ)) * (-(p : ℝ)) ^ m| :=
          abs_add_le _ _
        _ = (p : ℝ) * (1 - (p : ℝ)) ^ m + (1 - (p : ℝ)) * (p : ℝ) ^ m := by
          simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp1)]
        _ ≤ (p : ℝ) * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) * (p : ℝ) ^ 2 := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (by linarith) hm2) hp)
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp1 hm2) (sub_nonneg.mpr hp1))
        _ ≤ _ := by
          have hsq := sq_nonneg (p : ℝ)
          linarith only [show (p : ℝ) * (1 - (p : ℝ)) ^ 2 +
            (1 - (p : ℝ)) * (p : ℝ) ^ 2 = (p : ℝ) - (p : ℝ) ^ 2 by ring, hsq]
    · have hz : m = 0 := by omega
      simp [hz, hd]

private def pat {m : ℕ} (star : Bool) (i : Fin m) : Fin (m + 1) :=
  if star then 0 else i.castSucc

private theorem connected_pattern {m : ℕ} (star : Bool)
    {V : Type*} (G : SimpleGraph V) (v : Fin (m + 1) → V) (hv : Function.Surjective v)
    (hr : ∀ i : Fin m, G.Reachable (v (pat star i)) (v i.succ)) : G.Connected := by
  have h : ∀ j : Fin (m + 1), G.Reachable (v 0) (v j) := by
    cases star
    · intro j
      refine Fin.inductionOn j (SimpleGraph.Reachable.refl _) ?_
      intro i hi
      exact hi.trans (hr i)
    · intro j
      refine Fin.cases (SimpleGraph.Reachable.refl _) (fun i => hr i) j
  let _ : Nonempty V := ⟨v 0⟩
  refine ⟨?_⟩
  intro u w
  obtain ⟨i, rfl⟩ := hv u
  obtain ⟨j, rfl⟩ := hv w
  exact (h i).symm.trans (h j)

private def wordEdges {m n : ℕ} (star : Bool) (w : Fin (m + 1) → Fin n) :
    Fin m → Sym2 (Fin n) :=
  fun i => s(w (pat star i), w i.succ)

private noncomputable def multiplicity {m n : ℕ} (e : Fin m → Sym2 (Fin n))
    (x : Sym2 (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => e i = x)).card

private noncomputable def usedEdges {m n : ℕ} (e : Fin m → Sym2 (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun x => 0 < multiplicity e x ∧ ¬ x.IsDiag)

private theorem pattern_support {m n : ℕ} (star : Bool) (w : Fin (m + 1) → Fin n) :
    (Finset.univ.image w).card ≤ (usedEdges (wordEdges star w)).card + 1 := by
  classical
  let T := Finset.univ.image w
  let v (i : Fin (m + 1)) : T := ⟨w i, by simp [T]⟩
  let e (i : Fin m) : Sym2 T := s(v (pat star i), v i.succ)
  let G : SimpleGraph T := SimpleGraph.fromEdgeSet (Set.range e)
  have hC : G.Connected := by
    apply connected_pattern star G v
    · intro u
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp u.property
      exact ⟨i, Subtype.ext hi⟩
    · intro i
      by_cases H : v (pat star i) = v i.succ
      · simpa only [H] using SimpleGraph.Reachable.refl (G := G) (v i.succ)
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj (Set.range e)).mpr ⟨⟨i, rfl⟩, H⟩)
  have hCard := hC.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hCard
  apply hCard.trans
  gcongr
  have hM : ∀ x ∈ G.edgeSet, Sym2.map (Subtype.val : T → Fin n) x ∈
      (usedEdges (wordEdges star w) : Set (Sym2 (Fin n))) := by
    intro x hx
    rw [show G.edgeSet = _ from SimpleGraph.edgeSet_fromEdgeSet _] at hx
    obtain ⟨⟨i, rfl⟩, hd⟩ := hx
    change wordEdges star w i ∈ usedEdges (wordEdges star w)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · simp only [Sym2.mem_diagSet, e, Sym2.mk_isDiag_iff] at hd
      intro hh
      exact hd (Subtype.ext (Sym2.mk_isDiag_iff.mp hh))
  have hb := Set.ncard_le_ncard_of_injOn _ hM (Sym2.map.injective Subtype.val_injective).injOn
  simpa using hb

private theorem matrix_pow_word {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (i j : Fin n) :
    (A ^ m) i j = ∑ w : Fin m → Fin n,
      if (Fin.cons (α := fun _ => Fin n) i w) (Fin.last m) = j then
        ∏ x : Fin m, A ((Fin.cons (α := fun _ => Fin n) i w) x.castSucc) ((Fin.cons (α := fun _ => Fin n) i w) x.succ)
      else 0 := by
  induction m generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    let equiv := Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)
    rw [← equiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro tail _
    simp only [equiv, Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.succ_last,
      Fin.cons_succ, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
      Fin.castSucc_succ]
    split_ifs <;> simp_all

private theorem matrix_trace_word {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix.trace (A ^ m) = ∑ w : Fin (m + 1) → Fin n,
      if w (Fin.last m) = w 0 then ∏ x : Fin m, A (w x.castSucc) (w x.succ) else 0 := by
  let eqv := Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.diag, matrix_pow_word, eqv, Fin.consEquiv]

private theorem count_words {l n d : ℕ} (hn : 0 < n) (hd : d ≤ l)
    (S : Finset (Fin l → Fin n))
    (hS : ∀ w ∈ S, (Finset.univ.image w).card ≤ d) :
    S.card ≤ l ^ l * n ^ d := by
  classical
  let E (w : S) := (Finset.univ.image w.1).equivFin
  let encode (w : S) : (Fin l → Fin d) × (Fin d → Fin n) :=
    (fun i => Fin.castLE (hS w.1 w.2) (E w ⟨w.1 i, by simp⟩),
      fun j => if h : j.val < (Finset.univ.image w.1).card then
        (E w).symm ⟨j.val, h⟩ else ⟨0, hn⟩)
  have hrecon (w : S) (i : Fin l) : (encode w).2 ((encode w).1 i) = w.1 i := by
    simp only [encode, Fin.val_castLE]
    rw [dif_pos (E w ⟨w.1 i, by simp⟩).isLt]
    exact congrArg Subtype.val ((E w).symm_apply_apply _)
  have hInj : Function.Injective encode := by
    intro w u h
    apply Subtype.ext
    funext i
    rw [← hrecon w i, ← hrecon u i, h]
  have hc := Fintype.card_le_of_injective encode hInj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _))

private theorem card_used_le {k n : ℕ} (edges : Fin (2 * k) → Sym2 (Fin n))
    (h : ∀ x ∈ usedEdges edges, multiplicity edges x ≠ 1) :
    (usedEdges edges).card ≤ k := by
  have hm : ∀ x ∈ usedEdges edges, 2 ≤ multiplicity edges x := by
    intro x hx
    have hp := (Finset.mem_filter.mp hx).2.1
    have hn := h x hx
    omega
  have hbound : (usedEdges edges).card * 2 ≤ ∑ x ∈ usedEdges edges, multiplicity edges x := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hm
  have hF : ∑ x : Sym2 (Fin n), multiplicity edges x = 2 * k := by
    dsimp only [multiplicity]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hall : ∑ x ∈ usedEdges edges, multiplicity edges x ≤ 2 * k :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq hF
  omega

private theorem word_sum_bound {l k n : ℕ} (hn : 0 < n) (p : Set.Icc (0 : ℝ) 1)
    (hD : 1 ≤ (n : ℝ) * (p : ℝ))
    (E : (Fin l → Fin n) → Finset (Sym2 (Fin n))) (f : (Fin l → Fin n) → ℝ)
    (S : Finset (Fin l → Fin n))
    (hz : ∀ w, w ∉ S → f w = 0)
    (hm : ∀ w ∈ S, (E w).card ≤ k ∧ (Finset.univ.image w).card ≤ (E w).card + 1)
    (hf : ∀ w ∈ S, f w ≤ (p : ℝ) ^ (E w).card) :
    ∑ w, f w ≤ ((k + 1 : ℕ) : ℝ) * (l : ℝ) ^ l * n * ((n : ℝ) * (p : ℝ)) ^ k := by
  classical
  have hsum : ∑ w, f w = ∑ w ∈ S, f w :=
    (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hz w hw).symm
  rw [hsum]
  calc
    _ ≤ ∑ w ∈ S, (p : ℝ) ^ (E w).card := Finset.sum_le_sum hf
    _ = ∑ e ∈ Finset.range (k + 1),
        ∑ w ∈ S.filter (fun w => (E w).card = e), (p : ℝ) ^ e := by
      apply (Finset.sum_fiberwise_of_maps_to' (g := fun w => (E w).card) _ _).symm
      intro w hw
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm w hw).1)
    _ ≤ ∑ _e ∈ Finset.range (k + 1),
        (l : ℝ) ^ l * n * ((n : ℝ) * (p : ℝ)) ^ k := by
      apply Finset.sum_le_sum
      intro e he
      let T := S.filter (fun w => (E w).card = e)
      change ∑ w ∈ T, (p : ℝ) ^ e ≤ _
      have hc : T.card ≤ l ^ l * n ^ (e + 1) := by
        have hc' := count_words hn (min_le_left l (e + 1)) T (by
          intro w hw
          obtain ⟨hwS, hwE⟩ := Finset.mem_filter.mp hw
          exact le_min (by simpa using Finset.card_image_le (f := w) (s := Finset.univ))
            (hwE ▸ (hm w hwS).2))
        have hn1 : 1 ≤ n := hn
        exact hc'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (min_le_right _ _)))
      have hcR : (T.card : ℝ) ≤ (l : ℝ) ^ l * (n : ℝ) ^ (e + 1) := by exact_mod_cast hc
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (l : ℝ) ^ l * (n : ℝ) ^ (e + 1) * (p : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right hcR (pow_nonneg p.2.1 _)
        _ = (l : ℝ) ^ l * n * ((n : ℝ) * (p : ℝ)) ^ e := by
          rw [pow_succ, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hD (Nat.le_of_lt_succ (Finset.mem_range.mp he)))
          (by positivity)
    _ = _ := by simp [mul_assoc]

private theorem edge_product_formula {m n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (e : Fin m → Sym2 (Fin n)) :
    (∫ G, ∏ i, centeredEdge p G (e i) ∂SimpleGraph.binomialRandom (Fin n) p) =
      ∏ x : Sym2 (Fin n), (∫ b, bitValue p x b ^ multiplicity e x ∂edgeBit p x) := by
  have hprod (G : SimpleGraph (Fin n)) :
      ∏ i, centeredEdge p G (e i) = ∏ x, centeredEdge p G x ^ multiplicity e x := by
    rw [← Finset.prod_fiberwise' Finset.univ e (centeredEdge p G)]
    simp [multiplicity]
  simp_rw [hprod]
  exact moment_formula p (multiplicity e)

private theorem edge_product_zero {m n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (e : Fin m → Sym2 (Fin n)) (x : Sym2 (Fin n))
    (hx : x ∈ usedEdges e) (hm : multiplicity e x = 1) :
    (∫ G, ∏ i, centeredEdge p G (e i) ∂SimpleGraph.binomialRandom (Fin n) p) = 0 := by
  rw [edge_product_formula]
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  rw [hm, moment_eval, if_neg (Finset.mem_filter.mp hx).2.2]
  ring

private theorem edge_product_bound {m n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (e : Fin m → Sym2 (Fin n)) :
    (∫ G, ∏ i, centeredEdge p G (e i) ∂SimpleGraph.binomialRandom (Fin n) p) ≤
      (p : ℝ) ^ (usedEdges e).card := by
  rw [edge_product_formula]
  apply le_trans (le_abs_self _)
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ x : Sym2 (Fin n), if 0 < multiplicity e x ∧ ¬ x.IsDiag then (p : ℝ) else 1 :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun x _ =>
        moment_bound p x (multiplicity e x)
    _ = _ := by rw [← Finset.prod_filter]; simp [usedEdges]

private theorem pattern_moment {k n : ℕ} (star : Bool) (p : Set.Icc (0 : ℝ) 1)
    (hD : 1 ≤ (n : ℝ) * (p : ℝ)) (Q : (Fin (2 * k + 1) → Fin n) → Prop) :
    (∫ G, ∑ w : Fin (2 * k + 1) → Fin n,
      if Q w then ∏ i, centeredEdge p G (wordEdges star w i) else 0
      ∂SimpleGraph.binomialRandom (Fin n) p)
      ≤ ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1) * n *
        ((n : ℝ) * (p : ℝ)) ^ k := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let E (w : Fin (2 * k + 1) → Fin n) := usedEdges (wordEdges star w)
  let S := Finset.univ.filter (fun w => Q w ∧ ∀ x ∈ E w, multiplicity (wordEdges star w) x ≠ 1)
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    norm_num [hz] at hD
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply word_sum_bound hn p hD E _ S
  · intro w hw
    by_cases hq : Q w
    · obtain ⟨x, hx, hm⟩ : ∃ x ∈ E w, multiplicity (wordEdges star w) x = 1 := by
        simpa [S, hq] using hw
      simp only [hq, if_true]
      exact edge_product_zero p _ x hx hm
    · simp [hq]
  · intro w hw
    exact ⟨card_used_le _ (Finset.mem_filter.mp hw).2.2, pattern_support star w⟩
  · intro w hw
    simp only [(Finset.mem_filter.mp hw).2.1, if_true]
    exact edge_product_bound p _

private theorem center_degree {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (G : SimpleGraph (Fin n))
    (i : Fin n) : ∑ j, centered p G i j = (G.degree i : ℝ) - (n : ℝ) * (p : ℝ) := by
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
  rw [← G.card_neighborFinset_eq_degree i, G.neighborFinset_eq_filter]

private theorem degree_word {n m : ℕ} (p : Set.Icc (0 : ℝ) 1) (G : SimpleGraph (Fin n)) :
    (∑ i, ((G.degree i : ℝ) - (n : ℝ) * (p : ℝ)) ^ m) =
      ∑ w : Fin (m + 1) → Fin n, ∏ x, centeredEdge p G (wordEdges true w x) := by
  let eqv := Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  simp_rw [← center_degree p G, Fintype.sum_pow]
  simp [eqv, Fin.consEquiv, wordEdges, pat, centered, centeredEdge, SimpleGraph.mem_edgeSet]

private theorem degree_moments : H1 := by
  intro k hk
  refine ⟨((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1), by positivity, ?_⟩
  intro n p
  dsimp only
  intro hD
  simp_rw [degree_word]
  simpa using pattern_moment true p hD (fun _ => True)

private theorem trace_moments : H2 := by
  intro k hk
  refine ⟨((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ (2 * k + 1), by positivity, ?_⟩
  intro n p
  dsimp only
  intro hD
  simp_rw [matrix_trace_word]
  simpa only [wordEdges, pat, Bool.false_eq_true, if_false, centeredEdge,
    SimpleGraph.mem_edgeSet, centered] using
    pattern_moment false p hD (fun w => w (Fin.last (2 * k)) = w 0)

theorem full : HTarget :=
  main degree_moments trace_moments

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2.full
