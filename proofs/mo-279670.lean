import OMAStatements.S_mo_279670
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

open MeasureTheory Set

namespace OMAH

lemma ae_linIndep (N : ℕ) : ∀ k, k ≤ N → ∀ᵐ v : Fin k → (Fin N → ℝ), LinearIndependent ℝ v := by
  intro k
  induction k with
  | zero => intro _; exact Filter.Eventually.of_forall (fun v => linearIndependent_empty_type)
  | succ k ih =>
    intro hk
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Fin N → ℝ) 0
    set S : Set ((Fin N → ℝ) × (Fin k → Fin N → ℝ)) :=
      {z | LinearIndependent ℝ (Fin.cons z.1 z.2 : Fin (k+1) → Fin N → ℝ)} with hSdef
    have hS : MeasurableSet S := by
      refine (isOpen_setOfPred_linearIndependent.preimage ?_).measurableSet
      exact continuous_pi (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_fst
        · simp only [Fin.cons_succ]; fun_prop)
    have hae : ∀ᵐ z ∂((volume : Measure (Fin N → ℝ)).prod (volume : Measure (Fin k → Fin N → ℝ))), z ∈ S := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hS]
      rw [Measure.ae_ae_comm (p := fun x w => (x, w) ∈ S) hS]
      filter_upwards [ih (by omega)] with w hw
      have hne : Submodule.span ℝ (range w) ≠ ⊤ := by
        intro h
        have := finrank_le_of_span_eq_top h
        simp at this
        omega
      have h0 := Measure.addHaar_submodule (volume : Measure (Fin N → ℝ)) _ hne
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
      exact linearIndependent_finCons.mpr ⟨hw, hx⟩
    have := hmp.quasiMeasurePreserving.tendsto_ae.eventually hae
    filter_upwards [this] with v hv
    simp only [hSdef, mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply] at hv
    convert hv using 1
    ext i : 1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

lemma aff_of_lin {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ} (x : E) (q : Fin k → E)
    (h : LinearIndependent ℝ (fun i => q i - x)) : AffineIndependent ℝ (Fin.cons x q : Fin (k+1) → E) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin (k+1))]
  let e : Fin k ≃ {i : Fin (k+1) // i ≠ 0} := Equiv.ofBijective
    (fun j => ⟨j.succ, Fin.succ_ne_zero j⟩) ⟨fun a b hab => by simpa using hab,
      fun ⟨i, hi⟩ => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        exact ⟨j, rfl⟩⟩
  have heq : (fun i : {y : Fin (k+1) // y ≠ 0} =>
      (Fin.cons x q : Fin (k+1) → E) i -ᵥ (Fin.cons x q : Fin (k+1) → E) 0) ∘ e
      = fun i => q i - x := by
    funext j
    show (Fin.cons x q : Fin (k+1) → E) j.succ -ᵥ (Fin.cons x q : Fin (k+1) → E) 0 = q j - x
    simp [vsub_eq_sub]
  rw [← linearIndependent_equiv e, heq]; exact h

lemma ae_affIndep (N k : ℕ) (hk : k ≤ N) :
    ∀ᵐ p : Fin (k+1) → (Fin N → ℝ), AffineIndependent ℝ p := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Fin N → ℝ) 0
  set S : Set ((Fin N → ℝ) × (Fin k → Fin N → ℝ)) :=
    {z | AffineIndependent ℝ (Fin.cons z.1 z.2 : Fin (k+1) → Fin N → ℝ)} with hSdef
  have hS : MeasurableSet S := by
    refine (isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := Fin N → ℝ)
      (ι := Fin (k+1))).preimage ?_ |>.measurableSet
    exact continuous_pi (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_fst
      · simp only [Fin.cons_succ]; fun_prop)
  have hae : ∀ᵐ z ∂((volume : Measure (Fin N → ℝ)).prod (volume : Measure (Fin k → Fin N → ℝ))), z ∈ S := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hS]
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hmp2 := measurePreserving_sub_right (volume : Measure (Fin k → Fin N → ℝ)) (fun _ => x)
    filter_upwards [hmp2.quasiMeasurePreserving.tendsto_ae.eventually (ae_linIndep N k hk)] with q hq
    exact aff_of_lin x q hq
  have := hmp.quasiMeasurePreserving.tendsto_ae.eventually hae
  filter_upwards [this] with v hv
  simp only [hSdef, mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply] at hv
  convert hv using 1
  ext i : 1
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

lemma ae_main (N K : ℕ) (h2 : 2 ≤ K) (hK : K ≤ N+1) :
    ∀ᵐ p : Fin K → Fin N → ℝ, AffineIndependent ℝ
      (fun i => (WithLp.toLp 2 (p i) : OMA.S_mo_279670.Space N)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  filter_upwards [ae_affIndep N k (by omega)] with p hp
  exact hp.map' ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.toAffineMap)
    (WithLp.linearEquiv 2 ℝ _).symm.injective

lemma dense_main (N K : ℕ) (h2 : 2 ≤ K) (hK : K ≤ N+1) :
    Dense {p : Fin K → OMA.S_mo_279670.Space N | AffineIndependent ℝ p} := by
  have hd := Measure.dense_of_ae (μ := (volume : Measure (Fin K → Fin N → ℝ))) (ae_main N K h2 hK)
  let ψ : (Fin K → Fin N → ℝ) → (Fin K → OMA.S_mo_279670.Space N) := fun p i => WithLp.toLp 2 (p i)
  have hc : Continuous ψ := continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_apply i)
  have hs : Function.Surjective ψ := fun q => ⟨fun i => (q i).ofLp, by simp [ψ]⟩
  refine (hs.denseRange.dense_image hc hd).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hp

lemma exists_lin {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {ι : Type*}
    (v : ι → V) (hv : LinearIndependent ℝ v) (w : ι → W) :
    ∃ T : V →ₗ[ℝ] W, ∀ i, T (v i) = w i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr ℝ w)
  refine ⟨g, fun i => ?_⟩
  have := congrArg (fun f => f (Module.Basis.span hv i)) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
    Module.Basis.constr_basis, Module.Basis.coe_span_apply] at this
  exact this

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma gram_sqrt {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (hG : G.PosSemidef) :
    ∃ B : Matrix (Fin K) (Fin K) ℝ, G = B.transpose * B := by
  have h0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.mpr hG
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

lemma psd_aux (K : ℕ) (hK : 0 < K) (c : Fin K → Fin K → ℝ) (hc0 : ∀ i j, 0 ≤ c i j)
    (hc1 : ∀ i j, c i j * K ≤ 1) (hcs : ∀ i j, c i j = c j i) :
    Matrix.PosSemidef (Matrix.of fun i j =>
      (if i = j then (1/2 + 1/(2*(K:ℝ))) else 0) - c i j / 2) := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Matrix.conjTranspose_apply, hcs i j, eq_comm]
  · intro x
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply]
    set a : ℝ := 1/2 + 1/(2*(K:ℝ))
    have hterm : ∀ i j, (if i = j then a * x i * x j else 0) - (x i^2 + x j^2)/(4*K)
        ≤ x i * (((if i = j then a else 0) - c i j / 2) * x j) := by
      intro i j
      have h1 := mul_nonneg (hc0 i j) (sq_nonneg (x i - x j))
      have h2 := mul_nonneg (sub_nonneg.2 (hc1 i j)) (add_nonneg (sq_nonneg (x i)) (sq_nonneg (x j)))
      have key : c i j * (x i * x j) ≤ (x i^2 + x j^2) / (2*K) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have key2 : (x i^2 + x j^2)/(4*K) = (x i^2 + x j^2) / (2*K) / 2 := by
        field_simp; ring
      split_ifs <;> nlinarith
    have hsum : ∑ i, ∑ j, ((if i = j then a * x i * x j else 0) - (x i^2 + x j^2)/(4*K))
        = (a - 1/2) * ∑ i, x i ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have e1 : ∑ i, a * x i * x i = a * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [e1, ← Finset.mul_sum]
      field_simp
      ring
    have hpos : 0 ≤ (a - 1/2) * ∑ i, x i ^ 2 := by
      apply mul_nonneg
      · have : 0 ≤ 1/(2*(K:ℝ)) := by positivity
        simp only [a]; linarith
      · positivity
    calc (0:ℝ) ≤ _ := hpos
      _ = _ := hsum.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j _
        exact hterm i j

lemma realize_main (N M K : ℕ) (hNM : N < M) (h2 : 2 ≤ K) (hK : K ≤ N+1)
    (p : Fin K → OMA.S_mo_279670.Space N) (hp : AffineIndependent ℝ p) :
    OMA.S_mo_279670.realizes M p (OMA.S_mo_279670.profile K) := by
  have hK0 : 0 < K := by omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hK0
  set c : Fin K → Fin K → ℝ := fun i j => 1 / ((K:ℝ) * (1 + dist (p i) (p j) ^ 2)) with hc
  have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by simp only [hc]; positivity
  have hc1 : ∀ i j, c i j * K ≤ 1 := by
    intro i j; simp only [hc]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg (dist (p i) (p j))]
  have hcs : ∀ i j, c i j = c j i := fun i j => by simp only [hc, dist_comm]
  obtain ⟨B, hB⟩ := gram_sqrt _ (psd_aux K hK0 c hc0 hc1 hcs)
  have hG : ∀ i j, ∑ k, B k i * B k j = (if i = j then (1/2 + 1/(2*(K:ℝ))) else 0) - c i j / 2 := by
    intro i j
    have := congrFun (congrFun hB i) j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply] at this
    rw [← this]
  obtain ⟨r, rfl⟩ : ∃ r, M = K + r := ⟨M - K, by omega⟩
  let w : Fin K → OMA.S_mo_279670.Space (K + r) := fun i =>
    WithLp.toLp 2 (fun m : Fin (K+r) => if h : (m:ℕ) < K then B ⟨m, h⟩ i else 0)
  have hw : ∀ i j, i ≠ j → dist (w i) (w j) = OMA.S_mo_279670.profile K (dist (p i) (p j)) := by
    intro i j hij
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_add]
    simp [w, Real.dist_eq, sq_abs]
    unfold OMA.S_mo_279670.profile
    congr 1
    have : ∑ k, (B k i - B k j)^2
        = ∑ k, B k i * B k i + ∑ k, B k j * B k j - 2 * ∑ k, B k i * B k j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro _ _; ring
    rw [this, hG, hG, hG]
    simp [hij, hc]
    field_simp
    ring
  set i0 : Fin K := ⟨0, hK0⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p i0] at hp
  obtain ⟨T, hT⟩ := exists_lin _ hp (fun i : {x // x ≠ i0} => w i - w i0)
  have hT' : ∀ i, T (p i) - T (p i0) = w i - w i0 := by
    intro i
    by_cases h : i = i0
    · subst h; simp
    · have := hT ⟨i, h⟩
      simp only [vsub_eq_sub, map_sub] at this
      exact this
  refine ⟨T, fun i j hij => ?_⟩
  rw [dist_eq_norm, show T (p i) - T (p j) = (T (p i) - T (p i0)) - (T (p j) - T (p i0)) by abel,
    hT', hT', show w i - w i0 - (w j - w i0) = w i - w j by abel, ← dist_eq_norm]
  exact hw i j hij

lemma obstruct {N M K : ℕ} (hN : 0 < N) (p : Fin K → OMA.S_mo_279670.Space N) (i0 : Fin K)
    (vtx : Fin (N+1) → Fin K)
    (hne0 : i0 ≠ vtx 0) (hne1 : ∀ j : Fin N, vtx j.succ ≠ vtx 0)
    (hd : ∀ j : Fin N, dist (p i0) (p (vtx 0)) < dist (p (vtx j.succ)) (p (vtx 0)))
    (hG : ∀ u : OMA.S_mo_279670.Space N, ‖u‖ = 1 → ∃ j, 0 < inner ℝ u (p (vtx j) - p i0))
    (f : ℝ → ℝ) (hf : StrictAntiOn f (Ici 0)) : ¬ OMA.S_mo_279670.realizes M p f := by
  rintro ⟨T, hT⟩
  set a := T (p i0) - T (p (vtx 0)) with ha_def
  have key : ∀ j : Fin N, ‖T (p (vtx j.succ)) - T (p (vtx 0))‖ < ‖a‖ := by
    intro j
    rw [ha_def, ← dist_eq_norm, ← dist_eq_norm, hT _ _ (hne1 j), hT _ _ hne0]
    exact hf (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg) (hd j)
  have hb : ∀ j, ‖T (p (vtx j)) - T (p (vtx 0))‖ < ‖a‖ := by
    intro j
    refine Fin.cases ?_ (fun j => key j) j
    simpa using lt_of_le_of_lt (norm_nonneg _) (key ⟨0, hN⟩)
  have hneg : ∀ j, inner ℝ a (T (p (vtx j)) - T (p i0)) < 0 := by
    intro j
    have e : T (p (vtx j)) - T (p i0) = (T (p (vtx j)) - T (p (vtx 0))) - a := by
      rw [ha_def]; abel
    rw [e, inner_sub_right, real_inner_self_eq_norm_sq]
    have h1 := real_inner_le_norm a (T (p (vtx j)) - T (p (vtx 0)))
    have h2 := hb j
    have h3 := norm_nonneg (T (p (vtx j)) - T (p (vtx 0)))
    nlinarith
  set u0 := LinearMap.adjoint T a with hu0_def
  have hu0 : ∀ x, inner ℝ u0 x = inner ℝ a (T x) := fun x => LinearMap.adjoint_inner_left T x a
  have hu0ne : u0 ≠ 0 := by
    intro h
    have := hneg 0
    rw [← map_sub, ← hu0, h, inner_zero_left] at this
    exact lt_irrefl _ this
  obtain ⟨j, hj⟩ := hG (‖u0‖⁻¹ • u0) (norm_smul_inv_norm hu0ne)
  rw [real_inner_smul_left, hu0, map_sub] at hj
  have h1 := hneg j
  have h2 : 0 < ‖u0‖⁻¹ := by positivity
  nlinarith

noncomputable def Gf {N K : ℕ} (i0 : Fin K) (vtx : Fin (N+1) → Fin K)
    (p : Fin K → OMA.S_mo_279670.Space N) (u : OMA.S_mo_279670.Space N) : ℝ :=
  ∑ j, max 0 (inner ℝ u (p (vtx j) - p i0))

noncomputable def gf {N K : ℕ} (i0 : Fin K) (vtx : Fin (N+1) → Fin K)
    (p : Fin K → OMA.S_mo_279670.Space N) : ℝ :=
  sInf ((Gf i0 vtx p) '' Metric.sphere 0 1)

lemma Gf_cont {N K : ℕ} (i0 : Fin K) (vtx : Fin (N+1) → Fin K) :
    Continuous (fun x : (Fin K → OMA.S_mo_279670.Space N) × OMA.S_mo_279670.Space N =>
      Gf i0 vtx x.1 x.2) := by
  unfold Gf
  fun_prop

lemma gf_cont {N K : ℕ} (i0 : Fin K) (vtx : Fin (N+1) → Fin K) :
    Continuous (gf (N := N) i0 vtx) :=
  (isCompact_sphere (0 : OMA.S_mo_279670.Space N) 1).continuous_sInf (Gf_cont i0 vtx)

lemma Gf_nonneg {N K : ℕ} (i0 : Fin K) (vtx : Fin (N+1) → Fin K)
    (p : Fin K → OMA.S_mo_279670.Space N) (u : OMA.S_mo_279670.Space N) : 0 ≤ Gf i0 vtx p u :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

lemma of_gf_pos {N K : ℕ} (i0 : Fin K) (vtx : Fin (N+1) → Fin K)
    (p : Fin K → OMA.S_mo_279670.Space N) (h : 0 < gf i0 vtx p) :
    ∀ u : OMA.S_mo_279670.Space N, ‖u‖ = 1 → ∃ j, 0 < inner ℝ u (p (vtx j) - p i0) := by
  intro u hu
  by_contra hc
  push Not at hc
  have h0 : Gf i0 vtx p u = 0 := by
    unfold Gf
    exact Finset.sum_eq_zero (fun j _ => max_eq_left (hc j))
  have hle : gf i0 vtx p ≤ Gf i0 vtx p u := by
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨v, _, rfl⟩; exact Gf_nonneg i0 vtx p v⟩
    · exact ⟨u, by simpa using hu, rfl⟩
  linarith

lemma cast_aux (s : ℝ) (hs : 0 < s) (K a b : ℕ) (hK : (0:ℝ) < K)
    (h : s * (a:ℝ) / K = s * (b:ℝ) / K) : a = b := by
  have h1 : s * (a:ℝ) = s * (b:ℝ) := by
    have h2 : s * (a:ℝ) / K * K = s * (b:ℝ) / K * K := by rw [h]
    rwa [div_mul_cancel₀ _ hK.ne', div_mul_cancel₀ _ hK.ne'] at h2
  exact_mod_cast mul_left_cancel₀ hs.ne' h1

noncomputable def coord (N K : ℕ) (s : ℝ) (i : Fin K) (k : Fin N) : ℝ :=
  if (i:ℕ) = 0 then s / (2 * N) else if (i:ℕ) = 1 then 0
  else if (i:ℕ) ≤ N + 1 then (if (k:ℕ) + 2 = i then s else 0)
  else (if (k:ℕ) = 0 then -(s * (i:ℕ) / K) else 0)

lemma coord_abs (N K : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (i : Fin K) (k : Fin N) :
    |coord N K s i k| ≤ s := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hi : (i:ℕ) < K := i.isLt
  have hKr : ((i:ℕ):ℝ) < K := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := by positivity
  have hK0 : (0:ℝ) < K := by linarith
  unfold coord
  split_ifs
  · rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  · simp [hs.le]
  · simp [abs_of_pos hs]
  · simp [hs.le]
  · rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hK0]; nlinarith
  · simp [hs.le]

lemma coord_inj_aux (N K : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (i j : Fin K)
    (h : ∀ k, coord N K s i k = coord N K s j k) (hij' : (i:ℕ) ≠ j)
    (hiv : 2 ≤ (i:ℕ) ∧ (i:ℕ) ≤ N + 1) : False := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := Fin.pos i
    exact_mod_cast this
  have hj := j.isLt
  have hc : s / (2 * N) < s := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hc0 : 0 < s / (2 * N) := by positivity
  have hnj : (j:ℕ) ≠ 0 → -(s * ((j:ℕ):ℝ) / K) < 0 := by
    intro hm
    have : (0:ℝ) < (j:ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have : 0 < s * ((j:ℕ):ℝ) / K := by positivity
    linarith
  have hk := h ⟨(i:ℕ) - 2, by omega⟩
  unfold coord at hk
  simp only at hk
  rw [if_neg (by omega), if_neg (by omega), if_pos hiv.2, if_pos (by omega)] at hk
  split_ifs at hk with h1 h2 h3 h4 h5
  · linarith
  · linarith
  · omega
  · linarith
  · have := hnj (by omega); linarith
  · linarith

lemma coord_inj (N K : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (i j : Fin K)
    (h : ∀ k, coord N K s i k = coord N K s j k) : i = j := by
  by_contra hij
  have hij' : (i:ℕ) ≠ j := fun e => hij (Fin.ext e)
  by_cases hiv : 2 ≤ (i:ℕ) ∧ (i:ℕ) ≤ N + 1
  · exact coord_inj_aux N K hN s hs i j h hij' hiv
  by_cases hjv : 2 ≤ (j:ℕ) ∧ (j:ℕ) ≤ N + 1
  · exact coord_inj_aux N K hN s hs j i (fun k => (h k).symm) (Ne.symm hij') hjv
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := Fin.pos i
    exact_mod_cast this
  have hc0 : 0 < s / (2 * N) := by positivity
  have hn : ∀ m : ℕ, m ≠ 0 → -(s * (m:ℝ) / K) < 0 := by
    intro m hm
    have : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have : 0 < s * (m:ℝ) / K := by positivity
    linarith
  have c0 : ∀ m : Fin K, (m:ℕ) = 0 → coord N K s m ⟨0, hN⟩ = s / (2 * N) := by
    intro m hm; unfold coord; rw [if_pos hm]
  have c1 : ∀ m : Fin K, (m:ℕ) = 1 → coord N K s m ⟨0, hN⟩ = 0 := by
    intro m hm; unfold coord; rw [if_neg (by omega), if_pos hm]
  have cx : ∀ m : Fin K, N + 1 < (m:ℕ) → coord N K s m ⟨0, hN⟩ = -(s * ((m:ℕ):ℝ) / K) := by
    intro m hm; unfold coord; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have h0 := h ⟨0, hN⟩
  have hi3 : (i:ℕ) = 0 ∨ (i:ℕ) = 1 ∨ N + 1 < (i:ℕ) := by omega
  have hj3 : (j:ℕ) = 0 ∨ (j:ℕ) = 1 ∨ N + 1 < (j:ℕ) := by omega
  rcases hi3 with hi | hi | hi <;> rcases hj3 with hj | hj | hj
  · exact hij' (by omega)
  · rw [c0 i hi, c1 j hj] at h0; linarith
  · rw [c0 i hi, cx j hj] at h0; have := hn (j:ℕ) (by omega); linarith
  · rw [c1 i hi, c0 j hj] at h0; linarith
  · exact hij' (by omega)
  · rw [c1 i hi, cx j hj] at h0; have := hn (j:ℕ) (by omega); linarith
  · rw [cx i hi, c0 j hj] at h0; have := hn (i:ℕ) (by omega); linarith
  · rw [cx i hi, c1 j hj] at h0; have := hn (i:ℕ) (by omega); linarith
  · rw [cx i hi, cx j hj] at h0
    exact hij' (cast_aux s hs K _ _ hK0 (by linarith))

noncomputable def pstar (N K : ℕ) (s : ℝ) : Fin K → OMA.S_mo_279670.Space N :=
  fun i => WithLp.toLp 2 (coord N K s i)

lemma coord_i0 (N K : ℕ) (s : ℝ) (h : 0 < K) (k : Fin N) :
    coord N K s ⟨0, h⟩ k = s / (2 * N) := by
  unfold coord; simp

lemma coord_v0 (N K : ℕ) (s : ℝ) (h : 1 < K) (k : Fin N) :
    coord N K s ⟨1, h⟩ k = 0 := by
  unfold coord; simp

lemma coord_v (N K : ℕ) (s : ℝ) (j : Fin N) (h : (j:ℕ) + 2 < K) (k : Fin N) :
    coord N K s ⟨(j:ℕ) + 2, h⟩ k = if k = j then s else 0 := by
  unfold coord
  have hj := j.isLt
  rw [if_neg (by simp), if_neg (by simp), if_pos (by simp)]
  by_cases hk : k = j
  · subst hk; simp
  · rw [if_neg, if_neg hk]
    intro e; apply hk; ext; simp at e; omega

lemma pstar_inner (N K : ℕ) (hN : 0 < N) (hK : N + 2 ≤ K) (s : ℝ) (hs : 0 < s)
    (u : OMA.S_mo_279670.Space N) (hu : ‖u‖ = 1) :
    ∃ j : Fin (N+1), 0 < inner ℝ u (pstar N K s ⟨(j:ℕ) + 1, by omega⟩ - pstar N K s ⟨0, by omega⟩) := by
  by_contra hc
  push Not at hc
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  set c := s / (2 * (N:ℝ)) with hc_def
  have hinner : ∀ x : OMA.S_mo_279670.Space N, inner ℝ u x = ∑ k, u k * x k := by
    intro x; simp [PiLp.inner_apply, mul_comm]
  set σ := ∑ k, u k with hσ
  have h0 := hc 0
  rw [hinner] at h0
  simp only [pstar, Fin.val_zero, zero_add, PiLp.sub_apply, coord_v0, coord_i0, ← hc_def] at h0
  have hσ0 : 0 ≤ σ := by
    have e : ∑ k, u k * (0 - c) = -c * σ := by rw [hσ, Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [e] at h0
    have : 0 < c := by positivity
    nlinarith
  have hj : ∀ j : Fin N, s * u j - c * σ ≤ 0 := by
    intro j
    have h1 := hc j.succ
    rw [hinner] at h1
    simp only [pstar, Fin.val_succ, PiLp.sub_apply, coord_i0] at h1
    have e : ∀ k, coord N K s ⟨(j:ℕ) + 1 + 1, by omega⟩ k = if k = j then s else 0 :=
      fun k => coord_v N K s j (by omega) k
    simp only [e, ← hc_def] at h1
    have e2 : ∑ k, u k * ((if k = j then s else 0) - c) = s * u j - c * σ := by
      have : ∀ k, u k * ((if k = j then s else 0) - c) = (if k = j then s * u k else 0) - c * u k := by
        intro k; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib, Finset.sum_ite_eq',
        hσ, Finset.mul_sum]
      simp
    linarith
  have hsum : ∑ j : Fin N, (s * u j - c * σ) ≤ 0 := Finset.sum_nonpos (fun j _ => hj j)
  have e3 : ∑ j : Fin N, (s * u j - c * σ) = s * σ - N * c * σ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hσ]; simp; ring
  have hNc : (N:ℝ) * c = s / 2 := by rw [hc_def]; field_simp
  rw [e3, hNc] at hsum
  have hσz : σ = 0 := by nlinarith
  have hule : ∀ j, u j ≤ 0 := by
    intro j; have := hj j; rw [hσz, mul_zero, sub_zero] at this; nlinarith
  have hz : ∀ j, u j = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hule j)).mp (hσ ▸ hσz) j (Finset.mem_univ _)
  have hn := EuclideanSpace.real_norm_sq_eq u
  simp [hz, hu] at hn

lemma pstar_norm (N K : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 < s) (i : Fin K) :
    ‖pstar N K s i‖ ^ 2 ≤ N * s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pstar]
  calc ∑ k, (coord N K s i k) ^ 2 ≤ ∑ _k : Fin N, s ^ 2 := by
        apply Finset.sum_le_sum; intro k _
        have := abs_le.mp (coord_abs N K hN s hs i k)
        nlinarith
    _ = N * s ^ 2 := by simp

lemma pstar_dist (N K : ℕ) (hN : 0 < N) (hK : N + 2 ≤ K) (s : ℝ) (hs : 0 < s) (j : Fin N) :
    dist (pstar N K s ⟨0, by omega⟩) (pstar N K s ⟨1, by omega⟩)
      < dist (pstar N K s ⟨(j:ℕ) + 2, by omega⟩) (pstar N K s ⟨1, by omega⟩) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : dist (pstar N K s ⟨0, by omega⟩) (pstar N K s ⟨1, by omega⟩) ^ 2 = N * (s / (2 * N)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [pstar, coord_i0, coord_v0, abs_of_pos hs]
  have h2 : s ^ 2 ≤ dist (pstar N K s ⟨(j:ℕ) + 2, by omega⟩) (pstar N K s ⟨1, by omega⟩) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have := Finset.single_le_sum (f := fun k : Fin N =>
      dist ((pstar N K s ⟨(j:ℕ) + 2, by omega⟩) k) ((pstar N K s ⟨1, by omega⟩) k) ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ j)
    refine le_trans ?_ this
    simp [pstar, coord_v, coord_v0, abs_of_pos hs]
  have h3 : N * (s / (2 * N)) ^ 2 < s ^ 2 := by
    have : N * (s / (2 * N)) ^ 2 = s ^ 2 / (4 * N) := by field_simp; ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hs]
  by_contra hc
  push Not at hc
  have := pow_le_pow_left₀ dist_nonneg hc 2
  linarith

lemma part3 (N M K : ℕ) (hN : 0 < N) (hK : N + 2 ≤ K) (R : ℝ) (hR : 0 < R) :
    ∃ U : Set (Fin K → OMA.S_mo_279670.Space N),
      IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, Function.Injective p ∧
        (∀ i, ‖p i‖ < R) ∧ ∀ f : ℝ → ℝ, StrictAntiOn f (Ici 0) →
          ¬ OMA.S_mo_279670.realizes M p f := by
  let i0 : Fin K := ⟨0, by omega⟩
  let vtx : Fin (N+1) → Fin K := fun j => ⟨(j:ℕ) + 1, by omega⟩
  let U : Set (Fin K → OMA.S_mo_279670.Space N) :=
    {p | ∀ i j, i ≠ j → p i ≠ p j} ∩ {p | ∀ i, ‖p i‖ < R} ∩
    {p | ∀ j : Fin N, dist (p i0) (p (vtx 0)) < dist (p (vtx j.succ)) (p (vtx 0))} ∩
    {p | 0 < gf i0 vtx p}
  have hne0 : i0 ≠ vtx 0 := by simp [i0, vtx, Fin.ext_iff]
  have hne1 : ∀ j : Fin N, vtx j.succ ≠ vtx 0 := by intro j; simp [vtx, Fin.ext_iff]
  refine ⟨U, ?_, ?_, ?_⟩
  · refine IsOpen.inter (IsOpen.inter (IsOpen.inter ?_ ?_) ?_) ?_
    · have : {p : Fin K → OMA.S_mo_279670.Space N | ∀ i j, i ≠ j → p i ≠ p j}
          = ⋂ i, ⋂ j, {p | i ≠ j → p i ≠ p j} := by ext; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      by_cases h : i = j
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, forall_const]
        exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    · rw [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    · rw [setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt continuous_const (gf_cont i0 vtx)
  · have hNr : (0:ℝ) < N := by exact_mod_cast hN
    set s := R / (2 * N) with hs_def
    have hs : 0 < s := by positivity
    refine ⟨pstar N K s, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j hij h
      apply hij
      apply coord_inj N K hN s hs
      intro k
      have := congrArg (fun x : OMA.S_mo_279670.Space N => x k) h
      simpa [pstar] using this
    · intro i
      have h1 := pstar_norm N K hN s hs i
      have h2 : (N:ℝ) * s ^ 2 < R ^ 2 := by
        have : (N:ℝ) * s ^ 2 = R ^ 2 / (4 * N) := by rw [hs_def]; field_simp; ring
        rw [this, div_lt_iff₀ (by positivity)]
        have : (1:ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [sq_pos_of_pos hR]
      by_contra hc
      push Not at hc
      have := pow_le_pow_left₀ hR.le hc 2
      linarith
    · intro j
      have := pstar_dist N K hN hK s hs j
      have e : vtx j.succ = ⟨(j:ℕ) + 2, by omega⟩ := by simp [vtx, Fin.ext_iff]
      rw [e]
      exact this
    · show 0 < gf i0 vtx (pstar N K s)
      have hne : (Metric.sphere (0 : OMA.S_mo_279670.Space N) 1).Nonempty :=
        ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp⟩
      obtain ⟨u, hu, heq⟩ := (isCompact_sphere (0 : OMA.S_mo_279670.Space N) 1).exists_sInf_image_eq hne
        (f := Gf i0 vtx (pstar N K s))
        ((Gf_cont i0 vtx).comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
      unfold gf
      rw [heq]
      obtain ⟨j, hj⟩ := pstar_inner N K hN hK s hs u (by simpa using hu)
      unfold Gf
      exact Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨j, Finset.mem_univ _, lt_max_of_lt_right hj⟩
  · rintro p ⟨⟨⟨hinj, hnorm⟩, hd⟩, hg⟩
    refine ⟨fun a b hab => ?_, hnorm, fun f hf => ?_⟩
    · by_contra h; exact hinj a b h hab
    · exact obstruct hN p i0 vtx hne0 hne1 hd (of_gf_pos i0 vtx p hg) f hf

lemma profile_anti (K : ℕ) (h2 : 2 ≤ K) :
    StrictAntiOn (OMA.S_mo_279670.profile K) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold OMA.S_mo_279670.profile
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  apply Real.sqrt_lt_sqrt (by positivity)
  have h1 : a ^ 2 < b ^ 2 := by nlinarith
  have : 1 / ((K:ℝ) * (1 + b ^ 2)) < 1 / ((K:ℝ) * (1 + a ^ 2)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  linarith

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_279670.main := by
  intro N M K hN hNM
  refine ⟨?_, ?_, ?_⟩
  · intro hK p f
    refine ⟨0, fun i j hij => absurd ?_ hij⟩
    have : Subsingleton (Fin K) := by
      constructor; intro a b; ext; omega
    exact Subsingleton.elim _ _
  · intro h2 hK
    exact ⟨OMAH.profile_anti K h2, fun p hp => OMAH.realize_main N M K hNM h2 hK p hp,
      isOpen_setOfPred_affineIndependent, OMAH.dense_main N K h2 hK, OMAH.ae_main N K h2 hK⟩
  · intro hK R hR
    exact OMAH.part3 N M K hN hK R hR
