import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

-- === MOD 133: OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K
open Arith GoN Metric MeasureTheory Real Module
namespace SpanCost
lemma prodMin_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 < r → r ^ n ≤ μ.real (closedBall 0 r)) :
    prodMin L n ≤ 8 ^ n * ZLattice.covolume L μ := by
  subst n
  let r := GoN.radius L (finrank ℝ E) + 1
  have hr : GoN.radius L (finrank ℝ E) < r := lt_add_one _
  have hp : 0 < profile L r := Finset.prod_pos (fun _ _ => by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [profile_mul L rfl hr.le, ← mul_assoc, mul_comm _ (8 ^ _)]
  refine (hμ r ((radius_nonneg ..).trans_lt hr)).trans ?_
  refine (measure_compare L μ rfl (s := closedBall 0 r) (t := closedBall 0 (2*r))
    isBounded_closedBall (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))).1.trans
        (mul_le_mul_of_nonneg_right ?_ (ZLattice.covolume_pos L μ).le)
  refine (card_le L (2*r)).trans (le_trans ?_ (profile_scale L (by norm_num) le_rfl r))
  simp_rw [← mul_div_assoc, ← mul_assoc, show (2 : ℝ) * 2 * 2 = 8 by norm_num]
  exact le_rfl
open NumberField
open mixedEmbedding
open scoped NNReal Classical
variable (K : Type*) [Field K] [NumberField K]
lemma body_eq (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    convexBodyLT K (fun _ => r) = ball 0 (r : ℝ) := by
  rw [Prod.mk_zero_zero.symm, ← ball_prod_same, ball_pi _ hr, ball_pi _ hr]
  rfl
lemma vol (r : ℝ) (hr : 0 < r) :
    r ^ (Module.finrank ℚ K) ≤ volume.real (closedBall (0 : mixedSpace K) r) := by
  refine le_trans ?_ (measureReal_mono ball_subset_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb : convexBodyLT K (fun _ => ⟨r,hr.le⟩) = ball 0 r := body_eq K _ hr
  erw [measureReal_def, ← hb, convexBodyLT_volume,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor K)
lemma touch (b : Basis (Fin (Module.finrank ℚ K)) ℚ K) (f : Dual ℚ K) (hf : f ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (Module.finrank ℚ K)), ∀ i, f (b i * b (σ i)) ≠ 0 := by
  let M := Matrix.of fun j i => f (b i * b j)
  have det : M.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let x := ∑ i, v i • b i
    have hx : x ≠ 0 := fun h => hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v h))
    have vanish : f.comp (LinearMap.mulLeft ℚ x) = 0 := by
      refine b.ext fun j => ?_
      change f (x * b j) = 0
      dsimp only [x]
      rw [Finset.sum_mul, map_sum]
      refine Eq.trans ?_ (show M.mulVec v j = 0 from congrFun he j)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
      rfl
    apply hf
    ext y
    simpa [hx] using DFunLike.congr_fun vanish (x⁻¹ * y)
  rw [Matrix.det_apply'] at det
  obtain ⟨σ,-,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero det
  exact ⟨σ, fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩
lemma basis :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      (∀ i : Fin (Module.finrank ℚ K), ∀ w : InfinitePlace K, w (b i) ≤ latticeMin (mixedEmbedding.integerLattice K) i) := by
  have : NeZero (Module.finrank ℚ K) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨B,hB,h⟩ := (discreteCost_lattice (mixedEmbedding.integerLattice K)).exists_basis (mixedEmbedding.finrank K)
  have hl i : ∃ x : 𝓞 K, mixedEmbedding K x = B i := hB i
  choose x hx using hl
  let b := fun i => (x i : K)
  have hi : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp (mixedEmbedding K).toRatAlgHom.toLinearMap
    simpa only [← show ((mixedEmbedding K).toRatAlgHom.toLinearMap ∘ b) = B from funext hx]
      using B.linearIndependent.restrict_scalars' ℚ
  refine ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge,
    fun i => ?_, fun i w => ?_⟩
  · rw [Basis.mk_apply]
    exact (x i).property
  · rw [Basis.mk_apply, latticeMin, ← h i]
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    refine ((convexBodyLT_mem K (fun _ => ⟨r,hr0.le⟩)).mp ?_ w).le
    rw [body_eq _ ⟨r,_⟩ hr0, mem_ball_zero_iff, show mixedEmbedding K (b i) = _ from hx i]
    exact hr
lemma root_one_le : 1 ≤ rootDiscr K := by
  rw [rootDiscr_def]
  exact one_le_rpow (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)) (by positivity)
lemma match_small (σ : Equiv.Perm (Fin (Module.finrank ℚ K))) :
    ∃ i, latticeMin (mixedEmbedding.integerLattice K) (i : Fin (Module.finrank ℚ K)) * latticeMin (mixedEmbedding.integerLattice K) (σ i) ≤ 64 * rootDiscr K := by
  have : NeZero (Module.finrank ℚ K) := ⟨Module.finrank_pos.ne'⟩
  let m : Fin (Module.finrank ℚ K) → ℝ := fun i => latticeMin (mixedEmbedding.integerLattice K) i
  have bound : (∏ i, m i) ≤ 8 ^ (Module.finrank ℚ K) * √|discr K| := by
    unfold m
    rw [Fin.prod_univ_eq_prod_range]
    refine (prodMin_bound (mixedEmbedding.integerLattice K) volume (mixedEmbedding.finrank K) (vol K)).trans ?_
    rw [mixedEmbedding.covolume_integerLattice]
    gcongr
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  by_contra! h
  have lt : (∏ _ : Fin (Module.finrank ℚ K), 64 * rootDiscr K) < ∏ i, m i * m (σ i) :=
    Finset.prod_lt_prod_of_nonempty (fun _ _ => by have := root_one_le K; positivity)
      (fun i _ => h i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, rootDiscr_def,
    Int.cast_abs, rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne _), Finset.prod_mul_distrib,
    Equiv.prod_comp σ m, ← sq] at lt
  have hm i : 0 < m i := latticeMin_pos (mixedEmbedding.integerLattice K) (by rw [mixedEmbedding.finrank]; exact i.isLt)
  refine lt.not_ge ((pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => (hm i).le)) bound 2).trans ?_)
  rw [mul_pow, sq_sqrt (abs_nonneg _), pow_right_comm]
  norm_num
lemma small_basis :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, ∀ i, IsIntegral ℤ (b i) ∧
      ∀ w : InfinitePlace K, w (b i) ≤ 64 * rootDiscr K := by
  obtain ⟨b,hb,h⟩ := basis K
  let S := {x : K | IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w x ≤ 64 * rootDiscr K}
  have hs : ⊤ ≤ Submodule.span ℚ S := by
    refine (Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)).ge
    intro f hf
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨σ,hσ⟩ := touch K b f hne
    obtain ⟨i,hi⟩ := match_small K σ
    refine hσ i ((Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span
      ⟨(hb i).mul (hb (σ i)), fun w => ?_⟩))
    rw [map_mul]
    refine (mul_le_mul (h i w) (h _ w) (w.val.nonneg _) ((w.val.nonneg _).trans (h i w))).trans hi
  let B := Basis.ofSpan hs
  refine ⟨B.reindex (B.indexEquiv b), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset hs (Set.mem_range_self _)
lemma spanLoss_le :
    Gauge.spanLoss K ≤ log (Module.finrank ℚ K) + log 64 + log (rootDiscr K) := by
  have hn : 1 ≤ ((Module.finrank ℚ K) : ℝ) := by exact_mod_cast Module.finrank_pos
  have hr := root_one_le K
  have hp : 0 ≤ log (Module.finrank ℚ K) + log 64 + log (rootDiscr K) :=
    add_nonneg (add_nonneg (log_nonneg hn) (by positivity)) (log_nonneg hr)
  obtain ⟨b,h⟩ := small_basis K
  refine max_le hp (csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨hp,b,fun i => (h i).1,fun w => ?_⟩)
  rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity),
    exp_log (by positivity), mul_assoc]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2 w
lemma log_rootDiscr :
    log (rootDiscr K) = log (discr K) / (Module.finrank ℚ K) := by
  have hd := discr_ne_zero K
  rw [rootDiscr_def, Int.cast_abs, log_rpow (abs_pos.mpr (by exact_mod_cast hd)),
    log_abs, div_eq_inv_mul]
lemma fieldLoss_le :
    Gauge.fieldLoss K ≤ 164 + log (Module.finrank ℚ K) + 2 * log (rootDiscr K) := by
  have hD : 0 ≤ log (discr K) := by
    rw [← log_abs]
    exact log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  rw [Gauge.fieldLoss, abs_of_nonneg hD, ← log_rootDiscr]
  linarith only [spanLoss_le K, log_le_sub_one_of_pos (show (0 : ℝ) < 64 by norm_num)]
end SpanCost
open NumberField Local
variable {K : Type} [Field K] [NumberField K]
private abbrev codiff (K : Type) [Field K] [NumberField K] : FracIdeal K :=
  FractionalIdeal.dual ℤ ℚ 1
private lemma mem_diff (z : 𝓞 K) :
    z ∈ differentIdeal ℤ (𝓞 K) ↔
    ∀ w ∈ codiff K, IsIntegral ℤ ((z : K) * w) := by
  have h : z ∈ differentIdeal ℤ (𝓞 K) ↔
      (z : K) ∈ (differentIdeal ℤ (𝓞 K) : FracIdeal K) := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact ⟨fun hz => ⟨z,hz,rfl⟩, fun ⟨z',hz,he⟩ => (show z' = z from Subtype.ext he) ▸ hz⟩
  rw [h, coeIdeal_differentIdeal ℤ ℚ,
    FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ
      (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))]
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩
private lemma pow_mem_diff (M k : ℕ) (hk : finrank ℚ K < 2 ^ k)
    (hM : ∀ p : Nat.Primes, (p.val : ℤ) ∣ discr K → p.val ∣ M) :
    ((M ^ k : ℕ) : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  rw [mem_diff]
  intro w hw
  rw [FinPlace.isIntegral_iff]
  intro v
  let p := v.resPrime
  rw [map_mul]
  by_cases he : (p.val : ℤ) ∣ discr K
  · let a : PPlace K p.val := ⟨v, rfl⟩
    rw [show v = a.val from rfl, ← a.norm_embedding, ← a.norm_embedding,
      show (((M ^ k : ℕ) : 𝓞 K) : K) = ((M ^ k : ℕ) : K)
        from map_natCast (algebraMap (𝓞 K) K) _, map_natCast]
    have hd := hk.trans_le (Nat.pow_le_pow_left p.property.two_le k)
    obtain ⟨z, hz⟩ := pow_dvd_pow_of_dvd (hM p he) k
    rw [hz, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p p.val, inv_pow]
    have hp' : 0 < (p.val : ℝ)^k := by have := p.property.pos; positivity
    calc
      _ ≤ ((p.val : ℝ)^k)⁻¹ * 1 * (p.val : ℝ)^k := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact (Hermite.dual_small hw _ k a.embedding.toRatAlgHom hd).le
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hp'.ne']
  · have h := (mem_diff _).mp (discr_mem_differentIdeal K (𝓞 K)) w hw
    have h' := (FinPlace.isIntegral_iff _).mp h v
    have e := (v.abv_eq_one_iff _).mpr (mt (v.intCast_mem _).mp he)
    rw [map_mul, e, one_mul] at h'
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one _)).trans h'
lemma log_two_half : (1 : ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by positivity)
  rw [log_inv] at h
  linarith
lemma natLog_two {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2 * log n := by
  have h : (2:ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h' := log_le_log (by positivity) h
  rw [log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left log_two_half (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
theorem root_bound {M : ℕ} (pos : 0 < M)
    (hM : ∀ p : Nat.Primes, (p.val : ℤ) ∣ discr K → p.val ∣ M) :
    log (rootDiscr K) ≤ (2 * log (finrank ℚ K) + 1) * log M := by
  have hd := Ideal.absNorm_dvd_norm_of_mem
    (pow_mem_diff M _ (Nat.lt_pow_succ_log_self (by decide) _) hM)
  rw [absNorm_differentIdeal K, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
    ← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
  have h := Nat.le_of_dvd (by positivity) hd
  have l := log_le_log (by have := Int.natAbs_pos.mpr (discr_ne_zero K); positivity)
    (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_natAbs, Int.cast_abs, log_abs, Nat.cast_pow, Nat.cast_pow, log_pow,
    log_pow, Nat.cast_succ] at l
  rw [SpanCost.log_rootDiscr, div_le_iff₀' (by exact_mod_cast Module.finrank_pos)]
  refine l.trans ?_
  gcongr
  exact natLog_two Module.finrank_pos
end OAI.NumberTheory.Transcendence.Exponential.RR.K
end
end

-- === MOD 134: OAI.NumberTheory.Vojta.Unbounded.Transfer.NegligibleFieldCost ===
section
open Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Exponential.RR.K Real Module
namespace OAI.NumberTheory.Vojta.Unbounded
theorem fieldLoss_le_cost (F : Type) [Field F] [NumberField F]
    {r : ℝ} (hr : 0 < r) :
    Gauge.fieldLoss F ≤ (164 + r⁻¹) * cost r F := by
  apply (SpanCost.fieldLoss_le F).trans
  rw [cost, normalizedLogDiscriminant, log_abs, ← SpanCost.log_rootDiscr]
  have h := log_nonneg (SpanCost.root_one_le F)
  have d : 1 ≤ (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
  have p := one_le_rpow d hr.le
  have ri := inv_nonneg.mpr hr.le
  have dp := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) (finrank ℚ F)) hr
  rw [div_eq_mul_inv] at dp
  nlinarith [mul_nonneg ri (mul_nonneg (zero_le_one.trans p) h)]
theorem NegligibleFieldCost.fieldLoss {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (hc : NegligibleFieldCost u H F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, Gauge.fieldLoss (F i) ≤ ε * H i := by
  obtain ⟨r, hr, h⟩ := hc
  filter_upwards [h (fun r => (164 + r⁻¹) / ε)] with i hi
  refine (fieldLoss_le_cost (F i) (hr i)).trans ?_
  rw [← div_le_iff₀' hε, mul_div_right_comm]
  exact hi
end OAI.NumberTheory.Vojta.Unbounded
end

-- === MOD 135: OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter NumberField MvPolynomial
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith
open Fintype (card)
open scoped Matrix
namespace Assembly
variable {α β γ τ σ : Type} {idx : β → α → γ}
variable [Fintype α] [DecidableEq α] {E k s T₀ : ℕ} {ρ u : ℝ}
variable {base : β} {M : β → (Matrix α α ℤ)ˣ} {Q : MvPolynomial α ℚ}
private def Available (b E s : ℕ) [NeZero s] (ρ u : ℝ) (k : ℕ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (ratio : ℝ),
    ∃ c : OAI.NumberTheory.ABC.Scale, b ≤ c.S ∧ (s : ℝ) + 3 ≤ c.Cstar ∧ c.rho ≤ ρ ∧
      c.zeta ≤ 1 / E ∧ ratio ≤ c.n ∧ FiniteObstruction.NoList c s u k σ
private theorem scales (fo : FiniteObstruction.ListObstruction) (b : ℕ) [NeZero s]
    (hs : 10 ^ 6 ≤ s) (hE : 0 < E) (hρ : 0 < ρ) (hu : 0 < u) :
    ∀ᶠ k : ℕ in atTop, Available b E s ρ u k := by
  have h : ∀ᶠ S : ℝ in atTop, b ≤ S ∧ (s : ℝ) + 3 ≤ S ^ 2 ∧
      1 / S ^ 3 ≤ ρ ∧ 1 / S ≤ 1 / E := by
    simp only [eventually_and, one_div]
    exact ⟨eventually_ge_atTop _,
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop _),
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).inv_tendsto_atTop.eventually (ge_mem_nhds hρ),
      tendsto_inv_atTop_zero.eventually (ge_mem_nhds (by positivity))⟩
  obtain ⟨S, hk, hb, hs', hr, hz⟩ := ((fo s hs u hu).and h).exists
  refine hk.mono fun k hk σ _ _ _ ratio => ?_
  obtain ⟨c, rfl, hn, hc⟩ := hk σ ⌈ratio⌉₊
  exact ⟨c, hb, hs', hr, hz, Nat.ceil_le.mp hn, hc⟩
private def frame (R : Type) [CommRing R] (m : (Matrix α α ℤ)ˣ) : (Matrix α α R)ˣ :=
  Units.map (Int.castRingHom R).mapMatrix.toMonoidHom m
private theorem frame_map {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (m : (Matrix α α ℤ)ˣ) (x : α → R) (i : α) :
    f (((frame R m).val *ᵥ x) i) = ((frame R' m).val *ᵥ (f ∘ x)) i := by
  have h : (frame R m).val.map f = (frame R' m).val := by
    ext i j
    exact map_intCast f (m.val i j)
  rw [f.map_mulVec, h]
private def good (M : β → (Matrix α α ℤ)ˣ)
    (E s T₀ : ℕ) [NeZero s] (ρ : ℝ) (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial α (ZMod p)) : Prop :=
  JetCount.Avoids E T₀ (frame (W p s (ZMod p)) ∘ M) ρ P
section
variable [Nonempty α] [Fintype β] [DecidableEq β] [Nontrivial β]
variable [Fintype τ] [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable [NeZero s]
private def Label (F : ProbePlan idx τ σ E k)
    (base : β) (M : β → (Matrix α α ℤ)ˣ) (Q : MvPolynomial α ℚ)
    (ρ u C H : ℝ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (y : σ → 𝓞 L),
    C * cost u L ≤ H ∧
    ProbePlan.Modest k H y ∧
    (∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ H y) ∧
    (∀ b, (frame _ (M b)).val *ᵥ (F.val y ∘ idx b) = F.val y ∘ idx base) ∧
    aeval (fun j => (F.val y (idx base j)).val) Q ≠ 0
private theorem separate {P : ℝ → ℝ → Prop}
    (h : ∃ᶠ C in atTop, ∃ H, C ≤ H ∧ P C H)
    (c b : ℝ) (n : ℕ) :
    ∃ H : Fin n → ℝ, (∀ i j, i < j → b * H i ≤ H j) ∧
      (∀ i, 0 < H i) ∧ (∀ i, ∃ C, c ≤ C ∧ P C (H i)) := by
  let Q x := 0 < x ∧ ∃ C, c ≤ C ∧ P C x
  have hs (s : Finset ℝ) : ∃ x, Q x ∧ ∀ y ∈ s, b * y ≤ x := by
    obtain ⟨d, hd⟩ := Finite.exists_le (fun y : s => b * y)
    obtain ⟨C, ⟨x, hx, hp⟩, hpos, hc, hge⟩ :=
      (h.and_eventually ((eventually_gt_atTop 0).and
        ((eventually_ge_atTop c).and (eventually_ge_atTop d)))).exists
    exact ⟨x, ⟨hpos.trans_le hx, C, hc, hp⟩, fun y hy => (hd ⟨y, hy⟩).trans (hge.trans hx)⟩
  obtain ⟨H, hH, sep⟩ := exists_seq_of_forall_finset_exists Q
    (fun x y => b * x ≤ y) (fun s _ => hs s)
  exact ⟨fun i => H i, fun i j hij => sep i j hij, fun i => (hH i).1, fun i => (hH i).2⟩
private theorem bound (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hle : ρ ≤ 1)
    (works : Descent.Works (good M E s T₀ ρ) s Q)
    (av : Available (card β) E s ρ u k) (F : ProbePlan idx τ σ E k) :
    ∀ᶠ C in atTop, ¬ ∃ H, C ≤ H ∧ Label F base M Q ρ u C H := by
  obtain ⟨growth, ratio, dims⟩ := F.dimensions hρ hle
  obtain ⟨c, halt, hd, hr, hz, hn, A, no⟩ := av σ ratio
  apply not_frequently.mp
  intro freq
  obtain ⟨H, sep, pos, h⟩ := separate freq A c.separation c.N
  choose C hC hL using h
  unfold Label at hL
  choose L field nf y hH modest cheap rel ne using hL
  obtain ⟨K, _, _, f, hp⟩ := works _ L (fun i => F.val (y i) ∘ idx base) ne
  let g i := RingOfIntegers.mapRingHom (f i)
  let z i := g i ∘ y i
  refine no K z H sep (fun i => ?_) ?_
  · exact ⟨L i, inferInstance, inferInstance, g i, y i, fun _ => rfl, modest i,
      (mul_le_mul_of_nonneg_right (hC i) (cost_pos _ _).le).trans (hH i)⟩
  have freqT : ∃ᶠ T : ℕ in atTop, T₀ ∣ T :=
    frequently_atTop.mpr fun m => ⟨T₀ * m, Nat.le_mul_of_pos_left _ hT₀, dvd_mul_right ..⟩
  refine ⟨growth, (freqT.and_eventually (dims.and ((eventually_all.mpr cheap).and
    (eventually_ge_atTop (card σ))))).mono ?_⟩
  rintro T ⟨dvd, dim, low, hT⟩
  let J := ⌊ρ * T⌋₊
  have hzlow i : F.HasSavings T J (H i) (z i) := (low i).map (f i)
  have Th i : 0 < T * H i :=
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos.trans_le hT)) (pos i)
  let d : ProbeData K c := {
    Row := F.Row T J
    rowNe := ⟨⟨base, 0⟩⟩
    Col := Mon σ J
    Alt := β
    first := base
    another := exists_ne _
    halt := halt
    h i := T * H i
    h_pos := Th
    h_sep i j hij := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sep i j hij) (Nat.cast_nonneg _)
    probe i := F.S T J (z i)
    upper i := (hzlow i).upper
    saving i := by
      obtain ⟨v, l, m, a⟩ := (hzlow i).saving
      exact ⟨v, l, m.trans (mul_le_mul_of_nonneg_right (neg_le_neg hz) (Th i).le), a⟩
    disjoint i b hb row col nz col' := by
      have h : row.1 = base := by
        by_contra h
        exact nz (by rw [F.S_apply, if_neg h])
      simp only [F.S_apply, h, if_neg hb.symm]
    aspect := dim.aspect.trans (add_le_add_left hn _)
  }
  refine ⟨d, fun i => rfl, dim.row, dim.col, hp.mono ?_⟩
  rintro p ⟨hp', red, P, hP, hx⟩
  let r i := red.comp (g i)
  refine ⟨hp', red, fun target => ?_⟩
  rw [mul_assoc, mul_assoc]
  refine F.certificate (x := fun i => r i ∘ F.val (y i) ∘ idx base)
    hT hle dvd hP ?_ (hx target)
    (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity))
  intro i b
  have e : (fun j => red (F.val (z i) (idx b j))) = r i ∘ F.val (y i) ∘ idx b := by
    funext j
    rw [F.val_map (g i) (y i)]
    rfl
  rw [e]
  funext j
  refine (frame_map (r i) (M b) (F.val (y i) ∘ idx b) j).symm.trans ?_
  rw [rel]
  rfl
end
private theorem threshold (hu : 0 < u) (C₀ : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K],
      C₀ * Gauge.fieldLoss K ≤ C * cost u K := by
  refine (eventually_ge_atTop (|C₀| * (164 + u⁻¹))).mono fun C h K _ _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h (cost_pos _ _).le)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (fieldLoss_le_cost K hu)
    (le_trans (by norm_num) (Gauge.fieldLoss_ge K)) (abs_nonneg _)
end Assembly
open Assembly
theorem uniformFormsBound_of_listObstruction {deg}
    (jet : JetCount.WittPolynomialBound deg) (plan : ProbePlan.SavingsBound)
    (fo : FiniteObstruction.ListObstruction) : UniformFormsBound deg := by
  intro α β _ _ _ _ _ _ d
  obtain ⟨comp, h⟩ := jet α β
  refine ⟨comp, ?_⟩
  intro γ _ _ _ idx base M E hE
  obtain ⟨s, T₀, ρ, hs, hT₀, hρ, hρ', h⟩ := h E hE
  have : NeZero s := ⟨(lt_of_lt_of_le (by norm_num) hs).ne'⟩
  obtain ⟨Q, hQ, hom, works⟩ :=
    Descent.descend (good M E s T₀ ρ) (d E) s (h.mono fun _ hp _ => hp _)
  refine ⟨Q, hQ, hom, fun u hu => ?_⟩
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hle : ρ ≤ 1 := hρ'.trans <| div_le_self zero_le_one <|
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hE0)
  obtain ⟨k, av, τ, σ, _, _, _, _, _, plans, fin, C₀, get⟩ :=
    ((scales fo (card β) hs hE0 hρ hu).and (plan α β γ idx E ρ hE hρ hρ')).exists
  have := fin.to_subtype
  have he := eventually_all.mpr fun F : plans => bound (base := base) hT₀ hρ hle works av F.val
  obtain ⟨C, no, th, hC⟩ :=
    (he.and ((threshold hu C₀).and (eventually_ge_atTop 0))).exists
  refine ⟨card α * card γ * C, ?_⟩
  intro K _ _ a ne ha rel sel
  rcases le_total (projectiveHeight a) (C * cost u K) with lo|hi
  · have hn : 0 ≤ factor α γ E * projectiveHeight a + radical a :=
      add_nonneg (mul_nonneg (by unfold factor; positivity)
        (projectiveHeight_nonneg _)) (radical_nonneg _)
    rw [mul_assoc ((card α : ℝ) * card γ)]
    exact (mean_sum_lam_le ha _).trans <| (mul_le_mul_of_nonneg_left lo
      (by positivity)).trans (le_add_of_nonneg_left hn)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (cost_pos _ _).le)
  by_contra! win
  obtain ⟨F, mem, y, ⟨c, hc, hy⟩, modest, cheap⟩ :=
    get K a ((th K).trans hi) ha ⟨sel, win⟩
  have tall := (le_mul_of_one_le_right hC (one_le_cost K hu.le)).trans hi
  have e b : algebraMap (𝓞 K) K ∘ F.val y ∘ idx b = c • (a ∘ idx b) :=
    funext fun _ => hy _
  refine no ⟨F, mem⟩ ⟨_, tall, K, inferInstance, inferInstance, y,
    hi, modest, cheap, ?_, ?_⟩
  · intro b
    have hr : (frame K (M b)).val *ᵥ (a ∘ idx b) = a ∘ idx base := rel b
    funext i
    apply RingOfIntegers.coe_injective
    rw [frame_map, e, Matrix.mulVec_smul, hr]
    exact congrFun (e base).symm i
  · change aeval (algebraMap (𝓞 K) K ∘ F.val y ∘ idx base) Q ≠ 0
    rw [e, Curve.aeval_smul hom]
    exact mul_ne_zero (pow_ne_zero _ hc) ne
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

-- === MOD 136: OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
public def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥
public abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ
variable {I : Type} {m : ℕ}
open Classical in
public def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0
public def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)
variable [Fintype I]
public def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|
public structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))
public structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)
public def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
public def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- === MOD 137: OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {I : Type} [Fintype I] {m : ℕ}
public def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)
public def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D
public def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card
public def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- === MOD 138: OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)
lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh
public def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x
namespace Tilt
variable {α β : Type} {f g : α → ℝ} {c : ℝ}
lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩
lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)
lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i
lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)
lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'
end Tilt
public def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹
lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)
lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))
lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])
lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)
lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith
lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring
lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]
lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring
variable {I : Type} [Fintype I] {m : ℕ}
public def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)
public def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
public def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)
lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))
lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith
lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])
variable {p : ℕ} {q : ℝ}
lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity
lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
public def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)
public def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)
lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))
lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring
public def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)
lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [if_pos, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp
lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]
public def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))
lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]
public def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2
public def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2
lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- === MOD 139: OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)
lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring
variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}
public def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl
lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl
variable {a b c τ θ B : ℝ}
lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith
lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))
open Filter
lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- === MOD 140: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
lemma slots_ge (n k Q : ℕ) : 10 ^ 6 ≤ slots n k Q := by
  unfold slots
  apply le_trans (show 10^6 ≤ 3^20 from by norm_num)
  gcongr
  · norm_num
  · exact Nat.le_add_right _ _
variable {α : Type} [Fintype α] {m p k B Q : ℕ}
lemma exp_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)
lemma bound_le : bound α + 1 ≤ coarse (Fintype.card α) := by
  have h := Real.exp_nat_mul 1 5
  rw [mul_one, Nat.cast_ofNat] at h
  unfold bound coarse
  rw [h]
  push_cast
  gcongr
  calc
    _ ≤ 2 * (3 : ℝ)^5 := by gcongr; exact exp_le_three
    _ ≤ _ := by norm_num
lemma le_oddH (n : ℕ) : 1/2 * n ≤ oddH (3 ^ n) := by
  have h : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_three
  calc
    _ ≤ 1/2 * Real.log ↑(3 ^ n : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) h
    _ ≤ 1/2 * harmonic (3 ^ n) := by
      gcongr
      simpa only [Nat.floor_natCast] using log_le_harmonic_floor ↑(3 ^ n : ℕ) (by positivity)
    _ ≤ _ := by
      unfold harmonic
      push_cast
      rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma oddH_le : oddH m ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by simp
lemma concentrate_aux (hp : 0 < p) (hk : 0 < k) {R : ℝ} (hR : 1 ≤ R)
    (hc : (2*Q+1) * (bound α + 1) ≤ R)
    (hm : (2 : ℝ) * k * R ≤ oddH m)
    (hB : (m : ℝ) ^ 3 * (p : ℝ) ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  have : 0 < R := zero_lt_one.trans_le hR
  have hH : 0 < oddH m := lt_of_lt_of_le (by positivity) hm
  have : (0 : ℝ) < m := hH.trans_le oddH_le
  have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 < k * (B : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine concentrated_of_rate (θ := 1/R) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hR) ?_ hp (div_pos hH hD) hD ?_
    (div_mul_cancel₀ _ hD.ne') (by positivity) ?_
  · field_simp
    linarith
  · field_simp
    calc
      _ ≤ (m : ℝ) * m^2 * (p : ℝ)^m := by gcongr; exact oddH_le
      _ = (m : ℝ)^3 * (p : ℝ)^m := by ring
      _ ≤ _ := hB.trans (le_mul_of_one_le_left (by positivity) hk1)
  · field_simp
    linarith
lemma concentrate (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  refine concentrate_aux hp hk (R := (2*(Q : ℝ)+1) * coarse (Fintype.card α)) ?_ ?_ ?_
    (by exact_mod_cast hB)
  · unfold coarse
    push_cast
    apply one_le_mul_of_one_le_of_one_le
    all_goals exact le_add_of_nonneg_left (by positivity)
  · exact mul_le_mul_of_nonneg_left bound_le (by positivity)
  · rw [hm, slots]
    refine le_trans ?_ (le_oddH _)
    push_cast
    linarith
lemma grid (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    ∃ cut : ℝ, ∃ ok bad : Finset (Exps α m),
      Q * bad.card < ok.card ∧
      (∀ e, shiftEn p e ≤ cut ↔ e ∈ ok ∨ e ∈ bad) ∧
      ∀ e ∈ ok, ∀ i : α, |rowWt p i e - k * B| ≤ B := by
  classical
  obtain ⟨cut, g, hg, hc⟩ := concentrate hp hk hm hB
  let ok := good g p (k * (B : ℝ)) cut (1 / k)
  have sub : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨cut, ok, g \ ok, ?_, ?_, ?_⟩
  · have : Q * g.card < (Q + 1) * ok.card := by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
      rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [← Finset.card_sdiff_add_card_eq_card sub, mul_add, add_mul, one_mul,
      add_comm (Q * ok.card), Nat.add_lt_add_iff_right] at this
  · intro e
    rw [← hg, ← Finset.mem_union, Finset.union_sdiff_of_subset sub]
  · intro e he i
    obtain ⟨heg, he⟩ := Finset.mem_filter.mp he
    rw [err, one_div, inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)] at he
    apply le_trans _ ((le_add_of_nonneg_right (sub_nonneg.mpr ((hg e).mp heg))).trans he)
    unfold dev
    apply Finset.single_le_sum (f := fun j => |rowWt p j e - k * B|) (fun _ _ => abs_nonneg _)
    exact Finset.mem_univ i
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 141: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)
variable {α : Type} [Fintype α] {p m B : ℕ}
public def above (e : Exps α (m+1)) : Exps α m :=
  Finsupp.equivFunOnFinite.symm (fun a => e (a.1,a.2.succ))
public def plug (x : Exps α m × (α → Fin B)) : Exps α (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (x.2 a.1).val (fun j => x.1 (a.1,j)) a.2
lemma above_plug (x : Exps α m × (α → Fin B)) : above (plug x) = x.1 := by
  ext ⟨i,j⟩
  simp [plug, above]
lemma base_plug (x : Exps α m × (α → Fin B)) (i : α) :
    plug x (i,0) = (x.2 i).val := by
  simp [plug]
lemma plug_inj : Function.Injective (plug (α:=α) (m:=m) (B:=B)) := by
  intro x y h
  refine Prod.ext ?_ (funext fun i => Fin.ext ?_)
  · rw [← above_plug, ← above_plug y, h]
  · rw [← base_plug, ← base_plug, h]
section
lemma box (s : Finset (Exps α m)) (B : ℕ) :
    ∃ t : Finset (Exps α (m+1)), t.card = s.card * B ^ Fintype.card α ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ ∀ i, e (i,0) < B := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (plug (B:=B)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ plug_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [above_plug]
    refine ⟨(Finset.mem_product.mp hx).1, fun i => ?_⟩
    rw [base_plug]
    exact (x.2 i).isLt
  · rintro ⟨he, hb⟩
    refine ⟨(above e, fun i => ⟨_, hb i⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases <;> simp [plug, above]
public def en {s : ℕ} (p : ℕ) (a : α × Fin s) : ℝ :=
  ↑(2 * a.2.val - 1 : ℕ) * wt p a
lemma en_above (e : Exps α (m+1)) :
    weight (en p) e = shiftEn p (above e) := by
  have h (j : ℕ) : 2 * (j + 1) - 1 = 2*j+1 := by omega
  simp [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, en, wt, above, h]
lemma scaledWt_above (v : α → ℝ) (e : Exps α (m+1)) :
    weight (scaledWt p v) e =
      ∑ i, v i * (e (i,0) + rowWt p i (above e)) := by
  classical
  simp [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, scaledWt, wt, above]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm _ (v i), mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
lemma wt_above (e : Exps α (m+1)) :
    weight (wt p) e = ∑ i, (e (i,0) + rowWt p i (above e)) := by
  have : scaledWt (s:=m+1) p (fun _ : α => 1) = wt p := by
    funext a
    rw [scaledWt, one_mul]
  rw [← this, scaledWt_above]
  simp only [one_mul]
end
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 142: OAI.NumberTheory.ABC.Count.Statement ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {R : Type*} [CommRing R]
public def xWt (p : ℕ) (i : Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0
public def xBase [NeZero s] (i : Fin 2 × Fin s) : ℝ :=
  if i = (0, 0) then 1 else 0
variable [Fact p.Prime]
public def pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx
variable (p)
public def powX (e : ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0 ^ e, wx 1]
public def Strong [NeZero s] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4) * D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase ((((e : ℝ) - 1)/2 - ε * e) * D) (powX p e f)
public def AuxBound : Prop :=
  ∀ {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] {ε D : ℝ}, D = T * (p:ℝ)^(s-1) →
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c : ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Strong p ε D (pull (c i) f)
end OAI.NumberTheory.ABC.Count
end
end

-- === MOD 143: OAI.NumberTheory.ABC.Count.Tilt ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ : Type*}
lemma exists_slice (s : Finset σ) (f v : σ → ℝ) (hv : ∀ x ∈ s, 0 ≤ v x)
    (hs : 0 < ∑ x ∈ s, v x * f x) :
    ∃ a ∈ s, 0 < ∑ x ∈ s with v a ≤ v x, f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b, hb, hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h : 0 < ∑ x ∈ s, f x
  · exact ⟨b, hb, by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts : t ⊂ s :=
    ⟨filter_subset .., fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos : 0 < ∑ x ∈ t, (v x - v b) * f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul, sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb : v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx, hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a, ha, ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli : s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter, t]; grind
  exact ⟨a, hts.1 ha, by rwa [hsli]⟩
section
public def mass (energy : σ → ℝ) (R : ℝ) (x : σ →₀ ℕ) := Real.exp (-(weight energy x / R))
public def μ (R e : ℝ) := (Real.exp (e / R) - 1)⁻¹
public def center (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * w i
public def varianceProxy (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * (μ R (energy i) + 1) * w i ^ 2
end
variable {energy w : σ → ℝ} {R : ℝ}
theorem sublevel {box : Finset (σ →₀ ℕ)} {f : (σ →₀ ℕ) → ℝ} (hR : 0 < R)
    (h : 0 < ∑ x ∈ box, mass energy R x * f x) :
    ∃ L, 0 < ∑ x ∈ box with weight energy x ≤ L, f x := by
  obtain ⟨a, -, ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a, by simpa only [mass, Real.exp_le_exp, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩
lemma μ_pos {e : ℝ} (hR : 0 < R) (he : 0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR
lemma one_add {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e + 1 = μ R e * Real.exp (e / R) := by
  have h : 0 < Real.exp (e / R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'
lemma μ_le {e : ℝ} (hR : 0 < R) (he : 0 < e) : μ R e ≤ R / e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
lemma le_μ {e : ℝ} (hR : 0 < R) (he : 0 < e) : R / e ≤ μ R e + 1 := by
  have hpos := μ_pos hR he
  rw [← inv_div, inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr : (μ R e + 1) * Real.exp (-(e / R)) = μ R e := by
    rw [one_add hR he, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (μ R e + 1) * Real.add_one_le_exp (-(e / R)) + hr
lemma μ_var_le {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e * (μ R e + 1) ≤ 3 * (R / e) ^ 2 := by
  have he' := div_pos he hR
  have h : μ R e ≤ ((e / R) ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le + he'.le
  rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div] at h
  linear_combination h + pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2
lemma mass_step {i : σ} (x : σ →₀ ℕ) (hR : 0 < R) (he : 0 < energy i) :
    mass energy R (x + single i 1) * (μ R (energy i) + 1)
      = mass energy R x * μ R (energy i) := by
  rw [one_add hR he, mul_left_comm, mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add, Finsupp.weight_single, add_div]
variable [DecidableEq σ] {N : σ →₀ ℕ}
lemma flux (i : σ) (g : (σ →₀ ℕ) → ℝ)
    (h0 : ∀ x, x i = 0 → g x = 0) (h1 : ∀ x, N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N, g x ≤ ∑ x ∈ Iic N, g (x + single i 1) := by
  calc ∑ x ∈ Iic N, g x
    _ = ∑ x ∈ Iic N with x i ≠ 0, g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx, h⟩))).symm
    _ = ∑ x ∈ Iic N with x + single i 1 ≤ N, g (x + single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x + single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2, by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx, fun j => ?_⟩
      by_cases h : i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j
lemma stein_at {i : σ} (hR : 0 < R) (he : 0 < energy i)
    (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ x, f (x + single i 1) = f x + d)
    (htop : ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * μ R (energy i) * (μ R (energy i) + 1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm : 0 < m := μ_pos hR he
  let g (x : σ →₀ ℕ) := (mass energy R x * (m + 1)) * x i * (f x + d * m)
  have hg : ∑ x ∈ Iic N, (g x - g (x + single i 1)) ≤ 0 := by
    rw [sum_sub_distrib, sub_nonpos]
    refine flux i g (fun x hx => by simp [g, hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g, m]
  rw [hadd, mass_step x hR he, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one]
  ring
variable {t : Finset σ}
variable (hN : N.support ⊆ t) (hR : 0 < R) (he : ∀ i ∈ t, 0 < energy i) (hw : ∀ i, 0 ≤ w i)
include hN hR he hw
lemma stein (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ i x, f (x + single i 1) = f x + d * w i)
    (htop : ∀ i ∈ t, 0 < w i → ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) * f x - d * varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * w i * μ R (energy i) * (μ R (energy i) + 1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t, w i * I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw : weight w x = ∑ i ∈ t, (x i : ℝ) * w i := by
      simp [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))
theorem mean :
    ∑ x ∈ Iic N, mass energy R x * (weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)
theorem variance (hbox : ∀ i ∈ t, 0 < w i → center t energy w R ≤ N i * w i) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) ^ 2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi : i ∈ t) (hw' : 0 < w i) (x : σ →₀ ℕ) (hx : N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply, sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j : ℝ) * w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul, pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop
end OAI.NumberTheory.ABC.Count.Tilt
end
end

-- === MOD 144: OAI.NumberTheory.ABC.Count.Concentration ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)
section
public abbrev Slot (s : ℕ) := Fin 2 × Fin s
public abbrev Exps (s : ℕ) := Slot s →₀ ℕ
public def box (s D : ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s * D
public def grid (p s D : ℕ) (L : ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L
lemma box_apply {s D : ℕ} (i : Slot s) :
    box s D i = if i.2.val = 0 then 0 else s * D := rfl
public structure Budget (p s D : ℕ) (ε K L M : ℝ) : Prop where
  big : 100 ≤ ε * D
  cutoff : L ≤ s * (D:ℝ)
  slack : (1/2 - ε/8) * D ≤ M
  half : M ≤ D / 2
  gain : 0 < ∑ x ∈ grid p s D L,
    (ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2))
end
public def slots (s : ℕ) := univ.filter fun i : Fin s => 0 < i.val
public def both (s : ℕ) : Finset (Slot s) := univ ×ˢ slots s
variable {s p D : ℕ} {ε R K : ℝ}
lemma slot_pos {j : Fin s} (hj : j ∈ slots s) : 0 < (j.val : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2
lemma mem_both {i : Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both, slots]
lemma support_box : (box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both, Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply, he])
lemma wt_one_le (hp : 0 < p) (i : Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)
lemma wt_nonneg (i : Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity
lemma xWt_nonneg (i : Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl
lemma energy_pos (hp : 0 < p) (i : Slot s) (hi : i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))
lemma weight_energy_le (x : Exps s) :
    weight (energy p) x ≤ s * weight (wt p) x := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)
public def H (s : ℕ) := ∑ j ∈ slots s, (j.val : ℝ)⁻¹
lemma sum_slots (s : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ slots s, f j.val = ∑ j ∈ Ioo 0 s, f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j, (mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hj).1⟩
  all_goals intros; rfl
lemma log_le_H (hs : 2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset : Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc, mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc, Nat.sub_add_cancel (by omega), hset] at h
  push_cast at h
  simpa only [H, sum_slots s (fun j => (j:ℝ)⁻¹)] using h
lemma squares_le (s : ℕ) : ∑ j ∈ slots s, ((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)
lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s, μ R (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val := by
  simp [center, both, sum_product, xWt, energy, wt]
lemma center_twice :
    center (both s) (energy p) (wt p) R = 2 * center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center, both, sum_product, energy, wt, two_mul]
lemma center_upper (hp : 0 < p) (hR : 0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R * H s := by
  rw [center_X, H, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
lemma center_lower (hp : 0 < p) (hR : 0 < R) :
    R * H s ≤ center (both s) (energy p) (xWt p) R + s * (p:ℝ)^(s-1) := by
  rw [center_X, H, mul_sum]
  have hcard : ((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
    _ ≤ (μ R (j.val * (p:ℝ)^j.val) + 1) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))
lemma variance_upper (hp : 0 < p) (hR : 0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6 * R^2 := by
  rw [varianceProxy, both, sum_product, Fin.sum_univ_two]
  simp only [xWt, energy, wt, ite_true, Fin.isValue, one_ne_zero, ite_false,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
  rw [show 6 * R^2 = 3 * R^2 * 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3 * (R / (j.val * (p:ℝ)^j.val))^2 * ((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div, div_mul_cancel₀ _ hw.ne']; ring
lemma of_temperature {M : ℝ} (hp : 0 < p) (hs : 2 ≤ s) (hR : 0 < R) (_hε : 0 < ε) (hK : 0 ≤ K)
    (hbig : 100 ≤ ε * D)
    (hM : M = center (both s) (energy p) (xWt p) R)
    (hlo : (1/2 - ε/8) * D ≤ M)
    (hhi : M ≤ D / 2)
    (hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2*M)) :
    ∃ L, Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K * (16 * V) < _ at hmargin
  have hb (i : Slot s) (hi : i ∈ both s) (hp' : 0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i * xWt p i := by
    have hwi : 1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM, box_apply, if_neg (mem_both.mp hi).ne', Nat.cast_mul]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _, _ * (_ - V) ≤ _ at hv
  let g (x : Exps s) :=
    ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ε * D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ K * 16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_, mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x * hmargin
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s * (D:ℝ)), ⟨hbig, min_le_right .., hlo, hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L, g x ≤ ∑ x ∈ grid p s D _, g x
  have hsub : grid p s D (min L (s * (D : ℝ))) ⊆ grid p s D L := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => -g x) hsub
    (fun x hx hnot => neg_nonneg.mpr <| by
      have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
        ⟨(mem_filter.mp hx).1, le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
          (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
      exact sub_nonpos.mpr <| le_trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
        (by positivity))
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  exact hle
theorem exists_budget (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, Budget p s D ε K L M := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 1000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hmin : 1000 ≤ ε * s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2 * h + ε^2 * hl.le + sq_nonneg ε + hscale / 2 + 60 * hK + 1000 * hε'
    have hDr : (s:ℝ)^2 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s * (p:ℝ)^(s-1)) * hmin + ε * hDr
  have hbig : 100 ≤ ε * D :=
    (le_trans (by norm_num : (100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround
  have hH : 0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10) * D / H s
  have hR : 0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH : R * H s = (1/2 - ε/10) * D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu : M ≤ (1/2 - ε/10) * D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo : (1/2 - ε/8) * D ≤ M := by
    have hl : (1/2 - ε/10) * D ≤ M + s * (p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl + hround / 1000 + 24 * hεD.le / 1000
  have hhi : M ≤ D / 2 := by linear_combination hMu + hεD.le / 10
  have hsmall : (ε * Real.log s) * R < ε * ((D : ℝ) / 2) := by
    calc
      _ ≤ ε * H s * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε * ((1/2 - ε/10) * D) := by rw [mul_assoc, mul_comm _ R, hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD / 10) hε
  have hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2 * M) := by
    calc
      _ ≤ K * (16 * (6 * R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
        linear_combination
          4 * R^2 * hscale / 5 + 4 * hsquare / 5 + 2 * (ε * D) * hMu
  obtain ⟨L, h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L, M, h⟩
end OAI.NumberTheory.ABC.Count
end
end

-- === MOD 145: OAI.NumberTheory.ABC.Count.Encoding ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight single)
variable {s p : ℕ}
section
public def powWt (p e : ℕ) (i : Slot s) : ℝ := if i.1 = 0 then wt p i else e * wt p i
public def target (ε D : ℝ) := (1/2 - ε/4) * D
public def charge (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - ε * e) * D
public def Input (p : ℕ) (D L : ℝ) (m : Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L
public structure Violation [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e * target ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < charge ε D e
end
variable [NeZero s]
public def tailPart (m : Exps s) := m.filter fun i => i.2 ≠ 0
public def extendTerm (x : Exps s) (i j : ℕ) : Exps s :=
  x + single (0, 0) i + single (1, 0) j
lemma reconstruct (m : Exps s) : extendTerm (tailPart m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm, tailPart]
  simp [extendTerm, tailPart, hj]
lemma extend_energy (x : Exps s) (i j : ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm, Finsupp.weight_single, energy]
lemma weight_x (m : Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m) + (m (0, 0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, xWt, wt]
lemma weight_pow (m : Exps s) (e : ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m) + m (0, 0) + (m (1, 0):ℝ) * e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, powWt, wt]
variable {D : ℕ} {L ε M K : ℝ}
lemma no_base {x : Exps s} (hx : x ∈ grid p s D L) (i : Fin 2) : x (i, 0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i, 0)
lemma recover {x : Exps s} (hx : x ∈ grid p s D L) (i j : ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0, 0) = i := by
  constructor
  · ext ⟨a, b⟩
    by_cases hb : b = 0
    · subst b; simp [tailPart, no_base hx]
    simp [tailPart, extendTerm, hb]
  · simp [extendTerm, no_base hx]
lemma tail_in_grid (hp : 0 < p) (hb : Budget p s D ε K L M) {m : Exps s}
    (hm : weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he : weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0, 0)) (m (1, 0)), reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart, hi']
  · rename_i hi
    suffices ((tailPart m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((tailPart m) i : ℝ) * energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))
lemma inputs (p s D : ℕ) [NeZero s] (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ m ∈ U, Input p D L m) ∧
      (∑ x ∈ grid p s D L, ((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d, Finsupp.weight_apply, Finsupp.sum, wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q : (_ : Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hi⟩ := mem_sigma.mp hxi
    have hi' : i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk, extendTerm, map_add, Finsupp.weight_single]
      rw [← hd]
      simp only [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast (show d x + i + (D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1, heq, (decode q' hq').1]
      · rw [← (decode q hq).2, heq, (decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
public def deviation (p : ℕ) (M : ℝ) (x : Exps s) := |weight (xWt p) x - M|
public def mark (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0, 0) else ⌊charge ε D e⌋₊ - m (0, 0)) + 1
variable {e : ℕ} {m m' : Exps s}
lemma mark_sub (h : Violation p ε D L e m) (he : e ≠ 1) :
    m (0, 0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((if_neg he ▸ h.issue).2.le)
lemma mark_inj (h : Violation p ε D L e m) (h' : Violation p ε D L e m')
    (ht : tailPart m = tailPart m') (heq : mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [mark, he] using heq
    · simp [mark, he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, h0] at hw
  have h1 : m (1, 0) = m' (1, 0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]
lemma mark_bound (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    mark ε D e m + ε * D * e / 16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark, ite_true, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le + hb.slack + hb.big / 16
  · rename_i he
    have hbig : 100 ≤ ε * D * e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark, if_neg he, Nat.cast_add, Nat.cast_one, Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf + hx + hb.half + 11 * hbig / 16
public def rectangle (ε : ℝ) (D : ℕ) (z : ℝ) :=
  (Ioc 0 ⌊16 * z / (ε * D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)
lemma mark_mem (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    (e, mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos, Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _, Nat.le_floor ?_⟩⟩
  · linarith only [hm, Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm
lemma rectangle_card (hεD : 0 < ε * D) {z : ℝ} (hz : 0 ≤ z) :
    ε * D * (rectangle ε D z).card ≤ 16 * z^2 := by
  rw [rectangle, card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity : 0 ≤ 16 * z / (ε * D)))
  rw [← mul_assoc, mul_comm (ε * D), pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)
lemma violations (hp : 0 < p) (hb : Budget p s D ε K L M) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) ∧
      ε * D * B.card ≤ ∑ x ∈ grid p s D L, (16 * (deviation p M x)^2) := by
  let S := {q : ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2, q.1, mark ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S codes := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le, mark_mem hb h⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m) ⟨e', m'⟩ (h' : Violation p ε D L e' m') heq
    simp only [enc, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨ht, rfl, hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf : S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset, fun e m => by simp [S], ?_⟩
  have hc : hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)
theorem packing (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Finset (ℕ × Exps s)),
      K * B.card < U.card ∧
      (∀ m ∈ U, Input p D L m) ∧
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) := by
  obtain ⟨L, M, h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U, hU, huc⟩ := inputs p s D L
  obtain ⟨B, hB, hbc⟩ := violations hp h
  refine ⟨L, U, B, ?_, hU, hB⟩
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) h.big
  have hk : 0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation, sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K * hbc + (ε * D) * huc + hg
end OAI.NumberTheory.ABC.Count
end
end

-- === MOD 146: OAI.NumberTheory.ABC.Count.Pull ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
theorem waeval_pull [Algebra R A] (x : Fin 2 → W p s A) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]
theorem waeval_pull_self (x : Fin 2 → W p s R) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval (c.mulVec x) f :=
  waeval_pull ..
theorem pull_pull (c c' : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    pull c (pull c' f) = pull (c' * c) f := by
  rw [pull, waeval_pull, Matrix.mulVec_mulVec, pull, Matrix.map_mul]
  rfl
@[simp]  theorem pull_one (f : WP (Fin 2) s R) : pull (p := p) 1 f = f := by
  rw [pull, Matrix.map_one, Matrix.one_mulVec, waeval_wx]
  · exact map_zero _
  · exact map_one _
theorem waeval_powX [Algebra R A] (x : Fin 2 → W p s A) (e : ℕ) (f : WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0 ^ e, x 1] f := by
  rw [powX, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
@[simp]  theorem powX_one (f : WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX, pow_one]
  have hx (x : Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0, x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hx, waeval_wx]
theorem map_pull (g : R →+* A) (c : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    map g (pull c f) = pull (c.map (W.map g)) (map g f) := by
  rw [pull, map_waeval, pull]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    map_map_map_C, map_map_wx]
theorem map_powX (g : R →+* A) (e : ℕ) (f : WP (Fin 2) s R) :
    map g (powX p e f) = powX p e (map g f) := by
  rw [powX, map_waeval, powX]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
end OAI.NumberTheory.ABC.Count
end
end

-- === MOD 147: OAI.NumberTheory.ABC.Count.PullBounds ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {f : WP (Fin 2) s R} {d : ℝ}
lemma slotwise_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (i : Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1 : ℝ)]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx
lemma deg_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Deg (wt p) d f) :
    Deg (wt p) d (pull c f) :=
  hf.waeval_wt fun i => (slotwise_pull c i).deg
lemma homog_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)
lemma energy_pull [CharP R p] (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (hf : Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun _ => WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx
end OAI.NumberTheory.ABC.Count
end
end

-- === MOD 148: OAI.NumberTheory.ABC.Count.Recipe ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}
lemma homog_pow (hf : Homog (wt p) D f) (e : ℕ) :
    Homog (powWt p e) (e * D) (powX p e f) := by
  have h0 : WHomog (powWt p e) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Homog.X (by simp [powWt, wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Homog.X (by simp [powWt])
lemma low_pow (hf : Low (xWt p) D f) (e : ℕ) :
    Low (xWt p) (e * D) (powX p e f) := by
  have h0 : WLow (xWt p) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Low.X (by simp [xWt, wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt, wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Low.X (by simp [xWt])
variable [CharP R p]
lemma energy_pow (hf : Deg (energy p) D f) (e : ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e, WEnergy.wx⟩)
variable [NeZero s]
omit [Fact p.Prime] in
lemma xBase_eq (m : Exps s) :
    Finsupp.weight xBase m = (m (0, 0) : ℝ) := by
  have hw : (xBase : Slot s → ℝ) = Pi.single (0, 0) 1 := by
    ext i; simp [xBase, Pi.single_apply]
  rw [hw, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
lemma strong_of_vanish (hε : 0 < ε) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e * target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [if_neg he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩
universe u
theorem recipe {K : ℝ} {T : ℕ}
    (hD : D = T * (p:ℝ)^(s-1)) (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hs : 2 ≤ s) (hT : s^6 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K) :
    ∃ (U : Finset (Fin 2 × Fin s →₀ ℕ)) (B : Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K * B.card < U.card ∧
      (∀ m ∈ U, Finsupp.weight (wt p) m = D) ∧
      ∀ {R : Type u} [CommRing R] [CharP R p] (f : WP (Fin 2) s R), f.support ⊆ U →
        ∀ c : Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B, (powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^2 * p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 6)).trans hT)
  obtain ⟨L, U, B, hcount, hU, hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U, B, hcount, fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e, m) ((hB e m).mp hbad)
end OAI.NumberTheory.ABC.Count
end
end

-- === MOD 149: OAI.NumberTheory.ABC.Count.Main ===
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩
public def _milestoneProp_3 : Prop := AuxBound
end OAI.NumberTheory.ABC.Count
end

-- === MOD 150: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SimultaneousTests ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {α K : Type} [Fintype α] [Field K] {m p k B L : ℕ}
public def RegularRows (p : ℕ) (center tol : ℝ) (f : WP α (m+1) K) : Prop :=
  OnSupp (fun e => ∀ i, |rowWt p i (above e) - center| ≤ tol) f
theorem count {ι : Type} [Fintype ι] {D D' : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k (Fintype.card ι * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hD' : D' < L * B)
    (test : ι → WP α (m+1) K →ₐ[K] WP α (m+1) K)
    (hwt : ∀ i {f}, Deg (wt p) D f → Deg (wt p) D' (test i f))
    (hen : ∀ i {d f}, Deg (en p) d f → Deg (en p) d (test i f)) :
    ∃ f, f ≠ 0 ∧ Deg (wt p) D f ∧ ∀ i, RegularRows p (k * B) B (test i f) := by
  obtain ⟨cut, ok, bad, hc, hcut, hok⟩ := grid hp hk hm hB
  obtain ⟨U, hcu, hu⟩ := box ok B
  obtain ⟨V, hcv, hv⟩ := box bad (L * B)
  have hcard : Fintype.card (ι × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcv, hcu, mul_pow,
      ← mul_assoc bad.card, ← mul_assoc, mul_comm bad.card, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
  let ℓ : ι × V → WP α (m+1) K →ₗ[K] K := fun (i, e) =>
    (lcoeff K e.val).comp (test i).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := OAI.NumberTheory.ABC.Count.solve hcard ℓ
  have hfwt : Deg (wt p) D f := by
    intro e he
    obtain ⟨he', hb⟩ := (hu e).mp (hsupp he)
    rw [wt_above]
    calc
      _ ≤ ∑ _ : α, ((k:ℝ) + 2) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : (e (i,0) : ℝ) < B := Nat.cast_lt.mpr (hb i)
        linarith only [h, (abs_le.mp (hok _ he' i)).2]
      _ ≤ D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact hD
  have hfen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hcut]
    exact Or.inl ((hu e).mp (hsupp he)).1
  refine ⟨f, hf, hfwt, fun i e he => ?_⟩
  have he' : Finsupp.weight (en p) e ≤ cut := hen i hfen e he
  rw [en_above, hcut] at he'
  rcases he' with h|h
  · exact hok _ h
  · have hev : e ∈ V := by
      refine (hv e).mpr ⟨h, fun j => ?_⟩
      have h' := ((nsmul_le_weight (wt_nonneg p) e (j,0)).trans
        (hwt i hfwt e he)).trans_lt hD'
      rw [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one] at h'
      exact_mod_cast h'
    exact (mem_support_iff.mp he (hkill (i,⟨e,hev⟩))).elim
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 151: OAI.NumberTheory.ABC.Vanishing.Statement ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter
public def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)
section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]
public def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)
public def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end
public def zBad (s T₀ : ℕ) : ℕ := (8*T₀)^(2^s)
public def TargetLemma : Prop :=
  ∀ {s T₀ : ℕ} [NeZero s] {ε : ℝ} {ι : Type} [Fintype ι],
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2 * (s : ℝ) ≤ ε * T₀ →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∃ S : Finset K, S.card ≤ zBad s T₀ ∧
          ∀ x y : W p s K, y.slot 0 ≠ 0 → x.slot 0 / y.slot 0 ∉ S →
          ∀ T : ℕ, T₀ ∣ T →
            ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0
end OAI.NumberTheory.ABC.Vanishing
end
end

-- === MOD 152: OAI.NumberTheory.ABC.Vanishing.Shear ===
section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial
noncomputable section
namespace Shear
variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)
public def move (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m + Finsupp.single b (Finsupp.weight r m)
lemma move_injective : Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h
public def send : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b ^ r i * X i
@[simp]  lemma send_X (i : σ) : send b r (X i : MvPolynomial σ R) = X b ^ r i * X i :=
  aeval_X _ _
lemma send_monomial (m : σ →₀ ℕ) (x : R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send, aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul, mul_comm _ (m.prod (fun i k => X i ^ k)),
    ← mul_assoc, algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, monomial_mul, mul_one]
  rfl
lemma coeff_move_send (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial, coeff_monomial, (move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, hp, hq]
end Shear
end
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD 153: OAI.NumberTheory.ABC.Vanishing.Stability ===
section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
noncomputable section
namespace Stability
variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]
section
variable [CharP R p]
lemma root (he : ¬ p ∣ e) (x : W p s R) (hx : W.base x = 1) :
    ∃ u, u ^ e = x := by
  let P := Polynomial.X ^ e - Polynomial.C x
  have hi : IsNilpotent (Polynomial.aeval (1 : W p s R) P) :=
    ⟨s, W.pow_s_eq_zero (by simp [P, hx])⟩
  have hd : IsUnit (Polynomial.aeval (1 : W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P, Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r, by simpa [P, sub_eq_zero] using hr⟩
lemma dvd_teich_power (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)
end
variable {σ : Type*}
lemma low_of_shear {r : σ → ℕ} {w v : σ → ℝ} {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff, Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]
omit [NeZero s] in
lemma map_wx_same (b : σ × Fin s) {r : σ × Fin s → ℕ}
    (i : σ) (h : ∀ j, r (i, j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map, slot_wx, Shear.send_X, h, pow_zero, one_mul]
omit [NeZero s] in
lemma algHom_binary {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (x y : W p s A) (f : WP (Fin 2) s R) :
    g (waeval ![x, y] f) = waeval ![W.map g x, W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f
variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}
lemma on_power (hw : ∀ i, 0 ≤ w i) (hf : Low xBase b (powX p e f))
    (G Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e, Y] f) := by
  have h : Low w b (waeval ![G, Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h
public inductive Var | g | z | δ | y
open Var
public def cost (p k : ℕ) : Var × Fin s → ℝ
  | (g, j) => if j.val = 0 then 1 else 0
  | (δ, j) => k * (p:ℝ)^j.val
  | _ => 0
omit [NeZero s] in
lemma cost_nonneg (p k : ℕ) (i : Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity
public def pack {A : Type*} (G Z Δ Y : A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y
lemma specialize (hw : ∀ i, 0 ≤ w i)
    {P : WP Var s R} (hP : Low (cost p k) b P)
    (G Z Δ Y : W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i, j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw
lemma low_g : Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])
public def rZ (p e : ℕ) : Var × Fin s → ℕ
  | (z, j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0
variable [CharP R p]
lemma z_root (he : ¬ p ∣ e) :
    ∃ v : W p s (WP Var s R),
      W.map (Shear.send (z, 0) (rZ p e)) (wx z) = v ^ e := by
  let U : W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z, j)
  obtain ⟨u, hu⟩ := root he U (by simp [W.base_apply, U])
  refine ⟨W.teich (X (z, 0)) * u, ?_⟩
  rw [mul_pow, ← map_pow, hu]
  refine W.ext fun j => ?_
  rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
  by_cases hj : j.val = 0
  · have he' : 0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ, U, ← pow_succ, Nat.sub_add_cancel he']
  · simp [rZ, U, hj]
lemma formal_factor (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g ^ e * wx z, wx y] f) := by
  apply low_of_shear (r := rZ p e) (b := (z, 0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary, map_mul, map_pow, hv, ← mul_pow, map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)
lemma on_product (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    (hw : ∀ i, 0 ≤ w i) (G Z Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e * Z, Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary, map_mul, map_pow, map_waeval_wx, map_waeval_wx, map_waeval_wx] at h
public def rΔ (p k : ℕ) : Var × Fin s → ℕ
  | (δ, j) => k*p^j.val
  | _ => 0
lemma shear_dvd (hk : s + e ≤ k + 1) :
    wx (p := p) (s := s) (R := R) g ^ e ∣
      W.map (Shear.send (g, 0) (rΔ p k)) (wx δ) := by
  have h : W.map (Shear.send (g, 0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g)) ^ k * wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _
lemma formal_translation (hk : s + e ≤ k + 1)
    (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g ^ e * wx z + wx δ, wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g, 0)) (v := cost p 0)
  · rintro ⟨i, j⟩
    cases i <;> simp [cost, rΔ]
  obtain ⟨v, hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary, map_add, map_mul, map_pow, map_wx_same _ g (fun _ => rfl), hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g
theorem translation (hw : ∀ i, 0 ≤ w i)
    (hk : s + e ≤ k + 1) (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    {G Z Δ Y : W p s (MvPolynomial σ R)} (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval ![G ^ e * Z + Δ, Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary, map_add, map_mul, map_pow, map_waeval_wx, map_waeval_wx,
    map_waeval_wx, map_waeval_wx] at h
end Stability
theorem stability : StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk : s + e ≤ e*s + 1 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, mul_one, one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])
end
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD 154: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Divisibility ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]
variable [DecidableEq α]
variable (p) in
public def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)
public def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0
variable {w : σ → ℝ} {i : α} {r : α → ℕ}
  {f : WP α s R} {d : ℝ}
lemma low_of_share (hf : Low (baseWt i) d (share p i r f)) (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R))
    (hi : x i = G ^ r i) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  let z := fun j => if j = i then G else Y j
  rw [show waeval x f = waeval z (share p i r f) by
    rw [share, algHom_waeval]
    refine waeval_congr (fun j => ?_) f
    rw [map_mul, map_pow, map_waeval_wx]
    by_cases hj : j = i
    · subst j; simpa [z] using hi
    · simpa [hj, z] using hY j]
  refine hf.waeval fun j a => ?_
  unfold baseWt
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa only [z, ↓reduceIte, W.base_apply] using hG
  · exact Low.any hw
public inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)
open Var
public def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j
public def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val
variable {k : ℕ}
omit [Fact p.Prime] [DecidableEq α] in
lemma charge_nonneg (v : Var α × Fin s) : 0 ≤ charge p k v := by
  unfold charge; split
  · split <;> positivity
  · exact le_rfl
  · positivity
omit [DecidableEq α] in
lemma low_g :
    Low (charge p k) 1 (W.base (wx (p := p) (s := s) (R := R) (g (α := α)))) := by
  rw [base_wx]; exact Low.X (by simp [charge])
omit [DecidableEq α] in
lemma low_specialize {q : WP (Var α) s R} (hq : Low (charge p k) d q)
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (pack G Y Δ) q) := by
  refine hq.waeval ?_
  rintro (_ | j | j) a
  · change Low w (if a = 0 then 1 else 0) (G.slot a)
    split
    · subst a; exact hG
    · exact Low.any hw
  · exact Low.any hw
  · exact hΔ _ _
open OAI.NumberTheory.ABC.Vanishing
public def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0
variable [CharP R p]
lemma slide_root (hi : ¬ p ∣ r i) :
    let Y' : α → W p s (WP (Var α) s R) :=
      fun j => W.map (Shear.send (y i, 0) (slide p i r)) (wx (y j))
    ∃ v, Y' i = v ^ r i ∧ ∀ j, v ^ r j ∣ Y' j := by
  intro Y'
  let U : W p s (WP (Var α) s R) :=
    W.mk fun a => if a = 0 then 1 else X (y i, a)
  have hU : W.base U = 1 := by simp [W.base_apply, U]
  obtain ⟨u, hu⟩ := Stability.root hi U hU
  have hri : 0 < r i := Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero p))
  have hu' : IsUnit u := by
    have : IsUnit (u ^ r i) := by rw [hu, W.isUnit_iff, hU]; exact isUnit_one
    exact isUnit_of_dvd_unit (dvd_pow_self u hri.ne') this
  let x : W p s (WP (Var α) s R) := W.teich (X (y i, 0))
  have he : Y' i = (x * u) ^ r i := by
    rw [mul_pow, hu]
    refine W.ext fun a => ?_
    rw [show x ^ r i = W.teich ((X (y i, 0)) ^ r i) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    by_cases ha : a = 0
    · subst a; simp [Y', slide, U, ← pow_succ, Nat.sub_add_cancel hri]
    · simp [Y', slide, U, ha, pow_mul]
  refine ⟨_, he, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact he.symm.dvd
  rw [mul_pow]
  have ey : Y' j = x ^ r j * wx (y j) := by
    refine W.ext fun a => ?_
    rw [show x ^ r j = W.teich ((X (y i, 0)) ^ r j) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    simp [Y', slide, hj, pow_mul]
  rw [ey]
  exact mul_dvd_mul_left _ ((hu'.pow _).dvd)
lemma low_free_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f)) :
    Low (charge p 0) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j)) f) := by
  apply Stability.low_of_shear (r := slide p i r) (b := (y i, 0)) (v := charge p 0)
  · intro z; rw [show charge p 0 (y i, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv, hd⟩ := slide_root (s := s) (R := R) hi
  rw [algHom_waeval]
  simp only [map_mul, map_pow,
    Stability.map_wx_same (r := slide p i r) _ g (fun _ => rfl)]
  refine low_of_share hf charge_nonneg (wx g * v) ?_ _ ?_ ?_
  · rw [map_mul]
    exact low_g.mul_right charge_nonneg
  · rw [mul_pow, ← hv]
  · intro j
    rw [mul_pow]
    exact mul_dvd_mul_left _ (hd j)
lemma low_free (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R)) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  have h := low_specialize (low_free_formal hi hf) hw G Y 0 hG (fun _ => WLow.zero)
  rw [funext hY]
  simpa only [algHom_waeval, map_mul, map_pow, map_waeval_wx, pack] using h
public def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0
lemma low_translated_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) :
    Low (charge p k) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j) + wx (δ j)) f) := by
  apply Stability.low_of_shear (r := shrink p k) (b := (g, 0)) (v := charge p 0)
  · rintro ⟨(_ | j | j), a⟩ <;> simp [shrink, charge]
  rw [algHom_waeval]
  refine low_free hi hf charge_nonneg _ low_g _ fun j => ?_
  rw [map_add, map_mul, map_pow, Stability.map_wx_same _ g (fun _ => rfl)]
  refine dvd_add (dvd_mul_right _ _) ?_
  let G := wx (p := p) (s := s) (R := R) (g (α := α))
  calc
    _ ∣ W.teich (W.base G) ^ k := Stability.dvd_teich_power _ (hk j)
    _ ∣ _ := by
      refine ⟨wx (δ j), W.ext fun a => ?_⟩
      rw [← map_pow, W.slot_teich_mul]
      simp [shrink, G, pow_mul]
theorem stability (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ R)} {Y Δ : α → W p s (MvPolynomial σ R)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (fun j => G ^ r j * Y j + Δ j) f) := by
  have h := low_specialize (low_translated_formal hi hf hk) hw G Y Δ hG hΔ
  simpa only [algHom_waeval, map_add, map_mul, map_pow, map_waeval_wx, pack] using h
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 155: OAI.NumberTheory.Vojta.Geometry.WittDifferential ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}
omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩
section
variable [CharP R p]
private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]
private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp
public def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)
theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    refine W.ext fun k => ?_
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => if_pos hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]
end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end

-- === MOD 156: OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt
public structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)
namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}
lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)
lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx
lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h
lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)
lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)
lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd
public def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [MvPolynomial.coeff_zero]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [MvPolynomial.coeff_add]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)
lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero
lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero
section
open AddMonoidAlgebra
private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero
private def rees : Subring (AddMonoidAlgebra R ℝ) where
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))
variable {p s : ℕ} [Fact p.Prime]
private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm
end
public structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)
lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)
variable {p s : ℕ} [Fact p.Prime]
open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)
private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i
variable [CharP R p]
public def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero
end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- === MOD 157: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian
variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}
section
variable [CharP R p]
public def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul
public def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega
public def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance
lemma F_wx (i : α) : (F (R:=R) (p:=p) (s:=s)).has 0 (wx i) := by
  intro j
  rw [slot_wx, zero_add]
  exact Deg.X le_rfl
lemma F_waeval (hf : Deg (en p) d f)
    {x : α → W p s (WP α s R)} (hx : ∀ i, F.has 0 (x i)) :
    Deg (en p) d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  have h := hx i j
  rw [zero_add] at h
  exact h
lemma en_pull [Fintype α] (m : Matrix α α (W p s R))
    (hf : Deg (en p) d f) : Deg (en p) d (pull m f) := by
  refine F_waeval hf fun i => F.sum fun j _ => ?_
  dsimp only
  rw [← zero_add (0 : ℝ), Matrix.map_apply]
  refine F.mul ?_ (F_wx j)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))
lemma en_share [DecidableEq α] (i : α) (r : α → ℕ)
    (hf : Deg (en p) d f) : Deg (en p) d (share p i r f) := by
  refine F_waeval hf fun j => ?_
  rw [← zero_add (0 : ℝ)]
  apply F.mul
  · simpa only [mul_zero] using F.pow (F_wx (p:=p) (s:=s) (R:=R) i) (r j)
  · split
    · exact F.one
    · exact F_wx j
end
variable [DecidableEq α]
lemma wt_share (i : α) {r : α → ℕ} (hr : ∀ j, r j ≤ E)
    (hf : Deg (wt p) d f) : Deg (wt p) ((E + 1)*d) (share p i r f) := by
  have h : Deg (scaledWt p (fun _ => E + 1)) ((E + 1)*d) f :=
    hf.scaled (by positivity)
  refine h.waeval_scaled fun j => WDeg.mul ((WDeg.wx.pow _).mono ?_) ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (hr j)
  · split
    · exact WDeg.one.mono zero_le_one
    · exact WDeg.wx
lemma low_share (i : α) {r : α → ℕ}
    (hf : Low (scaledWt p (fun j => r j)) d f) :
    Low (scaledWt p (fun j => if j = i then 1 else 0)) d (share p i r f) := by
  let v : α → ℝ := fun j => if j = i then 1 else 0
  refine hf.waeval_scaled fun j => ?_
  rw [← add_zero ((r j : ℕ) : ℝ)]
  apply WLow.mul
  · have : (r j : ℝ) = r j * v i := by simp [v]
    rw [this]
    exact WLow.wx_scaled.pow _
  · split
    · exact WLow.one
    · rename_i hj
      have : v j = 0 := if_neg hj
      change WLow (scaledWt p v) 0 (wx (R:=R) (s:=s) (p:=p) j)
      rw [← this]
      exact WLow.wx_scaled
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 158: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.InitialPolynomial ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m+1) K}
lemma regular_low (hf : RegularRows p c tol f) (r : α → ℕ) :
    Low (scaledWt p (fun j => r j)) (↑(∑ j, r j) * (c - tol)) f := by
  intro e he
  rw [scaledWt_above, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (hf e he j)).1, (Nat.cast_nonneg (e (j,0)) : (0:ℝ) ≤ _)]
variable [DecidableEq α] [Fact p.Prime]
lemma regular_share (hf : RegularRows p c tol f)
    {i : α} {r : α → ℕ} (h : RegularRows p c tol (share p i r f)) :
    Low (baseWt i) (↑(∑ j, r j) * (c - tol) - (c + tol)) (share p i r f) := by
  intro e he
  have h' := low_share i (regular_low hf r) e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h'
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [Nat.cast_sum] at h'
  linarith only [h', (abs_le.mp (h e he i)).2]
public def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)
variable (M : β → (Matrix α α (W p (m+1) K))ˣ)
  {ρ D : ℝ}
lemma target_regular [CharP K p] (hp : E < p)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D c tol) (hc : 0 ≤ c + tol)
    (hw : Deg (wt p) D f)
    (hf : ∀ b, RegularRows p c tol (pull (M b).val f))
    (hs : ∀ b i (r : α → ℕ), (∀ j, r j ≤ E) →
      RegularRows p c tol (share p i r (pull (M b).val f))) :
    IsTarget E M ρ D f := by
  refine ⟨hw, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ
  refine Low.mono ?_ (margin _ (Nat.cast_nonneg _))
  by_cases h : ∀ i, r i = 0
  · refine (Low.any hw).mono ?_
    simp [h]
    linarith only [hc]
  push_neg at h
  obtain ⟨i, hi⟩ := h
  have hi' : ¬ p ∣ r i := fun hd =>
    hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd).trans (hr i))
  refine stability (k:=E+(m+1)) hi' (regular_share (hf b) (hs b i r hr)) ?_ hw hG ?_
  · intro j; have := hr j; omega
  · rw [Nat.cast_add]
    exact hΔ
public def test : β × Option (α × (α → Fin (E+1))) →
    WP α (m+1) K →ₐ[K] WP α (m+1) K
  | (b, none) => pull (M b).val
  | (b, some (i,r)) => (share p i (fun j => r j)).comp (pull (M b).val)
theorem initial [Fintype β] [CharP K p] {k B L : ℕ} (hp : E < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k
      (tests (Fintype.card α) (Fintype.card β) E * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hL : (E + 1)*D < L * B)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D (k * B) B) :
    ∃ f, f ≠ 0 ∧ IsTarget E M ρ D f := by
  refine Exists.elim (count (Nat.zero_le E |>.trans_lt hp) hk ?_ hB0 hB hD hL
    (test (E:=E) M) ?_ ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    exact hm
  · rintro ⟨b, _|⟨i,r⟩⟩ f h
    · apply (deg_pull (M b).val h).mono
      exact le_mul_of_one_le_left (le_trans (by positivity) hD) (by simp)
    · rw [test, AlgHom.comp_apply]
      exact wt_share i (fun j => Nat.le_of_lt_succ (r j).isLt) (deg_pull (M b).val h)
  · rintro ⟨b, _|⟨i,r⟩⟩ d f h
    · exact en_pull (M b).val h
    · rw [test, AlgHom.comp_apply]
      exact en_share i (fun j => r j) (en_pull (M b).val h)
  · rintro f ⟨hf, hfwt, ht⟩
    refine ⟨f, hf, target_regular M hp margin (by positivity) hfwt
      (fun b => ht (b, none)) (fun b i r hr => ?_)⟩
    simpa only [test, AlgHom.comp_apply] using
      ht (b, some (i, fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 159: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end
end

-- === MOD 160: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum ===
section
noncomputable section
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ : Type*}
namespace Finsupp
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => by
    have e : d = Finsupp.sumElim (d.comapDomain Sum.inl Sum.inl_injective.injOn)
        (d.comapDomain Sum.inr Sum.inr_injective.injOn) := by
      ext (x | y) <;> simp
    rw [e]; exact h _ _, fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end
end

-- === MOD 161: OAI.NumberTheory.ABC.Witt.Translate ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
section
variable (p)
public def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp]  theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl
theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> refine W.ext fun _ => by simp
theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]
theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> refine W.ext fun _ => by simp
theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]
theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd, coeff_C]
end
section Evaluation
variable [Algebra R A]
theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> refine W.ext fun _ => by simp
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..
theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h]
theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h
theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  rw [algHom_eq_waeval p, waeval_invDeriv]
end Evaluation
variable (p)
@[simp]  theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f
@[simp]  theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.NumberTheory.ABC.Witt
end
end

-- === MOD 162: OAI.NumberTheory.ABC.Zero.Root ===
section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply RingHom.mem_range (f := frobenius (MvPolynomial σ K) p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => MvPolynomial.coeff (m - Finsupp.single i 1) q) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      MvPolynomial.coeff_zero, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, D i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : (MvPolynomial σ K)) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn
end OAI.NumberTheory.ABC.Zero
end

-- === MOD 163: OAI.NumberTheory.ABC.Zero.Difference ===
section
namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff
variable {A M R : Type*} [AddCommMonoid M] [CommRing R]
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    (fwdDiff h)^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    ((fwdDiff h)^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : Δ_[h] (F f) = ∑ j ∈ S, (X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), if_pos (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), if_neg (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), if_neg (by omega)]
      · rfl
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [if_pos rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', if_neg this.not_ge]
end OAI.NumberTheory.ABC.Zero
end

-- === MOD 164: OAI.NumberTheory.ABC.Zero.Tangent ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
variable (p) in
public def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm])
variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl
variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f
section
variable [DecidableEq σ]
private def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0
omit [Fact p.Prime] in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl
private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  refine funext fun j => W.ext fun m => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]
end
variable (p) [CharP R p]
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h
variable [NeZero s]
theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _
end OAI.NumberTheory.ABC.Zero
end
end

-- === MOD 165: OAI.NumberTheory.ABC.Witt.WeightsCoeffL ===
section
noncomputable section
variable {σ τ υ R S : Type*}
namespace OAI.NumberTheory.ABC.Witt
open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)
theorem coeffL_apply : coeffL m f = (sumAlgEquiv R σ τ f).coeff m := rfl
theorem coeffL_ne_zero : coeffL m f ≠ 0 ↔ m ∈ (sumAlgEquiv R σ τ f).support := by
  rw [coeffL_apply, mem_support_iff]
@[simp]  theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f
theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
theorem coeffL_mul [DecidableEq σ] :
    coeffL m (f * g) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal m, coeffL k.1 f * coeffL k.2 g := by
  simp only [coeffL_apply, map_mul, coeff_mul]
@[simp]  theorem coeffL_map (φ : R →+* S) :
    coeffL m (map φ f) = map φ (coeffL m f) := by
  simp only [coeffL_apply, sumAlgEquiv_map, coeff_map]
theorem coeffL_rename_inl (p : MvPolynomial σ R) :
    coeffL m (rename Sum.inl p) = (C (p.coeff m) : MvPolynomial τ R) := by
  rw [coeffL_apply, sumAlgEquiv_rename_inl, coeff_map]
theorem coeffL_rename_inr [DecidableEq σ] (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p) = if m = 0 then p else 0 := by
  rw [coeffL_apply, sumAlgEquiv_rename_inr, coeff_C]
  simp only [@eq_comm _ 0 m]
theorem coeffL_rename_inr_mul (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p * f) = p * coeffL m f := by
  rw [coeffL_apply, map_mul, sumAlgEquiv_rename_inr, coeff_C_mul]
  rfl
theorem as_sum_coeffL :
    f = ∑ m ∈ (sumAlgEquiv R σ τ f).support,
      rename Sum.inr (coeffL m f) * rename Sum.inl (monomial m (1 : R)) := by
  apply (sumAlgEquiv R σ τ).injective
  simp only [map_sum, map_mul, sumAlgEquiv_rename_inr, sumAlgEquiv_rename_inl, map_monomial,
    map_one, C_mul_monomial, mul_one]
  exact as_sum _
variable {m n f g}
theorem ext_coeffL (h : ∀ m, coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Deg.of_coeffL (hf : ∀ m, Deg v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Deg (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← le_sub_iff_add_le', ← mem_support_coeffL]
    exact hf m n
theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Low.of_coeffL (hf : ∀ m, Low v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Low (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_le_iff_le_add', ← mem_support_coeffL]
    exact hf m n
theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem High.of_coeffL (hf : ∀ m, High v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    High (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_lt_iff_lt_add', ← mem_support_coeffL]
    exact hf m n
theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Homog.of_coeffL (hf : ∀ m, Homog v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Homog (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← eq_sub_iff_add_eq', ← mem_support_coeffL]
    exact hf m n
theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl
theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]
variable [Algebra R S]
theorem algHom_coeffL (g : MvPolynomial τ R →ₐ[R] S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc : g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C, MvPolynomial.algebraMap_apply, hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl
theorem aeval_coeffL_coeff (x : τ → S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]
theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl
end OAI.NumberTheory.ABC.Witt
end
end

-- === MOD 166: OAI.NumberTheory.ABC.Witt.TranslateBounds ===
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}
omit [Fact p.Prime] in
private theorem scaledWt_one_m166 : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
section
variable {v : σ → ℝ}
private theorem coadd_aux (i : σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl
theorem Deg.coadd_scaled (hf : Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg
theorem Low.coadd_scaled (hf : Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem High.coadd_scaled (hf : High (scaledWt p v) d f) :
    High (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem Homog.coadd_scaled (hf : Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i
theorem Deg.invDeriv_scaled (hf : Deg (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Low.invDeriv_scaled (hf : Low (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem High.invDeriv_scaled (hf : High (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    High (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Homog.invDeriv_scaled (hf : Homog (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_m166] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_m166] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem High.invDeriv (hf : High (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    High (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_m166] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Homog.invDeriv (hf : Homog (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_m166] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Jet.invDeriv {z : σ → W p s R} (h : Jet z d f g)
    (m : σ × Fin s →₀ ℕ) :
    Jet z (d - Finsupp.weight (wt p) m) (invDeriv p m f) (invDeriv p m g) := by
  rw [Jet, ← map_sub, shift_invDeriv]
  exact High.invDeriv h m
end OAI.NumberTheory.ABC.Witt
end

-- === MOD 167: OAI.NumberTheory.ABC.Witt.Determinant ===
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}
section
variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ R)} {c : ι → ℝ}
theorem Deg.det (h : ∀ i j, Deg w (c j) (M i j)) : Deg w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _
theorem Low.det (h : ∀ i j, Low w (c j) (M i j)) : Low w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _
theorem Low.det_col (hw : ∀ i, 0 ≤ w i) (j : ι) (h : ∀ i, Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k : ι, if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw
end
section
variable [Fact p.Prime] [CharP R p] [IsDomain R]
theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]
theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
theorem Low.of_frobenius (hf : Low w (p * d) (f ^ p)) : Low w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
end
theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h
end OAI.NumberTheory.ABC.Witt
end

-- === MOD 168: OAI.LinearAlgebra.Determinant.Jacobi ===
section
namespace OAI.LinearAlgebra.Determinant
variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D : Derivation S R R)
private lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, if_pos rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (if_neg (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, if_neg (by rintro rfl; contradiction)]
lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all
end OAI.LinearAlgebra.Determinant
end

-- === MOD 169: OAI.NumberTheory.ABC.Zero.Wronskian ===
section
namespace OAI.NumberTheory.ABC.Zero
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, hv, Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le, map_zero, h (i + 1) hi, add_zero, eq_comm] at e
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h, map_zero, ih _ (stable x h), zero_add, eq_comm] at e
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p * (d - i.val))
      simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val + i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt, mul_zero]
        · rw [hkill _ (by omega), zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      have : Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · let k : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have ne : j ≠ k := by simp [k, Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self, step, updateCol_apply, if_neg ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _
end OAI.NumberTheory.ABC.Zero
end

-- === MOD 170: OAI.NumberTheory.ABC.Zero.Eliminate ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}
public structure Good (S : Set (σ → W p s K)) (d r : ℝ) (f : WP σ s K) : Prop where
  ne : f ≠ 0
  deg : Deg (wt p) d f
  low : ∀ z ∈ S, Low (wt p) r (shift z f)
theorem Good.mono (hf : Good S d r f) {d' r' : ℝ} (hd : d ≤ d') (hr : r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne, hf.deg.mono hd, fun z hz => (hf.low z hz).mono hr⟩
theorem Good.pow (hf : Good S d r f) (n : ℕ) : Good S (n * d) (n * r) (f ^ n) :=
  ⟨pow_ne_zero _ hf.ne, hf.deg.pow n, by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩
theorem Good.root [CharP K p] (hf : Good S (p * d) (p * r) (f ^ p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne, hf.deg.of_frobenius, fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius
section
variable (i : σ) (k : Fin s)
private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * ((p : ℝ) ^ Fin.val (k : Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))
private theorem lowD {z : σ → W p s K} (hf : Low (wt p) r (shift z f)) (n : ℕ) :
    Low (wt p) (r - n * ((p : ℝ) ^ Fin.val (k : Fin s))) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply, shift_invDeriv]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _
private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _
private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp
end
variable [CharP K p] {k l : Fin s} {a : ℕ}
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) :
    ∃ g, Good S (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, ⟨hne', ?_, ?_⟩, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)
theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) (t : Finset σ) :
    ∃ g, Good S (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - jump^[t.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hkill⟩ := ih
    obtain ⟨q, hq, hqi, hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)
theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (k : Fin s))) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq, hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, (hq.pow (2 * ((Fintype.card σ) + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (((p : ℝ) ^ Fin.val (k : Fin s))), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]
variable [NeZero s]
theorem kill_base (hf : Good S d r f) (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, Good S d (r - t.card * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, ⟨hne, degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n
theorem descend [PerfectRing K p] [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (l : Fin s))) ((p : ℝ) ^ Fin.val (l : Fin s)) g := by
  obtain ⟨q, hq, hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u, hu, _, hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  exact ⟨g, hu.root⟩
end OAI.NumberTheory.ABC.Zero
end
end

-- === MOD 171: OAI.NumberTheory.ABC.Zero.Main ===
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩
private theorem rise_one (a : ℕ) : 8 * rise 1 a ≤ (8 * a) ^ 2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise, Function.iterate_one, jump]
    calc 8 * (2 * (1 + 1) * (((n + 1) + 1) * (n + 1)))
      _ ≤ 8 * (2 * (1 + 1) * (((n + 1) + (n + 1)) * (n + 1))) := by
        gcongr
        omega
      _ = _ := by ring
private theorem rise_iter_one (a k : ℕ) :
    8 * (rise 1)^[k] a ≤ (8 * a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2, pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)
omit [Fintype σ] in
private theorem root_bound [Unique σ] (f : MvPolynomial σ K) (hn : f ≠ 0) :
    ∃ T : Finset K, T.card ≤ f.totalDegree ∧
      ∀ x : σ → K, eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h : g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx
theorem badBound : BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g, hg, dg, hz⟩ := hp f hn hd
  obtain ⟨T, hT, hroot⟩ := root_bound g hg
  refine ⟨T, hT.trans (dg.trans ?_), fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0 : ℕ) rfl)
  rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
  have h : ∀ a, a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)
end OAI.NumberTheory.ABC.Zero
end

-- === MOD 172: OAI.NumberTheory.ABC.Vanishing.Extract ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)
public def extract : WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)
lemma waeval_extract (x : ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u * W.map C (x i) + δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i : ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL_coeff, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]
lemma waeval_extract_poly (x : ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i : ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    conv_rhs => rw [W.slot_map, rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]
lemma pull_extract (c : Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η : Fin 2 → W p s (MvPolynomial σ R)}
    (h : (c.map (W.map C)).mulVec η = δ) (f : WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable (p)
public def affine : WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (), 1]
public def slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f
lemma pull_slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R)
    (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f
private abbrev Split (s : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R
lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f : WP (Fin 2) s R} (hf : f ≠ 0) :
    ∃ n, affine p (slice p n f) ≠ 0 := by
  let U : W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T : W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U * T, U] f
  have hP : P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj : Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy : IsUnit y := by
      rw [W.isUnit_iff, W.base_map, base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t, ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ : Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu : W.map φ U = y := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have ht' : W.map φ T = t := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have he : φ P = g f := by
      unfold P
      rw [algHom_waeval, algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_, hu⟩) f
      rw [Matrix.cons_val_zero, map_mul, hu, ht', ht]
    intro h
    apply inj.ne hf
    rw [← he, h, map_zero, map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n, affine, slice, waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U, T]
  · simp [U]
variable {p}
public def scaledDiff (v : W p s R) (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (), 0] n f
lemma waeval_scaledDiff (v x y : W p s R) (hy : v * y = 1)
    (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    waeval ![x, y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff, waeval_extract, affine, algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul, hy]
end OAI.NumberTheory.ABC.Vanishing
end
end

-- === MOD 173: OAI.NumberTheory.ABC.Vanishing.Bounds ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}
private lemma degree_left {τ : Type} (w : τ → ℝ) (x : W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul, W.slot_map]
  have h : Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl
lemma deg_extract {ι : Type} {f : WP ι s R} (hf : Deg (wt p) d f)
    (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R)) (m : σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1 : ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Deg.X le_rfl
lemma deg_affine (hf : Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx, WDeg.one.mono zero_le_one⟩)
variable {w : σ → ℝ}
omit [Fact p.Prime] in
lemma low_waeval (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} (hx : WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h : i = 0
  · subst i
    simpa [xWt, wt] using hx j
  · rw [xWt, if_neg h]
    exact Low.any hw
private lemma low_left {τ : Type} {x : W p s (MvPolynomial σ R)}
    {v : τ → ℝ} (hx : WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl
section
variable {u : W p s (MvPolynomial σ R)} {δ : Fin 2 → W p s (MvPolynomial σ R)}
variable {m : σ →₀ ℕ}
lemma low_extract (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    (hδ : WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i, 0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1 : ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Low.X (by simp [xWt, wt])
variable [NeZero s] [CharP R p]
private lemma low_product_waeval {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} {g z Δ : W p s (MvPolynomial σ R)}
    (hx : x 0 = g^e * z + Δ) (hg : Low w 1 (W.base g)) (hΔ : WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e * z + Δ, x 1] from funext (Fin.forall_fin_two.mpr ⟨hx, rfl⟩)]
  exact stability hw he hep hf hg hΔ
lemma low_powX_extract {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i) (hδ : WLow w 1 (δ 0)) :
    Low xBase (d - e*s * Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes : 0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i, 0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX, waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero, map_pow, mul_comm]
  · rw [W.base_map, base_wx, rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)
end
variable [NeZero s] {ε D L : ℝ}
variable (p) in
public def WithLoss (ε D L : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e : ℕ, 0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)
lemma start_loss (hf : Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1, fun e he _ => by rw [mul_zero, sub_zero]; exact hf.2 e he⟩
lemma end_loss (hf : WithLoss p ε D L f)
    (hL : 0 ≤ L) (h : 2 * (s:ℝ) * L ≤ ε * D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_, fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h, hL, mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]
variable [CharP R p]
lemma loss_extract (hf : WithLoss p ε D L f) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : WLow w 1 (δ 0)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ
lemma loss_slice (hf : WithLoss p ε D L f) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n
lemma loss_pull_extract {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D L (pull c f)) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i, WLow w 1 (δ i)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d, hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη : (c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hd,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i) * δ i)
  rw [← zero_add (1 : ℝ)]
  exact WLow.map_C.mul (hδ i)
lemma loss_pull_scaledDiff {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D 0 (pull c f))
    (v : W p s R) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx, WLow.zero⟩
end OAI.NumberTheory.ABC.Vanishing
end
end

-- === MOD 174: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Extraction ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]
variable {f : WP α s R}
lemma pull_extract {σ : Type} (c : Matrix α α (W p s R)) (u : W p s (MvPolynomial σ R))
    {δ η : α → W p s (MvPolynomial σ R)} (h : (c.map (W.map C)).mulVec η = δ)
    (m : σ →₀ ℕ) (f : WP α s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable [DecidableEq α] [NeZero s]
  {E : ℕ} {M : β → (Matrix α α (W p s R))ˣ} {ρ D : ℝ}
lemma extract_target (hf : IsTarget E M (2 * ρ) D f)
    (u : W p s (WP α s R))
    {m : α × Fin s →₀ ℕ} (hm : Finsupp.weight (wt p) m ≤ ρ * D) :
    IsTarget E M ρ D (extract u wx m f) := by
  refine ⟨deg_extract hf.deg u wx m, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  let η : α → W p s (WP α s R) :=
    ((M b)⁻¹.val.map (W.map C)).mulVec wx
  have hη : ((M b).val.map (W.map C)).mulVec η = wx := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let v : α × Fin s → ℝ := (E + (s : ℝ)) • wt p
  have ηlow (i) : WLow v (E + s) (η i) := by
    rw [← zero_add (E + (s : ℝ))]
    refine WLow.sum fun j _ => WLow.map_C.mul ?_
    exact fun _ => Low.X le_rfl
  have nn : ∀ i, 0 ≤ Sum.elim v w i := by
    rintro (i | i)
    · exact mul_nonneg (by positivity : 0 ≤ E + (s : ℝ)) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p := p) (s := s) (rename (R := R) (Sum.inl (α := α × Fin s) (β := σ)))
  let N := W.map (p := p) (s := s) (rename (R := R) (Sum.inr (α := α × Fin s) (β := σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) :=
    hG.rename fun _ => le_rfl
  have hpert (i) :
      WLow (Sum.elim v w) (E + s) (L u * N (Δ i) + L (η i)) := by
    refine WLow.add ?_ (fun j => (ηlow i j).rename fun _ => le_rfl)
    rw [← zero_add (E + (s : ℝ))]
    exact (WLow.any nn).mul (fun j => (hΔ i j).rename fun _ => le_rfl)
  have hstep := hf.order b r hr nn (N G) (fun i => L u * N (Y i)) _ hNG hpert
  rw [pull_extract _ u hη, waeval_extract_poly,
    show (fun i => L u * N (G ^ r i * Y i + Δ i) + L (η i)) =
      (fun i => N G ^ r i * (L u * N (Y i)) + (L u * N (Δ i) + L (η i))) by
        funext i; rw [map_add, map_mul, map_pow, mul_add, add_assoc, mul_left_comm]]
  refine (hstep.coeffL m).mono ?_
  rw [weight_smul]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ E + (s : ℝ))]
lemma IsTarget.extract (hf : IsTarget E M (2 * ρ) D f)
    {x : α → W p s R} (u : W p s R)
    (hx : ¬ Low (wt p) (ρ * D) (shift (fun i => u * x i) f)) :
    ∃ g, IsTarget E M ρ D g ∧ waeval x g ≠ 0 := by
  unfold Low OnSupp at hx
  push_neg at hx
  obtain ⟨m, hm, hwt⟩ := hx
  refine ⟨_, extract_target hf (W.map C u) hwt.le, ?_⟩
  simpa only [waeval_extract, shift, map_mul] using mem_support_iff.mp hm
lemma IsTarget.pow (hf : IsTarget E M ρ D f) (k : ℕ) :
    IsTarget E M ρ (k * D) (f ^ k) := by
  refine ⟨hf.deg.pow _, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  rw [map_pow, map_pow, mul_left_comm]
  exact (hf.order b r hr hw G Y Δ hG hΔ).pow _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 175: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.ExceptionalPolynomial ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
lemma homogeneous_avoid {α K : Type} [Nonempty α] [Field K]
    {q : MvPolynomial α K} (hne : q ≠ 0) {d : ℕ}
    (hd : q.totalDegree ≤ d) (hcard : d < Cardinal.mk K) :
    ∃ g : MvPolynomial α K, g ≠ 0 ∧ g.IsHomogeneous d ∧
      ∀ x : α → K, eval x g ≠ 0 → ∃ c : K, eval (c • x) q ≠ 0 := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_homogeneousComponent q).trans_ne hne)
  have hid : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨homogeneousComponent i q * X a ^ (d - i),
    mul_ne_zero hn (pow_ne_zero _ (X_ne_zero _)), ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hid] using
      (homogeneousComponent_isHomogeneous i q).mul (isHomogeneous_X_pow a (d - i))
  intro x hx
  let p := ∑ n ∈ Finset.range (q.totalDegree + 1),
    Polynomial.monomial n (eval x (homogeneousComponent n q))
  have hp : p.coeff i ≠ 0 := by
    rw [map_mul] at hx
    simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', if_pos hi] using left_ne_zero_of_mul hx
  have hpd : p.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_monomial_le _).trans
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hd)
  obtain ⟨c, hc⟩ := p.exists_eval_ne_zero_of_natDegree_lt_card
    (fun h => hp (by rw [h, Polynomial.coeff_zero]))
    ((Nat.cast_le.mpr hpd).trans_lt hcard)
  refine ⟨c, ne_of_eq_of_ne ?_ hc⟩
  conv_lhs => rw [← sum_homogeneousComponent q, map_sum]
  unfold p
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_monomial,
    OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous j q), mul_comm]
open OAI.NumberTheory.ABC.Zero
lemma IsTarget.project {α β : Type} [Nonempty α] [Fintype α] [DecidableEq α]
    {E T₀ p s : ℕ} [Fact p.Prime] [NeZero s]
    {M : β → (Matrix α α (W p s (ZMod p)))ˣ}
    (hT : 0 < T₀) (hp : (rise (Fintype.card α))^[s - 1] T₀ < p)
    {f : WP α s (ZMod p)} (hn : f ≠ 0)
    (hf : IsTarget E M (2 * (1 / T₀)) (T₀ * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial α (ZMod p), g ≠ 0 ∧
      g.IsHomogeneous ((rise (Fintype.card α))^[s - 1] T₀) ∧
      Avoids E T₀ M (1 / T₀) g := by
  let S := {z | Low (wt p) ((p : ℝ) ^ (s - 1)) (shift (p := p) z f)}
  obtain ⟨q, hq, hd, hz⟩ := OAI.NumberTheory.ABC.Zero.project (S := S) (s - 1) T₀
    (Nat.sub_lt (NeZero.pos s) zero_lt_one) hp ⟨hn, hf.deg, fun _ h => h⟩
  obtain ⟨g, hg, hgd, hv⟩ := homogeneous_avoid hq hd
    (by rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]; exact hp)
  refine ⟨g, hg, hgd, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hv _ hx
  have hm : (fun i => W.teich c * x i) ∉ S := fun h => hc (by
    have eq : c • (W.base ∘ x) = fun i => (W.teich c * x i).slot 0 := by
      funext i; rw [← W.base_apply, map_mul]
      simp [W.base_apply]
    rw [eq]; exact hz _ h)
  obtain ⟨f', htarget, hne⟩ := hf.extract (x := x) (W.teich c) (by
    rw [one_div, inv_mul_cancel_left₀ (by positivity)]; exact hm)
  rintro _ ⟨k, rfl⟩
  rw [Nat.cast_mul, mul_comm (T₀ : ℝ), mul_assoc]
  exact ⟨f' ^ k, htarget.pow _, by rw [map_pow]; exact pow_ne_zero _ hne⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 176: OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero Filter
lemma unit_ge {n : ℕ} (hn : 0 < n) (E m : ℕ) :
    10*E ≤ unitScale n E m := by
  unfold unitScale buffer
  exact ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
lemma margin {n E A s P : ℝ} (hn : 1 ≤ n) (he : 0 < E)
    (ha : 0 < A) (hp : 0 < P) (hw : 2*(E+s) ≤ A) :
    let T := n * (10*E + 2) * A
    Margin n s E (2*(1/T)) (T*P) (10*E*(A*P)) (A*P) := by
  intro T t ht
  have : 0 < n := zero_lt_one.trans_le hn
  have h : 3 ≤ n * (10*E + 2) / E :=
    (le_div_iff₀ he).mpr (le_trans (by linarith : 3*E ≤ 10*E + 2)
      (le_mul_of_one_le_left (by positivity) hn))
  calc
    _ = (t-1)*(10*E + 2)*A*P - (n * (10*E + 2) / E)*t*A*P + 2*(E+s)*P := by
      dsimp only [T]; field_simp
    _ ≤ (t-1)*(10*E + 2)*A*P - 3*t*A*P + A*P := by gcongr
    _ = _ := by ring
lemma start {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    {E m p : ℕ} [Fact p.Prime] (he : 0 < E) (hp : E < p)
    (hm : m = number (Fintype.card α) (Fintype.card β) E)
    (M : β → (Matrix α α (W p (m+1) (ZMod p)))ˣ) :
    let T := unitScale (Fintype.card α) E m
    ∃ f, f ≠ 0 ∧ IsTarget E M (2*(1/T)) (T * (p:ℝ)^m) f := by
  have : 0 < p := he.trans hp
  have : 0 < buffer E m := by unfold buffer; positivity
  dsimp only
  refine initial (k:=10*E) (L:=dilation (Fintype.card α) E)
    (B:=buffer E m * p ^ m) M hp (by positivity) hm (by positivity) ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · unfold unitScale
    push_cast
    exact (mul_assoc ..).ge
  · unfold dilation unitScale
    push_cast
    conv_rhs => rw [add_mul, one_mul]
    refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ (by positivity))
    ring
  · unfold unitScale
    push_cast
    apply margin (by exact_mod_cast (Fintype.card_pos (α:=α))) (by positivity)
      (by positivity) (by positivity)
    unfold buffer
    push_cast
    exact le_add_of_nonneg_right (by positivity)
theorem wittPolynomialBound : WittPolynomialBound exceptionalDegree := by
  intro α β _ _ _ _
  let n := Fintype.card α
  let b := Fintype.card β
  have hn : 0 < n := Fintype.card_pos
  refine ⟨(primrec_exceptionalDegree (.const n) (.const b) .id).to_comp, fun E he => ?_⟩
  have he' : 0 < E := (Nat.mul_pos (by decide) hn).trans_le he
  let m := number n b E
  let T := unitScale n E m
  have hm : 10^6 ≤ m := slots_ge _ _ _
  have hu := unit_ge hn E m
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hu
  refine ⟨m+1, T, 1/T, Nat.le_succ_of_le hm, hT, by positivity,
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu), ?_⟩
  intro _
  filter_upwards [eventually_gt_atTop E, eventually_gt_atTop (exceptionalDegree n b E)] with p hp hp'
  intro _ M
  obtain ⟨f, hn, hf⟩ := start he' hp rfl M
  unfold exceptionalDegree at hp' ⊢
  exact IsTarget.project hT hp' hn hf
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

-- === MOD 177: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Matching ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open NumberField OAI.NumberTheory.Transcendence.Arith Gauge
variable {α β γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {idx : β → α → γ} {τ σ : Type} [Fintype τ]
public structure Splits (E : ℕ) (r : τ → γ → ℕ) (a : γ → K)
    (v : Place K) (D : τ → ℝ) : Prop where
  nonneg (e) : 0 ≤ D e
  budget : ∑ e, D e ≤ localRad a v + (∑ j, lam a v j) / E
  split (j) : ∑ e, r e j * D e = lam a v j
public def pad (E k : ℕ) (H i : ℝ) : ℝ :=
  (1 + i / E) * (H / k)
public structure Matches {E k : ℕ} (F : ProbePlan idx τ σ E k)
    (a : γ → K) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  small : ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (pad E k H 3)
  factors : ∀ v : Place K, ∃ D, Splits E F.mult a v D ∧ ∀ e,
    v.abv (MvPolynomial.aeval z (F.g e)).val ≤
      Real.exp (arch v (F.len e * pad E k H 2) - D e)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

-- === MOD 178: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.LocalLosses ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open OAI.NumberTheory.Transcendence.Arith
public abbrev Remainder (γ : Type) (E : ℕ) := {r : γ → Fin E // ∃ j, 0 < (r j).val}
public abbrev Pattern (γ : Type) (E : ℕ) := γ ⊕ Remainder γ E
variable {γ : Type} [DecidableEq γ] {E : ℕ}
public def weights (e : Pattern γ E) (j : γ) : ℕ := match e with
  | .inl i => if i = j then E else 0
  | .inr r => (r.val j).val
lemma weights_le (e : Pattern γ E) (j) : weights e j ≤ E := by
  cases e with
  | inl i => simp only [weights]; split <;> simp
  | inr r => exact (r.val j).isLt.le
lemma weights_pos (hE : 0 < E) (e : Pattern γ E) : ∃ j, 0 < weights e j := by
  cases e with
  | inl i => exact ⟨i, by simpa [weights]⟩
  | inr r => exact r.property
variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}
omit [DecidableEq γ] in
private lemma exists_steps (v : FinPlace K) (ha : ∀ j, a j ≠ 0) (j : γ) :
    ∃ n : ℕ, lam a (.fin v) j = n * Real.log v.step := by
  let : Nonempty γ := ⟨j⟩
  obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
  have h := lam_nonneg ha (.fin v) j
  rw [lam, ← hi, Place.abv_fin, v.abv_eq_step (ha i), v.abv_eq_step (ha j),
    Real.log_zpow, Real.log_zpow, ← sub_mul, ← Int.cast_sub] at h ⊢
  generalize (_ - _ : ℤ) = z at *
  have hz : (0 : ℝ) ≤ z :=
    nonneg_of_mul_nonneg_left h (Real.log_pos v.one_lt_step)
  refine ⟨z.toNat, ?_⟩
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hz : 0 ≤ z)).symm
private lemma place_remainder (s : γ → Fin E) :
    ∃ c : Remainder γ E → ℕ, ∑ r, c r ≤ 1 ∧
      ∀ j, ∑ r, (r.val j).val * c r = (s j).val := by
  by_cases h : ∃ j, 0 < (s j).val
  · exact ⟨fun r => if r = ⟨s, h⟩ then 1 else 0, by simp, by simp [mul_ite]⟩
  · push_neg at h
    exact ⟨0, by simp, fun j => by simp [(h j).antisymm (Nat.zero_le _)]⟩
private lemma split_mult (n : γ → ℕ) (hE : 0 < E) :
    ∃ m : Pattern γ E → ℕ, (∀ j, ∑ e, weights e j * m e = n j) ∧
      (∑ e, m e) * E ≤ (∑ j, n j) + E := by
  obtain ⟨c, hc, hc'⟩ := place_remainder fun j => (⟨n j % E, Nat.mod_lt _ hE⟩ : Fin E)
  refine ⟨Sum.elim (fun j => n j / E) c, fun j => ?_, ?_⟩
  · simpa [Fintype.sum_sum_type, weights, ite_mul, hc'] using Nat.div_add_mod (n j) E
  · rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _)
      (mul_le_of_le_one_left (Nat.zero_le E) hc)
lemma allocate (ha : ∀ j, a j ≠ 0) (hE : 0 < E) (v : Place K) :
    ∃ D : Pattern γ E → ℝ, Splits E weights a v D ∧
      (¬ v.IsInf → ∀ e, ∃ x : K, v.abv x = Real.exp (-D e)) := by
  have hE' : 0 < (E : ℝ) := by positivity
  cases v with
  | inf v =>
    refine ⟨Sum.elim (fun j => lam a (.inf v) j / E) (fun _ => 0),
      ⟨?_, ?_, ?_⟩, fun h => (h rfl).elim⟩
    · rintro (j|r)
      · exact div_nonneg (lam_nonneg ha _ _) hE'.le
      · exact le_rfl
    · simp [Fintype.sum_sum_type, localRad_inf, Finset.sum_div]
    · simp [Fintype.sum_sum_type, weights, ite_mul, mul_div_cancel₀ _ hE'.ne']
  | fin v =>
    by_cases h : ∀ i j, (Place.fin v).abv (a i) = (Place.fin v).abv (a j)
    · have h' (j) : lam a (.fin v) j = 0 := by
        let : Nonempty γ := ⟨j⟩
        obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
        rw [lam, ← hi, h i j, sub_self]
      exact ⟨0, ⟨by simp, by simp [h', localRad_eq_zero h], by simp [h']⟩,
        fun _ _ => ⟨1, by simp⟩⟩
    choose n hn using exists_steps v ha
    obtain ⟨m, hm, hbudget⟩ := split_mult n hE
    have hstep := Real.log_pos v.one_lt_step
    refine ⟨fun e => m e * Real.log v.step, ⟨fun e => by positivity, ?_, ?_⟩, ?_⟩
    · have hrad : localRad a (.fin v) = Real.log v.step :=
        (localRad_eq_step h).trans (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log v)
      have hbudget' : (∑ e, (m e : ℝ)) * E ≤ (∑ j, (n j : ℝ)) + E := by
        exact_mod_cast hbudget
      simp_rw [hrad, hn, ← Finset.sum_mul, ← sub_le_iff_le_add', le_div_iff₀ hE']
      linear_combination Real.log v.step * hbudget'
    · intro j
      rw [hn, ← hm, Nat.cast_sum, Finset.sum_mul]
      simp [mul_assoc]
    · intro _ e
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log v.step_pos,
        ← zpow_natCast, ← zpow_neg]
      exact v.exists_abv_eq_step_zpow _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

-- === MOD 179: OAI.NumberTheory.ABC.LogRootDiscriminant ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField Real
public def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K
variable (K : Type*) [Field K] [NumberField K]
lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)
end OAI.NumberTheory.ABC
end
end
end

-- === MOD 180: OAI.NumberTheory.Transcendence.Arith.Gauge.Operations ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}
open Function (Surjective)
section
variable {p : V →ₗ[K] W} {g : V → ℝ}
theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg : IsSeminorm v g)
include hg
theorem quotient_le (p : V →ₗ[K] W) (x) : quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩
theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩
theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
private theorem ratio_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) (x) : abv v (f x) / g x ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  exact (div_le_iff₀ (hg.pos hx)).mpr (h x)
private theorem ratio_bdd (f : V →ₗ[K] K) :
    BddAbove (Set.range fun x => abv v (f x) / g x) := by
  obtain ⟨c, hc⟩ := hg.bound_exp f
  exact ⟨exp c, by rintro _ ⟨x, rfl⟩; exact hg.ratio_le (exp_pos _).le hc x⟩
theorem dual_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) : dual v g f ≤ C :=
  ciSup_le (hg.ratio_le hC h)
theorem apply_le_dual (f : V →ₗ[K] K) (x) :
    abv v (f x) ≤ dual v g f * g x := by
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  exact (div_le_iff₀ (hg.pos hx)).mp (le_ciSup (hg.ratio_bdd f) x)
theorem dual_seminorm : IsSeminorm v (dual v g) := by
  refine isSeminorm_iSup (fun x => ?_) hg.ratio_bdd
  simp_rw [div_eq_inv_mul]
  exact ((isSeminorm_abv v).comp (Module.Dual.eval K V x)).scale
    (inv_nonneg.mpr (hg.nonneg _))
theorem dual_nonneg (f) : 0 ≤ dual v g f := hg.dual_seminorm.nonneg f
theorem dual [FiniteDimensional K V] : IsGauge v (dual v g) := by
  refine ⟨hg.dual_seminorm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
  exact ⟨g x, fun l => (hg.apply_le_dual l x).trans_eq (mul_comm ..)⟩
end IsGauge
theorem Good.dual [FiniteDimensional K V] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => dual v (g v)) := by
  refine ⟨fun v => (hg.isGauge v).dual_seminorm, fun l => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.lower l
    exact ⟨E, hE, fun v => (hg.isGauge v).dual_le (exp_pos _).le (h v)⟩
  · obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
    obtain ⟨E, hE, h⟩ := hg.upper x
    refine ⟨E, hE, fun v l => ((hg.isGauge v).apply_le_dual l x).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h v) ((hg.isGauge v).dual_nonneg _)
section
variable {g : V → ℝ} {h : W → ℝ}
private abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z with
  | zero => exact ⟨0, by rintro _ ⟨r, rfl⟩; have hz := r.2.1.smul (0 : K) (0 : V ⊗[K] W); rw [zero_smul, map_zero, zero_mul] at hz; exact hz.le⟩
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => have hz := hr.smul (0 : K) (0 : V ⊗[K] W); rw [zero_smul, AbsoluteValue.map_zero, zero_mul] at hz; exact hz.le
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
theorem tensor_map_le {g' : V' → ℝ} {h' : W' → ℝ}
    (hg' : IsSeminorm v g') (hh' : IsSeminorm v h')
    {f : V →ₗ[K] V'} {l : W →ₗ[K] W'} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ x, g' (f x) ≤ C * g x)
    (hl : ∀ y, h' (l y) ≤ D * h y) (z) :
    tensor v g' h' (TensorProduct.map f l z) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_tensor ..).map_le_mul_tensor _ (mul_nonneg hC hD) (fun x y => ?_) z
  rw [TensorProduct.map_tmul, mul_mul_mul_comm C D]
  exact (hg'.tensor_tmul_le hh' ..).trans
    (mul_le_mul (hf _) (hl _) (hh'.nonneg _) ((hg'.nonneg _).trans (hf _)))
end IsSeminorm
variable {ι κ : Type*}
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
theorem IsGauge.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : IsGauge v g) (hh : IsGauge v h) : IsGauge v (tensor v g h) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨d, hd⟩ := hg.lower_basis b
  obtain ⟨e, he⟩ := hh.lower_basis c
  apply isGauge_of_basis (isSeminorm_tensor ..) (b.tensorProduct c) (d + e)
  rintro z ⟨i, j⟩
  rw [exp_add]
  exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
    (fun x => hd x i) (fun y => he y j) z
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
public def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
public def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]
theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z with
  | zero => simp
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
variable {g : V → ℝ} {h : W → ℝ}
theorem IsSeminorm.evalLeft_le (hh : IsSeminorm v h) (f : V →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, abv v (f x) ≤ C * g x) (z) :
    h (evalLeft f z) ≤ C * tensor v g h z := by
  refine hh.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalLeft_tmul, hh.smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (hh.nonneg _)
theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end

-- === MOD 181: OAI.NumberTheory.Transcendence.Arith.Gauge.Exact ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}
section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
public def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}
theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem cost_submodule_quotient_le (S : Submodule K V) :
    cost g ≤ cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ) :=
  hg.cost_exact_le (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
theorem le_cost_of_surjective
    (hh : Good h) (hp : Surjective p) (hF : Light F)
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost (fun v (x : LinearMap.ker p) => g v x) + cost h
      ≤ cost g + finrank K (LinearMap.ker p) * log (finrank K V) + finrank K W * mean F := by
  simpa only [mean_zero, zero_add] using hg.le_cost_exact_of_bound
    (hg.submodule (LinearMap.ker p)) hh (LinearMap.ker p).subtype_injective hp
    (LinearMap.exact_subtype_ker_map p) light_zero hF (by simp) hf
end Good
variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}
private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d : Detect g E)
include d
theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective
theorem of_bound {h : P → V → ℝ}
    (hb : ∀ v x, g v x ≤ exp (F v) * h v x) : Detect h (fun v => E v + F v) := by
  intro S hS
  obtain ⟨f, hf, hb'⟩ := d S hS
  refine ⟨f,hf,fun v x hx => (hb' v x hx).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ..) (exp_pos _).le
theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
theorem detect_test [Finite ι] {f : V →ₗ[K] (ι → K)} (hf : Injective f) :
    Detect (fun v => test v f) (fun _ : P => 0) := by
  intro S hS
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by simpa [funext_iff] using ((map_ne_zero_iff f hf).mpr hx0)
  exact ⟨(LinearMap.proj i).comp f, ⟨x,hx,hi⟩, fun v y _ => by
    rw [exp_zero, one_mul]; exact le_test v f y i⟩
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
public def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring
theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl
theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_dualBasis (b a : Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹ := by
  have hi := Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.dualBasis_repr]
theorem Framed.dual {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsGauge v g) :
    Framed v (dual v g) b.dualBasis (-t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨a.dualBasis, fun i => - w i, fun i => ?_, fun f i => ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact hg.dual_le (exp_pos _).le (fun x => by simpa using hr x i)
  · rw [Basis.dualBasis_repr, sub_neg_eq_add, mul_comm]
    exact (hg.apply_le_dual f (a i)).trans
      (mul_le_mul_of_nonneg_left (ha i) (hg.dual_nonneg _))
  · rw [Finset.sum_neg_distrib, det_dualBasis, map_inv₀, log_inv]
    ring
theorem Good.cost_dual [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.dual v (g v)) ≤ - cost g ∧
    - cost g ≤ cost (fun v => Gauge.dual v (g v)) + finrank K V * log (finrank K V) := by
  let b := Module.finBasis K V
  have h := hg.dual.cost_of_framed (hg.hasMean_logDet b).neg
    (fun v => ((hg.isGauge v).framed b).dual (hg.isGauge v))
  rwa [show finrank K (V →ₗ[K] K) = _ from Subspace.dual_finrank_eq] at h
theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]
theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end

-- === MOD 182: OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
open Filter NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos
theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))
open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _
private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)
theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w
variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop
theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h
private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1
theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w
theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha
theorem cover_ne {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : fieldLoss K - 50 ≤ mean R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    (y : K) :
    ∃ a : K, a ≠ y ∧ ∀ v, v.abv (a - c v) ≤ exp (R v) := by
  obtain ⟨s, hcard, hs⟩ := cover_many hR hf c hc le_rfl (by rwa [zero_add])
  rw [mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hcard
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z, hxz.symm, hs z hz⟩
  · exact ⟨x, h, hs x hx⟩
theorem ScalarCover.assemblyStep : ScalarCover where
  cover hR hf hm c hc := cover_ne hR hf (by linarith) c
    ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv])) _
theorem finite_box {R : Place K → ℝ} (hR : Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))
variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}
theorem ball_mono : Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))
theorem Rounds.mean_nonneg (h : Rounds g E) : 0 ≤ mean E :=
  hasMean_zero.le h.light.hasMean h.nonneg
variable [AddCommGroup V] [Module K V]
theorem Good.zero_mem_ball (hg : Good g) (t) : (0 : V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le
theorem Good.height_le_of_mem (hg : Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)
theorem Good.finite [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (ball g t).Finite := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)
theorem Good.card_pos [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)
public def baseLoss (E : Place K → ℝ) : ℝ := fieldLoss K + mean E - 40
theorem Good.cover_smul (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]
theorem Good.represent (hg : Good g) (hE : Rounds g E) (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v
theorem Good.discrete [FiniteDimensional K V] (hg : Good g) :
    DiscreteCost K Set.univ (height g) where
  span := Submodule.span_univ
  finite t := by
    obtain ⟨E, hE⟩ := hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hg.represent hE x
    exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩
theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl
omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))
theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)
theorem Rounds.quotient_line (hE : Rounds g E) (hg : Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light := hE.light
  nonneg := hE.nonneg
  up v hv y := by
    obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z
theorem Good.fiber_many (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact if_pos ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]
private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)
public def logCount (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  log (ball g t).ncard / finrank ℚ K
variable [FiniteDimensional K V]
theorem Good.logCount_nonneg (hg : Good g) (t : ℝ) : 0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le
theorem Good.logCount_le_iff (hg : Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]
theorem Good.le_logCount_iff (hg : Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]
theorem Good.fiber_count (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))
theorem Good.eventually_le_logCount (hg : Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN
theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank
theorem Good.finrank_ball (hg : Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)
omit [FiniteDimensional K V] in
theorem Good.half (hg : Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx
public def profile (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)
theorem Good.bound (hg : Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]
omit [FiniteDimensional K V] in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))
theorem Good.logCount_le (hg : Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))
theorem Good.le_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E) := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  have h (i : Fin (finrank K V)) : ∃ u : Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u, a • b i ∈ ball g (t + baseLoss E - 1) := by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0}, by simp, by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u, hu, hu'⟩ := hg.cover_smul hE (b.ne_zero i)
      (t := t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm, add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u, hu.le, fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff, profile, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add, exp_le_exp, ← arch_add, Fintype.card_fin]
  apply arch_mono
  have hlog : log (finrank K V) ≤ log (finrank K V + 1) := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]
theorem Good.abs_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E := by
  have hL : 2 ≤ loss (finrank K V) E := by
    unfold loss
    linarith [fieldLoss_ge K, hE.mean_nonneg, log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t := t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)
theorem Good.cost_le_sum_min (hg : Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))
theorem Good.sum_minHeight (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'
theorem MinkowskiLaws.assemblyStep : MinkowskiLaws where
  finite := Good.finite
  height_le hg := hg.height_le_of_mem
  represent hg := hg.represent
  discrete := Good.discrete
  sum_minHeight hg := hg.sum_minHeight
  log_count hg := hg.abs_logCount
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end

-- === MOD 183: OAI.NumberTheory.ABC.HeightNormalization ===
section
section
namespace OAI.NumberTheory.ABC
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {K ι : Type*} [Field K] [NumberField K]
lemma logRootDiscriminant_eq_abs (K : Type*) [Field K] [NumberField K] :
    logRootDiscriminant K = |log (discr K)| / Module.finrank ℚ K := by
  rw [← abs_of_nonneg (logRootDiscriminant_nonneg K), logRootDiscriminant, abs_div, log_abs, Nat.abs_cast]
theorem exists_box {R : Place K → ℝ} {μ} (h : HasMean R μ)
    (hex : ∀ v : FinPlace K, ∃ x, v.abv x = exp (R (.fin v))) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v + arch v (logRootDiscriminant K + 2 - μ)) := by
  have h' := h.add (hasMean_arch (logRootDiscriminant K + 2 - μ))
  apply exists_small_scalar h'.light
  · intro v hv
    rw [arch_eq_zero hv, add_zero]
    cases v with
    | inf => exact (hv rfl).elim
    | fin v => exact hex v
  · rw [h'.eq, ← logRootDiscriminant_eq_abs]
    linarith
theorem exists_normalization [Finite ι] (x : ι → K) :
    ∃ c : K, c ≠ 0 ∧ ∀ (v : Place K) (i : ι),
      v.abv (c * x i) ≤ exp (arch v (projectiveHeight x + logRootDiscriminant K + 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by simp [exp_nonneg]⟩
  have hf := Set.finite_range x
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  have hex (v : Place K) : ∃ y, v.abv y = exp (-log (v.abvMax x)) := by
    obtain ⟨i, hi⟩ := v.exists_eq_abvMax hf
    exact ⟨_, by rw [exp_neg, exp_log (v.abvMax_pos hf hx), ← hi, ← map_inv₀]⟩
  obtain ⟨c, hc, h⟩ := exists_box (hasMean_projectiveHeight hf).neg (fun v => hex (.fin v))
  refine ⟨c, hc, fun v i => ?_⟩
  rw [map_mul]
  refine (mul_le_mul (h v) ((v.le_abvMax hf i).trans (le_exp_log _))
    (v.abv.nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, neg_add_cancel_comm, sub_neg_eq_add, add_comm _ (projectiveHeight x),
    ← add_assoc]
end OAI.NumberTheory.ABC
end
end

-- === MOD 184: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Factorization ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
open Fintype (card)
variable {γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {E : ℕ} {a : γ → K}
public abbrev Factors (γ : Type) (E : ℕ) := Pattern γ E ⊕ γ
section
variable [DecidableEq γ]
public def powers : Factors γ E → γ → ℕ :=
  Sum.elim weights (fun i j => if i = j then 1 else 0)
omit [Fintype γ] in
lemma powers_le (hE : 0 < E) (e : Factors γ E) (j) : powers e j ≤ E := by
  cases e with
  | inl e => exact weights_le ..
  | inr i => simp only [powers, Sum.elim_inr]; split <;> omega
omit [Fintype γ] in
lemma powers_pos (hE : 0 < E) (e : Factors γ E) : ∃ j, 0 < powers e j := by
  cases e with
  | inl e => exact weights_pos hE e
  | inr i => exact ⟨i, by simp [powers]⟩
end
public structure Factored {τ : Type} [Fintype τ] (E : ℕ) (C : ℝ) (a : γ → K)
    (r : τ → γ → ℕ) where
  g : τ → K
  exact : ∃ c : K, c ≠ 0 ∧ ∀ j, ∏ e, g e ^ r e j = c * a j
  m : τ → ℝ
  nonneg (e) : 0 ≤ m e
  budget (j) : ∑ e, r e j * m e = projectiveHeight a
  factors (v : Place K) : ∃ D, Splits E r a v D ∧ ∀ e,
    v.abv (g e) ≤ exp (arch v (m e + C * fieldLoss K) - D e)
section
variable {τ : Type} [Fintype τ] {r : τ → γ → ℕ}
lemma Factored.integral {C : ℝ} (A : Factored E C a r) (e : τ) :
    IsIntegral ℤ (A.g e) := by
  rw [FinPlace.isIntegral_iff]
  intro v
  obtain ⟨_, hD, h⟩ := A.factors (.fin v)
  refine (h e).trans ?_
  rw [arch_eq_zero (Place.not_isInf_fin _), exp_le_one_iff, sub_nonpos]
  exact hD.nonneg e
private lemma delta_le : OAI.NumberTheory.ABC.logRootDiscriminant K + 2 ≤ fieldLoss K := by
  rw [fieldLoss, ← OAI.NumberTheory.ABC.logRootDiscriminant_eq_abs]
  linarith [spanLoss_nonneg K]
variable {m : τ → ℝ} {D : Place K → τ → ℝ}
private lemma losses_light (hs : ∀ v, Splits E r a v (D v))
    (e : τ) (he : ∃ j, 0 < r e j) : Light (D · e) := by
  obtain ⟨j, hj⟩ := he
  refine light_squeeze light_zero (hasMean_lam a j).light (fun v => (hs v).nonneg e)
    (fun v => ?_)
  rw [← (hs v).split j]
  refine (le_mul_of_one_le_left ((hs v).nonneg e) (Nat.one_le_cast.mpr hj)).trans ?_
  exact Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg (r i j)) ((hs v).nonneg i))
    (Finset.mem_univ e)
private lemma budget_eq (hs : ∀ v, Splits E r a v (D v))
    (avg : ∀ e, HasMean (D · e) (m e)) (j) :
    ∑ e, r e j * m e = projectiveHeight a := by
  rw [← (hasMean_sum (s := Finset.univ) fun e _ => (avg e).const_mul (r e j)).eq,
    funext fun v => (hs v).split j]
  exact (hasMean_lam a j).eq
private lemma correction_height [Nonempty γ] (ha : ∀ j, a j ≠ 0)
    (hs : ∀ v, Splits E r a v (D v)) (hr : ∀ e j, r e j ≤ E)
    (avg : ∀ e, HasMean (D · e) (m e))
    {g : τ → K} (hne : ∀ e, g e ≠ 0)
    (hg : ∀ e (v : Place K), v.abv (g e) ≤ exp (arch v (m e + fieldLoss K) - D v e)) :
    projectiveHeight (fun j => a j / ∏ e, g e ^ r e j) ≤ E * (card τ * fieldLoss K) := by
  let err (e : τ) (v : Place K) :=
    arch v (m e + fieldLoss K) - D v e - log (v.abv (g e))
  have mean_err (e) : HasMean (err e) (fieldLoss K) := by
    simpa only [abv_place, add_sub_cancel_left, sub_zero] using
      ((hasMean_arch (m e + fieldLoss K)).sub (avg e)).sub (hasMean_log (g e))
  have hm := ((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub
    (hasMean_arch (projectiveHeight a))).add
    ((hasMean_sum (s := Finset.univ) fun e _ => mean_err e).const_mul E)
  rw [sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
  apply (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range _)).le hm
  intro v
  obtain ⟨j, hj⟩ := v.exists_eq_abvMax (Set.finite_range (fun j => a j / ∏ e, g e ^ r e j))
  have nz (e) : v.abv (g e ^ r e j) ≠ 0 :=
    (v.abv.pos (pow_ne_zero _ (hne e))).ne'
  rw [← hj, map_div₀, map_prod, log_div (v.abv.pos (ha j)).ne'
    (Finset.prod_ne_zero_iff.mpr fun e _ => nz e), log_prod (fun e _ => nz e)]
  simp_rw [map_pow, log_pow]
  have key :
      ∑ e, r e j * (arch v (m e) - D v e - log (v.abv (g e))) ≤
        E * ∑ e, err e v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have he : 0 ≤ err e v :=
      sub_nonneg.mpr ((log_le_iff_le_exp (v.abv.pos (hne e))).mpr (hg e v))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr e j)) he)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold err
    have hfl : 0 ≤ fieldLoss K := by linarith [OAI.NumberTheory.ABC.logRootDiscriminant_nonneg K, delta_le (K := K)]
    by_cases ha_v : IsArch v <;> simp [arch_eq, arch_eq_zero, ha_v, hfl]
  simp only [mul_sub, Finset.sum_sub_distrib, (hs v).split j, lam] at key
  have hs' : ∑ e, r e j * arch v (m e) = arch v (projectiveHeight a) := by
    by_cases h : IsArch v
    · simpa [arch_eq h] using budget_eq hs avg j
    · simp [arch_eq_zero h]
  rw [hs'] at key
  linarith only [key]
end
variable [DecidableEq γ] [Nonempty γ]
lemma factor (ha : ∀ j, a j ≠ 0) (hE : 0 < E)
    {C : ℝ} (hC : E * (card (Pattern γ E) : ℝ) + 1 ≤ C) :
    Nonempty (Factored E C a (powers : Factors γ E → γ → ℕ)) := by
  choose D hs hreal using allocate ha hE
  let m (e) := mean (D · e)
  have avg (e) : HasMean (D · e) (m e) :=
    (losses_light hs e (weights_pos hE e)).hasMean
  have box (e) : ∃ g : K, g ≠ 0 ∧ ∀ v : Place K,
      v.abv g ≤ exp (arch v (m e + fieldLoss K) - D v e) := by
    obtain ⟨g, hg, h⟩ := OAI.NumberTheory.ABC.exists_box (avg e).neg
      (fun v => hreal (.fin v) (Place.not_isInf_fin _) e)
    refine ⟨g, hg, fun v => (h v).trans (exp_le_exp.mpr ?_)⟩
    rw [sub_neg_eq_add, add_comm _ (m e), add_comm (-_)]
    exact sub_le_sub_right (arch_mono v (add_le_add le_rfl delta_le)) _
  choose g hne hg using box
  let x (j) := a j / ∏ e, g e ^ weights e j
  obtain ⟨c, hc, hcx⟩ := OAI.NumberTheory.ABC.exists_normalization x
  have hΔ : 0 ≤ fieldLoss K := (by norm_num : (0 : ℝ) ≤ 100).trans (fieldLoss_ge K)
  refine ⟨{
    g := Sum.elim g (fun j => c * x j)
    m := Sum.elim m (fun _ => 0)
    exact := ⟨c, hc, fun j => ?_⟩
    nonneg := ?_
    budget := ?_
    factors := fun v => ⟨Sum.elim (D v) (fun _ => 0), ⟨?_, ?_, ?_⟩, ?_⟩
  }⟩
  · have nz : ∏ e, g e ^ weights e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun e _ => pow_ne_zero _ (hne e))
    rw [Fintype.prod_sum_type]
    simp [powers, pow_ite, x, -Fintype.prod_sum_type]
    rw [← mul_div_assoc c, mul_div_cancel₀ _ nz]
  · rintro (e|_)
    · exact hasMean_zero.le (avg e) (fun v => (hs v).nonneg e)
    · exact le_rfl
  · simpa [powers, Fintype.sum_sum_type] using budget_eq hs avg
  · rintro (e|_)
    · exact (hs v).nonneg e
    · exact le_rfl
  · simpa [Fintype.sum_sum_type] using (hs v).budget
  · simpa [powers, Fintype.sum_sum_type] using (hs v).split
  · rintro (e|j)
    · refine (hg e v).trans ?_
      simp only [Sum.elim_inl]
      have h1 : 1 ≤ C := (le_add_of_nonneg_left (by positivity)).trans hC
      have hle : fieldLoss K ≤ C * fieldLoss K := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hΔ
      by_cases hv : IsArch v <;> simp [arch_eq, arch_eq_zero, hv] <;> linarith
    · simp only [Sum.elim_inr, zero_add, sub_zero]
      refine (hcx v j).trans ?_
      have hle : projectiveHeight x + OAI.NumberTheory.ABC.logRootDiscriminant K + 2 ≤ C * fieldLoss K := by
        apply le_trans _ (mul_le_mul_of_nonneg_right hC hΔ)
        rw [add_one_mul, mul_assoc, add_assoc]
        exact add_le_add (correction_height ha hs weights_le avg hne hg) delta_le
      by_cases hv : IsArch v <;> simp [arch_eq, arch_eq_zero, hv] <;> linarith
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

-- === MOD 185: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Digits ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open NumberField Real OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits
variable {K : Type} [Field K] [NumberField K] {h : ℝ}
lemma integral_near (x : K) :
    ∃ q : 𝓞 K, ∀ v : InfinitePlace K, v ((q : K) - x) ≤ exp (fieldLoss K - 2) := by
  obtain ⟨s, hs, H⟩ := many_integral_near_inf (fun _ => x) le_rfl
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans hs))
  refine ⟨⟨q, (H q hq).1⟩, fun v => ((H q hq).2 v).trans ?_⟩
  rw [exp_le_exp, fieldLoss]
  have : 0 ≤ |log (discr K)| / Module.finrank ℚ K := by positivity
  linarith
private lemma base_cost (hh : 0 ≤ h) : 1 + (base h : ℝ) ≤ exp (h + 2) := by
  rw [exp_add]
  linear_combination base_le h + 2 * (one_le_exp hh) + exp h * (add_one_le_exp 2)
lemma base_bound (hh : 0 ≤ h) (v : InfinitePlace K) :
    v (base h : K) ≤ exp (h + fieldLoss K) := by
  rw [v.map_natCast]
  apply le_trans (le_add_of_nonneg_left zero_le_one)
  exact (base_cost hh).trans (exp_le_exp.mpr (by linarith [fieldLoss_ge K]))
lemma to_digits {n : ℕ} (hn : 0 < n) (hh : 0 ≤ h)
    (y : 𝓞 K) (hy : ∀ v : InfinitePlace K, v (y : K) ≤ exp (n * h)) :
    ∃ d : ℕ → 𝓞 K, (∑ i : Fin n, d i * (base h : 𝓞 K) ^ i.val) = y ∧
      ∀ i (v : InfinitePlace K), v (d i : K) ≤ exp (h + fieldLoss K) := by
  let t (i : ℕ) := (y : K) / (base h : K) ^ i
  have neg (v : InfinitePlace K) (x : K) : v (-x) = v x := v.1.map_neg x
  have hb : exp h ≤ (base h : ℝ) := Nat.le_ceil _
  have hb' := (exp_pos h).trans_le hb
  have round_scaled (i : ℕ) : ∃ q : 𝓞 K, (i = 0 → q = y) ∧ (i = n → q = 0) ∧
      ∀ v : InfinitePlace K, v ((q : K) - t i) ≤ exp (fieldLoss K - 2) := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨y, fun _ => rfl, by omega, by simp [t, exp_nonneg]⟩
    by_cases hin : i = n
    · subst i
      refine ⟨0, by omega, fun _ => rfl, fun v => le_trans (b := 1) ?_
        (one_le_exp (by linarith [fieldLoss_ge K]))⟩
      simpa [t, neg, div_le_one (pow_pos hb' n)] using
        (hy v).trans (show exp (n * h) ≤ (base h : ℝ) ^ n by rw [exp_nat_mul]; gcongr)
    · obtain ⟨q, hq⟩ := integral_near (t i)
      exact ⟨q, by omega, by omega, hq⟩
  choose q q0 qn hq using round_scaled
  refine ⟨fun i => q i - base h * q (i + 1), ?_, fun i v => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => (q i - base h * q (i + 1)) * (base h : 𝓞 K) ^ i)]
    apply Eq.trans _ (Eq.trans (Finset.sum_range_sub' (fun i => q i * (base h : 𝓞 K) ^ i) n)
      (by simp [q0 0 rfl, qn n rfl]))
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · push_cast
    apply le_trans (v.1.sub_le _ (t i) _)
    change v _ + v _ ≤ _
    have ht : t i = base h * t (i + 1) := by
      have : (base h : K) ≠ 0 := by exact_mod_cast hb'.ne'
      dsimp [t]
      rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ this]
    apply le_trans (add_le_add (hq i v) le_rfl)
    rw [ht, ← mul_sub, map_mul, v.map_natCast, ← neg_sub (q (i + 1) : K), neg]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq (i + 1) v) hb'.le))
    rw [show h + fieldLoss K = (h + 2) + (fieldLoss K - 2) by ring, exp_add]
    linear_combination exp (fieldLoss K - 2) * base_cost hh
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end

-- === MOD 186: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Padding ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
public def slack (E k : ℕ) (H : ℝ) : ℝ := H / k / E
variable {E k : ℕ} {H i j : ℝ}
lemma pad_nonneg (hH : 0 ≤ H) (hi : 0 ≤ i) : 0 ≤ pad E k H i := by
  unfold pad
  positivity
lemma slack_nonneg (hH : 0 ≤ H) : 0 ≤ slack E k H := by
  unfold slack
  positivity
lemma pad_step (hH : 0 ≤ H) (hij : i + 1 ≤ j) :
    pad E k H i + slack E k H ≤ pad E k H j := by
  have h := slack_nonneg (E := E) (k := k) hH
  unfold pad slack at *
  linear_combination H / k / E * hij
lemma le_slack {x : ℝ} (hE : 0 < E) (hk : 0 < k) (hx : E * k * x ≤ H) :
    x ≤ slack E k H := by
  rw [slack, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  linear_combination hx
lemma pad_small (hH : 0 ≤ H) (hE : 3 ≤ E) :
    pad E k H 3 ≤ 2 * H / k := by
  rw [pad, mul_div_assoc 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (3 : ℝ) / E ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hE) (by positivity)
  linarith
lemma pad_max (hH : 0 ≤ H) (hE : 4 ≤ E) (hk : E ≤ k) :
    ((k : ℝ) + 1) * pad E k H 4 ≤ (1 + 6 / E) * H := by
  have hE' : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have hk' : (E : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < k := by linarith
  unfold pad
  field_simp
  linear_combination H * hE' + 2 * H * hk'
lemma room (hH : 0 < H) (hE : 0 < E) {R : ℝ}
    (h : ((E : ℝ) + 1) * R ≤ k) :
    H / pad E k H 1 + R ≤ k := by
  unfold pad
  field_simp
  linear_combination h
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

-- === MOD 187: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Construction ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits
variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}
public abbrev Axis (τ : Type) (k : ℕ) := Option (τ × Fin k)
public abbrev Lengths (k : ℕ) (r : τ → γ → ℕ) :=
  {len : τ → Fin (k + 1) // (∀ e, 0 < (len e).val) ∧ (∀ j, ∑ e, r e j * (len e).val ≤ k)}
variable {r : τ → γ → ℕ}
public def make (idx : β → α → γ) (hr : ∀ e j, r e j ≤ E)
    (len : Lengths k r) : ProbePlan idx τ (Axis τ k) E k where
  mult := r
  mult_le := hr
  len e := (len.val e).val
  len_pos := len.prop.1
  budget := len.prop.2
  g e := poly none fun i : Fin (len.val e).val =>
    some (e, i.castLE (Nat.le_of_lt_succ (len.val e).isLt))
  deg _ := OAI.NumberTheory.ABC.Rational.Probes.Digits.degree ..
variable [Fintype γ] [Field K] [NumberField K]
    {a : γ → K} {C H : ℝ}
private lemma choose_lengths (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H) :
    ∃ L : Lengths k r, ∀ e, A.m e ≤ (L.val e).val * pad E k H 1 := by
  have hpad : 0 < pad E k H 1 := by unfold pad; positivity
  let len (e) := ⌊A.m e / pad E k H 1⌋₊ + 1
  have budget (j) : ∑ e, r e j * len e ≤ k := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ e, (r e j * A.m e / pad E k H 1 + E) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Nat.cast_mul, Nat.cast_add_one, mul_add, mul_one, mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Nat.floor_le (div_nonneg (A.nonneg e) hpad.le)) (by positivity))
          (Nat.cast_le.mpr (hr e j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, A.budget, hHt, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact room hH hE (by exact_mod_cast hroom)
  have hlen (e) : len e < k + 1 := by
    obtain ⟨j, hj⟩ := huse e
    apply Nat.lt_succ_of_le
    refine (Nat.le_mul_of_pos_left _ hj).trans (le_trans ?_ (budget j))
    exact Finset.single_le_sum (f := fun e => r e j * len e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  refine ⟨⟨fun e => ⟨len e, hlen e⟩, fun _ => Nat.succ_pos _, budget⟩, fun e => ?_⟩
  change _ ≤ (len e : ℝ) * _
  rw [← div_le_iff₀ hpad, Nat.cast_add_one]
  exact (Nat.lt_floor_add_one _).le
lemma digits (idx : β → α → γ) (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H)
    (hC : 1 ≤ C) (hslack : C * fieldLoss K ≤ slack E k H) :
    ∃ F ∈ Set.range (make (k := k) idx hr), ∃ z : Axis τ k → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧ F.Matches a H z := by
  obtain ⟨L, hL⟩ := choose_lengths A hr huse hE hk hroom hH hHt
  let F := make idx hr L
  let y (e) : 𝓞 K := ⟨A.g e, A.integral e⟩
  have hlen (e) : A.m e + C * fieldLoss K ≤ F.len e * pad E k H 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pad_step hH.le (i := 1) (by norm_num)) (by positivity))
    rw [mul_add]
    exact add_le_add (hL e) (hslack.trans (le_mul_of_one_le_left (slack_nonneg hH.le)
      (Nat.one_le_cast.mpr (F.len_pos _))))
  have hy (e) (v : InfinitePlace K) : v (y e : K) ≤ exp (F.len e * pad E k H 2) := by
    obtain ⟨D, hD, h⟩ := A.factors (.inf v)
    refine (h e).trans (exp_le_exp.mpr ?_)
    rw [arch_eq (Place.isInf_inf _)]
    exact (sub_le_self _ (hD.nonneg e)).trans (hlen e)
  have hh : 0 ≤ pad E k H 2 := pad_nonneg hH.le (by norm_num)
  choose d hd hsmall using fun e => to_digits (F.len_pos e) hh (y e) (hy e)
  let z : Axis τ k → 𝓞 K := fun
    | none => base (pad E k H 2)
    | some (e, i) => d e i
  have hzy (e) : aeval z (F.g e) = y e := by
    simp [F, make, poly, z]
    exact hd e
  refine ⟨F, Set.mem_range_self _, z, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hc'⟩ := A.exact
    exact ⟨c, hc, fun j => by
      simp only [val, ProbePlan.a, map_prod, map_pow, hzy]
      exact hc' j⟩
  · have hbound : exp (pad E k H 2 + fieldLoss K) ≤ exp (pad E k H 3) := by
      rw [exp_le_exp]
      apply le_trans _ (pad_step hH.le (i := 2) (by norm_num))
      exact add_le_add le_rfl (le_trans (le_mul_of_one_le_left
        (by linarith [fieldLoss_ge K]) hC) hslack)
    rintro (_|⟨e, i⟩) v
    · simpa [z] using (base_bound hh v).trans hbound
    · exact (hsmall e i v).trans hbound
  · intro v
    obtain ⟨D, hD, h⟩ := A.factors v
    refine ⟨D, hD, fun e => ?_⟩
    rw [hzy]
    refine (h e).trans ?_
    by_cases hv : IsArch v <;> simp [arch_eq, arch_eq_zero, hv]; exact hlen e
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end

-- === MOD 188: OAI.NumberTheory.ABC.Rational.CoefficientBound ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial Real
open scoped NNReal
variable {σ R : Type*} [CommRing R] (v : RingSeminorm R)
lemma l1_shrink {r : ℝ≥0} (hr : (r : ℝ) ≤ 1) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ v (constantCoeff p) + l1 v 1 p * r := by
  classical
  let s := insert 0 p.support
  have hs : p.support ⊆ s := Finset.subset_insert ..
  rw [l1_apply_of_support_subset _ _ hs, l1_apply_of_support_subset _ _ hs]
  have hz : v (constantCoeff p) =
      ∑ d ∈ s, if d = 0 then v (coeff d p) else 0 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_insert_self ..), constantCoeff_eq]
  rw [hz, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [radiusWeight_one, mul_one]
  by_cases hd : d = 0
  · rw [if_pos hd, hd, radiusWeight_zero, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (apply_nonneg v _) r.coe_nonneg)
  · rw [if_neg hd, zero_add, radiusWeight_const]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one r.coe_nonneg hr (d.degree_eq_zero_iff.not.mpr hd)) (apply_nonneg v _)
variable {ι : Type*}
private lemma prod_bound (hv : v 1 ≤ 1)
    (a : ι → R) (b : ι → ℕ) (c : ι → ℝ) (ha : ∀ i, v (a i) ≤ exp (c i)) (s : Finset ι) :
    v (∏ i ∈ s, a i ^ b i) ≤ exp (∑ i ∈ s, b i * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hv
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, exp_add, exp_nat_mul]
    refine (map_mul_le_mul v _ _).trans (mul_le_mul ?_ ih (apply_nonneg v _) (by positivity))
    by_cases hb : b i = 0
    · rwa [hb, pow_zero, pow_zero]
    · exact (map_pow_le_pow v _ hb).trans (pow_le_pow_left₀ (apply_nonneg v _) (ha i) _)
private lemma recover {r : ℝ≥0} (hr : (r : ℝ) ≤ 1)
    {p : MvPolynomial σ R} {a d : ℝ} (hr' : (r : ℝ) ≤ exp (-d))
    (hl : l1 v 1 p ≤ exp (a - 1)) (hc : v (constantCoeff p) ≤ exp (a - 1 - d)) :
    l1 v (fun _ => r) p ≤ exp (a - d) := by
  refine (l1_shrink v hr p).trans
    ((add_le_add hc (mul_le_mul hl hr' r.coe_nonneg (by positivity))).trans ?_)
  rw [← exp_add, ← sub_eq_add_neg, ← mul_two]
  refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans ?_
  rw [← exp_add, show a - 1 - d + 1 = a - d by ring]
theorem coeff_bound [Fintype ι] (hv : v 1 ≤ 1)
    (p : ι → MvPolynomial σ R) (b : ι → ℕ) (a d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ i, l1 v 1 (p i) ≤ exp (a i - 1))
    (hc : ∀ i, v (constantCoeff (p i)) ≤ exp (a i - 1 - d i))
    {q : MvPolynomial σ R} {A : ℝ} (hq : l1 v 1 q ≤ exp A)
    {k : σ →₀ ℕ} {J : ℕ} (hk : k.degree ≤ J) :
    v (coeff k ((∏ i, p i ^ b i) * q)) ≤
      exp ((∑ i, b i * a i) + A - ∑ i, ((b i - J : ℕ) : ℝ) * d i) := by
  let d' (i : ι) := if J ≤ b i then d i else 0
  have hd' (i : ι) : 0 ≤ d' i := by
    dsimp [d']
    split
    · exact hd i
    · rfl
  let D := ∑ i, d' i
  have hdD (i : ι) : d' i ≤ D :=
    Finset.single_le_sum (fun j _ => hd' j) (Finset.mem_univ i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hd' i
  let r : ℝ≥0 := ⟨exp (-D), (exp_pos _).le⟩
  have hr : (r : ℝ) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  let rad (_ : σ) := r
  have hq' : l1 v rad q ≤ exp A := by
    refine le_trans ?_ hq
    conv_rhs => rw [← mul_one (l1 v 1 q)]
    refine l1_le_of_radiusWeight_le v (fun e _ => ?_)
    rw [radiusWeight_const]
    exact pow_le_one₀ r.coe_nonneg hr
  have hp (i) : l1 v rad (p i) ≤ exp (a i - d' i) := by
    refine recover v hr (exp_le_exp.mpr (neg_le_neg (hdD i))) (hl i) ((hc i).trans ?_)
    refine exp_le_exp.mpr (sub_le_sub_left ?_ _)
    dsimp [d']
    split
    · rfl
    · exact hd i
  have hprod := prod_bound (l1 v rad) (by simpa using hv)
    p b (fun i => a i - d' i) hp Finset.univ
  apply le_of_mul_le_mul_right _ (exp_pos (k.degree * -D))
  rw [← exp_add]
  have hrk : exp (k.degree * -D) = radiusWeight rad k := by
    rw [radiusWeight_const, exp_nat_mul]
    rfl
  rw [hrk]
  refine (coeff_weight_le_l1 ..).trans
    ((map_mul_le_mul (l1 v rad) ..).trans
      ((mul_le_mul hprod hq' (apply_nonneg _ _) (exp_pos _).le).trans ?_))
  rw [← exp_add]
  have he :
      (∑ i, ((b i - J : ℕ) : ℝ) * d i) =
      (∑ i, b i * d' i) - J * D := by
    rw [show D = ∑ i, d' i from rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← sub_mul]
    dsimp [d']
    split
    next h => rw [Nat.cast_sub h]
    next h =>
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero]
  apply exp_le_exp.mpr
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hD]
end OAI.NumberTheory.ABC.Rational
end
end

-- === MOD 189: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Recovery ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open NumberField Real MvPolynomial OAI.NumberTheory.Transcendence.Arith Gauge OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ : Type}
lemma translate_bound {R : Type*} [CommRing R] (v : RingSeminorm R) (hv : v 1 = 1)
    {x : σ → R} {w : ℝ} (hw : 0 ≤ w) (hx : ∀ i, v (x i) ≤ exp w)
    (p : MvPolynomial σ R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    l1 v 1 (translate x p) ≤ l1 v 1 p * exp (d * (w + 1)) := by
  let B : NNReal := ⟨exp (w + 1), (exp_pos _).le⟩
  have B_large : exp w + 1 ≤ B := by
    change _ ≤ exp _
    rw [exp_add]
    linear_combination exp w * add_one_le_exp 1 + one_le_exp hw
  have B_ge : 1 ≤ (B : ℝ) := by linarith [exp_pos w]
  rw [exp_nat_mul]
  refine (l1_bind₁_le (x := fun i => C (x i) + X i) (r := fun _ => B) ?_ p).trans
    ((l1_const_le _ (NNReal.coe_le_coe.mp B_ge) p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B_ge hd) (apply_nonneg _ _)))
  intro i
  refine (map_add_le_add (l1 v 1) _ _).trans ?_
  rw [l1_C, l1_X, hv, Pi.one_apply, NNReal.coe_one, one_mul]
  exact (add_le_add (hx i) le_rfl).trans B_large
variable {α β γ : Type} {idx : β → α → γ} {τ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)
public def toll : ℝ := 2 + ∑ e, ‖F.g e‖
public structure Paid (H : ℝ) : Prop where
  emin : 4 ≤ E
  kmin : E ≤ k
  height : 0 ≤ H
  absorbs : F.toll ≤ slack E k H
public def retained [Fintype α] (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota' T J b e - J
variable {K : Type} [Field K] [NumberField K]
namespace Recovery
private def lifted (x : σ → 𝓞 K) (e : τ) : MvPolynomial σ (𝓞 K) :=
  translate x (map (Int.castRingHom _) (F.g e))
omit [NumberField K] in
private lemma const_lifted (x : σ → 𝓞 K) (e : τ) :
    constantCoeff (lifted F x e) = aeval x (F.g e) := by
  rw [lifted, constantCoeff_translate, eval_map, aeval_def]
  rfl
private def normInf (v : InfinitePlace K) : RingSeminorm (𝓞 K) where
  toFun a := v (a : K)
  map_zero' := map_zero v
  add_le' a b := (Place.inf v).abv.add_le (a : K) (b : K)
  neg' a := (Place.inf v).abv.map_neg (a : K)
  mul_le' a b := (map_mul v (a : K) (b : K)).le
private lemma normInf_one (v : InfinitePlace K) : normInf v 1 = 1 := map_one v
private lemma cast_le (v : InfinitePlace K) (a : ℤ) :
    normInf v (Int.castRingHom _ a) ≤ SeminormedRing.toRingSeminorm ℤ a := by
  change v ((a : 𝓞 K) : K) ≤ ‖a‖
  simp
variable {F} {x : σ → 𝓞 K} {H : ℝ}
    (h : F.Paid H)
section
include h
private lemma headroom {i : ℝ} (hi : i ≤ 3) :
    pad E k H i + 1 ≤ pad E k H 4 := by
  have ht : 2 ≤ F.toll := le_add_of_nonneg_right (by positivity)
  have : 1 ≤ slack E k H := le_trans (by norm_num) (ht.trans h.absorbs)
  exact (add_le_add le_rfl this).trans (pad_step h.height (by linarith))
private lemma lifted_bound (v : InfinitePlace K)
    (hx : ∀ i, v (x i : K) ≤ exp (pad E k H 3)) (e : τ) :
    l1 (normInf v) 1 (lifted F x e) ≤ exp (F.len e * pad E k H 4 - 1) := by
  have hd : (map (Int.castRingHom (𝓞 K)) (F.g e)).totalDegree ≤ F.len e :=
    (Finset.sup_mono (support_map_subset ..)).trans (F.deg e)
  refine (translate_bound _ (normInf_one v) (pad_nonneg h.height (by norm_num))
    hx _ hd).trans ?_
  have hl :
      l1 (normInf v) 1 (map (Int.castRingHom _) (F.g e)) ≤ exp ‖F.g e‖ :=
    (l1_map_le _ (cast_le v) _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp ‖F.g e‖))
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hstep := pad_step (E := E) (k := k) h.height (by norm_num : (3 : ℝ) + 1 ≤ 4)
  have he : 2 + ‖F.g e‖ ≤ slack E k H :=
    le_trans (add_le_add le_rfl (Finset.single_le_sum (fun i _ => norm_nonneg (F.g i))
      (Finset.mem_univ e))) h.absorbs
  have hm := le_mul_of_one_le_left (sub_nonneg.mpr (headroom h le_rfl))
    (Nat.one_le_cast.mpr (F.len_pos e))
  linear_combination hstep + he + hm
private lemma arch_monomial (v : InfinitePlace K)
    (hx : ∀ i, v (x i : K) ≤ exp (pad E k H 3)) {d} (n : Mon σ d) :
    l1 (normInf v) 1 (translate x (monomial n.val 1)) ≤ exp (d * pad E k H 4) := by
  refine (translate_bound _ (normInf_one v) (pad_nonneg h.height (by norm_num))
    hx _ ((totalDegree_monomial_le ..).trans n.le)).trans ?_
  rw [l1_monomial, normInf_one, radiusWeight_one, mul_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (headroom h le_rfl) (Nat.cast_nonneg _))
private lemma arch_budget [Fintype α] [Nonempty α] (T J : ℕ) (b : β) :
    (∑ e, (F.quota' T J b e : ℝ) * (F.len e * pad E k H 4)) +
        F.L T J b * pad E k H 4 ≤ (T : ℝ) * ((1 + 6 / E) * H) := by
  simp_rw [← mul_assoc (F.quota' T J b _ : ℝ), ← Nat.cast_mul]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add]
  change ((F.degH T J b + F.L T J b : ℕ) : ℝ) * _ ≤ _
  rw [F.degH_add_L, Nat.cast_mul, Nat.cast_add_one, mul_comm _ (T : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (pad_max h.height h.emin h.kmin) (Nat.cast_nonneg _)
end
lemma finite_saving (v : FinPlace K) (y : τ → 𝓞 K)
    (D : τ → ℝ) (hy : ∀ e, v.abv (y e : K) ≤ exp (-D e)) (w : τ → ℕ)
    {a : 𝓞 K} (hdiv : (∏ e, y e ^ w e) ∣ a) :
    v.abv (a : K) ≤ exp (-∑ e, w e * D e) := by
  obtain ⟨b, rfl⟩ := hdiv
  push_cast
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one b)).trans ?_
  rw [map_prod, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod (fun e _ => v.abv.nonneg _) (fun e _ => ?_)
  rw [map_pow, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) (hy e) _
variable [Fintype α] [Nonempty α] [DecidableEq β] [Fintype γ] {a : γ → K}
include h
lemma bound (hm : F.Matches a H x) (T J : ℕ) (v : Place K) :
    ∃ D, Splits E F.mult a v D ∧ ∀ b i m,
      v.abv (F.S T J x b i m).val ≤ exp (arch v (T * ((1 + 6 / E) * H)) -
        ∑ e, F.retained T J b e * D e) := by
  obtain ⟨D, hD, hf⟩ := hm.factors v
  refine ⟨D, hD, fun b i m => ?_⟩
  rcases i with ⟨b', n⟩
  rw [S_apply]
  rcases ne_or_eq b' b with hne | he
  · rw [if_neg hne]
    simpa using (exp_pos _).le
  subst b'
  rw [if_pos rfl, map_mul, ProbePlan.h, map_prod, map_prod]
  simp_rw [map_pow]
  cases v with
  | fin v =>
    rw [arch_eq_zero (Place.not_isInf_fin v), zero_sub]
    refine finite_saving v (fun e => constantCoeff (lifted F x e)) D ?_ _
      (OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul Finset.univ (lifted F x) _ _ _ m.le)
    intro e
    rw [const_lifted]
    specialize hf e
    rw [arch_eq_zero (Place.not_isInf_fin v), zero_sub] at hf
    exact hf
  | inf v =>
    rw [arch_eq (Place.isInf_inf v)]
    refine (OAI.NumberTheory.ABC.Rational.coeff_bound (normInf v) (normInf_one v).le (lifted F x) _
      (fun e => F.len e * pad E k H 4) _ hD.nonneg (lifted_bound h v (hm.small · v))
      ?_ (arch_monomial h v (hm.small · v) n) m.le).trans
        (exp_le_exp.mpr (sub_le_sub (arch_budget h T J b) le_rfl))
    intro e
    rw [const_lifted]
    refine (hf e).trans (exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
    rw [arch_eq (Place.isInf_inf v), le_sub_iff_add_le]
    calc
      _ ≤ (F.len e : ℝ) * (pad E k H 2 + 1) := by
        rw [mul_add, mul_one]
        exact add_le_add le_rfl (Nat.one_le_cast.mpr (F.len_pos e))
      _ ≤ _ := mul_le_mul_of_nonneg_left (headroom h (by norm_num)) (Nat.cast_nonneg _)
end Recovery
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

-- === MOD 190: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.GlobalSavings ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Fintype (card)
open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α]
lemma retained_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) (e : τ) :
    T * ((1 / (card α : ℝ) - 2 / E) * F.mass b e - 1 / card α) ≤
      F.retained T J b e := by
  rcases (F.mass b e).eq_zero_or_pos with hz | hp
  · rw [hz, Nat.cast_zero, mul_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by positivity))) (by positivity)
  have hJ' := hJ.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hp))
  have hr : (F.quota T b e : ℝ) ≤ F.retained T J b e + 3 * J := by
    exact_mod_cast show F.quota T b e ≤ F.retained T J b e + 3 * J from by
      rw [retained, quota']; omega
  have hq : (T : ℝ) * (((F.mass b e : ℝ) - 1) / card α - F.mass b e / E) ≤
      F.quota T b e + (1 : ℝ) :=
    (Nat.lt_floor_add_one _).le
  linear_combination hJ' + hr + hq
variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}
lemma split_mass (b : β) {v : Place K} {D}
    (hD : Splits E F.mult a v D) :
    ∑ e, F.mass b e * D e = ∑ i, lam a v (idx b i) := by
  simp only [mass, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hD.split]
lemma recovery_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) {v : Place K} {D} (hD : Splits E F.mult a v D) :
    T * ((1 / (card α : ℝ) - 2 / E) * (∑ i, lam a v (idx b i)) -
      (1 / (card α : ℝ)) * (localRad a v + (1 / (E : ℝ)) * ∑ j, lam a v j)) ≤
      ∑ e, F.retained T J b e * D e := by
  rw [one_div (E : ℝ), ← div_eq_inv_mul, ← F.split_mass b hD]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hD.budget (by positivity)))
    (by positivity)) ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc _ (F.mass b e : ℝ), ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.retained_lower hJ b e) (hD.nonneg e)
private lemma net {n q e H R X : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (he : 0 < e) (hH : 0 ≤ H)
    (win : (n + 100 * n ^ 2 * q / e) * H + R ≤ X)
    (crude : X ≤ n * q * H) :
    (1 + 6 / e) * H -
      ((1 / n - 2 / e) * X - (1 / n) * (R + (1 / e) * (q * H))) ≤
    -(1 / e) * H := by
  have hn' : 0 < n := by linarith
  have h1 : n ≤ n ^ 2 * q :=
    (le_self_pow₀ hn two_ne_zero).trans (le_mul_of_one_le_right (by positivity) hq)
  have h2 : q ≤ n ^ 2 * q :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have h : 7 * n + q ≤ 98 * n ^ 2 * q := by linarith
  field_simp at win ⊢
  linear_combination win + 2 * n * crude + H * h
variable [Nonempty α] [Nonempty γ] [DecidableEq β] {F}
    {z : σ → 𝓞 K}
lemma saving {T J : ℕ} (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E) :
    F.HasSavings T J (projectiveHeight a) z := by
  have hE : (4 : ℝ) ≤ E := by exact_mod_cast hp.emin
  constructor
  · intro b v i m
    obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
    have h0 : 0 ≤ ∑ e, F.retained T J b e * D e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hD.nonneg e)
    refine (h b i m).trans (exp_le_exp.mpr ((sub_le_self _ h0).trans (arch_mono _ ?_)))
    rw [mul_left_comm 3]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp.height) (by positivity)
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨sel, hw⟩ := hw
    have hr : HasMean (localRad a) (radical a) :=
      ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
    have hx := (light_sum_lam a (fun v => idx (sel v))).hasMean
    have hmean :=
      (hasMean_arch (T * ((1 + 6 / (E : ℝ)) * projectiveHeight a))).sub
        (((hx.const_mul (1 / (card α : ℝ) - 2 / E)).sub
          ((hr.add ((hasMean_sum_lam a).const_mul (1 / E))).const_mul (1 / card α))).const_mul T)
    refine ⟨_, hmean.light, hmean.eq.trans_le ?_, fun v => ⟨sel v, fun i m => ?_⟩⟩
    · rw [← mul_sub, mul_left_comm (-_)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact net (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.one_le_cast.mpr Fintype.card_pos) (by linarith) hp.height hw.le
        (mean_sum_lam_le ha (fun v => idx (sel v)))
    · obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
      exact (h _ i m).trans (exp_le_exp.mpr
        (sub_le_sub le_rfl (F.recovery_lower hJ _ hD)))
open Filter in
lemma eventually_cheap (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / (10 * E : ℝ)) :
    ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z := by
  filter_upwards [eventually_ge_atTop (2 * E)] with T hT
  apply saving hp ha hw hm
  have hE : 0 < (E : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hp.emin
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hρ' (by positivity)))
    (by positivity))) ?_
  have : (2 : ℝ) * E ≤ T := by exact_mod_cast hT
  field_simp
  linarith
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- === MOD 191: OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Fintype (card)
open Filter
open OAI.NumberTheory.Transcendence.Arith Gauge
open Encode
theorem savingsBound : SavingsBound := by
  intro α β γ _ _ _ _ _ idx E ρ hE hρ hρ'
  classical
  have hn : 0 < card α := Fintype.card_pos
  have hE' : 0 < E := by omega
  let τ := Factors γ E
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop ((E + 1) * (card τ * E))]
    with k hk hroom
  have hk' := hE'.trans_le hk
  let plans := Set.range (make (k := k) idx (powers_le hE'))
  have hfin : plans.Finite := Set.finite_range _
  obtain ⟨C, hC⟩ := ((hfin.image toll).insert
    ((E : ℝ) * card (Pattern γ E) + 1)).bddAbove
  have hC' : (E : ℝ) * card (Pattern γ E) + 1 ≤ C := hC (Set.mem_insert ..)
  have hC1 : 1 ≤ C := (le_add_of_nonneg_left (by positivity)).trans hC'
  refine ⟨τ, Axis τ k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    plans, hfin, (E : ℝ) * k * C, ?_⟩
  intro K _ _ a hhigh ha hw
  have hΔ : 1 ≤ fieldLoss K := by linarith [fieldLoss_ge K]
  have hslack : C * fieldLoss K ≤ slack E k (projectiveHeight a) :=
    le_slack hE' hk' (by rwa [← mul_assoc])
  have hH : 0 < projectiveHeight a := lt_of_lt_of_le (by positivity) hhigh
  obtain ⟨A⟩ := Encode.factor ha hE' hC'
  obtain ⟨F, hF, z, hz, hm⟩ := digits idx A (powers_le hE') (powers_pos hE')
    hE' hk' hroom hH rfl hC1 hslack
  have htoll : F.toll ≤ C := hC (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hF))
  have hp : F.Paid (projectiveHeight a) :=
    ⟨by omega, hk, hH.le,
      htoll.trans ((le_mul_of_one_le_right (by positivity) hΔ).trans hslack)⟩
  refine ⟨F, hF, z, hz, ?_, eventually_cheap hp ha hw hm hρ hρ'⟩
  exact fun i v => (hm.small i v).trans (Real.exp_le_exp.mpr (pad_small hH.le (by omega)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- === MOD 192: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJet ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
public def Encoded (s r : ℕ) {L : Type} [Field L] [NumberField L] (y : 𝓞 L)
    (J cost : ℝ) : Prop :=
  ∃ D ≥ s, ∃ H : ℝ, 1 + D ≤ H ∧ D * H ≤ cost ∧
    ∃ f : MvPolynomial (Fin r) ℤ, f.totalDegree ≤ D ∧ ‖f‖ ≤ Real.exp (J + cost) ∧
      ∃ a : Fin r → L,
        (∀ i, ∃ b c : 𝓞 L, c ≠ 0 ∧ a i * (c : L) = b ∧
          ∀ v : InfinitePlace L, v (b : L) ≤ Real.exp H ∧ v (c : L) ≤ Real.exp H) ∧
        ∀ α : Fin r →₀ ℕ, α.degree < s →
          eval₂Hom (Int.castRingHom L) a (hasse α f) = if α = 0 then (y : L) else 0
public def ConstantJetBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ u : ℝ, 0 < u →
    ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ), 0 ≤ J →
        (∀ v : InfinitePlace L, v (y : L) ≤ Real.exp J) →
        Encoded s r y J (C * cost u L)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- === MOD 193: OAI.NumberTheory.Transcendence.PolyAction.Span ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end

-- === MOD 194: OAI.NumberTheory.Transcendence.Shared.Rank ===
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end

-- === MOD 195: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp]  lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp]  lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp]  lemma height_zero : height (0 : K) = 0 := affineHeight_zero
section Reindex
variable {x : ι → K} {y : κ → K}
lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]
lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]
lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp]  lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)
@[simp]  lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x : ι → K}
lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb
lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp]  lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
public structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a
namespace Budget
variable {f g : Emb K → ℝ} {a b : ℝ}
lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩
lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩
lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y : ι → K}
lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp]  lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))
lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)
end Arithmetic
section
variable (v : Emb K)
lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha
lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a
end
lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, if_pos rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, if_neg ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD 196: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Polynomial
section Normed
variable {K : Type*} [NormedField K] {P : K[X]} {x : K}
lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))
private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith
lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _
end Normed
variable {K ι : Type*} [Field K] {P : K[X]}
lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    have hlt : ∀ i ∈ Finset.range (P.natDegree + 1), i ≠ P.natDegree →
        v (P.coeff i * x ^ i) < v (P.leadingCoeff * x ^ P.natDegree) := by
      intro i hi hne
      simp only [map_mul, map_pow]
      calc
        _ < (v x * v P.leadingCoeff) * v x ^ i :=
          (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
            ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
        _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree))]
    have hlead : P.coeff P.natDegree = P.leadingCoeff := rfl
    rw [hlead]
    have hrest : v (∑ i ∈ (Finset.range (P.natDegree + 1)).erase P.natDegree, P.coeff i * x ^ i)
        < v (P.leadingCoeff * x ^ P.natDegree) := by
      have aux : ∀ s : Finset ℕ, (∀ i ∈ s, v (P.coeff i * x ^ i) < v (P.leadingCoeff * x ^ P.natDegree)) →
          v (∑ i ∈ s, P.coeff i * x ^ i) < v (P.leadingCoeff * x ^ P.natDegree) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty, map_zero, map_mul, map_pow]; positivity
        | insert a s ha ih =>
          intro hs; rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (hv _ _) (max_lt (hs a (Finset.mem_insert_self ..)) (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
      exact aux _ (fun i hi => hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    apply le_antisymm
    · exact (hv _ _).trans (max_le le_rfl hrest.le)
    · by_contra! hsm
      have htri := hv (P.leadingCoeff * x ^ P.natDegree +
          ∑ i ∈ (Finset.range (P.natDegree + 1)).erase P.natDegree, P.coeff i * x ^ i)
        (-(∑ i ∈ (Finset.range (P.natDegree + 1)).erase P.natDegree, P.coeff i * x ^ i))
      rw [add_neg_cancel_right, v.map_neg] at htri
      exact (lt_of_le_of_lt htri (max_lt hsm hrest)).false
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he
lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) hx.map (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h
variable [CharZero K]
section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j
lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)
end Height
open IntermediateField
private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F
lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)
lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he
lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1
section
variable [Algebra.IsAlgebraic ℚ K]
open Emb
lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]
lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))
lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)
lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _
end
lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..
lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp
lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)
lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())
lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD 197: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial Real
variable {ι κ τ : Type*}
lemma finiteRange_mvCoeff {R : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    (Set.range f.coeff).Finite :=
  (AddMonoidAlgebra.coeff f).finite_range
lemma totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} (hσ : Function.Injective σ) (f : MvPolynomial ι R) :
    (map σ f).totalDegree = f.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective _ hσ]
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
public structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h
lemma mvSize_iff (d e h : ℝ) (f : MvPolynomial ι K) :
    MvSize d e h f ↔ f.totalDegree ≤ d ∧ jointDegree f.coeff ≤ e ∧ affineHeight f.coeff ≤ h :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
lemma MvSize.mono {d e h d' e' h' : ℝ} {f : MvPolynomial ι K}
    (hf : MvSize d e h f) (hd : d ≤ d') (he : e ≤ e') (hh : h ≤ h') :
    MvSize d' e' h' f :=
  ⟨hf.deg.trans hd, hf.extDeg.trans he, hf.height.trans hh⟩
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    affineHeight y ≤ affineHeight x := by
  refine (Emb.budget_logsAff hx).aff ?_
  intro v i
  rcases h i with h | ⟨j, h⟩
  · rw [h, map_zero]; exact (exp_pos _).le
  · rw [← h]
    exact v.abv_le_exp_logsAff hx j
lemma jointDegree_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    jointDegree y ≤ jointDegree x := by
  refine jointDegree_mono hx fun i ↦ ?_
  rcases h i with h | ⟨j, h⟩
  · rw [h]
    exact zero_mem _
  · rw [← h]
    exact mem_jointField x j
namespace MvSize
variable {d e h : ℝ} {f : MvPolynomial ι K}
lemma select (hf : MvSize d e h f) {g : MvPolynomial κ K}
    (hd : g.totalDegree ≤ d) (hs : ∀ i, coeff i g ∈ insert 0 (Set.range f.coeff)) :
    MvSize d e h g :=
  ⟨hd, (Nat.cast_le.mpr (jointDegree_le_allow_zero (finiteRange_mvCoeff f) hs)).trans hf.extDeg,
    (affineHeight_le_allow_zero (finiteRange_mvCoeff f) hs).trans hf.height⟩
lemma rename (hf : MvSize d e h f) {s : ι → κ} (hs : Function.Injective s) :
    MvSize d e h (rename s f) := by
  refine hf.select ((Nat.cast_le.mpr (totalDegree_rename_le s f)).trans hf.deg) ?_
  intro i
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain s)
  · obtain ⟨j, rfl⟩ := hi
    exact .inr ⟨_, (coeff_rename_mapDomain _ hs ..).symm⟩
  · exact .inl (coeff_rename_eq_zero s f i (fun j h ↦ (hi ⟨j, h⟩).elim))
lemma optionCoeff {f : MvPolynomial (Option ι) K} (hf : MvSize d e h f) (j : ℕ) :
    MvSize d e h ((optionEquivLeft K ι f).coeff j) :=
  hf.select ((Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg)
    (fun _ ↦ .inr ⟨_, (optionEquivLeft_coeff_coeff ..).symm⟩)
lemma var (i : ι) : MvSize 1 1 0 (X i : MvPolynomial ι K) := by
  classical
  let y : Unit → K := 1
  have h (j : ι →₀ ℕ) : AddMonoidAlgebra.coeff (X i : MvPolynomial ι K) j ∈ insert 0 (Set.range y) := by
    rw [show AddMonoidAlgebra.coeff (X i : MvPolynomial ι K) j = coeff j (X i) from rfl, coeff_X]
    split
    · exact .inr ⟨(), rfl⟩
    · exact .inl rfl
  exact ⟨by simp, (Nat.cast_le.mpr (jointDegree_le_allow_zero (Set.finite_range y) h)).trans
    (by simp [y]),
    (affineHeight_le_allow_zero (Set.finite_range y) h).trans (by simp [y])⟩
end MvSize
lemma jointDegree_sub_le {x y : ι → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    jointDegree (fun i ↦ x i - y i) ≤ jointDegree x * jointDegree y := by
  refine le_trans (jointDegree_mono (finiteRange_sumElim hx hy) ?_) (jointDegree_sumElim_le ..)
  intro i
  exact sub_mem (mem_jointField (Sum.elim x y) (.inl i)) (mem_jointField (Sum.elim x y) (.inr i))
lemma MvSize.sub {d e e' h h' : ℝ} {f g : MvPolynomial ι K}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) :
    MvSize d (e * e') (log 2 + (h + h')) (f - g) := by
  have p := finiteRange_mvCoeff f
  have q := finiteRange_mvCoeff g
  have he : 0 ≤ e := (Nat.cast_nonneg _).trans hf.extDeg
  constructor
  · refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    exact max_le hf.deg hg.deg
  · change (jointDegree (fun i => AddMonoidAlgebra.coeff (f - g) i) : ℝ) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    refine (Nat.cast_le.mpr (jointDegree_sub_le p q)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _) he
  · change affineHeight (fun i => AddMonoidAlgebra.coeff (f - g) i) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    exact (affineHeight_sub_le p q).trans (add_le_add le_rfl (add_le_add hf.height hg.height))
omit [Algebra.IsAlgebraic ℚ K] in
lemma mvSize_map_iff {d e h : ℝ} {f : MvPolynomial ι K}
    (σ : K →+* L) : MvSize d e h (map σ f) ↔ MvSize d e h f := by
  have h : (fun x => (map σ f).coeff x) = σ ∘ fun x => f.coeff x := funext (coeff_map σ f)
  simp_rw [mvSize_iff, totalDegree_map_of_injective σ.injective, h, Function.comp_def,
    jointDegree_map, affineHeight_map]
lemma card_support_exp [Finite ι] {R : Type*} [CommSemiring R] {d : ℝ} {f : MvPolynomial ι R}
    (hd : f.totalDegree ≤ d) :
    f.support.card ≤ exp (Nat.card ι * d) := by
  cases nonempty_fintype ι
  rw [exp_nat_mul, Nat.card_eq_fintype_card]
  refine (Nat.cast_le.mpr f.card_support_le).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    ((add_le_add hd le_rfl).trans (add_one_le_exp d)) _
lemma cast_totalDegree_prod_le {R : Type*} [CommSemiring R] {d : ℝ}
    {s : Finset κ} {f : κ → MvPolynomial ι R} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d) :
    (∏ j ∈ s, f j).totalDegree ≤ s.card * d := by
  refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hd
namespace Emb
omit [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma abv_mvCoeff_mul_le (v : Emb K) {f g : MvPolynomial ι K} {c a b : ℝ}
    (hc : f.support.card ≤ exp c)
    (hf : ∀ i, v.abv (coeff i f) ≤ exp a)
    (hg : ∀ i, v.abv (coeff i g) ≤ exp b)
    (i : ι →₀ ℕ) :
    v.abv (coeff i (f * g)) ≤ exp (v.arch c + (a + b)) := by
  classical
  rw [f.as_sum, Finset.sum_mul, coeff_sum_apply]
  refine v.abv_sum_le_of_card hc fun j _ ↦ ?_
  change v.abv (coeff i (monomial j (f.coeff j) * g)) ≤ _
  rw [coeff_monomial_mul']
  split
  · exact v.abv_mul_le (hf _) (hg _)
  · rw [map_zero]
    exact (exp_pos _).le
lemma abv_mvCoeff_prod_le (v : Emb K) {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c a : κ → ℝ}
    (hc : ∀ j ∈ s, (f j).support.card ≤ exp (c j))
    (hf : ∀ j ∈ s, ∀ i, v.abv (coeff i (f j)) ≤ exp (a j))
    (i : ι →₀ ℕ) :
    v.abv (coeff i (∏ j ∈ s, f j)) ≤ exp (∑ j ∈ s, (v.arch (c j) + a j)) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, exp_zero, coeff_one_apply]
    split <;> simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_assoc]
    rw [Finset.forall_mem_insert] at hc hf
    exact v.abv_mvCoeff_mul_le hc.1 hf.1 (ih hc.2 hf.2) i
end Emb
lemma affineHeight_mvCoeff_prod_le {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c : κ → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j)
    (hs : ∀ j ∈ s, (f j).support.card ≤ exp (c j)) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ ∑ j ∈ s, (c j + affineHeight (f j).coeff) :=
  (Emb.Budget.sum fun j hj ↦
    (Emb.budget_arch (hc j hj)).add (Emb.budget_logsAff (finiteRange_mvCoeff (f j)))).aff
      fun v ↦ v.abv_mvCoeff_prod_le hs
        (fun j _ ↦ v.abv_le_exp_logsAff (finiteRange_mvCoeff (f j)))
lemma affineHeight_mvCoeff_prod_le' [Finite ι] {s : Finset κ} {f : κ → MvPolynomial ι K}
    {d h : ℝ} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d)
    (hh : ∀ j ∈ s, affineHeight (f j).coeff ≤ h) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ s.card * (Nat.card ι * d + h) := by
  refine (affineHeight_mvCoeff_prod_le (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hd j hj))) (fun j hj ↦ card_support_exp (hd j hj))).trans ?_
  conv_rhs => rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun j hj ↦ add_le_add le_rfl (hh j hj))
section
variable [Fintype κ] [DecidableEq κ]
lemma cast_totalDegree_det_le {R : Type*} [CommRing R]
    {A : Matrix κ κ (MvPolynomial ι R)} {d : ℝ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card κ * d := by
  rw [Matrix.det_apply]
  refine (Nat.cast_le.mpr (totalDegree_finsetSum ..)).trans ?_
  obtain ⟨σ, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun σ : Equiv.Perm κ ↦ totalDegree (σ.sign • ∏ i, A (σ i) i))
  rw [he]
  have hb := cast_totalDegree_prod_le (s := Finset.univ) (fun i _ ↦ hd (σ i) i)
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h] using hb
omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma Emb.abv_mvCoeff_det_le (v : Emb K) {A : Matrix κ κ (MvPolynomial ι K)} {c a : ℝ}
    (hc : ∀ i j, (A i j).support.card ≤ exp c)
    (ha : ∀ i j m, v.abv (coeff m (A i j)) ≤ exp a)
    (m : ι →₀ ℕ) :
    v.abv (coeff m A.det) ≤ exp
      (v.arch ((Fintype.card κ : ℝ) ^ 2) + Fintype.card κ * (v.arch c + a)) := by
  have hb : Fintype.card (Equiv.Perm κ) ≤ exp ((Fintype.card κ : ℝ)^2) := by
    rw [Fintype.card_perm, sq, exp_nat_mul]
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _
  rw [Matrix.det_apply, coeff_sum_apply]
  refine v.abv_sum_le_of_card (by simpa using hb) fun σ _ ↦ ?_
  have hp := v.abv_mvCoeff_prod_le (s := Finset.univ)
    (fun j _ ↦ hc (σ j) j) (fun j _ ↦ ha (σ j) j) m
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h, v.abv.map_neg, mul_add] using hp
lemma mvSize_det [Finite ι] {A : Matrix κ κ (MvPolynomial ι K)} {x : τ → K}
    (hx : (Set.range x).Finite) {d : ℝ} (hd : 0 ≤ d)
    (hdA : ∀ i j, (A i j).totalDegree ≤ d)
    (hxA : ∀ i j m, coeff m (A i j) ∈ insert 0 (Set.range x)) :
    MvSize (Fintype.card κ * d) (jointDegree x)
      ((Fintype.card κ : ℝ)^2 + Fintype.card κ * (Nat.card ι * d + affineHeight x)) A.det := by
  refine ⟨cast_totalDegree_det_le hdA, Nat.cast_le.mpr (jointDegree_mono hx ?_), ?_⟩
  · let S := coeffsSubring ι (jointField x).toSubalgebra.toSubring
    change A.det ∈ S
    rw [Matrix.det_apply']
    refine S.sum_mem fun σ _ ↦ S.mul_mem (intCast_mem S _) (S.prod_mem ?_)
    intro j _ m
    rcases hxA (σ j) j m with h | ⟨k, h⟩
    · rw [h]; exact zero_mem _
    · rw [← h]; exact mem_jointField x k
  · refine ((Emb.budget_arch (sq_nonneg (Fintype.card κ : ℝ))).add
      (((Emb.budget_arch (mul_nonneg (Nat.cast_nonneg _) hd)).add
        (Emb.budget_logsAff hx)).mul (Nat.cast_nonneg _))).aff ?_
    intro v
    refine v.abv_mvCoeff_det_le (fun i j ↦ card_support_exp (hdA i j)) fun i j m ↦ ?_
    rcases hxA i j m with h | ⟨k, h⟩
    · rw [h, map_zero]; exact (exp_pos _).le
    · rw [← h]; exact v.abv_le_exp_logsAff hx k
end
lemma mvSize_individual [Finite ι] {d e N : ℕ} {b : ℝ}
    {f : MvPolynomial ι K}
    (hN : (d + 1) ^ Nat.card ι ≤ N)
    (hd : f.totalDegree ≤ d)
    (hb : ∀ i, (minpoly ℚ (coeff i f)).natDegree ≤ e ∧ height (coeff i f) ≤ b) :
    MvSize d (((e^N : ℕ) : ℝ)) (N * b) f := by
  classical
  have he : 1 ≤ e := le_trans (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)) (hb 0).1
  have hb' : 0 ≤ b := (height_nonneg _).trans (hb 0).2
  let x : f.support → K := fun i ↦ coeff i f
  have hx (i) : coeff i f ∈ insert 0 (Set.range x) := by
    by_cases hi : coeff i f = 0
    · exact .inl hi
    · exact .inr ⟨⟨i, mem_support_iff.mpr hi⟩, rfl⟩
  have hcard : Fintype.card f.support ≤ N := by
    cases nonempty_fintype ι
    refine le_trans ?_ hN
    rw [Fintype.card_coe, Nat.card_eq_fintype_card]
    exact f.card_support_le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hd) _)
  refine ⟨Nat.cast_le.mpr hd, Nat.cast_le.mpr ?_, ?_⟩
  · refine (jointDegree_le_allow_zero (Set.finite_range x) hx).trans
      ((jointDegree_le_prod x).trans ?_)
    refine le_trans ?_ (Nat.pow_le_pow_right he hcard)
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ (hb i).1)
  · refine (affineHeight_le_allow_zero (Set.finite_range x) hx).trans
      ((affineHeight_le_sum x).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb')
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ (hb i).2)
section
variable [Finite ι]
lemma norm_aeval_le {R S : Type*} [SeminormedCommRing R] [SeminormedCommRing S] [Algebra R S]
    (h : ∀ a, ‖algebraMap R S a‖ ≤ ‖a‖) (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι R},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i ↦ ‖x i‖)).bddAbove
  let c := max B 0
  have hc : 0 ≤ c := le_max_right ..
  have hx (i) : ‖x i‖ ≤ exp c :=
    (hB (Set.mem_range_self i)).trans ((le_max_left ..).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp c)))
  refine ⟨Nat.card ι + c, by positivity, fun {d b f} hd hf ↦ ?_⟩
  refine (norm_eval₂Hom_le_pow h (one_le_exp hc) hx f).trans ?_
  rw [add_mul, add_right_comm (_ * d) _ b, exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, exp_add]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ hf i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_support_exp hd) (exp_pos _).le
  · rw [← exp_nat_mul, mul_comm c, exp_le_exp]
    exact mul_le_mul_of_nonneg_right hd hc
lemma norm_aeval_int_le {S : Type*} [NormedField S] (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι ℤ},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) :=
  norm_aeval_le (fun a ↦ by simpa using norm_zsmul_le a (1 : S)) x
lemma norm_aeval_qbar_le (x : ι → ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d e h : ℝ} {f : MvPolynomial ι qbar},
      MvSize d e h f → ‖aeval x f‖ ≤ exp (A * d + e * h) := by
  obtain ⟨A, hA, hb⟩ := norm_aeval_le (R := qbar) (S := ℂ) (fun _ ↦ le_rfl) x
  refine ⟨A, hA, fun {d e h f} hf ↦ hb hf.deg fun i ↦ ?_⟩
  refine le_trans (Emb.abv_le_affineHeight ⟨none, algebraMap qbar ℂ⟩
    (finiteRange_mvCoeff f) i) ?_
  exact exp_le_exp.mpr (mul_le_mul hf.extDeg hf.height (affineHeight_nonneg _)
    ((Nat.cast_nonneg _).trans hf.extDeg))
end
public structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖MvPolynomial.coeff i f‖ ≤ exp h
namespace IntMvSize
lemma mono {d h d' h' : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hd : d ≤ d') (hh : h ≤ h') : IntMvSize d' h' f :=
  ⟨hf.deg.trans hd, fun i ↦ (hf.coeff i).trans (exp_le_exp.mpr hh)⟩
lemma optionCoeff {d h : ℝ} {f : MvPolynomial (Option ι) ℤ}
    (hf : IntMvSize d h f) (j : ℕ) :
    IntMvSize d h ((optionEquivLeft ℤ ι f).coeff j) := by
  refine ⟨(Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg, fun i ↦ ?_⟩
  change ‖MvPolynomial.coeff i ((optionEquivLeft ℤ ι f).coeff j)‖ ≤ _
  rw [optionEquivLeft_coeff_coeff]
  exact hf.coeff _
lemma mvSize (K : Type*) [Field K] [CharZero K] {d h : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hh : 0 ≤ h) :
    MvSize d 1 h (map (Int.castRingHom K) f) := by
  constructor
  · rw [totalDegree_map_of_injective (σ := Int.castRingHom K) Int.cast_injective]
    exact hf.deg
  · simp_rw [coeff_map, Int.coe_castRingHom, jointDegree_intCast]
    exact (Nat.cast_one).le
  · simp_rw [coeff_map]
    exact affineHeight_intCast_le K hh hf.coeff
end IntMvSize
lemma intMvSize_clear {f : MvPolynomial ι ℚ} {d h : ℝ}
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ D : ℕ, 0 < D ∧ D ≤ exp h ∧
      ∃ g : MvPolynomial ι ℤ, IntMvSize d h g ∧ map (Int.castRingHom ℚ) g = C (D : ℚ) * f := by
  have hf := finiteRange_mvCoeff f
  rw [affineHeight_eq hf, Module.finrank_self, Nat.cast_one, div_one] at hh
  obtain ⟨D, hD, hb, hi⟩ := Place.exists_denominator' (finiteRange_option hf 1)
    (fun v ↦ v.one_le_abvMax_elim hf)
  let w : NumberField.InfinitePlace ℚ := Classical.ofNonempty
  have hb' := (hb w).trans (exp_le_exp.mpr hh)
  have hm : C (D : ℚ) * f ∈ (map (Int.castRingHom ℚ)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    rw [coeff_C_mul_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mp (hi (some i))
  obtain ⟨g, hg⟩ := hm
  refine ⟨D, hD, (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Place.inf w).one_le_abvMax_elim hf)).trans hb', g, ⟨?_, fun i ↦ ?_⟩, hg⟩
  · rw [← totalDegree_map_of_injective (σ := Int.castRingHom ℚ) Int.cast_injective g, hg]
    refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
    rwa [totalDegree_C, zero_add]
  · have he : ((coeff i g : ℤ) : ℚ) = D * coeff i f := by
      change Int.castRingHom ℚ (coeff i g) = _
      rw [← coeff_map_apply, hg, coeff_C_mul_apply]
    rw [← w.map_intCast, he, map_mul, w.map_natCast]
    have hb'' := (Place.inf w).le_abvMax (finiteRange_option hf 1) (some i)
    rw [Place.abv_inf] at hb''
    exact (mul_le_mul_of_nonneg_left hb'' (Nat.cast_nonneg _)).trans hb'
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD 198: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallGenerators ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix
variable {ι κ : Type*} {m : ℕ}
public def evalMat {R : Type*} [CommMonoid R] (idx : κ → Mon ι m)
    (z : κ → ι → R) : Matrix κ κ R :=
  Matrix.of fun i j => monoEval (idx j).val (z i)
variable [Finite ι] [Fintype κ] [DecidableEq κ]
lemma exists_evalMat {K : Type*} [Field K] [Infinite K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) :
    ∃ (idx : κ → Mon ι m) (z : κ → ι → K), (evalMat idx z).det ≠ 0 := by
  classical
  obtain ⟨x, _, b, hb⟩ := exists_basis_evalVec (d := m)
    (s := (Set.univ : Set (ι → K))) (by rw [Set.image_univ, span_evalVec])
  let A := Matrix.of fun i => evalVec m (x i)
  have hA : IsUnit A := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    exact (show b = A.row from funext hb) ▸ b.linearIndependent
  rw [← A.rank_of_isUnit hA] at h
  obtain ⟨rows, cols, hdet⟩ := A.exists_submatrix_det_ne_zero h
  exact ⟨cols, x ∘ rows, hdet⟩
lemma grid {K : Type*} [Field K] [CharZero K] (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ x : ι → ℕ, (∀ i, x i ≤ f.totalDegree) ∧ eval (fun i => (x i : K)) f ≠ 0 := by
  by_contra! h
  let g := (Finset.range (f.totalDegree + 1)).map (⟨_, Nat.cast_injective⟩ : ℕ ↪ K)
  refine hf (eq_zero_of_eval_zero_at_prod_finset f (fun _ => g) ?_ ?_)
  · simpa [g] using degreeOf_le_totalDegree f
  · intro x hx
    choose y hy he using fun i => Finset.mem_map.mp (hx i)
    rw [← funext he]
    exact h y (fun i => by simpa using hy i)
lemma specialize_evalMat {K : Type*} [Field K] [CharZero K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) (A : Matrix κ κ K) (hA : IsUnit A) :
    ∃ (idx : κ → Mon ι m) (x : ι × κ → ℕ), (∀ i, x i ≤ Fintype.card κ * m) ∧
      IsUnit (evalMat idx fun i t => ∑ j, A i j * x (t, j)) := by
  obtain ⟨idx, z, hz⟩ := exists_evalMat (K := K) h
  let coords i (t : ι) := ∑ j, C (A i j) * X (t, j)
  have deg i t : (coords i t).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  let f := (evalMat idx coords).det
  have degf : f.totalDegree ≤ Fintype.card κ * m := by
    have entry (i j : κ) : ((evalMat idx coords i j).totalDegree : ℝ) ≤ m := by
      apply Nat.cast_le.mpr
      refine (totalDegree_monoEval_le (deg i) _).trans ?_
      rw [mul_one]
      exact (idx j).le
    exact_mod_cast OAI.NumberTheory.Transcendence.Arith.cast_totalDegree_det_le entry
  have ev (x : ι × κ → K) :
      eval x f = (evalMat idx fun i t => ∑ j, A i j * x (t, j)).det := by
    unfold f
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [evalMat, map_monoEval, coords]
  have ne : f ≠ 0 := by
    intro hf
    choose y hy using fun t => Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun i => z i t)
    have he : (fun i t => ∑ j, A i j * y t j) = z :=
      funext fun i => funext fun t => congrFun (hy t) i
    apply hz
    rw [← he, ← ev (fun p => y p.1 p.2), hf, map_zero]
  obtain ⟨x, hx, hf⟩ := grid f ne
  refine ⟨idx, x, fun i => (hx i).trans degf, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [ev] at hf
  exact isUnit_iff_ne_zero.mpr hf
open NumberField
variable (L : Type*) [Field L] [NumberField L]
lemma generators (h : (Module.finrank ℚ L) ≤ Fintype.card (Mon ι m)) :
    ∃ b : ι → 𝓞 L,
      (∀ t, ∀ v : InfinitePlace L, v (b t : L) ≤ (Module.finrank ℚ L) * (64 * rootDiscr L * ((Module.finrank ℚ L) * (m : ℝ)))) ∧
      ∃ (σ : Fin (Module.finrank ℚ L) → (𝓞 L →+* ℂ)) (idx : Fin (Module.finrank ℚ L) → Mon ι m),
        IsUnit (evalMat idx fun i t => σ i (b t)) := by
  obtain ⟨ω, hω⟩ := OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost.small_basis L
  let e : Fin (Module.finrank ℚ L) ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, Fintype.card_fin])
  let A := (Algebra.embeddingsMatrixReindex ℚ ℂ ω e)ᵀ
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
      ← pow_ne_zero_iff two_ne_zero, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
      map_ne_zero]
    exact Algebra.discr_not_zero_of_basis ℚ ω
  obtain ⟨idx, x, hx, heval⟩ := specialize_evalMat (ι := ι) (m := m) (by simpa using h) A hA
  let ω' : Fin (Module.finrank ℚ L) → 𝓞 L := fun j => ⟨ω j, (hω j).1⟩
  let b (t : ι) := ∑ j, ω' j * x (t, j)
  have hb t : algebraMap (𝓞 L) L (b t) = ∑ j, ω j * x (t, j) := by
    simp only [b, map_sum, map_mul, map_natCast]
    rfl
  refine ⟨b, ?_, fun i => (e i).toRingHom.comp (algebraMap (𝓞 L) L), idx, ?_⟩
  · intro t v
    change v (algebraMap _ _ _) ≤ _
    rw [hb]
    refine (v.val.sum_le ..).trans ?_
    have step j : v (ω j * x (t, j)) ≤ 64 * rootDiscr L * ((Module.finrank ℚ L) * (m : ℝ)) := by
      rw [map_mul, InfinitePlace.map_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg v _) |>.trans
        (mul_le_mul_of_nonneg_right ((hω j).2 v) (by positivity))
      exact_mod_cast show x (t, j) ≤ (Module.finrank ℚ L) * m by simpa using hx (t, j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  · simp only [RingHom.comp_apply, hb, map_sum, map_mul, map_natCast]
    exact heval
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- === MOD 199: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.TaylorCoefficients ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix
variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}
public abbrev trunc (s : ℕ) :=
  Ideal.Quotient.mk (idealOfVars ι R ^ s)
lemma trunc_eq_iff (hs : 0 < s) (p q : MvPolynomial ι R) :
    trunc s p = trunc s q ↔ coeffVec (s - 1) p = coeffVec (s - 1) q := by
  rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
  simp only [coeff_sub, sub_eq_zero]
  constructor
  · exact fun h => funext fun α => h _ (lt_of_le_of_lt α.le (by omega))
  · exact fun h α hα => congrFun h ⟨α, by omega⟩
lemma trunc_pow {p : MvPolynomial ι R} (hp : constantCoeff p = 0) (s : ℕ) :
    trunc s (p ^ s) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.pow_mem_pow ?_ _
  rw [← pow_one (idealOfVars ι R), mem_pow_idealOfVars_iff']
  intro α h
  have : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using h
  subst α
  exact hp
section
variable [Fintype κ] (idx : κ → Mon ι m)
public def sparse (x : κ → R) : MvPolynomial ι R :=
  ∑ j, monomial (idx j).val (x j)
lemma deg_sparse (x : κ → R) : (sparse idx x).totalDegree ≤ m :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans (idx j).le
lemma map_sparse (f : R →+* S) (x : κ → R) :
    map f (sparse idx x) = sparse idx (f ∘ x) := by simp [sparse]
lemma eval_sparse (x : κ → R) (z : κ → ι → R) (i : κ) :
    eval (z i) (sparse idx x) = (evalMat idx z *ᵥ x) i := by
  rw [sparse, map_sum]
  exact Finset.sum_congr rfl fun j _ => eval_monomial.trans (mul_comm ..)
end
variable {idx : κ → Mon ι m}
section
variable [Fintype κ] [DecidableEq κ] {z : κ → ι → R}
lemma exists_indicator (hz : IsUnit (evalMat idx z)) (s : ℕ) (j : κ) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) ∧
      ∀ i, trunc s (MvPolynomial.translate (z i) p) = if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hz
    (fun i => if i = j then 1 else 0)
  let e := sparse idx x
  refine ⟨1 - (1 - e ^ s) ^ s, ?_, ?_⟩
  · have bound (q : MvPolynomial ι R) (n) (h : q.totalDegree ≤ n) :
        (1 - q ^ s).totalDegree ≤ s * n :=
      (totalDegree_sub ..).trans (max_le (by simp)
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ h)))
    exact bound _ _ (bound _ _ (deg_sparse ..))
  · intro i
    have he : constantCoeff (MvPolynomial.translate (z i) e) = if i = j then 1 else 0 := by
      rw [constantCoeff_translate, eval_sparse, hx]
    simp only [map_sub (MvPolynomial.translate (z i)), map_one (MvPolynomial.translate (z i)), map_pow (MvPolynomial.translate (z i))]
    rw [map_sub, map_one]
    split_ifs at he ⊢
    · rw [trunc_pow, sub_zero]
      rw [map_sub, map_one, map_pow, he, one_pow, sub_self]
    · rw [map_pow, map_sub, map_one, trunc_pow he, sub_zero, one_pow, sub_self]
lemma interpolate [Finite ι] (hz : IsUnit (evalMat idx z)) (hs : 0 < s)
    (y : κ → Mon ι (s - 1) → R) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) + s ∧
      ∀ i, coeffVec (s - 1) (MvPolynomial.translate (z i) p) = y i := by
  choose e de he using exists_indicator hz s
  refine ⟨∑ j, e j * MvPolynomial.translate (-z j) (fromCoeffs (y j)), ?_, fun i => ?_⟩
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans
      (add_le_add (de j) ((totalDegree_translate_le ..).trans ?_))
    exact (totalDegree_fromCoeffs _).trans (Nat.sub_le ..)
  · refine Eq.trans ?_ (coeffVec_fromCoeffs _)
    rw [← trunc_eq_iff hs]
    simp [he, MvPolynomial.translate_translate]
end
public def jetMat (s : ℕ) (q : ν → Mon ι m) (z : κ → ι → R) :
    Matrix (κ × Mon ι (s - 1)) ν R :=
  Matrix.of fun i j => coeffVec _ (MvPolynomial.translate (z i.1) (monomial (q j).val 1)) i.2
lemma jetMat_sparse [Fintype ν] (s : ℕ) (q : ν → Mon ι m) (x : ν → R)
    (z : κ → ι → R) (i : κ) (α : Mon ι (s - 1)) :
    coeffVec _ (MvPolynomial.translate (z i) (sparse q x)) α = (jetMat s q z *ᵥ x) (i, α) := by
  rw [sparse, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show monomial (q j).val (x j) = x j • monomial (q j).val (1 : R)
      by simp [smul_monomial],
    map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm ..
variable {K : Type*} [Field K]
lemma jetMat_minor [Fintype κ] [DecidableEq κ] [Finite ι] [DecidableEq ι]
    {z : κ → ι → K} (hz : IsUnit (evalMat idx z)) (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s), IsUnit (jetMat s q z) := by
  let M := s * (s * m) + s
  let A := jetMat (m := M) s id z
  have surj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨p, dp, hp⟩ := interpolate hz hs (fun i α => y (i, α))
    refine ⟨coeffVec M p, ?_⟩
    funext ⟨i, α⟩
    have he : sparse id (coeffVec M p) = p := fromCoeffs_coeffVec dp
    unfold A
    rw [← jetMat_sparse, he, hp]
  have hrank : A.rank = Fintype.card (κ × Mon ι (s - 1)) := by
    change Function.Surjective A.mulVecLin at surj
    rw [Matrix.rank, LinearMap.range_eq_top.mpr surj]
    simp
  obtain ⟨q, hq⟩ := A.exists_independent_cols hrank.ge
  exact ⟨q, Matrix.linearIndependent_cols_iff_isUnit.mp hq⟩
public def expandAt (b : ι → R) : MvPolynomial ι ℤ →+* MvPolynomial ι R :=
  (MvPolynomial.translate b).toRingHom.comp (map (Int.castRingHom R))
lemma expandAt_apply (b : ι → R) (p : MvPolynomial ι ℤ) :
    expandAt b p = MvPolynomial.translate b (map (Int.castRingHom R) p) := rfl
lemma map_expandAt (f : R →+* S) (b : ι → R) (p : MvPolynomial ι ℤ) :
    map f (expandAt b p) = expandAt (f ∘ b) p := by
  rw [expandAt_apply, expandAt_apply, map_translate, map_map,
    RingHom.ext_int (f.comp _) (Int.castRingHom S)]
public def jetAt (s : ℕ) (b : ι → R) :
    MvPolynomial ι ℤ →+ (Mon ι (s - 1) → R) :=
  (coeffVec _).toAddMonoidHom.comp (expandAt b).toAddMonoidHom
lemma jetAt_apply (s : ℕ) (b : ι → R) (p : MvPolynomial ι ℤ) :
    jetAt s b p = coeffVec (s - 1) (expandAt b p) := rfl
variable [CharZero K] [Fintype κ] [DecidableEq κ] {b : ι → R} {σ : κ → R →+* K}
lemma inj_via_matrix (A : Matrix κ κ K) (hA : IsUnit A) (x y : κ → ℤ)
    (h : A *ᵥ (Int.castRingHom K ∘ x) = A *ᵥ (Int.castRingHom K ∘ y)) :
    x = y := by
  funext i
  exact Int.cast_injective (α := K) (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hA h) i)
lemma injective_value_sparse (hz : IsUnit (evalMat idx fun i => σ i ∘ b)) :
    Function.Injective (fun x => constantCoeff (expandAt b (sparse idx x))) := by
  intro x y h
  apply inj_via_matrix _ hz
  funext i
  rw [← eval_sparse, ← eval_sparse]
  have hh := congrArg (σ i) h
  simp only [← constantCoeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, constantCoeff_translate, map_sparse] using hh
lemma injective_jet_sparse [Finite ι] (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s),
      Function.Injective (fun x => jetAt s b (sparse q x)) := by
  classical
  obtain ⟨q, hq⟩ := jetMat_minor hz hs
  refine ⟨q, fun x y h => inj_via_matrix _ hq x y ?_⟩
  funext ⟨i, α⟩
  rw [← jetMat_sparse, ← jetMat_sparse]
  have hh := congrArg (σ i) (congrFun h α)
  simp only [jetAt_apply, coeffVec_apply, ← coeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, map_sparse, coeffVec_apply] using hh
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- === MOD 200: OAI.NumberTheory.Transcendence.Packing ===
section
namespace OAI.NumberTheory.Transcendence.Packing
open MeasureTheory MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} {r R : ℝ}
theorem card_le (hr : 0 < r) (hR : 0 ≤ R) (s : Finset α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : (s : Set α).Pairwise fun x y => r ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := addHaar
  have : ProperSpace E := FiniteDimensional.proper_real E
  have vol (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball x t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball 0 1) := by
    simp [Measure.real, μ.addHaar_ball_of_pos x ht, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have sub : ⋃ x ∈ s, Metric.ball (f x) (r / 2) ⊆ Metric.ball c (r / 2 + R) :=
    Set.iUnion₂_subset fun x hx y hy =>
      (dist_triangle y (f x) c).trans_lt (add_lt_add_of_lt_of_le hy (hb x hx))
  have h := measureReal_mono (μ := μ) sub
  have disj : (s : Set α).PairwiseDisjoint (fun x => Metric.ball (f x) (r / 2)) :=
    fun _ hx _ hy hn => Metric.ball_disjoint_ball (by rw [add_halves]; exact hs hx hy hn)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball),
    vol _ _ (by positivity)] at h
  simp_rw [fun x => vol x (r/2) (by positivity)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < μ.real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' (by finiteness)
  rw [show r / 2 + R = (1 + 2 * R / r) * (r / 2) by field_simp, mul_pow] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hv) (by positivity)
theorem ncard_le (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : s.Pairwise fun x y => r ≤ dist (f x) (f y)) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  have h (t : Finset α) (ht : (t : Set α) ⊆ s) := card_le hr hR t f c
    (fun x hx => hb x (ht hx)) (hs.mono ht)
  rcases s.finite_or_infinite with hfin | hinf
  · refine ⟨hfin, ?_⟩
    simpa [Set.ncard_eq_toFinset_card s hfin] using h hfin.toFinset (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / r) ^ Module.finrank ℝ E)
    obtain ⟨t, ht, rfl⟩ := hinf.exists_subset_card_eq n
    exact False.elim ((h _ ht).not_gt hn)
theorem exists_net (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R) :
    ∃ t : Finset α, (t : Set α) ⊆ s ∧
      (t.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E ∧
      ∀ x ∈ s, ∃ y ∈ t, dist (f x) (f y) < r := by
  classical
  let pack := {t : Finset α | (t : Set α) ⊆ s ∧
    (t : Set α).Pairwise (fun x y => r ≤ dist (f x) (f y))}
  have bound (t) (ht : t ∈ pack) :=
    card_le hr hR t f c (fun x hx => hb x (ht.1 hx)) ht.2
  have b : BddAbove (Finset.card '' pack) :=
    ⟨_, Set.forall_mem_image.mpr fun t ht => Nat.le_floor (bound t ht)⟩
  obtain ⟨t, ht, eq⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨∅, by simp [pack]⟩) b
  refine ⟨t, ht.1, bound t ht, ?_⟩
  intro x hx
  by_contra! h
  have hx' : x ∉ t := fun hm => hr.not_ge (by simpa using h x hm)
  have ins : insert x t ∈ pack := by
    simp only [pack, Set.mem_ofPred_eq, Finset.coe_insert, Set.pairwise_insert]
    exact ⟨Set.insert_subset hx ht.1, ht.2, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have := le_csSup b (Set.mem_image_of_mem Finset.card ins)
  rw [← eq, Finset.card_insert_of_notMem hx'] at this
  exact Nat.not_succ_le_self _ this
end OAI.NumberTheory.Transcendence.Packing
end

-- === MOD 201: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallQuotient ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {L : Type*} [Field L] [NumberField L]
section
open scoped Classical
open NumberField.mixedEmbedding in
lemma norm_mixed_le_iff (x : L) (B : ℝ) :
    ‖mixedEmbedding L x‖ ≤ B ↔ ∀ v : InfinitePlace L, v x ≤ B := by
  simp [norm_eq_sup'_normAtPlace, normAtPlace_apply]
lemma one_le_dist_mixed {x y : 𝓞 L} (h : x ≠ y) :
    1 ≤ dist (mixedEmbedding L (x : L)) (mixedEmbedding L (y : L)) := by
  change 1 ≤ dist (mixedEmbedding L (algebraMap (𝓞 L) L x))
    (mixedEmbedding L (algebraMap (𝓞 L) L y))
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (sub_ne_zero.mpr h)
  exact hσ.trans ((norm_mixed_le_iff ..).mp le_rfl (InfinitePlace.mk σ))
lemma packing {A I : Type*} [Fintype A] [Fintype I] (f : A → I → 𝓞 L)
    (hf : Function.Injective f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ a i (v : InfinitePlace L), v (f a i : L) ≤ B) :
    (Fintype.card A : ℝ) ≤ (1 + 2 * B) ^ (Fintype.card I * (Module.finrank ℚ L)) := by
  let g a i := mixedEmbedding L (f a i : L)
  have bound (a : A) (_ : a ∈ Finset.univ) : dist (g a) 0 ≤ B := by
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    exact fun i => (norm_mixed_le_iff ..).mpr (hb a i)
  have sep {a b : A} (hne : a ≠ b) : 1 ≤ dist (g a) (g b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hf.ne hne)
    exact (one_le_dist_mixed hi).trans (dist_le_pi_dist (g a) (g b) i)
  have h := OAI.NumberTheory.Transcendence.Packing.card_le zero_lt_one hB Finset.univ g 0 bound
    (fun _ _ _ _ => sep)
  rw [Module.finrank_pi_fintype, Finset.sum_const, mixedEmbedding.finrank] at h
  simpa using h
end
variable {R S : ℝ}
omit [NumberField L] in
lemma place_sub (x y : 𝓞 L) (v : InfinitePlace L) :
    v ((x - y : 𝓞 L) : L) ≤ v (x : L) + v (y : L) := by
  change v (algebraMap (𝓞 L) L (x - y)) ≤ _
  rw [map_sub, sub_eq_add_neg]
  refine (v.val.add_le ..).trans ?_
  rw [AbsoluteValue.map_neg]
  exact le_rfl
lemma collision {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (p : A → I → 𝓞 L) (q : B → I → 𝓞 L) {E : ℝ}
    (hA : exp ((Module.finrank ℚ L) * R) ≤ Fintype.card A)
    (hB : exp (((Module.finrank ℚ L) * Fintype.card I : ℕ) * S) ≤ Fintype.card B)
    (hp : ∀ a i (v : InfinitePlace L), v (p a i : L) ≤ exp (S + E))
    (hq : ∀ b i (v : InfinitePlace L), v (q b i : L) ≤ exp (S + E))
    (hi : Function.Injective q) (h : 0 ≤ S + E)
    (hR : Fintype.card I * (E + 4) < R) :
    ∃ a a' b b', a ≠ a' ∧ q b - q b' = p a - p a' := by
  let f (x : A × B) := q x.2 - p x.1
  have hb x i v : (v : InfinitePlace L) (f x i : L) ≤ exp (S + E) + exp (S + E) :=
    (place_sub ..).trans (add_le_add (hq x.2 i v) (hp x.1 i v))
  have hni : ¬ Function.Injective f := by
    intro hf
    have bound := packing f hf (by positivity) hb
    rw [Fintype.card_prod, Nat.cast_mul] at bound
    refine lt_irrefl _ (lt_of_le_of_lt
      ((mul_le_mul hA hB (exp_pos _).le (by positivity)).trans bound) ?_)
    have step : 1 + 2 * (exp (S + E) + exp (S + E)) ≤ exp (S + E + 4) := by
      have h1 : 1 ≤ exp (S + E) := one_le_exp h
      have h5 : (5 : ℝ) ≤ exp 4 := by
        have := add_one_le_exp (4 : ℝ); linarith
      calc 1 + 2 * (exp (S + E) + exp (S + E)) ≤ 5 * exp (S + E) := by linarith
        _ ≤ exp 4 * exp (S + E) := by gcongr
        _ = exp (S + E + 4) := by rw [← exp_add]; ring_nf
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) step _) ?_
    rw [← exp_nat_mul, ← exp_add, exp_lt_exp]
    have hd : 0 < ((Module.finrank ℚ L) : ℝ) := by exact_mod_cast Module.finrank_pos
    push_cast
    linarith only [mul_lt_mul_of_pos_left hR hd]
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, he, hne⟩ := hni
  change q b - p a = q b' - p a' at he
  refine ⟨a, a', b, b', ?_, sub_eq_sub_iff_sub_eq_sub.mp he⟩
  rintro rfl
  have : b = b' := hi (sub_left_inj.mp he)
  exact hne (by rw [this])
variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}
public structure Modest (b : ι → 𝓞 L) (M : ℕ) (R : ℝ) (p : MvPolynomial ι ℤ) : Prop where
  deg : p.totalDegree ≤ M
  norm_le : ‖p‖ ≤ exp R
  coeff_le (α : ι →₀ ℕ) (v : InfinitePlace L) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ exp R
omit [NumberField L] in
lemma Modest.sub {p q : MvPolynomial ι ℤ} (hp : Modest b M R p) (hq : Modest b M R q)
    (hle : R + 1 ≤ S) : Modest b M S (p - q) := by
  have h : exp R + exp R ≤ exp S := by
    calc exp R + exp R = 2 * exp R := by ring
      _ ≤ exp 1 * exp R := by gcongr; linarith [add_one_le_exp (1 : ℝ)]
      _ = exp (R + 1) := by rw [← exp_add]; ring_nf
      _ ≤ exp S := by gcongr
  refine ⟨(totalDegree_sub ..).trans (max_le hp.deg hq.deg),
    (norm_sub_le ..).trans ((add_le_add hp.norm_le hq.norm_le).trans h), ?_⟩
  intro α v
  rw [map_sub, coeff_sub_apply]
  exact (place_sub ..).trans ((add_le_add (hp.coeff_le ..) (hq.coeff_le ..)).trans h)
omit [NumberField L] in
set_option maxHeartbeats 800000 in
lemma coeff_bound (p : MvPolynomial ι ℤ) (α : ι →₀ ℕ) (v : InfinitePlace L)
    (hb : ∀ i, v (b i : L) ≤ exp U) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ ‖p‖ * (exp U + 1) ^ p.totalDegree := by
  let σ := v.embedding.comp (algebraMap (𝓞 L) L)
  rw [← v.norm_embedding_eq]
  change ‖σ (coeff α (expandAt b p))‖ ≤ _
  rw [← coeff_map, map_expandAt]
  refine (norm_coeff_le ..).trans ?_
  change ‖eval₂Hom C (fun i => C (σ (b i)) + X i) (map (Int.castRingHom ℂ) p)‖ ≤ _
  rw [eval₂Hom_map_hom]
  refine norm_eval₂Hom_le_pow ?_ (le_add_of_nonneg_left (exp_pos _).le) ?_ p
  · intro a
    rw [RingHom.comp_apply, norm_C]
    simp [Int.norm_eq_abs]
  · intro i
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X]
    change ‖v.embedding (b i : L)‖ + 1 ≤ _
    rw [v.norm_embedding_eq]
    gcongr
    exact hb i
public abbrev Box (κ : Type*) (R : ℝ) :=
  κ → Fin ⌈exp R⌉₊
lemma box_card (κ : Type*) [DecidableEq κ] [Fintype κ] (R : ℝ) :
    exp (Fintype.card κ * R) ≤ (Fintype.card (Box κ R) : ℝ) := by
  rw [exp_nat_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact Nat.le_ceil _
public def boxVal (x : Box κ R) (i : κ) : ℤ := (x i).val
lemma boxVal_inj : Function.Injective (boxVal : Box κ R → _) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h i))
omit [NumberField L] in
lemma modest_box [Fintype κ] (idx : κ → Mon ι m) (hm : m ≤ M) (hM : 1 ≤ M)
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : Fintype.card κ ≤ exp U) (x : Box κ R) :
    Modest b M (R + 8 * (M * U)) (sparse idx (boxVal x)) := by
  let p := sparse idx (boxVal x)
  have hd : p.totalDegree ≤ M := (deg_sparse ..).trans hm
  have hn : ‖p‖ ≤ exp U * exp R := by
    refine (norm_sum_le_of_le _ (n := fun _ => exp R) ?_).trans ?_
    · intro i _
      rw [norm_monomial, boxVal, Int.norm_natCast]
      exact (Nat.lt_ceil.mp (x i).isLt).le
    · simpa using mul_le_mul_of_nonneg_right hc (exp_pos R).le
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨hd, hn.trans (by
    rw [← exp_add]
    exact exp_le_exp.mpr (by nlinarith)), fun α v => ?_⟩
  refine (coeff_bound p α v (fun i => hb i v)).trans ?_
  have h1 : exp U + 1 ≤ exp (2 * U) := by
    calc exp U + 1 ≤ exp U + exp U := by gcongr; exact one_le_exp (by linarith only [hU])
      _ = 2 * exp U := by ring
      _ ≤ exp U * exp U := by gcongr; linarith [add_one_le_exp U]
      _ = exp (2 * U) := by rw [← exp_add]; ring_nf
  calc ‖p‖ * (exp U + 1) ^ p.totalDegree
      ≤ (exp U * exp R) * (exp (2 * U)) ^ M := by
          refine mul_le_mul hn ?_ (by positivity) (by positivity)
          exact (pow_le_pow_left₀ (by positivity) h1 _).trans
            (pow_le_pow_right₀ (one_le_exp (by linarith only [hU])) hd)
    _ = exp (U + R + 2 * (M : ℝ) * U) := by
          rw [← exp_nat_mul, ← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (R + 8 * ((M : ℝ) * U)) := exp_le_exp.mpr (by nlinarith)
omit [NumberField L] in
lemma Modest.mul_bound {p : MvPolynomial ι ℤ} (hp : Modest b M R p)
    (y : 𝓞 L) (J : ℝ) (α : Mon ι (s - 1)) (v : InfinitePlace L) (hy : v (y : L) ≤ exp J) :
    v (((y • jetAt s b p) α : 𝓞 L) : L) ≤ exp (J + R) := by
  change v (algebraMap (𝓞 L) L (y * jetAt s b p α)) ≤ _
  rw [map_mul, map_mul, exp_add]
  exact mul_le_mul hy (hp.coeff_le α.val v) (apply_nonneg v _) (exp_pos _).le
variable [Finite ι]
lemma quotient (hs : 0 < s)
    {idx : Fin (Module.finrank ℚ L) → Mon ι m} {σ : Fin (Module.finrank ℚ L) → (𝓞 L →+* ℂ)}
    (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : ((Module.finrank ℚ L) : ℝ) * (Fintype.card (Mon ι (s - 1))) ≤ exp U)
    (hdeg : s * (s * m) + s ≤ M) (hR : (64 : ℝ) * (Fintype.card (Mon ι (s - 1))) * (M * U) ≤ R)
    (y : 𝓞 L) {J : ℝ} (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    ∃ P Q : MvPolynomial ι ℤ,
      Modest b M (2 * R) P ∧ Modest b M (J + 2 * R) Q ∧
      constantCoeff (expandAt b P) ≠ 0 ∧ jetAt s b Q = y • jetAt s b P := by
  classical
  obtain ⟨idx', hi⟩ := injective_jet_sparse hz hs
  let p (a : Box (Fin (Module.finrank ℚ L)) R) := sparse idx (boxVal a)
  let q (c : Box (Fin (Module.finrank ℚ L) × (Mon ι (s - 1))) (J + R)) := sparse idx' (boxVal c)
  have hm : m ≤ M := by have : 1 * (1 * m) ≤ s * (s * m) := Nat.mul_le_mul hs (Nat.mul_le_mul hs le_rfl); omega
  have hM : 1 ≤ M := by omega
  have hj : 1 ≤ ((Fintype.card (Mon ι (s - 1))) : ℝ) := by exact_mod_cast Fintype.card_pos
  let E := 8 * (M * U)
  have hp a : Modest b M (R + E) (p a) :=
    modest_box idx hm hM hU hb (by
      rw [Fintype.card_fin]
      exact (le_mul_of_one_le_right (by positivity) hj).trans hc) a
  have hq c : Modest b M (J + R + E) (q c) :=
    modest_box idx' hdeg hM hU hb (by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hc) c
  have hpb a (α : (Mon ι (s - 1))) (v : InfinitePlace L) :
      v (((y • jetAt s b (p a)) α : 𝓞 L) : L) ≤ exp (J + R + E) := by
    rw [add_assoc]
    exact (hp a).mul_bound y J α v (hy v)
  have hE : ((Fintype.card (Mon ι (s - 1))) : ℝ) * (E + 4) < R := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hMU : 1 ≤ (M : ℝ) * U := by nlinarith
    have hj1 : (1 : ℝ) ≤ Fintype.card (Mon ι (s - 1)) := hj
    dsimp [E]
    nlinarith [mul_pos (show (0 : ℝ) < Fintype.card (Mon ι (s - 1)) by linarith) (show (0 : ℝ) < (M : ℝ) * U by linarith)]
  have hE0 : 0 ≤ E := by unfold E; positivity
  have hR' : E + 1 ≤ R := by nlinarith
  have hR0 : 0 ≤ R := by linarith only [hE0, hR']
  obtain ⟨a, a', c, c', hne, he⟩ :=
    collision (fun a => y • jetAt s b (p a)) (fun c => jetAt s b (q c))
      (by simpa only [Fintype.card_fin] using box_card (Fin (Module.finrank ℚ L)) R)
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using box_card (Fin (Module.finrank ℚ L) × (Mon ι (s - 1))) (J + R))
      hpb (fun c α v => (hq c).coeff_le α.val v) (hi.comp boxVal_inj) (by positivity) hE
  refine ⟨p a - p a', q c - q c', (hp a).sub (hp a') (by linarith only [hR']),
    (hq c).sub (hq c') (by linarith only [hR']), ?_, ?_⟩
  · rw [map_sub, map_sub]
    exact sub_ne_zero.mpr ((injective_value_sparse hz).ne (boxVal_inj.ne hne))
  · rw [map_sub, map_sub, smul_sub]
    exact he
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

namespace OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.ABC.Count._milestoneProp_3

def H2 : Prop := OAI.NumberTheory.ABC.Count._milestoneProp_3 → ∃ M : ℕ, 1 ≤ M ∧ ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1
