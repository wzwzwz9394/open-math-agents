-- Credit: @longvvy
import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

open OMA.S_finance_relative_arbitrage_eigenvalue_bound
open Set Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section
namespace BallProfile

variable {n k : ℕ} {L : ℝ}

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def admissible (k : ℕ) (L : ℝ) (p : Vec n) (a : Mat n) : Prop :=
  aᵀ = a ∧
  (∀ v : Vec n, 0 ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  a *ᵥ p = 0 ∧
  (∃ W : Submodule ℝ (Vec n),
    Module.finrank ℝ W = n - k ∧
    ∀ v ∈ W, v ⬝ᵥ v ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  (∀ v : Vec n, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v))

private lemma inner_dot (v w : Euc n) : ⟪v, w⟫ = v.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma trace_mat (a : Mat n) :
    LinearMap.trace ℝ (Euc n) a.toEuclideanLin = a.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/- Split the trace along an orthogonal decomposition. Cyclicity turns each
summand into the trace of the compression to the corresponding subspace. -/
private lemma trace_part (T : Euc n →ₗ[ℝ] Euc n) (U : Submodule ℝ (Euc n))
    (b : ℝ) (h : ∀ v ∈ U, b * ⟪v, v⟫ ≤ ⟪v, T v⟫) :
    (Module.finrank ℝ U : ℝ) * b ≤
      LinearMap.trace ℝ _ (U.starProjection.toLinearMap ∘ₗ T) := by
  let B := stdOrthonormalBasis ℝ U
  change _ ≤ LinearMap.trace ℝ _ (U.subtype ∘ₗ (U.orthogonalProjectionOnto.toLinearMap ∘ₗ T))
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ B]
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ U), b := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      change b ≤ ⟪B i, U.orthogonalProjectionOnto (T (B i))⟫
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      have hi := h (B i) (B i).property
      rw [real_inner_self_eq_norm_sq, show ‖(B i : Euc n)‖ = 1 from B.norm_eq_one i,
        one_pow, mul_one] at hi
      exact hi

private lemma trace_lb {p : Vec n} {a : Mat n} (ha : admissible k L p a) :
    ((n - k : ℕ) : ℝ) ≤ a.trace := by
  obtain ⟨W, hW, hw⟩ := ha.2.2.2.1
  let e := (WithLp.linearEquiv 2 ℝ (Vec n)).symm
  let U := W.map e.toLinearMap
  let T := a.toEuclideanLin
  have h₁ := trace_part T U 1 (by
    rintro _ ⟨v, hv, rfl⟩
    rw [one_mul, inner_dot, inner_dot]
    exact hw v hv)
  have h₀ := trace_part T Uᗮ 0 (by
    intro v _
    rw [zero_mul, inner_dot]
    exact ha.2.1 v.ofLp)
  have hT : T = U.starProjection.toLinearMap ∘ₗ T + Uᗮ.starProjection.toLinearMap ∘ₗ T := by
    ext1 v
    exact DFunLike.congr_fun
      (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := U)) (T v)
  have hd : Module.finrank ℝ U = n - k := (e.finrank_map_eq W).trans hW
  rw [hd, mul_one] at h₁
  rw [mul_zero] at h₀
  rw [← trace_mat]
  change _ ≤ LinearMap.trace ℝ _ T
  rw [hT, map_add]
  exact le_add_of_le_of_nonneg h₁ h₀

private lemma choose_space (p : Euc n) (hd : n - k < n) :
    ∃ U : Submodule ℝ (Euc n), Module.finrank ℝ U = n - k ∧ p ∈ Uᗮ := by
  let S := Submodule.span ℝ ({p} : Set (Euc n))
  have hS : Module.finrank ℝ S ≤ 1 := finrank_span_le_card ({p} : Set (Euc n))
  have ht := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at ht
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (show n - k ≤ Module.finrank ℝ Sᗮ by omega)
  let W := Submodule.span ℝ (Set.range f)
  refine ⟨W.map Sᗮ.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]
  · have hle : W.map Sᗮ.subtype ≤ Sᗮ := by
      rintro _ ⟨v, _, rfl⟩
      exact v.property
    exact Submodule.orthogonal_le hle
      (S.le_orthogonal_orthogonal (Submodule.mem_span_singleton_self p))

-- A rank-(n-k) projector in the orthogonal complement of p works for every cap L ≥ 1.
private lemma projection (hd : n - k < n) (hL : 1 ≤ L) (p : Vec n) :
    ∃ a : Mat n, admissible k L p a ∧ a.trace = ((n - k : ℕ) : ℝ) := by
  let e := WithLp.linearEquiv 2 ℝ (Vec n)
  obtain ⟨U, hU, hp⟩ := choose_space (e.symm p) hd
  let a : Mat n := Matrix.toEuclideanLin.symm U.starProjection.toLinearMap
  have ha : a.toEuclideanLin = U.starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hact (v : Euc n) : a *ᵥ v.ofLp = (U.starProjection v).ofLp :=
    congrArg WithLp.ofLp (DFunLike.congr_fun ha v)
  have hq (v : Euc n) : v.ofLp ⬝ᵥ (a *ᵥ v.ofLp) = ‖U.orthogonalProjectionOnto v‖ ^ 2 := by
    rw [hact, ← inner_dot, real_inner_comm]
    exact U.re_inner_starProjection_eq_normSq v
  refine ⟨a, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    rw [ha]
    exact U.starProjection_isSymmetric
  · intro v
    exact (sq_nonneg _).trans_eq (hq (e.symm v)).symm
  · exact (hact (e.symm p)).trans
      (congrArg WithLp.ofLp (U.starProjection_apply_eq_zero_iff.mpr hp))
  · refine ⟨U.map e.toLinearMap, (e.finrank_map_eq U).trans hU, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    change v.ofLp ⬝ᵥ v.ofLp ≤ v.ofLp ⬝ᵥ (a *ᵥ v.ofLp)
    rw [hact, Submodule.starProjection_eq_self_iff.mpr hv]
  · intro v
    let w := e.symm v
    change w.ofLp ⬝ᵥ (a *ᵥ w.ofLp) ≤ L * (w.ofLp ⬝ᵥ w.ofLp)
    rw [hq, ← inner_dot, real_inner_self_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le w) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) hL)
  · rw [← trace_mat, ha]
    change LinearMap.trace ℝ _ (U.subtype ∘ₗ U.orthogonalProjectionOnto.toLinearMap) = _
    have hi : U.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype = LinearMap.id := by
      ext1 v
      exact U.orthogonalProjectionOnto_mem_subspace_eq_self v
    rw [LinearMap.trace_comp_comm', hi, LinearMap.trace_id, hU]

private lemma entry_bound {p : Vec n} {a : Mat n} (ha : admissible k L p a)
    (i j : Fin n) : |a i j| ≤ L := by
  have diag (l : Fin n) : a l l ≤ L := by
    simpa [single_dotProduct, Matrix.mulVec_single_one] using ha.2.2.2.2 (Pi.single l 1)
  have hs : a j i = a i j := congrArg (fun A : Mat n => A i j) ha.1
  have h₁ := ha.2.1 (Pi.single i 1 + Pi.single j 1)
  have h₂ := ha.2.1 (Pi.single i 1 - Pi.single j 1)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply,
    hs] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [diag i, diag j], by linarith [diag i, diag j]⟩

private def cost (M a : Mat n) : ℝ := -(1 / 2 : ℝ) * (M * a).trace

private lemma perturb {p : Vec n} {a M N : Mat n} {ε : ℝ}
    (ha : admissible k L p a) (hN : ∀ i j, |N i j - M i j| < ε) :
    |cost N a - cost M a| ≤ (n ^ 2 * L / 2 : ℝ) * ε := by
  have ht : |((N - M) * a).trace| ≤ (n : ℝ) ^ 2 * L * ε := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ε * L := by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hN i j).le (entry_bound ha j i) (abs_nonneg _)
          ((abs_nonneg _).trans (hN i j).le)
      _ = _ := by simp; ring
  unfold cost
  rw [← mul_sub, ← Matrix.trace_sub, ← sub_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/- The two definitions of envelopes use the same order construction.
The central value bounds all local infima and suprema on the appropriate side. -/
private def lower (S : ℝ → Set ℝ) :=
  sSup {m | ∃ ε : ℝ, 0 < ε ∧ m = sInf (S ε)}

private def upper (S : ℝ → Set ℝ) :=
  sInf {m | ∃ ε : ℝ, 0 < ε ∧ m = sSup (S ε)}

private structure Windows (S : ℝ → Set ℝ) (z : ℝ) : Prop where
  point : ∀ ε : ℝ, 0 < ε → z ∈ S ε
  below : ∀ ε : ℝ, 0 < ε → BddBelow (S ε)
  above : ∀ ε : ℝ, 0 < ε → BddAbove (S ε)

namespace Windows

variable {S : ℝ → Set ℝ} {z ε : ℝ}

private lemma sandwich (h : Windows S z) : lower S ≤ z ∧ z ≤ upper S := by
  constructor
  · refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact csInf_le (h.below r hr) (h.point r hr)
  · refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact le_csSup (h.above r hr) (h.point r hr)

private lemma inf_le (h : Windows S z) (he : 0 < ε) : sInf (S ε) ≤ lower S := by
  refine le_csSup ⟨z, ?_⟩ ⟨ε, he, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact csInf_le (h.below r hr) (h.point r hr)

private lemma le_sup (h : Windows S z) (he : 0 < ε) : upper S ≤ sSup (S ε) := by
  refine csInf_le ⟨z, ?_⟩ ⟨ε, he, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact le_csSup (h.above r hr) (h.point r hr)

end Windows

private def scalarH (n k : ℕ) (t : ℝ) : Mat n :=
  (-2 * t / ((n - k : ℕ) : ℝ)) • (1 : Mat n)

private lemma scalar_cost (a : Mat n) (k : ℕ) (t : ℝ) :
    cost (scalarH n k t) a = t / ((n - k : ℕ) : ℝ) * a.trace := by
  rw [cost, scalarH, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]
  ring

-- The error bound is uniform in the gradient, including at p = 0.
private lemma near_scalar (hd : n - k < n) (hd₀ : 0 < n - k) (hL : 1 ≤ L)
    {t ε : ℝ} (ht : 0 < t) (p : Vec n) (N : Mat n)
    (hN : ∀ i j, |N i j - scalarH n k t i j| < ε) :
    t - (n ^ 2 * L / 2 : ℝ) * ε ≤ pdeF n k L p N ∧
    pdeF n k L p N ≤ t + (n ^ 2 * L / 2 : ℝ) * ε := by
  let d : ℝ := ((n - k : ℕ) : ℝ)
  have hd' : 0 < d := by unfold d; exact_mod_cast hd₀
  obtain ⟨P, hP, htr⟩ := projection hd hL p
  have heq : cost (scalarH n k t) P = t := by
    rw [scalar_cost, htr, div_mul_cancel₀ _ hd'.ne']
  have hcost (a : Mat n) (ha : admissible k L p a) :
      t - (n ^ 2 * L / 2 : ℝ) * ε ≤ cost N a := by
    have hbase : t ≤ cost (scalarH n k t) a := by
      rw [scalar_cost]
      exact (div_mul_cancel₀ t hd'.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (trace_lb ha) (div_pos ht hd').le)
    linarith [(abs_le.mp (perturb ha hN)).1]
  have htop : cost N P ≤ t + (n ^ 2 * L / 2 : ℝ) * ε := by
    linarith [(abs_le.mp (perturb hP hN)).2]
  obtain ⟨hs, hpos, hp, hw, hcap⟩ := hP
  unfold pdeF
  constructor
  · refine le_csInf ⟨_, P, hs, hpos, hp, hw, hcap, rfl⟩ ?_
    rintro _ ⟨a, h₁, h₂, h₃, h₄, h₅, rfl⟩
    exact hcost a ⟨h₁, h₂, h₃, h₄, h₅⟩
  · refine le_trans ?_ htop
    refine csInf_le ⟨t - (n ^ 2 * L / 2 : ℝ) * ε, ?_⟩ ⟨P, hs, hpos, hp, hw, hcap, rfl⟩
    rintro _ ⟨a, h₁, h₂, h₃, h₄, h₅, rfl⟩
    exact hcost a ⟨h₁, h₂, h₃, h₄, h₅⟩

private lemma envelope_values (hd : n - k < n) (hd₀ : 0 < n - k) (hL : 1 ≤ L)
    {t : ℝ} (ht : 0 < t) (p : Vec n) :
    pdeFLower n k L p (scalarH n k t) = t ∧
    pdeFUpper n k L p (scalarH n k t) = t := by
  let M := scalarH n k t
  let S := fun ε : ℝ => {r : ℝ | ∃ (p' : Vec n) (N : Mat n),
    Nᵀ = N ∧ (∀ i, |p' i - p i| < ε) ∧ (∀ i j, |N i j - M i j| < ε) ∧
    r = pdeF n k L p' N}
  let C : ℝ := n ^ 2 * L / 2
  have hC : 0 < C := by
    have hn : 0 < n := by omega
    have hL' : 0 < L := by linarith
    unfold C
    positivity
  have bounds (ε : ℝ) : ∀ z ∈ S ε, t - C * ε ≤ z ∧ z ≤ t + C * ε := by
    rintro _ ⟨p', N, _, _, hN, rfl⟩
    exact near_scalar hd hd₀ hL ht p' N hN
  have h : Windows S (pdeF n k L p M) := by
    refine ⟨fun ε hε => ⟨p, M, ?_, ?_, ?_, rfl⟩,
      fun ε _ => ⟨t - C * ε, fun z hz => (bounds ε z hz).1⟩,
      fun ε _ => ⟨t + C * ε, fun z hz => (bounds ε z hz).2⟩⟩
    · simp [M, scalarH]
    · simpa using fun _ : Fin n => hε
    · simpa using fun _ _ : Fin n => hε
  have hclose (δ : ℝ) (hδ : 0 < δ) : t - δ ≤ lower S ∧ upper S ≤ t + δ := by
    have he := div_pos hδ hC
    have hne : (S (δ / C)).Nonempty := ⟨_, h.point _ he⟩
    have heq := mul_div_cancel₀ δ hC.ne'
    constructor
    · refine (le_csInf hne ?_).trans (h.inf_le he)
      intro z hz
      simpa only [heq] using (bounds _ z hz).1
    · refine (h.le_sup he).trans (csSup_le hne ?_)
      intro z hz
      simpa only [heq] using (bounds _ z hz).2
  have hlo : t ≤ lower S := le_of_forall_pos_le_add fun δ hδ => by
    linarith [(hclose δ hδ).1]
  have hup : upper S ≤ t := le_of_forall_pos_le_add fun δ hδ => (hclose δ hδ).2
  have hle := h.sandwich.1.trans h.sandwich.2
  exact ⟨le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle)⟩

private def values (K : Set (Vec n)) (u : Vec n → ℝ) (x : Vec n) (ε : ℝ) : Set ℝ :=
  {r | ∃ y ∈ K, (∀ i, |y i - x i| < ε) ∧ r = u y}

-- A box of half the radius about a nearby centre lies in the original box.
private lemma nested {K : Set (Vec n)} {u : Vec n → ℝ} {x y : Vec n} {ε : ℝ}
    (hε : 0 < ε) (hy : dist y x < ε / 2) :
    values K u y (ε / 2) ⊆ values K u x ε := by
  rw [dist_eq_norm] at hy
  rintro _ ⟨z, hz, hzy, rfl⟩
  refine ⟨z, hz, fun i => ?_, rfl⟩
  have hyi := (pi_norm_lt_iff (half_pos hε)).mp hy i
  rw [Pi.sub_apply, Real.norm_eq_abs] at hyi
  linarith [abs_sub_le (z i) (y i) (x i), hzy i]

private lemma semicont {K : Set (Vec n)} {u : Vec n → ℝ}
    (hb : ∃ B : ℝ, ∀ x ∈ K, |u x| ≤ B) :
    UpperSemicontinuousOn (uUpper K u) K ∧ LowerSemicontinuousOn (uLower K u) K ∧
    ∀ x ∈ K, uLower K u x ≤ u x := by
  obtain ⟨B, hB⟩ := hb
  have h (x) (hx : x ∈ K) : Windows (values K u x) (u x) := by
    refine ⟨fun ε hε => ⟨x, hx, fun i => by simpa using hε, rfl⟩,
      fun _ _ => ⟨-B, ?_⟩, fun _ _ => ⟨B, ?_⟩⟩
    · rintro _ ⟨y, hy, _, rfl⟩
      exact (abs_le.mp (hB y hy)).1
    · rintro _ ⟨y, hy, _, rfl⟩
      exact (abs_le.mp (hB y hy)).2
  refine ⟨?_, ?_, fun x hx => (h x hx).sandwich.1⟩
  · intro x hx b hb
    change upper (values K u x) < b at hb
    unfold upper at hb
    obtain ⟨_, ⟨ε, hε, rfl⟩, he⟩ := exists_lt_of_csInf_lt (by exact ⟨_, 1, one_pos, rfl⟩) hb
    filter_upwards [self_mem_nhdsWithin,
      (Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun _ hy => hy⟩ :
        ∀ᶠ y in 𝓝 x, dist y x < ε / 2).filter_mono nhdsWithin_le_nhds] with y hy hyx
    exact ((h y hy).le_sup (half_pos hε)).trans_lt
      ((csSup_le_csSup ((h x hx).above _ hε)
        ⟨_, (h y hy).point _ (half_pos hε)⟩ (nested hε hyx)).trans_lt he)
  · intro x hx b hb
    change b < lower (values K u x) at hb
    unfold lower at hb
    obtain ⟨_, ⟨ε, hε, rfl⟩, he⟩ := exists_lt_of_lt_csSup (by exact ⟨_, 1, one_pos, rfl⟩) hb
    filter_upwards [self_mem_nhdsWithin,
      (Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun _ hy => hy⟩ :
        ∀ᶠ y in 𝓝 x, dist y x < ε / 2).filter_mono nhdsWithin_le_nhds] with y hy hyx
    exact (he.trans_le (csInf_le_csInf ((h x hx).below _ hε)
      ⟨_, (h y hy).point _ (half_pos hε)⟩ (nested hε hyx))).trans_le
        ((h y hy).inf_le (half_pos hε))

private def profile (c : Vec n) (R s : ℝ) (x : Vec n) : ℝ :=
  s * (R ^ 2 - (x - c) ⬝ᵥ (x - c))

private lemma profile_smooth {m : ℕ∞ω} (c : Vec n) (R s : ℝ) :
    ContDiff ℝ m (profile c R s) := by
  unfold profile dotProduct
  simp only [Pi.sub_apply]
  fun_prop

private lemma profile_grad (c : Vec n) (R s : ℝ) (x : Vec n) (j : Fin n) :
    grad (profile c R s) x j = (-2 * s) * (x j - c j) := by
  have h (i : Fin n) := (hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (c i)
  have hd := ((HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (h i).fun_mul (h i))).const_sub (R ^ 2)).const_mul s
  unfold grad profile dotProduct
  simp only [Pi.sub_apply]
  rw [hd.fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, _root_.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
    ring
  · intro i _ hij
    simp [hij]
  · simp

private lemma profile_hess (c : Vec n) (R t : ℝ) (k : ℕ) (x : Vec n) :
    hess (profile c R (t / ((n - k : ℕ) : ℝ))) x = scalarH n k t := by
  ext i j
  simp only [hess, profile_grad, scalarH, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [(((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (c j)).const_mul _).fderiv]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [hij, Ne.symm hij]

private def domain (c : Vec n) (R : ℝ) : Set (Vec n) :=
  {y | (y - c) ⬝ᵥ (y - c) ≤ R ^ 2}

private lemma geometry (c : Vec n) {R : ℝ} (hR : 0 < R) :
    IsCompact (domain c R) ∧ ∀ y ∈ domain c R,
      y ∈ interior (domain c R) ∨
      (y ∈ frontier (domain c R) ∧ ∀ s, profile c R s y = 0) := by
  have hc : Continuous (fun y : Vec n => (y - c) ⬝ᵥ (y - c)) := by
    simp only [dotProduct, Pi.sub_apply]
    fun_prop
  constructor
  · refine (isCompact_closedBall c R).of_isClosed_subset (isClosed_le hc continuous_const) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [Real.norm_eq_abs]
    have hi : (y - c) i ^ 2 ≤ (y - c) ⬝ᵥ (y - c) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun j => (y - c) j * (y - c) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (hi.trans hy) hR.le
  · intro y hy
    by_cases hint : y ∈ interior (domain c R)
    · exact Or.inl hint
    have he : (y - c) ⬝ᵥ (y - c) = R ^ 2 := by
      apply le_antisymm hy
      by_contra! hlt
      apply hint
      have ho : {z : Vec n | (z - c) ⬝ᵥ (z - c) < R ^ 2} ∈ 𝓝 y :=
        (isOpen_lt hc continuous_const).mem_nhds hlt
      apply mem_interior_iff_mem_nhds.mpr
      refine Filter.mem_of_superset ho ?_
      intro z hz
      exact (show (z - c) ⬝ᵥ (z - c) < R ^ 2 from hz).le
    exact Or.inr ⟨⟨subset_closure hy, hint⟩, fun s => by simp [profile, he]⟩

end BallProfile

open BallProfile

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H1 := by
  intro n k hn hk hnk L hL c R hR u hu x hx
  have hd : n - k < n := by omega
  have hd₀ : 0 < n - k := by omega
  let K := domain c R
  let d : ℝ := ((n - k : ℕ) : ℝ)
  let φ := fun t : ℝ => profile c R (t / d)
  change IsViscSol n k L K u at hu
  change x ∈ K at hx
  obtain ⟨hK, hbd⟩ := geometry c hR
  obtain ⟨hus, hls, hlo⟩ := semicont hu.1
  have hφ (t : ℝ) : ContDiff ℝ 2 (φ t) := profile_smooth c R _
  have htest (t : ℝ) (ht : 0 < t) (y : Vec n) :
      pdeFLower n k L (grad (φ t) y) (hess (φ t) y) = t ∧
      pdeFUpper n k L (grad (φ t) y) (hess (φ t) y) = t := by
    have he : hess (φ t) y = scalarH n k t := profile_hess c R t k y
    rw [he]
    exact envelope_values hd hd₀ hL ht _
  -- The tests use global extrema on K. On the frontier the profile vanishes.
  have above (t : ℝ) (ht : 1 < t) : u x ≤ φ t x := by
    rw [← hu.2.1 x hx]
    by_contra! h
    have hsc : UpperSemicontinuousOn (fun z => uUpper K u z - φ t z) K := by
      simp only [sub_eq_add_neg]
      exact hus.add (hφ t).continuous.neg.continuousOn.upperSemicontinuousOn
    obtain ⟨y, hy, hm⟩ := hsc.exists_isMaxOn ⟨x, hx⟩ hK
    have hm' := isMaxOn_iff.mp hm
    have hpos : 0 < uUpper K u y - φ t y := (sub_pos.mpr h).trans_le (hm' x hx)
    have htr : y ∈ interior K ∨ (y ∈ frontier K ∧ 0 < uUpper K u y) := by
      rcases hbd y hy with hi | ⟨hf, hz⟩
      · exact Or.inl hi
      · have he : φ t y = 0 := hz _
        exact Or.inr ⟨hf, by linarith⟩
    have hle := hu.2.2.1 y hy htr (φ t) (hφ t) hm'
    rw [(htest t (one_pos.trans ht) y).1] at hle
    exact ht.not_ge hle
  have below (t : ℝ) (ht : 0 < t) (ht' : t < 1) : φ t x ≤ u x := by
    refine le_trans ?_ (hlo x hx)
    by_contra! h
    have hsc : LowerSemicontinuousOn (fun z => uLower K u z - φ t z) K := by
      simp only [sub_eq_add_neg]
      exact hls.add (hφ t).continuous.neg.continuousOn.lowerSemicontinuousOn
    obtain ⟨y, hy, hm⟩ := hsc.exists_isMinOn ⟨x, hx⟩ hK
    have hm' := isMinOn_iff.mp hm
    have hneg : uLower K u y - φ t y < 0 := (hm' x hx).trans_lt (sub_neg.mpr h)
    have htr : y ∈ interior K ∨ (y ∈ frontier K ∧ uLower K u y < 0) := by
      rcases hbd y hy with hi | ⟨hf, hz⟩
      · exact Or.inl hi
      · have he : φ t y = 0 := hz _
        exact Or.inr ⟨hf, by linarith⟩
    have hge := hu.2.2.2 y hy htr (φ t) (hφ t) hm'
    rw [(htest t ht y).2] at hge
    exact ht'.not_ge hge
  have hc : Continuous (fun t => φ t x) := by
    unfold φ profile
    fun_prop
  have heq : u x = φ 1 x := by
    apply le_antisymm
    · apply ge_of_tendsto (hc.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact above t ht
    · apply le_of_tendsto (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with t ht ht₀
      exact below t ht₀ ht
  rw [heq]
  unfold φ profile d
  ring

end
