import OMAReductions.R_opg_c_r_stability_conjecture_R1_H2_R1_H1_R1

-- Step opg-c-r-stability-conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction opg-c-r-stability-conjecture.R1.H2.R1.H1.R1
-- Credit: @ebastos

namespace CRStabilityH1Proof

open Set Filter Topology Metric Function Manifold OMA.S_opg_c_r_stability_conjecture
open scoped ContDiff Manifold Topology Nat

noncomputable section

section PieceA

variable {d e : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M]

lemma eventuallyEq_iteratedFDeriv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (h : f₁ =ᶠ[𝓝 x] f₂) (j : ℕ) :
    iteratedFDeriv ℝ j f₁ x = iteratedFDeriv ℝ j f₂ x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by simpa using h) h.self_of_nhds j

omit [T2Space M] [Nonempty M] [IsManifold (Model d) ∞ M] in
/-- Smooth compactly-supported cutoff on `Space e` equal to `1` on an open neighborhood `W`
of `range A.embed`, with `tsupport χ ⊆ A.neighborhood`. -/
lemma exists_ambient_cutoff (A : AmbientModel d e M) :
    ∃ (χ : Space e → ℝ) (W : Set (Space e)),
      ContDiff ℝ ∞ χ ∧ IsOpen W ∧ Set.range A.embed ⊆ W ∧ W ⊆ A.neighborhood ∧
      (∀ y ∈ W, χ y = 1) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ A.neighborhood := by
  have hK : IsCompact (Set.range A.embed) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image A.embedding.contMDiff.continuous
  have hball : ∀ z : Set.range A.embed, ∃ ρ : ℝ, 0 < ρ ∧ closedBall z.1 ρ ⊆ A.neighborhood := by
    intro z
    exact Metric.nhds_basis_closedBall.mem_iff.mp
      (A.openNeighborhood.mem_nhds (A.imageInNeighborhood z.2))
  choose ρ hρ_pos hρ_sub using hball
  let bf : ∀ z : Set.range A.embed, ContDiffBump z.1 := fun z =>
    { rIn := ρ z / 2
      rOut := ρ z
      rIn_pos := half_pos (hρ_pos z)
      rIn_lt_rOut := half_lt_self (hρ_pos z) }
  have hcov : Set.range A.embed ⊆ ⋃ z : Set.range A.embed, ball z.1 (ρ z / 2) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨y, hy⟩))⟩
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun z : Set.range A.embed => ball z.1 (ρ z / 2))
    (fun _ => isOpen_ball) hcov
  let W' : Set (Space e) := ⋃ z ∈ S, ball z.1 (ρ z / 2)
  let χ : Space e → ℝ := fun y => 1 - ∏ z ∈ S, (1 - bf z y)
  have hprod_cd : ∀ T : Finset {z // z ∈ Set.range A.embed},
      ContDiff ℝ ∞ (fun y => ∏ z ∈ T, (1 - bf z y)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      have hmul : ContDiff ℝ ∞ (fun y => (1 - bf a y) * ∏ z ∈ s, (1 - bf z y)) :=
        (contDiff_const.sub ((bf a).contDiff.of_le (WithTop.coe_le_coe.mpr le_top))).mul ih
      convert hmul using 1
      funext y
      exact Finset.prod_insert ha
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_const.sub (hprod_cd S)
  have hW'_open : IsOpen W' := isOpen_biUnion fun _ _ => isOpen_ball
  have hW'_cov : Set.range A.embed ⊆ W' := hS_cov
  have hW'_sub : W' ⊆ A.neighborhood := by
    intro y hy
    obtain ⟨z, _, hyz⟩ := mem_iUnion₂.mp hy
    exact hρ_sub z (le_of_lt (lt_trans (mem_ball.mp hyz) (half_lt_self (hρ_pos z))))
  have hχ_one : ∀ y ∈ W', χ y = 1 := by
    intro y hy
    obtain ⟨z, hzS, hyz⟩ := mem_iUnion₂.mp hy
    have hbz : bf z y = 1 := (bf z).one_of_mem_closedBall (ball_subset_closedBall hyz)
    have hprod : ∏ w ∈ S, (1 - bf w y) = 0 := Finset.prod_eq_zero hzS (by simp [hbz])
    simp [χ, hprod]
  let K : Set (Space e) := ⋃ z ∈ S, closedBall z.1 (ρ z)
  have hK_compact : IsCompact K := S.isCompact_biUnion fun z _ => isCompact_closedBall _ _
  have hK_sub : K ⊆ A.neighborhood := by
    intro y hy
    obtain ⟨z, _, hyz⟩ := mem_iUnion₂.mp hy
    exact hρ_sub z hyz
  have hsupp : Function.support χ ⊆ K := by
    intro y hy
    by_contra hyK
    have hall : ∀ z ∈ S, bf z y = 0 := by
      intro z hzS
      have hnot : y ∉ closedBall z.1 (ρ z) := fun h => hyK (mem_biUnion hzS h)
      exact (bf z).zero_of_le_dist (le_of_not_ge (by simpa [mem_closedBall] using hnot))
    have hprod : ∏ z ∈ S, (1 - bf z y) = 1 :=
      Finset.prod_eq_one fun z hzS => by simp [hall z hzS]
    exact hy (by simp [χ, hprod])
  have htsupp : tsupport χ ⊆ K := closure_minimal hsupp hK_compact.isClosed
  refine ⟨χ, W', hχ_smooth, hW'_open, hW'_cov, hW'_sub, hχ_one, ?_, htsupp.trans hK_sub⟩
  exact hK_compact.of_isClosed_subset isClosed_closure htsupp

/-- Global smooth ambient extension of `g : M → M` via cutoff `χ`. -/
def ambExt (A : AmbientModel d e M) (χ : Space e → ℝ) (g : M → M) : Space e → Space e :=
  fun y => χ y • A.embed (g (A.retract y))

omit [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (Model d) ∞ M] in
lemma contDiffOn_embed_comp_retract (A : AmbientModel d e M) {r : ℕ∞} {g : M → M}
    (hg : ContMDiff (Model d) (Model d) r g) :
    ContDiffOn ℝ r (A.embed ∘ g ∘ A.retract) A.neighborhood := by
  have h1 : ContMDiffOn (Model e) (Model e) r (A.embed ∘ g ∘ A.retract) A.neighborhood :=
    ((A.embedding.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hg).comp_contMDiffOn
      (A.smoothRetract.of_le (WithTop.coe_le_coe.mpr le_top))
  rwa [contMDiffOn_iff_contDiffOn] at h1

omit [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (Model d) ∞ M] in
lemma ambExt_contDiff (A : AmbientModel d e M) {χ : Space e → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (htsupp : tsupport χ ⊆ A.neighborhood)
    {r : ℕ∞} {g : M → M} (hg : ContMDiff (Model d) (Model d) r g) :
    ContDiff ℝ r (ambExt A χ g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ A.neighborhood
  · have h1 : ContDiffAt ℝ r (A.embed ∘ g ∘ A.retract) y :=
      (contDiffOn_embed_comp_retract A hg).contDiffAt (A.openNeighborhood.mem_nhds hy)
    exact (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.smul h1
  · have hnot : y ∈ (tsupport χ)ᶜ := fun h => hy (htsupp h)
    have hev : ambExt A χ g =ᶠ[𝓝 y] (0 : Space e → Space e) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
      have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [ambExt, h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

omit [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (Model d) ∞ M] in
lemma ambExt_iteratedFDeriv_eq (A : AmbientModel d e M) {χ : Space e → ℝ} {W : Set (Space e)}
    (hW : IsOpen W) (hcov : Set.range A.embed ⊆ W) (hχ1 : ∀ y ∈ W, χ y = 1)
    (g : M → M) (x : M) (j : ℕ) :
    iteratedFDeriv ℝ j (ambExt A χ g) (A.embed x) =
      iteratedFDeriv ℝ j (A.embed ∘ g ∘ A.retract) (A.embed x) := by
  have hev : ambExt A χ g =ᶠ[𝓝 (A.embed x)] (A.embed ∘ g ∘ A.retract) := by
    filter_upwards [hW.mem_nhds (hcov ⟨x, rfl⟩)] with y hy
    simp [ambExt, hχ1 y hy]
  exact eventuallyEq_iteratedFDeriv_eq hev j

omit [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (Model d) ∞ M] in
lemma ambExt_diff_bound (A : AmbientModel d e M) {χ : Space e → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ) (htsupp : tsupport χ ⊆ A.neighborhood)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℕ∞}, (j : ℕ∞) ≤ r →
      ∀ {f g : M → M}, ContMDiff (Model d) (Model d) r f → ContMDiff (Model d) (Model d) r g →
      ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ (x : M) (i : ℕ), i ≤ j →
          ‖iteratedFDeriv ℝ i (A.embed ∘ g ∘ A.retract) (A.embed x) -
            iteratedFDeriv ℝ i (A.embed ∘ f ∘ A.retract) (A.embed x)‖ ≤ δ) →
        ∀ y : Space e, ‖iteratedFDeriv ℝ j (fun z => ambExt A χ g z - ambExt A χ f z) y‖ ≤ C * δ := by
  let P : Space e → Space e := A.embed ∘ A.retract
  have hP : ContDiffOn ℝ ∞ P A.neighborhood := by
    have h1 : ContMDiffOn (Model e) (Model e) ∞ P A.neighborhood :=
      A.embedding.contMDiff.comp_contMDiffOn A.smoothRetract
    rwa [contMDiffOn_iff_contDiffOn] at h1
  let K : Set (Space e) := tsupport χ
  have hK : IsCompact K := hcomp
  have hχ_bd : ∀ i ≤ j, ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ y ∈ K, ‖iteratedFDeriv ℝ i χ y‖ ≤ Mχ := by
    intro i _
    have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ i χ y‖) K :=
      (hχ.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).norm.continuousOn
    rcases K.eq_empty_or_nonempty with hne | hne
    · exact ⟨0, le_rfl, fun y hy => by simp [hne] at hy⟩
    · obtain ⟨y0, _, hy0⟩ := hK.exists_isMaxOn hne hcont
      exact ⟨‖iteratedFDeriv ℝ i χ y0‖, norm_nonneg _, fun y hy => hy0 hy⟩
  choose Mχ hMχ_nn hMχ_le using hχ_bd
  have hP_bd : ∀ i ≤ j, ∃ MP : ℝ, 0 ≤ MP ∧ ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i P A.neighborhood y‖ ≤ MP := by
    intro i _
    have hcont : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ i P A.neighborhood y‖) K := by
      have hc := hP.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top) A.openNeighborhood.uniqueDiffOn
      exact (hc.mono htsupp).norm
    rcases K.eq_empty_or_nonempty with hne | hne
    · exact ⟨0, le_rfl, fun y hy => by simp [hne] at hy⟩
    · obtain ⟨y0, _, hy0⟩ := hK.exists_isMaxOn hne hcont
      exact ⟨‖iteratedFDerivWithin ℝ i P A.neighborhood y0‖, norm_nonneg _, fun y hy => hy0 hy⟩
  choose MP hMP_nn hMP_le using hP_bd
  let D : ℝ := max 1 ((Finset.range (j + 1)).sup' (by simp) fun i => if hi : i ≤ j then MP i hi else 0)
  have hD_one : 1 ≤ D := le_max_left _ _
  have hD_pow : ∀ i, 1 ≤ i → i ≤ j → ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i P A.neighborhood y‖ ≤ D ^ i := by
    intro i hi1 hij y hy
    have h1 : ‖iteratedFDerivWithin ℝ i P A.neighborhood y‖ ≤ D := by
      refine (hMP_le i hij y hy).trans ?_
      refine le_trans ?_ (le_max_right _ _)
      have hmem : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hij)
      have hle := Finset.le_sup' (f := fun i => if hi : i ≤ j then MP i hi else 0) hmem
      simp only [hij, ↓reduceDIte] at hle
      exact hle
    exact h1.trans (le_self_pow₀ hD_one (by omega))
  let C : ℝ := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * (if hi : i ≤ j then Mχ i hi else 0) * ((j - i)! : ℝ) * D ^ (j - i)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => by
    have hD_nn : 0 ≤ D := zero_le_one.trans hD_one
    split_ifs with hi
    · have := hMχ_nn i hi; positivity
    · positivity
  refine ⟨C, hC_nn, fun {r} hjr {f g} hf hg {δ} hδ hclose y => ?_⟩
  by_cases hyK : y ∈ K
  · have hyN : y ∈ A.neighborhood := htsupp hyK
    let u : Space e → Space e := fun z => A.embed (g (A.retract z)) - A.embed (f (A.retract z))
    have hu : ContDiffOn ℝ r u A.neighborhood :=
      (contDiffOn_embed_comp_retract A hg).sub (contDiffOn_embed_comp_retract A hf)
    have heq_on : EqOn (fun z => ambExt A χ g z - ambExt A χ f z) (fun z => χ z • u (P z)) A.neighborhood := by
      intro z _
      simp only [ambExt, u, P, Function.comp_apply, A.leftInverse (A.retract z), smul_sub]
    have h1 : iteratedFDeriv ℝ j (fun z => ambExt A χ g z - ambExt A χ f z) y =
        iteratedFDerivWithin ℝ j (fun z => χ z • u (P z)) A.neighborhood y := by
      rw [← iteratedFDerivWithin_of_isOpen j A.openNeighborhood hyN]
      exact iteratedFDerivWithin_congr heq_on hyN j
    rw [h1]
    have hmaps : MapsTo P A.neighborhood A.neighborhood := fun z _ =>
      A.imageInNeighborhood ⟨A.retract z, rfl⟩
    have huP : ContDiffOn ℝ r (u ∘ P) A.neighborhood :=
      hu.comp (hP.of_le (WithTop.coe_le_coe.mpr le_top)) hmaps
    have hsmul := norm_iteratedFDerivWithin_smul_le (f := χ) (g := u ∘ P)
      (hχ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn huP A.openNeighborhood.uniqueDiffOn hyN (mod_cast hjr)
    refine hsmul.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hχi : ‖iteratedFDerivWithin ℝ i χ A.neighborhood y‖ ≤ Mχ i hij := by
      rw [iteratedFDerivWithin_of_isOpen i A.openNeighborhood hyN]
      exact hMχ_le i hij y hyK
    have huPi : ‖iteratedFDerivWithin ℝ (j - i) (u ∘ P) A.neighborhood y‖ ≤
        ((j - i)! : ℝ) * δ * D ^ (j - i) := by
      refine norm_iteratedFDerivWithin_comp_le hu (hP.of_le (WithTop.coe_le_coe.mpr le_top))
        (WithTop.coe_le_coe.mpr (le_trans (Nat.cast_le.mpr (Nat.sub_le j i)) hjr))
        A.openNeighborhood.uniqueDiffOn A.openNeighborhood.uniqueDiffOn hmaps hyN ?_ ?_
      · intro l hl
        have hl_j : l ≤ j := by omega
        have hl_r : (l : ℕ∞) ≤ r := le_trans (Nat.cast_le.mpr hl_j) hjr
        have hPy : P y ∈ A.neighborhood := hmaps hyN
        have hfg_sub : iteratedFDerivWithin ℝ l u A.neighborhood (P y) =
            iteratedFDerivWithin ℝ l (A.embed ∘ g ∘ A.retract) A.neighborhood (P y) -
              iteratedFDerivWithin ℝ l (A.embed ∘ f ∘ A.retract) A.neighborhood (P y) := by
          exact iteratedFDerivWithin_sub_apply
            (((contDiffOn_embed_comp_retract A hg).of_le (WithTop.coe_le_coe.mpr hl_r)) (P y) hPy)
            (((contDiffOn_embed_comp_retract A hf).of_le (WithTop.coe_le_coe.mpr hl_r)) (P y) hPy)
            A.openNeighborhood.uniqueDiffOn hPy
        rw [hfg_sub, iteratedFDerivWithin_of_isOpen l A.openNeighborhood hPy,
          iteratedFDerivWithin_of_isOpen l A.openNeighborhood hPy]
        exact hclose (A.retract y) l hl_j
      · intro l hl1 hli
        exact hD_pow l hl1 (by omega) y hyK
    simp only [hij, ↓reduceDIte]
    have hnonneg : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
    have hMnn : 0 ≤ Mχ i hij := hMχ_nn i hij
    calc (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i χ A.neighborhood y‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (u ∘ P) A.neighborhood y‖
        ≤ (j.choose i : ℝ) * Mχ i hij * (((j - i)! : ℝ) * δ * D ^ (j - i)) := by
          gcongr
      _ = (j.choose i : ℝ) * Mχ i hij * ((j - i)! : ℝ) * D ^ (j - i) * δ := by ring
  · have hev : (fun z => ambExt A χ g z - ambExt A χ f z) =ᶠ[𝓝 y] (fun _ => (0 : Space e)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyK] with z hz
      have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [ambExt, h0]
    rw [eventuallyEq_iteratedFDeriv_eq hev j, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC_nn hδ

omit [T2Space M] [Nonempty M] [IsManifold (Model d) ∞ M] in
/-- C^r completeness of sequences of `Diffeomorphism d M r` Cauchy in `A.Close`. -/
lemma ambient_limit_smooth (A : AmbientModel d e M) {r : ℕ∞}
    (g : ℕ → Diffeomorphism d M r) (k : ℕ → ℕ) (δ : ℕ → ℝ)
    (hk_le : ∀ n, (k n : ℕ∞) ≤ r) (hk_mono : Monotone k)
    (hk_cof : ∀ j : ℕ, (j : ℕ∞) ≤ r → ∃ N, j ≤ k N)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_sum : Summable δ)
    (hstep : ∀ n, A.Close (k n) (δ n) (g n).equiv (g (n + 1)).equiv) :
    ∃ g_lim : M → M, ContMDiff (Model d) (Model d) r g_lim ∧
      ∀ (m j : ℕ), j ≤ k m → ∀ x : M,
        ‖iteratedFDeriv ℝ j (A.embed ∘ g_lim ∘ A.retract) (A.embed x) -
          iteratedFDeriv ℝ j (A.embed ∘ (g m).equiv ∘ A.retract) (A.embed x)‖ ≤
          ∑' n, δ (m + n) := by
  obtain ⟨χ, W, hχ, hW_open, hW_cov, hW_sub, hχ1, hχ_comp, hχ_tsupp⟩ := exists_ambient_cutoff A
  let F : ℕ → Space e → Space e := fun n z => ambExt A χ (g (n + 1)).equiv z - ambExt A χ (g n).equiv z
  have hF_smooth : ∀ n, ContDiff ℝ r (F n) := fun n =>
    (ambExt_contDiff A hχ hχ_tsupp (g (n + 1)).smooth).sub (ambExt_contDiff A hχ hχ_tsupp (g n).smooth)
  have hC_ex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, j ≤ k n → ∀ y : Space e,
      ‖iteratedFDeriv ℝ j (F n) y‖ ≤ C * δ n := by
    intro j
    obtain ⟨C, hC_nn, hC⟩ := ambExt_diff_bound A hχ hχ_comp hχ_tsupp j
    refine ⟨C, hC_nn, fun n hjn y => ?_⟩
    have hjr : (j : ℕ∞) ≤ r := le_trans (Nat.cast_le.mpr hjn) (hk_le n)
    exact hC hjr (g n).smooth (g (n + 1)).smooth (hδ_pos n).le
      (fun x i hij => by
        rw [norm_sub_rev]
        exact (hstep n x i (hij.trans hjn)).le) y
  choose C hC_nn hC_bd using hC_ex
  let H_lim : Space e → Space e := fun y => ambExt A χ (g 0).equiv y + ∑' n, F n y
  have hsum_smooth : ContDiff ℝ r (fun y => ∑' n, F n y) := by
    refine contDiff_tsum_of_eventually (v := fun j n => C j * δ n) hF_smooth
      (fun j _ => hδ_sum.mul_left (C j)) ?_
    intro j hjr
    obtain ⟨N, hN⟩ := hk_cof j hjr
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    exact ⟨N, fun n hn y => hC_bd j n (hN.trans (hk_mono hn)) y⟩
  have hH_smooth : ContDiff ℝ r H_lim :=
    (ambExt_contDiff A hχ hχ_tsupp (g 0).smooth).add hsum_smooth
  have hF_summable : ∀ y : Space e, Summable (fun n => F n y) := by
    intro y
    obtain ⟨N, hN⟩ := hk_cof 0 bot_le
    refine Summable.of_norm_bounded_eventually (hδ_sum.mul_left (C 0)) ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using hC_bd 0 n (hN.trans (hk_mono hn)) y
  have htel : ∀ N y, ambExt A χ (g 0).equiv y + ∑ n ∈ Finset.range N, F n y = ambExt A χ (g N).equiv y := by
    intro N y
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; simp [F]
  have hH_tendsto : ∀ y : Space e, Tendsto (fun N => ambExt A χ (g N).equiv y) atTop (𝓝 (H_lim y)) := by
    intro y
    have h1 := (hF_summable y).hasSum.tendsto_sum_nat
    have h2 := tendsto_const_nhds (x := ambExt A χ (g 0).equiv y).add h1
    exact h2.congr (fun N => htel N y)
  have hH_range : ∀ x : M, H_lim (A.embed x) ∈ Set.range A.embed := by
    intro x
    have hcl : IsClosed (Set.range A.embed) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image A.embedding.contMDiff.continuous).isClosed
    refine hcl.mem_of_tendsto (hH_tendsto (A.embed x)) (Eventually.of_forall fun N => ?_)
    have h1 : ambExt A χ (g N).equiv (A.embed x) = A.embed ((g N).equiv x) := by
      simp [ambExt, hχ1 (A.embed x) (hW_cov ⟨x, rfl⟩), A.leftInverse x]
    rw [h1]
    exact ⟨(g N).equiv x, rfl⟩
  let g_lim : M → M := fun x => A.retract (H_lim (A.embed x))
  have hg_embed : ∀ x : M, A.embed (g_lim x) = H_lim (A.embed x) := by
    intro x
    obtain ⟨z, hz⟩ := hH_range x
    simp [g_lim, ← hz, A.leftInverse z]
  have hg_smooth : ContMDiff (Model d) (Model d) r g_lim := by
    have hH_m : ContMDiff (Model e) (Model e) r H_lim :=
      contMDiff_iff_contDiff.mpr hH_smooth
    have h1 : ContMDiff (Model d) (Model e) r (H_lim ∘ A.embed) :=
      hH_m.comp (A.embedding.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    exact (A.smoothRetract.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contMDiff h1 fun x =>
      A.imageInNeighborhood (hH_range x)
  have hH_eq_W : ∀ y ∈ W, H_lim y = A.embed (g_lim (A.retract y)) := by
    intro y hy
    have ht1 := hH_tendsto y
    have ht2 := hH_tendsto (A.embed (A.retract y))
    have heq : ∀ N, ambExt A χ (g N).equiv y = ambExt A χ (g N).equiv (A.embed (A.retract y)) := by
      intro N
      simp [ambExt, hχ1 y hy, hχ1 _ (hW_cov ⟨A.retract y, rfl⟩), A.leftInverse (A.retract y)]
    simp_rw [heq] at ht1
    rw [tendsto_nhds_unique ht1 ht2, ← hg_embed]
  refine ⟨g_lim, hg_smooth, fun m j hjm x => ?_⟩
  have htail_eq : H_lim = fun y => ambExt A χ (g m).equiv y + ∑' n, F (m + n) y := by
    ext y
    have hsum_m := (hF_summable y).sum_add_tsum_nat_add m
    simp_rw [add_comm _ m] at hsum_m
    simp only [H_lim, ← hsum_m, ← add_assoc, htel m y]
  have htail_deriv : iteratedFDeriv ℝ j (fun y => ∑' n, F (m + n) y) (A.embed x) =
      ∑' n, iteratedFDeriv ℝ j (F (m + n)) (A.embed x) := by
    have hjr : (j : ℕ∞) ≤ r := le_trans (Nat.cast_le.mpr hjm) (hk_le m)
    refine iteratedFDeriv_tsum_apply (N := (j : ℕ∞))
      (fun n => (hF_smooth (m + n)).of_le (mod_cast hjr))
      (v := fun l n => C l * δ (m + n))
      (fun l _ => (hδ_sum.comp_injective (add_right_injective m)).mul_left (C l))
      (fun l n y hl => hC_bd l (m + n) (le_trans (Nat.cast_le.mp hl) (hjm.trans (hk_mono (Nat.le_add_right m n)))) y)
      le_rfl (A.embed x)
  have htail_smooth : ContDiff ℝ (j : ℕ∞) (fun y => ∑' n, F (m + n) y) := by
    have hjr : (j : ℕ∞) ≤ r := le_trans (Nat.cast_le.mpr hjm) (hk_le m)
    refine contDiff_tsum (N := (j : ℕ∞))
      (fun n => (hF_smooth (m + n)).of_le (mod_cast hjr))
      (v := fun l n => C l * δ (m + n))
      (fun l _ => (hδ_sum.comp_injective (add_right_injective m)).mul_left (C l))
      (fun l n y hl => hC_bd l (m + n) (le_trans (Nat.cast_le.mp hl) (hjm.trans (hk_mono (Nat.le_add_right m n)))) y)
  have hHev : (A.embed ∘ g_lim ∘ A.retract) =ᶠ[𝓝 (A.embed x)] H_lim := by
    filter_upwards [hW_open.mem_nhds (hW_cov ⟨x, rfl⟩)] with y hy
    exact (hH_eq_W y hy).symm
  rw [eventuallyEq_iteratedFDeriv_eq hHev j, ← ambExt_iteratedFDeriv_eq A hW_open hW_cov hχ1]
  have hH_add : iteratedFDeriv ℝ j H_lim (A.embed x) =
      iteratedFDeriv ℝ j (ambExt A χ (g m).equiv) (A.embed x) +
        iteratedFDeriv ℝ j (fun y => ∑' n, F (m + n) y) (A.embed x) := by
    rw [htail_eq]
    have hjr : (j : ℕ∞) ≤ r := le_trans (Nat.cast_le.mpr hjm) (hk_le m)
    exact congrFun (iteratedFDeriv_add
      ((ambExt_contDiff A hχ hχ_tsupp (g m).smooth).of_le (WithTop.coe_le_coe.mpr hjr))
      htail_smooth) (A.embed x)
  rw [hH_add, add_sub_cancel_left, htail_deriv]
  have hpt : ∀ n, ‖iteratedFDeriv ℝ j (F (m + n)) (A.embed x)‖ ≤ δ (m + n) := by
    intro n
    have hjr : (j : ℕ∞) ≤ r := le_trans (Nat.cast_le.mpr hjm) (hk_le m)
    have hsub : iteratedFDeriv ℝ j (F (m + n)) (A.embed x) =
        iteratedFDeriv ℝ j (ambExt A χ (g (m + n + 1)).equiv) (A.embed x) -
          iteratedFDeriv ℝ j (ambExt A χ (g (m + n)).equiv) (A.embed x) :=
      congrFun (iteratedFDeriv_sub
        ((ambExt_contDiff A hχ hχ_tsupp (g (m + n + 1)).smooth).of_le (WithTop.coe_le_coe.mpr hjr))
        ((ambExt_contDiff A hχ hχ_tsupp (g (m + n)).smooth).of_le (WithTop.coe_le_coe.mpr hjr))) (A.embed x)
    rw [hsub, ambExt_iteratedFDeriv_eq A hW_open hW_cov hχ1,
      ambExt_iteratedFDeriv_eq A hW_open hW_cov hχ1, norm_sub_rev]
    exact (hstep (m + n) x j (hjm.trans (hk_mono (Nat.le_add_right m n)))).le
  have hsum_δm : Summable (fun n => δ (m + n)) :=
    hδ_sum.comp_injective (add_right_injective m)
  have hnorm_sum : Summable (fun n => ‖iteratedFDeriv ℝ j (F (m + n)) (A.embed x)‖) :=
    hsum_δm.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hpt hsum_δm)

end PieceA

section PieceB

variable {d e : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M]

lemma iteratedFDeriv_one_eq_curry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ f x) := by
  ext v
  simp [iteratedFDeriv_one_apply]

lemma norm_iteratedFDeriv_one_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  rw [iteratedFDeriv_one_eq_curry, LinearIsometryEquiv.norm_map]

lemma norm_iteratedFDeriv_one_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ = ‖fderiv ℝ f x - fderiv ℝ g x‖ := by
  rw [iteratedFDeriv_one_eq_curry, iteratedFDeriv_one_eq_curry, ← map_sub, LinearIsometryEquiv.norm_map]

lemma norm_iteratedFDeriv_zero_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = ‖f x - g x‖ := by
  have h1 : iteratedFDeriv ℝ 0 f x = (continuousMultilinearCurryFin0 ℝ E F).symm (f x) := by
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  have h2 : iteratedFDeriv ℝ 0 g x = (continuousMultilinearCurryFin0 ℝ E F).symm (g x) := by
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  rw [h1, h2, ← map_sub, LinearIsometryEquiv.norm_map]

omit [T2Space M] [IsManifold (Model d) ∞ M] in
lemma exists_compact_tubular_ball (A : AmbientModel d e M) :
    ∃ (ρ : ℝ) (K : Set (Space e)), 0 < ρ ∧ IsCompact K ∧ K ⊆ A.neighborhood ∧
      ∀ x : M, closedBall (A.embed x) ρ ⊆ K := by
  have hK : IsCompact (Set.range A.embed) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image A.embedding.contMDiff.continuous
  have hball : ∀ z : Set.range A.embed, ∃ r : ℝ, 0 < r ∧ closedBall z.1 (2 * r) ⊆ A.neighborhood := by
    intro z
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (A.openNeighborhood.mem_nhds (A.imageInNeighborhood z.2))
    exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub⟩
  choose rad hrad_pos hrad_sub using hball
  have hcov : Set.range A.embed ⊆ ⋃ z : Set.range A.embed, ball z.1 (rad z) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
  obtain ⟨S, hS_cov⟩ := hK.elim_finite_subcover (fun z : Set.range A.embed => ball z.1 (rad z))
    (fun _ => isOpen_ball) hcov
  have hS_ne : S.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty M›
    obtain ⟨z, hzS, _⟩ := mem_iUnion₂.mp (hS_cov ⟨x0, rfl⟩)
    exact ⟨z, hzS⟩
  let ρ : ℝ := S.inf' hS_ne rad
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hS_ne).mpr fun z _ => hrad_pos z
  let K : Set (Space e) := ⋃ z ∈ S, closedBall z.1 (2 * rad z)
  refine ⟨ρ, K, hρ_pos, S.isCompact_biUnion fun z _ => isCompact_closedBall _ _, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, hyz⟩ := mem_iUnion₂.mp hy
    exact hrad_sub z hyz
  · intro x y hy
    obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS_cov ⟨x, rfl⟩)
    refine mem_biUnion hzS ?_
    rw [mem_closedBall] at hy ⊢
    rw [mem_ball] at hxz
    have hρz : ρ ≤ rad z := Finset.inf'_le rad hzS
    linarith [dist_triangle y (A.embed x) z.1]

omit [T2Space M] [IsManifold (Model d) ∞ M] in
/-- Composing a C^2 ambient map with a C^1-close pair preserves C^1 closeness on `range A.embed`. -/
lemma c1_comp_close_left (A : AmbientModel d e M) {Φ : Space e → Space e}
    (hΦ : ContDiffOn ℝ 2 Φ A.neighborhood) {f0 : M → M}
    (hf0 : ContMDiff (Model d) (Model d) 1 f0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g : M → M}, ContMDiff (Model d) (Model d) 1 g →
      A.Close 1 δ f0 g →
      ∀ (x : M) (j : ℕ), j ≤ 1 →
        ‖iteratedFDeriv ℝ j (Φ ∘ A.embed ∘ g ∘ A.retract) (A.embed x) -
          iteratedFDeriv ℝ j (Φ ∘ A.embed ∘ f0 ∘ A.retract) (A.embed x)‖ < η := by
  obtain ⟨ρ, K, hρ_pos, hK_comp, hK_sub, hball_sub⟩ := exists_compact_tubular_ball A
  have hΦ_d1 : ContinuousOn (fun y => ‖fderiv ℝ Φ y‖) K := by
    have hc : ContinuousOn (fderivWithin ℝ Φ A.neighborhood) A.neighborhood :=
      hΦ.continuousOn_fderivWithin A.openNeighborhood.uniqueDiffOn (by norm_num)
    have hc' : ContinuousOn (fderiv ℝ Φ) A.neighborhood :=
      hc.congr fun y hy => (fderivWithin_of_isOpen A.openNeighborhood hy).symm
    exact (hc'.mono hK_sub).norm
  have hΦ_d2 : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ 2 Φ A.neighborhood y‖) K := by
    have hc : ContinuousOn (iteratedFDerivWithin ℝ 2 Φ A.neighborhood) A.neighborhood :=
      hΦ.continuousOn_iteratedFDerivWithin (m := 2) le_rfl A.openNeighborhood.uniqueDiffOn
    exact (hc.mono hK_sub).norm
  have hnorm_d2_le : ∀ y ∈ A.neighborhood,
      ‖fderiv ℝ (fderiv ℝ Φ) y‖ ≤ ‖iteratedFDerivWithin ℝ 2 Φ A.neighborhood y‖ := by
    intro y hy
    rw [iteratedFDerivWithin_of_isOpen 2 A.openNeighborhood hy]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
    have heq : fderiv ℝ (fderiv ℝ Φ) y v w = iteratedFDeriv ℝ 2 Φ y ![v, w] :=
      (iteratedFDeriv_two_apply Φ y ![v, w]).symm
    rw [heq]
    calc ‖iteratedFDeriv ℝ 2 Φ y ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 Φ y‖ * ∏ i : Fin 2, ‖(![v, w] : Fin 2 → Space e) i‖ :=
          (iteratedFDeriv ℝ 2 Φ y).le_opNorm ![v, w]
      _ = ‖iteratedFDeriv ℝ 2 Φ y‖ * ‖v‖ * ‖w‖ := by
          simp [Fin.prod_univ_two, mul_assoc]
  have hK_ne : K.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty M›
    exact ⟨A.embed x0, hball_sub x0 (mem_closedBall_self hρ_pos.le)⟩
  obtain ⟨y1, _, hy1⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_d1
  obtain ⟨y2, _, hy2⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_d2
  let M1 : ℝ := ‖fderiv ℝ Φ y1‖
  let M2 : ℝ := ‖iteratedFDerivWithin ℝ 2 Φ A.neighborhood y2‖
  have hM1_nn : 0 ≤ M1 := ContinuousLinearMap.opNorm_nonneg _
  have hM2_nn : 0 ≤ M2 := norm_nonneg _
  have hM1_le : ∀ y ∈ K, ‖fderiv ℝ Φ y‖ ≤ M1 := fun y hy => hy1 hy
  have hM2_le : ∀ y ∈ K, ‖fderiv ℝ (fderiv ℝ Φ) y‖ ≤ M2 :=
    fun y hy => (hnorm_d2_le y (hK_sub hy)).trans (hy2 hy)
  let hf0_amb := A.embed ∘ f0 ∘ A.retract
  have hf0_c1 : ContDiffOn ℝ 1 hf0_amb A.neighborhood := contDiffOn_embed_comp_retract A hf0
  have hf0_cont : Continuous (fun x : M => ‖fderiv ℝ hf0_amb (A.embed x)‖) := by
    have hc : ContinuousOn (fderivWithin ℝ hf0_amb A.neighborhood) A.neighborhood :=
      hf0_c1.continuousOn_fderivWithin A.openNeighborhood.uniqueDiffOn le_rfl
    have hc' : ContinuousOn (fderiv ℝ hf0_amb) A.neighborhood :=
      hc.congr fun y hy => (fderivWithin_of_isOpen A.openNeighborhood hy).symm
    exact (hc'.comp_continuous A.embedding.contMDiff.continuous fun x => A.imageInNeighborhood ⟨x, rfl⟩).norm
  obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf0_cont.continuousOn
  let Mf : ℝ := ‖fderiv ℝ hf0_amb (A.embed x0)‖
  have hMf_nn : 0 ≤ Mf := norm_nonneg _
  have hMf_le : ∀ x : M, ‖fderiv ℝ hf0_amb (A.embed x)‖ ≤ Mf := fun x => hx0 (mem_univ x)
  let denom : ℝ := M2 * (Mf + ρ) + M1 + 1
  have hden_pos : 0 < denom := by positivity
  let δ : ℝ := min ρ (η / denom)
  have hδ_pos : 0 < δ := lt_min hρ_pos (div_pos hη hden_pos)
  refine ⟨δ, hδ_pos, fun {g} hg hclose x j hj => ?_⟩
  let hg_amb := A.embed ∘ g ∘ A.retract
  have hg_c1 : ContDiffOn ℝ 1 hg_amb A.neighborhood := contDiffOn_embed_comp_retract A hg
  have hclose0 : ‖A.embed (g x) - A.embed (f0 x)‖ < δ := by
    have h0 := hclose x 0 (Nat.zero_le 1)
    rw [norm_iteratedFDeriv_zero_sub, norm_sub_rev] at h0
    simpa [A.leftInverse x] using h0
  have hclose1 : ‖fderiv ℝ hg_amb (A.embed x) - fderiv ℝ hf0_amb (A.embed x)‖ < δ := by
    have h1 := hclose x 1 le_rfl
    rw [norm_iteratedFDeriv_one_sub, norm_sub_rev] at h1
    exact h1
  have hgx_ball : A.embed (g x) ∈ closedBall (A.embed (f0 x)) ρ := by
    rw [mem_closedBall, dist_eq_norm]
    exact hclose0.le.trans (min_le_left _ _)
  have hΦ_lip0 : ‖Φ (A.embed (g x)) - Φ (A.embed (f0 x))‖ ≤ M1 * ‖A.embed (g x) - A.embed (f0 x)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => ?_)
      (fun y hy => hM1_le y (hball_sub (f0 x) hy)) (convex_closedBall _ _) (mem_closedBall_self hρ_pos.le) hgx_ball
    exact (hΦ.contDiffAt (A.openNeighborhood.mem_nhds (hK_sub (hball_sub (f0 x) hy)))).differentiableAt (by norm_num)
  have hΦ_lip1 : ‖fderiv ℝ Φ (A.embed (g x)) - fderiv ℝ Φ (A.embed (f0 x))‖ ≤
      M2 * ‖A.embed (g x) - A.embed (f0 x)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => ?_)
      (fun y hy => hM2_le y (hball_sub (f0 x) hy)) (convex_closedBall _ _) (mem_closedBall_self hρ_pos.le) hgx_ball
    have hd1 := (hΦ.contDiffAt (A.openNeighborhood.mem_nhds (hK_sub (hball_sub (f0 x) hy)))).fderiv_right (m := 1) (by norm_num)
    exact hd1.differentiableAt (by norm_num)
  have hδ_lt : denom * δ ≤ η := by
    calc denom * δ ≤ denom * (η / denom) := mul_le_mul_of_nonneg_left (min_le_right _ _) hden_pos.le
      _ = η := mul_div_cancel₀ η hden_pos.ne'
  interval_cases j
  · rw [norm_iteratedFDeriv_zero_sub]
    simp only [Function.comp_apply, A.leftInverse x]
    have h1 : M1 * ‖A.embed (g x) - A.embed (f0 x)‖ ≤ M1 * δ :=
      mul_le_mul_of_nonneg_left hclose0.le hM1_nn
    have h2 : M1 * δ < denom * δ := by
      apply mul_lt_mul_of_pos_right _ hδ_pos
      have : 0 ≤ M2 * (Mf + ρ) := by positivity
      linarith
    exact lt_of_le_of_lt (hΦ_lip0.trans h1) (lt_of_lt_of_le h2 hδ_lt)
  · rw [norm_iteratedFDeriv_one_sub]
    have hdg_at : DifferentiableAt ℝ hg_amb (A.embed x) :=
      (hg_c1.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨x, rfl⟩))).differentiableAt (by norm_num)
    have hdf_at : DifferentiableAt ℝ hf0_amb (A.embed x) :=
      (hf0_c1.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨x, rfl⟩))).differentiableAt (by norm_num)
    have hΦg_at : DifferentiableAt ℝ Φ (hg_amb (A.embed x)) :=
      (hΦ.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨g x, by simp [hg_amb, A.leftInverse x]⟩))).differentiableAt (by norm_num)
    have hΦf_at : DifferentiableAt ℝ Φ (hf0_amb (A.embed x)) :=
      (hΦ.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨f0 x, by simp [hf0_amb, A.leftInverse x]⟩))).differentiableAt (by norm_num)
    have hcomp_g : fderiv ℝ (Φ ∘ hg_amb) (A.embed x) = (fderiv ℝ Φ (A.embed (g x))).comp (fderiv ℝ hg_amb (A.embed x)) := by
      simpa [hg_amb, A.leftInverse x] using fderiv_comp (A.embed x) hΦg_at hdg_at
    have hcomp_f : fderiv ℝ (Φ ∘ hf0_amb) (A.embed x) = (fderiv ℝ Φ (A.embed (f0 x))).comp (fderiv ℝ hf0_amb (A.embed x)) := by
      simpa [hf0_amb, A.leftInverse x] using fderiv_comp (A.embed x) hΦf_at hdf_at
    change ‖fderiv ℝ (Φ ∘ hg_amb) (A.embed x) - fderiv ℝ (Φ ∘ hf0_amb) (A.embed x)‖ < η
    rw [hcomp_g, hcomp_f]
    have hsplit : (fderiv ℝ Φ (A.embed (g x))).comp (fderiv ℝ hg_amb (A.embed x)) -
        (fderiv ℝ Φ (A.embed (f0 x))).comp (fderiv ℝ hf0_amb (A.embed x)) =
        (fderiv ℝ Φ (A.embed (g x)) - fderiv ℝ Φ (A.embed (f0 x))).comp (fderiv ℝ hg_amb (A.embed x)) +
        (fderiv ℝ Φ (A.embed (f0 x))).comp (fderiv ℝ hg_amb (A.embed x) - fderiv ℝ hf0_amb (A.embed x)) := by
      ext v; simp [sub_eq_add_neg]
    rw [hsplit]
    have hng_le : ‖fderiv ℝ hg_amb (A.embed x)‖ ≤ Mf + ρ := by
      have htr := norm_le_norm_add_norm_sub' (fderiv ℝ hg_amb (A.embed x)) (fderiv ℝ hf0_amb (A.embed x))
      linarith [hMf_le x, hclose1, min_le_left ρ (η / denom)]
    have hterm1 : ‖(fderiv ℝ Φ (A.embed (g x)) - fderiv ℝ Φ (A.embed (f0 x))).comp (fderiv ℝ hg_amb (A.embed x))‖ ≤
        M2 * (Mf + ρ) * δ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖fderiv ℝ Φ (A.embed (g x)) - fderiv ℝ Φ (A.embed (f0 x))‖ ≤ M2 * δ :=
        hΦ_lip1.trans (mul_le_mul_of_nonneg_left hclose0.le hM2_nn)
      have h2 : M2 * δ * (Mf + ρ) = M2 * (Mf + ρ) * δ := by ring
      rw [← h2]
      exact mul_le_mul h1 hng_le (norm_nonneg _) (mul_nonneg hM2_nn hδ_pos.le)
    have hterm2 : ‖(fderiv ℝ Φ (A.embed (f0 x))).comp (fderiv ℝ hg_amb (A.embed x) - fderiv ℝ hf0_amb (A.embed x))‖ ≤
        M1 * δ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖fderiv ℝ Φ (A.embed (f0 x))‖ ≤ M1 := hM1_le _ (hball_sub (f0 x) (mem_closedBall_self hρ_pos.le))
      exact mul_le_mul h1 hclose1.le (norm_nonneg _) hM1_nn
    have hsum : (M2 * (Mf + ρ) + M1) * δ < denom * δ := by
      apply mul_lt_mul_of_pos_right _ hδ_pos
      simp only [denom]; linarith
    exact lt_of_le_of_lt ((norm_add_le _ _).trans (by linarith [hterm1, hterm2])) (lt_of_lt_of_le hsum hδ_lt)

/-- Any `C^r` self-map of `M` sufficiently `C^1`-close to `id` is a `C^r` diffeomorphism. -/
lemma close_to_id_is_diffeo (A : AmbientModel d e M) {r : ℕ∞} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u : M → M}, ContMDiff (Model d) (Model d) r u →
      A.Close 1 δ id u →
      ∃ (e_u : Diffeomorphism d M r), (e_u.equiv : M → M) = u := by
  obtain ⟨χ, W, hχ, hW_open, hW_cov, hW_sub, hχ1, hχ_comp, hχ_tsupp⟩ := exists_ambient_cutoff A
  obtain ⟨C1, hC1_nn, hC1_bd⟩ := ambExt_diff_bound A hχ hχ_comp hχ_tsupp 1
  -- Connected components of M are open (M is modeled on EuclideanSpace)
  have hcc_open : ∀ x : M, IsOpen (connectedComponent x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hsub : connectedComponent y = connectedComponent x := (connectedComponent_eq hy).symm
    rw [← hsub]
    let e_y := chartAt (Space d) y
    obtain ⟨ρy, hρy_pos, hρy_sub⟩ := Metric.isOpen_iff.mp e_y.open_target (e_y y) (e_y.map_source (mem_chart_source _ y))
    let V := e_y.source ∩ e_y ⁻¹' ball (e_y y) ρy
    have hV_open : IsOpen V := e_y.continuousOn_toFun.isOpen_inter_preimage e_y.open_source isOpen_ball
    have hyV : y ∈ V := ⟨mem_chart_source _ y, mem_ball_self hρy_pos⟩
    have hV_eq : V = e_y.symm '' ball (e_y y) ρy := by
      ext z; constructor
      · rintro ⟨hzs, hzb⟩
        exact ⟨e_y z, hzb, e_y.left_inv hzs⟩
      · rintro ⟨w, hwb, rfl⟩
        have hwt : w ∈ e_y.target := hρy_sub hwb
        exact ⟨e_y.map_target hwt, by simpa [e_y.right_inv hwt] using hwb⟩
    have hV_conn : IsConnected V := by
      rw [hV_eq]
      exact (convex_ball (e_y y) ρy).isPreconnected.image _
        (e_y.continuousOn_invFun.mono hρy_sub) |> fun hp => ⟨⟨y, hV_eq ▸ hyV⟩, hp⟩
    exact mem_of_superset (hV_open.mem_nhds hyV) (hV_conn.subset_connectedComponent hyV)
  -- For each x, get an ambient ball inside connectedComponent x
  have hcc_rad : ∀ x : M, ∃ ρx : ℝ, 0 < ρx ∧ ∀ y : M, ‖A.embed y - A.embed x‖ < ρx → y ∈ connectedComponent x := by
    intro x
    obtain ⟨U, hU_open, hU_eq⟩ := A.embedding.isEmbedding.isOpen_iff.mp (hcc_open x)
    have hxU : A.embed x ∈ U := by
      have : x ∈ A.embed ⁻¹' U := by rw [hU_eq]; exact mem_connectedComponent
      exact this
    obtain ⟨ρx, hρx_pos, hρx_sub⟩ := Metric.isOpen_iff.mp hU_open (A.embed x) hxU
    refine ⟨ρx, hρx_pos, fun y hy => ?_⟩
    have : A.embed y ∈ U := hρx_sub (by simpa [mem_ball, dist_eq_norm] using hy)
    have : y ∈ A.embed ⁻¹' U := this
    rwa [hU_eq] at this
  choose ρc hρc_pos hρc_mem using hcc_rad
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : M => connectedComponent x) hcc_open
    (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty M›
    obtain ⟨z, hzS, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ x0))
    exact ⟨z, hzS⟩
  let ρ_comp : ℝ := S.inf' hS_ne ρc
  have hρ_comp_pos : 0 < ρ_comp := (Finset.lt_inf'_iff hS_ne).mpr fun z _ => hρc_pos z
  let δ : ℝ := min (min (1 / 2) (1 / (2 * (C1 + 1)))) ρ_comp
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) hρ_comp_pos
  have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hC1δ : C1 * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (C1 + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : C1 * (1 / (2 * (C1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hC1_nn).trans h2
  have hδ_comp : δ ≤ ρ_comp := min_le_right _ _
  refine ⟨δ, hδ_pos, fun {u} hu hclose => ?_⟩
  -- Step 1: Global injectivity via MVT on H = ambExt id - ambExt u
  have hinj : Function.Injective u := by
    intro x y hxy
    have hH_smooth : ContDiff ℝ 1 (fun z => ambExt A χ id z - ambExt A χ u z) :=
      (ambExt_contDiff A hχ hχ_tsupp (contMDiff_id.of_le (WithTop.coe_le_coe.mpr le_top))).sub
        ((ambExt_contDiff A hχ hχ_tsupp hu).of_le (WithTop.coe_le_coe.mpr (le_trans (by norm_num) hr)))
    have hH_bd : ∀ z : Space e, ‖fderiv ℝ (fun w => ambExt A χ id w - ambExt A χ u w) z‖ ≤ 1 / 2 := by
      intro z
      have h1 := hC1_bd (r := r) (le_trans (by norm_num) hr) hu (contMDiff_id.of_le (WithTop.coe_le_coe.mpr le_top))
        hδ_pos.le (fun w i hi => (hclose w i hi).le) z
      rw [norm_iteratedFDeriv_one_eq] at h1
      exact h1.trans hC1δ
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH_smooth.differentiable (by norm_num) z)
      (fun z _ => hH_bd z) convex_univ (mem_univ (A.embed y)) (mem_univ (A.embed x))
    have hvalx : ambExt A χ id (A.embed x) - ambExt A χ u (A.embed x) = A.embed x - A.embed (u x) := by
      simp [ambExt, hχ1 _ (hW_cov ⟨x, rfl⟩), A.leftInverse x]
    have hvaly : ambExt A χ id (A.embed y) - ambExt A χ u (A.embed y) = A.embed y - A.embed (u y) := by
      simp [ambExt, hχ1 _ (hW_cov ⟨y, rfl⟩), A.leftInverse y]
    rw [hvalx, hvaly, hxy, sub_sub_sub_cancel_right] at hmvt
    have hnorm0 : ‖A.embed x - A.embed y‖ = 0 := by linarith [norm_nonneg (A.embed x - A.embed y)]
    exact A.embedding.isEmbedding.injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  -- Step 2: Local C^r inverse in charts at every x ∈ M (pure Euclidean fderiv)
  have hloc : ∀ x : M, ∃ (V : Set M) (inv_loc : M → M),
      IsOpen V ∧ u x ∈ V ∧ V ⊆ Set.range u ∧
      ContMDiffAt (Model d) (Model d) r inv_loc (u x) ∧
      ∀ z ∈ V, u (inv_loc z) = z := by
    intro x
    have hr_ne : (r : WithTop ℕ∞) ≠ 0 := by
      have h1 : (1 : ℕ∞) ≤ r := le_trans (by norm_num) hr
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (WithTop.coe_le_coe.mpr h1))
    let ex := chartAt (Space d) x
    let eux := chartAt (Space d) (u x)
    let u_loc : Space d → Space d := writtenInExtChartAt (Model d) (Model d) x u
    have hu_loc_cd : ContDiffAt ℝ r u_loc (ex x) := by
      have h1 := (contMDiffAt_iff.mp (hu.contMDiffAt (x := x))).2
      simpa [u_loc, extChartAt, ex, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h1
    have hu_loc_diff : DifferentiableAt ℝ u_loc (ex x) := hu_loc_cd.differentiableAt hr_ne
    -- Euclidean chart representatives of A.embed and A.retract
    let E_x : Space d → Space e := A.embed ∘ ex.symm
    let R_x : Space e → Space d := ex ∘ A.retract
    let E_ux : Space d → Space e := A.embed ∘ eux.symm
    have hEx_val : E_x (ex x) = A.embed x := by
      simp [E_x, ex.left_inv (mem_chart_source _ x)]
    have hEux_val : E_ux (eux (u x)) = A.embed (u x) := by
      simp [E_ux, eux.left_inv (mem_chart_source _ (u x))]
    have hu_loc_val : u_loc (ex x) = eux (u x) := by
      simp [u_loc, writtenInExtChartAt, extChartAt, ex, eux, ex.left_inv (mem_chart_source _ x)]
    have hEx_diff : DifferentiableAt ℝ E_x (ex x) := by
      have h1 : ContMDiffAt (Model d) (Model d) ∞ (ex.symm : Space d → M) (ex x) :=
        (contMDiffOn_chart_symm (I := Model d) (x := x)).contMDiffAt
          (ex.open_target.mem_nhds (ex.map_source (mem_chart_source _ x)))
      have h2 : ContMDiffAt (Model d) (Model e) ∞ E_x (ex x) := by
        have := A.embedding.contMDiff.contMDiffAt (x := ex.symm (ex x))
        exact this.comp (ex x) h1
      exact (contMDiffAt_iff_contDiffAt.mp h2).differentiableAt (by simp)
    have hEux_diff : DifferentiableAt ℝ E_ux (eux (u x)) := by
      have h1 : ContMDiffAt (Model d) (Model d) ∞ (eux.symm : Space d → M) (eux (u x)) :=
        (contMDiffOn_chart_symm (I := Model d) (x := u x)).contMDiffAt
          (eux.open_target.mem_nhds (eux.map_source (mem_chart_source _ (u x))))
      have h2 : ContMDiffAt (Model d) (Model e) ∞ E_ux (eux (u x)) := by
        have := A.embedding.contMDiff.contMDiffAt (x := eux.symm (eux (u x)))
        exact this.comp (eux (u x)) h1
      exact (contMDiffAt_iff_contDiffAt.mp h2).differentiableAt (by simp)
    have hRx_diff : DifferentiableAt ℝ R_x (A.embed x) := by
      have h1 : ContMDiffAt (Model e) (Model d) ∞ A.retract (A.embed x) :=
        A.smoothRetract.contMDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨x, rfl⟩))
      have h2 : ContMDiffAt (Model d) (Model d) ∞ (ex : M → Space d) (A.retract (A.embed x)) := by
        rw [A.leftInverse x]
        exact (contMDiffOn_chart (I := Model d) (x := x)).contMDiffAt
          (ex.open_source.mem_nhds (mem_chart_source _ x))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (A.embed x) h1)).differentiableAt (by simp)
    have hEx_inj : Function.Injective (fderiv ℝ E_x (ex x)) := by
      have hev : R_x ∘ E_x =ᶠ[𝓝 (ex x)] id := by
        filter_upwards [ex.open_target.mem_nhds (ex.map_source (mem_chart_source _ x))] with w hw
        change ex (A.retract (A.embed (ex.symm w))) = w
        rw [A.leftInverse, ex.right_inv hw]
      have hcomp : (fderiv ℝ R_x (A.embed x)).comp (fderiv ℝ E_x (ex x)) =
          ContinuousLinearMap.id ℝ (Space d) := by
        have h1 := fderiv_comp (ex x) (hEx_val.symm ▸ hRx_diff) hEx_diff
        rw [hEx_val] at h1
        rw [← h1, hev.fderiv_eq, fderiv_id]
      intro v1 v2 hv
      have h1 := congrArg (fun L => L v1) hcomp
      have h2 := congrArg (fun L => L v2) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    have hhu_diff : DifferentiableAt ℝ (A.embed ∘ u ∘ A.retract) (A.embed x) :=
      ((contDiffOn_embed_comp_retract A hu).contDiffAt
        (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨x, rfl⟩))).differentiableAt hr_ne
    have hhid_diff : DifferentiableAt ℝ (A.embed ∘ id ∘ A.retract) (A.embed x) :=
      ((contDiffOn_embed_comp_retract A (r := ⊤) contMDiff_id).contDiffAt
        (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨x, rfl⟩))).differentiableAt (by simp)
    have hcomp_u : (fderiv ℝ E_ux (eux (u x))).comp (fderiv ℝ u_loc (ex x)) =
        (fderiv ℝ (A.embed ∘ u ∘ A.retract) (A.embed x)).comp (fderiv ℝ E_x (ex x)) := by
      have hU_open : IsOpen (ex.target ∩ ex.symm ⁻¹' (u ⁻¹' eux.source)) :=
        ex.continuousOn_invFun.isOpen_inter_preimage ex.open_target
          (eux.open_source.preimage hu.continuous)
      have hxU : ex x ∈ ex.target ∩ ex.symm ⁻¹' (u ⁻¹' eux.source) :=
        ⟨ex.map_source (mem_chart_source _ x), by
          change u (ex.symm (ex x)) ∈ eux.source
          rw [ex.left_inv (mem_chart_source _ x)]
          exact mem_chart_source _ (u x)⟩
      have hev : E_ux ∘ u_loc =ᶠ[𝓝 (ex x)] (A.embed ∘ u ∘ A.retract) ∘ E_x := by
        filter_upwards [hU_open.mem_nhds hxU] with w ⟨_, hwu⟩
        change A.embed (eux.symm (eux (u (ex.symm w)))) = A.embed (u (A.retract (A.embed (ex.symm w))))
        rw [eux.left_inv hwu, A.leftInverse]
      have h1 := fderiv_comp (ex x) (hu_loc_val.symm ▸ hEux_diff) hu_loc_diff
      have h2 := fderiv_comp (ex x) (hEx_val.symm ▸ hhu_diff) hEx_diff
      rw [hu_loc_val] at h1
      rw [hEx_val] at h2
      rw [← h1, ← h2, hev.fderiv_eq]
    have hcomp_id : fderiv ℝ E_x (ex x) =
        (fderiv ℝ (A.embed ∘ id ∘ A.retract) (A.embed x)).comp (fderiv ℝ E_x (ex x)) := by
      have heq : E_x = (A.embed ∘ id ∘ A.retract) ∘ E_x := by
        funext w
        change A.embed (ex.symm w) = A.embed (A.retract (A.embed (ex.symm w)))
        rw [A.leftInverse]
      have h2 := fderiv_comp (ex x) (hEx_val.symm ▸ hhid_diff) hEx_diff
      rw [hEx_val] at h2
      conv_lhs => rw [heq]
      exact h2
    have hdu_inj : Function.Injective (fderiv ℝ u_loc (ex x)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsub : fderiv ℝ E_x (ex x) v =
          (fderiv ℝ (A.embed ∘ id ∘ A.retract) (A.embed x) -
            fderiv ℝ (A.embed ∘ u ∘ A.retract) (A.embed x)) (fderiv ℝ E_x (ex x) v) := by
        have h1 := congrArg (fun L => L v) hcomp_u
        have h2 := congrArg (fun L => L v) hcomp_id
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h1 h2
        rw [FunLike.coe_sub, Pi.sub_apply, ← h2, ← h1, sub_zero]
      have hbd : ‖fderiv ℝ E_x (ex x) v‖ ≤ (1 / 2) * ‖fderiv ℝ E_x (ex x) v‖ := by
        calc ‖fderiv ℝ E_x (ex x) v‖
            = ‖(fderiv ℝ (A.embed ∘ id ∘ A.retract) (A.embed x) -
                fderiv ℝ (A.embed ∘ u ∘ A.retract) (A.embed x)) (fderiv ℝ E_x (ex x) v)‖ := by rw [← hsub]
          _ ≤ ‖fderiv ℝ (A.embed ∘ id ∘ A.retract) (A.embed x) -
                fderiv ℝ (A.embed ∘ u ∘ A.retract) (A.embed x)‖ * ‖fderiv ℝ E_x (ex x) v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2) * ‖fderiv ℝ E_x (ex x) v‖ := by
              have hc1 := hclose x 1 le_rfl
              rw [norm_iteratedFDeriv_one_sub] at hc1
              exact mul_le_mul_of_nonneg_right (hc1.le.trans hδ_half) (norm_nonneg _)
      have h0 : fderiv ℝ E_x (ex x) v = 0 :=
        norm_eq_zero.mp (by linarith [norm_nonneg (fderiv ℝ E_x (ex x) v)])
      exact hEx_inj (h0.trans (map_zero _).symm)
    -- Convert to ContinuousLinearEquiv on Space d
    have hdu_bij : Function.Bijective (fderiv ℝ u_loc (ex x)) :=
      ⟨hdu_inj, LinearMap.injective_iff_surjective.mp hdu_inj⟩
    let L : Space d ≃L[ℝ] Space d :=
      (LinearEquiv.ofBijective (fderiv ℝ u_loc (ex x)).toLinearMap hdu_bij).toContinuousLinearEquiv
    have hu_loc_fderiv : HasFDerivAt u_loc (L : Space d →L[ℝ] Space d) (ex x) := by
      have heq : (L : Space d →L[ℝ] Space d) = fderiv ℝ u_loc (ex x) := by
        ext v; rfl
      rw [heq]
      exact hu_loc_diff.hasFDerivAt
    let ψ := hu_loc_cd.toOpenPartialHomeomorph u_loc hu_loc_fderiv hr_ne
    have hψ_src : ex x ∈ ψ.source := hu_loc_cd.mem_toOpenPartialHomeomorph_source hu_loc_fderiv hr_ne
    have hψ_tgt : eux (u x) ∈ ψ.target := by
      rw [← hu_loc_val]
      exact hu_loc_cd.image_mem_toOpenPartialHomeomorph_target hu_loc_fderiv hr_ne
    have hψ_symm_val : ψ.symm (eux (u x)) = ex x := by
      rw [← hu_loc_val]
      exact ψ.left_inv hψ_src
    have hψ_symm_cd : ContDiffAt ℝ r ψ.symm (eux (u x)) := by
      rw [← hu_loc_val]
      exact hu_loc_cd.to_localInverse hu_loc_fderiv hr_ne
    let U_src_loc : Set (Space d) :=
      ψ.source ∩ ex.target ∩ (ex.symm ⁻¹' (u ⁻¹' eux.source))
    have hU_src_open : IsOpen U_src_loc := by
      have h1 : IsOpen (ex.target ∩ ex.symm ⁻¹' (u ⁻¹' eux.source)) :=
        ex.continuousOn_invFun.isOpen_inter_preimage ex.open_target
          (eux.open_source.preimage hu.continuous)
      simpa [U_src_loc, inter_assoc] using ψ.open_source.inter h1
    have hU_src_mem : ex x ∈ U_src_loc :=
      ⟨⟨hψ_src, ex.map_source (mem_chart_source _ x)⟩, by
        change u (ex.symm (ex x)) ∈ eux.source
        rw [ex.left_inv (mem_chart_source _ x)]
        exact mem_chart_source _ (u x)⟩
    let T_loc : Set (Space d) := ψ.target ∩ eux.target ∩ ψ.symm ⁻¹' U_src_loc
    have hT_open : IsOpen T_loc := by
      have h1 : IsOpen (ψ.target ∩ ψ.symm ⁻¹' U_src_loc) :=
        ψ.continuousOn_invFun.isOpen_inter_preimage ψ.open_target hU_src_open
      have heq : T_loc = (ψ.target ∩ ψ.symm ⁻¹' U_src_loc) ∩ eux.target := by
        ext w; simp [T_loc]; tauto
      rw [heq]
      exact h1.inter eux.open_target
    have hT_mem : eux (u x) ∈ T_loc :=
      ⟨⟨hψ_tgt, eux.map_source (mem_chart_source _ (u x))⟩, by
        simpa [hψ_symm_val] using hU_src_mem⟩
    let V : Set M := eux.source ∩ eux ⁻¹' T_loc
    have hV_open : IsOpen V := eux.continuousOn_toFun.isOpen_inter_preimage eux.open_source hT_open
    have huxV : u x ∈ V := ⟨mem_chart_source _ (u x), hT_mem⟩
    let inv_loc : M → M := fun z => ex.symm (ψ.symm (eux z))
    have hinv_eq : ∀ z ∈ V, u (inv_loc z) = z := by
      intro z ⟨hz_src, hz_T⟩
      have hw_tgt : eux z ∈ ψ.target := hz_T.1.1
      have hy_src : ψ.symm (eux z) ∈ U_src_loc := hz_T.2
      have h_in_eux : u (ex.symm (ψ.symm (eux z))) ∈ eux.source := hy_src.2
      have heq_eux : eux (u (inv_loc z)) = eux z := by
        have h1 : eux (u (ex.symm (ψ.symm (eux z)))) = u_loc (ψ.symm (eux z)) := by
          simp [u_loc, writtenInExtChartAt, extChartAt, ex, eux]
        have h2 : u_loc (ψ.symm (eux z)) = ψ (ψ.symm (eux z)) := rfl
        rw [h1, h2, ψ.right_inv hw_tgt]
      have := congrArg eux.symm heq_eux
      rwa [eux.left_inv h_in_eux, eux.left_inv hz_src] at this
    have hinv_cd : ContMDiffAt (Model d) (Model d) r inv_loc (u x) := by
      have h1 : ContMDiffAt (Model d) (Model d) r (eux : M → Space d) (u x) :=
        (contMDiffOn_chart (I := Model d) (x := u x)).contMDiffAt
          (eux.open_source.mem_nhds (mem_chart_source _ (u x))) |>.of_le (WithTop.coe_le_coe.mpr le_top)
      have h2 : ContMDiffAt (Model d) (Model d) r ψ.symm (eux (u x)) :=
        contMDiffAt_iff_contDiffAt.mpr hψ_symm_cd
      have h3 : ContMDiffAt (Model d) (Model d) r (ex.symm : Space d → M) (ψ.symm (eux (u x))) := by
        rw [hψ_symm_val]
        exact ((contMDiffOn_chart_symm (I := Model d) (x := x)).contMDiffAt
          (ex.open_target.mem_nhds (ex.map_source (mem_chart_source _ x)))).of_le
          (WithTop.coe_le_coe.mpr le_top)
      exact h3.comp (u x) (h2.comp (u x) h1)
    exact ⟨V, inv_loc, hV_open, huxV, fun z hz => ⟨inv_loc z, hinv_eq z hz⟩, hinv_cd, hinv_eq⟩
  -- Step 3: Surjectivity from open + closed range hitting every connected component
  have hrange_open : IsOpen (Set.range u) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨V, _, hVo, huxV, hVsub, _, _⟩ := hloc x
    exact mem_of_superset (hVo.mem_nhds huxV) hVsub
  have hrange_closed : IsClosed (Set.range u) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hu.continuous).isClosed
  have hsurj : Function.Surjective u := by
    rw [← Set.range_eq_univ, Set.eq_univ_iff_forall]
    intro y
    obtain ⟨z, hzS, hyz⟩ := mem_iUnion₂.mp (hS_cov (mem_univ y))
    have huz_cc : u z ∈ connectedComponent z := by
      apply hρc_mem z
      have h0 := hclose z 0 (Nat.zero_le 1)
      rw [norm_iteratedFDeriv_zero_sub, norm_sub_rev] at h0
      simp only [Function.comp_apply, id_eq, A.leftInverse z] at h0
      exact lt_of_lt_of_le h0 (hδ_comp.trans (Finset.inf'_le ρc hzS))
    have hsub : connectedComponent z ⊆ Set.range u := by
      have hconn : IsPreconnected (connectedComponent z) := isPreconnected_connectedComponent
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨w, hw_cc, hw_n⟩ := hnot
      have h1 : (connectedComponent z ∩ Set.range u).Nonempty := ⟨u z, huz_cc, ⟨z, rfl⟩⟩
      have h2 : (connectedComponent z ∩ (Set.range u)ᶜ).Nonempty := ⟨w, hw_cc, hw_n⟩
      have hdisj := hconn (Set.range u) (Set.range u)ᶜ hrange_open hrange_closed.isOpen_compl
        (fun a _ => by simp) h1 h2
      obtain ⟨a, _, ha1, ha2⟩ := hdisj
      exact ha2 ha1
    exact hsub hyz
  -- Step 4: Assemble Diffeomorphism d M r
  let eq_u : M ≃ M := Equiv.ofBijective u ⟨hinj, hsurj⟩
  have hinv_smooth : ContMDiff (Model d) (Model d) r eq_u.symm := by
    intro y
    let x := eq_u.symm y
    have hux : u x = y := eq_u.apply_symm_apply y
    obtain ⟨V, inv_loc, hVo, huxV, _, hinv_cd, hinv_eq⟩ := hloc x
    rw [hux] at huxV hinv_cd
    have hev : (eq_u.symm : M → M) =ᶠ[𝓝 y] inv_loc := by
      filter_upwards [hVo.mem_nhds huxV] with z hz
      exact hinj ((eq_u.apply_symm_apply z).trans (hinv_eq z hz).symm)
    exact hinv_cd.congr_of_eventuallyEq hev
  exact ⟨⟨eq_u, hu, hinv_smooth⟩, rfl⟩

/-- C^1-openness of `Diffeomorphism d M r` around any `f : Diffeomorphism d M r`. -/
lemma close_is_diffeomorphism (A : AmbientModel d e M) {r : ℕ∞} (hr : 2 ≤ r)
    (f : Diffeomorphism d M r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g : M → M}, ContMDiff (Model d) (Model d) r g →
      A.Close 1 δ f.equiv g →
      ∃ (e_g : Diffeomorphism d M r), (e_g.equiv : M → M) = g := by
  obtain ⟨δ_id, hδ_id_pos, hclose_id⟩ := close_to_id_is_diffeo A hr
  let Φ : Space e → Space e := A.embed ∘ f.equiv.symm ∘ A.retract
  have hΦ2 : ContDiffOn ℝ 2 Φ A.neighborhood :=
    (contDiffOn_embed_comp_retract A f.smoothInverse).of_le (WithTop.coe_le_coe.mpr hr)
  obtain ⟨δ, hδ_pos, hcomp⟩ := c1_comp_close_left A hΦ2
    (f.smooth.of_le (WithTop.coe_le_coe.mpr (le_trans (by norm_num) hr))) hδ_id_pos
  refine ⟨δ, hδ_pos, fun {g} hg hclose => ?_⟩
  let u : M → M := f.equiv.symm ∘ g
  have hu : ContMDiff (Model d) (Model d) r u := f.smoothInverse.comp hg
  have hu_close : A.Close 1 δ_id id u := by
    intro x j hj
    have h1 := hcomp (hg.of_le (WithTop.coe_le_coe.mpr (le_trans (by norm_num) hr))) hclose x j hj
    have hEq1 : Φ ∘ A.embed ∘ g ∘ A.retract = A.embed ∘ u ∘ A.retract := by
      funext y
      change A.embed (f.equiv.symm (A.retract (A.embed (g (A.retract y))))) = A.embed (f.equiv.symm (g (A.retract y)))
      rw [A.leftInverse]
    have hEq2 : Φ ∘ A.embed ∘ f.equiv ∘ A.retract = A.embed ∘ id ∘ A.retract := by
      funext y
      change A.embed (f.equiv.symm (A.retract (A.embed (f.equiv (A.retract y))))) = A.embed (A.retract y)
      rw [A.leftInverse, f.equiv.symm_apply_apply]
    rw [hEq1, hEq2, norm_sub_rev] at h1
    exact h1
  obtain ⟨e_u, he_u⟩ := hclose_id hu hu_close
  let e_g : Diffeomorphism d M r :=
    { equiv := e_u.equiv.trans f.equiv
      smooth := f.smooth.comp e_u.smooth
      smoothInverse := e_u.smoothInverse.comp f.smoothInverse }
  refine ⟨e_g, ?_⟩
  ext x
  simp [e_g, he_u, u]

end PieceB

/-! ### Piece C: Perturbing a periodic point to be non-degenerate -/

section PieceC

private lemma norm_compContinuousLinearMap_inr_le {e j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × Space e) (Space e)) :
    ‖L.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space e))‖ ≤ ‖L‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  calc ‖L fun i => ContinuousLinearMap.inr ℝ ℝ (Space e) (v i)‖
      ≤ ‖L‖ * ∏ i : Fin j, ‖ContinuousLinearMap.inr ℝ ℝ (Space e) (v i)‖ := L.le_opNorm _
    _ = ‖L‖ * ∏ i : Fin j, ‖v i‖ := by
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        change ‖((0 : ℝ), v i)‖ = ‖v i‖
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

private lemma exists_small_pos_nondeg {d : ℕ} (L : Space d →L[ℝ] Space d) {t0 : ℝ} (ht0 : 0 < t0) :
    ∃ t : ℝ, 0 < t ∧ t < t0 ∧
      Function.Injective ((1 + t) • L - ContinuousLinearMap.id ℝ (Space d)) := by
  let f : Space d →ₗ[ℝ] Space d := L.toLinearMap
  have hmonic : f.charpoly.Monic := f.charpoly_monic
  have hne0 : f.charpoly ≠ 0 := hmonic.ne_zero
  have hroot : ∀ (μ : ℝ) (v : Space d), v ≠ 0 → f v = μ • v → μ ∈ f.charpoly.roots := by
    intro μ v hv hfv
    rw [Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
    have hpow : ∀ n : ℕ, (f ^ n) v = (μ ^ n) • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hfv, smul_smul, mul_comm, ← pow_succ']
    have hpoly : ∀ p : Polynomial ℝ, (Polynomial.aeval f p) v = (p.eval μ) • v := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          LinearMap.smul_apply, hpow n, smul_smul]
    have h0 := hpoly f.charpoly
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_right hv
  let bad : Set ℝ := {t | (1 + t)⁻¹ ∈ f.charpoly.roots}
  have hbad_fin : bad.Finite := by
    have hfin_roots : ({μ : ℝ | μ ∈ f.charpoly.roots}).Finite := by
      have heq : ({μ : ℝ | μ ∈ f.charpoly.roots}) = (f.charpoly.roots.toFinset : Set ℝ) := by
        ext μ; simp
      rw [heq]
      exact Finset.finite_toSet _
    have hinj : Function.Injective (fun t : ℝ => (1 + t)⁻¹) :=
      inv_injective.comp (add_right_injective 1)
    exact hfin_roots.preimage hinj.injOn
  have hinf : (Set.Ioo (0 : ℝ) t0).Infinite := Set.Ioo_infinite ht0
  have hdiff_ne : ((Set.Ioo (0 : ℝ) t0) \ bad).Nonempty :=
    (hinf.sdiff hbad_fin).nonempty
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_nbad⟩ := hdiff_ne
  refine ⟨t, ht_pos, ht_lt, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have h1t : (1 + t) ≠ 0 := by linarith
  have hLv : f v = (1 + t)⁻¹ • v := by
    have hsub : (1 + t) • L v - v = 0 := by
      simpa using hv
    have heq : (1 + t) • L v = v := sub_eq_zero.mp hsub
    calc f v = L v := rfl
      _ = (1 + t)⁻¹ • ((1 + t) • L v) := by rw [smul_smul, inv_mul_cancel₀ h1t, one_smul]
      _ = (1 + t)⁻¹ • v := by rw [heq]
  exact ht_nbad (hroot (1 + t)⁻¹ v hv0 hLv)

variable {d e : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M]

/-- Perturb a diffeomorphism `q` arbitrarily closely in `C^k` so that a given periodic point `z`
becomes a non-degenerate periodic point of its minimal period `m`. -/
lemma perturb_periodic_nondeg (A : AmbientModel d e M) {r : ℕ∞} (hr : 2 ≤ r)
    (q : Diffeomorphism d M r) (z : M) (hz : z ∈ periodic q.equiv)
    (k : ℕ) (hk : (k : ℕ∞) ≤ r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (q' : Diffeomorphism d M r) (m : ℕ),
      A.Close k δ q.equiv q'.equiv ∧
      0 < m ∧ (q'.equiv^[m]) z = z ∧
      Function.Injective
        (fderiv ℝ (chartAt (Space d) z ∘ (q'.equiv^[m]) ∘ (chartAt (Space d) z).symm)
          (chartAt (Space d) z z) - ContinuousLinearMap.id ℝ (Space d)) := by
  classical
  -- Step 1: Minimal period m ≥ 1 and orbit avoidance neighborhood O
  let m : ℕ := Nat.find hz
  have hm_spec : 0 < m ∧ (q.equiv^[m]) z = z := Nat.find_spec hz
  have hm_pos : 0 < m := hm_spec.1
  have hm_per : (q.equiv^[m]) z = z := hm_spec.2
  have hm_min : ∀ i : ℕ, 0 < i → i < m → (q.equiv^[i]) z ≠ z := by
    intro i hi0 him heq
    exact Nat.find_min hz him ⟨hi0, heq⟩
  let ez := chartAt (Space d) z
  let c : Space d := ez z
  let orbSet : Set M := ⋃ i ∈ Finset.Ioo 0 m, {(q.equiv^[i]) z}
  have horb_closed : IsClosed orbSet :=
    isClosed_biUnion_finset fun _ _ => isClosed_singleton
  have hz_not_orb : z ∉ orbSet := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := mem_iUnion₂.mp hmem
    rw [Finset.mem_Ioo] at hi
    exact hm_min i hi.1 hi.2 (Set.mem_singleton_iff.mp heq).symm
  let U_loc : Set (Space d) := ez.target ∩ ez.symm ⁻¹' orbSetᶜ
  have hU_loc_open : IsOpen U_loc :=
    ez.continuousOn_invFun.isOpen_inter_preimage ez.open_target horb_closed.isOpen_compl
  have hc_U : c ∈ U_loc :=
    ⟨ez.map_source (mem_chart_source _ z), by
      change ez.symm (ez z) ∈ orbSetᶜ
      rw [ez.left_inv (mem_chart_source _ z)]
      exact hz_not_orb⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_loc_open.mem_nhds hc_U)
  -- Step 2: Radial smooth bump vector field V_rad supported in closedBall c (ρ / 2)
  let b : ContDiffBump c := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let V_rad : Space d → Space d := fun w => b w • (w - c)
  have hb_cd : ContDiff ℝ ∞ (b : Space d → ℝ) := b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hV_cd : ContDiff ℝ ∞ V_rad := hb_cd.smul (contDiff_id.sub contDiff_const)
  let K_loc : Set (Space d) := closedBall c (ρ / 2)
  have hK_loc_sub_ρ : K_loc ⊆ closedBall c ρ :=
    closedBall_subset_closedBall (by linarith)
  have hK_loc_sub_tgt : K_loc ⊆ ez.target := fun w hw => (hρ_sub (hK_loc_sub_ρ hw)).1
  have hV_zero_out : ∀ w, w ∉ K_loc → V_rad w = 0 := by
    intro w hw
    have hbw : b w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      rwa [b.tsupport_eq]
    simp [V_rad, hbw]
  have hV_fderiv_zero_out : ∀ w, w ∉ K_loc → fderiv ℝ V_rad w = 0 := by
    intro w hw
    have hev : V_rad =ᶠ[𝓝 w] fun _ => (0 : Space d) := by
      filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hw] with u hu
      exact hV_zero_out u hu
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (0 : Space d) w).fderiv
  have hK_loc_comp : IsCompact K_loc := isCompact_closedBall c (ρ / 2)
  have hK_loc_ne : K_loc.Nonempty := ⟨c, mem_closedBall_self (by positivity)⟩
  obtain ⟨w_max, _, hw_max⟩ :=
    hK_loc_comp.exists_isMaxOn hK_loc_ne (hV_cd.continuous_fderiv (by simp)).norm.continuousOn
  let M_V : ℝ := ‖fderiv ℝ V_rad w_max‖
  have hM_V_nn : 0 ≤ M_V := ContinuousLinearMap.opNorm_nonneg _
  have hV_bd : ∀ w : Space d, ‖fderiv ℝ V_rad w‖ ≤ M_V := by
    intro w
    by_cases hw : w ∈ K_loc
    · exact hw_max hw
    · rw [hV_fderiv_zero_out w hw, norm_zero]
      exact hM_V_nn
  let t_max : ℝ := 1 / (2 * (M_V + 1))
  have ht_max_pos : 0 < t_max := by positivity
  -- Step 3: Family of Euclidean diffeomorphisms ψ_t(w) = w + t • V_rad w for |t| < t_max
  let Ψ : ℝ × Space d → Space d := fun p => p.2 + p.1 • V_rad p.2
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    contDiff_snd.add (contDiff_fst.smul (hV_cd.comp contDiff_snd))
  have hΨ_half : ∀ t : ℝ, |t| < t_max → ∀ w : Space d,
      ‖fderiv ℝ (fun u => t • V_rad u) w‖ ≤ 1 / 2 := by
    intro t ht w
    have hfd : fderiv ℝ (fun u => t • V_rad u) w = t • fderiv ℝ V_rad w :=
      fderiv_const_smul (hV_cd.differentiable (by simp) w) t
    rw [hfd, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖fderiv ℝ V_rad w‖
        ≤ t_max * M_V := mul_le_mul ht.le (hV_bd w) (norm_nonneg _) ht_max_pos.le
      _ ≤ 1 / 2 := by
          simp only [t_max, one_div]
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
  have hΨ_lip : ∀ t : ℝ, |t| < t_max → ∀ u v : Space d,
      ‖t • V_rad u - t • V_rad v‖ ≤ (1 / 2) * ‖u - v‖ := by
    intro t ht u v
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hV_cd.differentiable (by simp) w).const_smul t)
      (fun w _ => hΨ_half t ht w) convex_univ (mem_univ v) (mem_univ u)
  have hψ_equiv : ∀ t : ℝ, |t| < t_max →
      ∃ e : Space d ≃ Space d, (e : Space d → Space d) = (fun w => Ψ (t, w)) ∧
        ContDiff ℝ ∞ (e.symm : Space d → Space d) ∧
        (∀ w, w ∉ K_loc → e w = w) ∧ (∀ w, w ∈ K_loc → e w ∈ K_loc) ∧
        (∀ w, w ∉ K_loc → e.symm w = w) ∧ (∀ w, w ∈ K_loc → e.symm w ∈ K_loc) := by
    intro t ht
    let ψt : Space d → Space d := fun w => Ψ (t, w)
    have hψt_cd : ContDiff ℝ ∞ ψt := hΨ_cd.comp (contDiff_const.prodMk contDiff_id)
    have hinj : Function.Injective ψt := by
      intro u v huv
      have hsub : u - v = -(t • V_rad u - t • V_rad v) := by
        have : u + t • V_rad u = v + t • V_rad v := huv
        calc u - v = (u + t • V_rad u) - (v + t • V_rad v) - (t • V_rad u - t • V_rad v) := by abel
          _ = -(t • V_rad u - t • V_rad v) := by rw [this, sub_self, zero_sub]
      have hnorm : ‖u - v‖ ≤ (1 / 2) * ‖u - v‖ := by
        calc ‖u - v‖ = ‖t • V_rad u - t • V_rad v‖ := by rw [hsub, norm_neg]
          _ ≤ (1 / 2) * ‖u - v‖ := hΨ_lip t ht u v
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u - v)]))
    have hsurj : Function.Surjective ψt := by
      intro y
      let T : Space d → Space d := fun u => y - t • V_rad u
      have hT_con : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
        refine ⟨NNReal.coe_lt_coe.mp (by change (1 / 2 : ℝ) < 1; norm_num),
          LipschitzWith.of_dist_le_mul fun u v => ?_⟩
        simp only [T, dist_eq_norm, sub_sub_sub_cancel_left]
        change ‖t • V_rad v - t • V_rad u‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
        rw [norm_sub_rev u v]
        exact hΨ_lip t ht v u
      obtain ⟨u, hu_fix, _, _⟩ := hT_con.exists_fixedPoint y (edist_ne_top _ _)
      refine ⟨u, ?_⟩
      change u + t • V_rad u = y
      have : y - t • V_rad u = u := hu_fix
      calc u + t • V_rad u = (y - t • V_rad u) + t • V_rad u := by rw [this]
        _ = y := sub_add_cancel y _
    let e : Space d ≃ Space d := Equiv.ofBijective ψt ⟨hinj, hsurj⟩
    have he_out : ∀ w, w ∉ K_loc → e w = w := by
      intro w hw
      change w + t • V_rad w = w
      rw [hV_zero_out w hw, smul_zero, add_zero]
    have he_in : ∀ w, w ∈ K_loc → e w ∈ K_loc := by
      intro w hw
      by_contra hnot
      have h1 : e (e w) = e w := he_out (e w) hnot
      have h2 : e w = w := e.injective h1
      exact hnot (h2.symm ▸ hw)
    have hsymm_out : ∀ w, w ∉ K_loc → e.symm w = w := by
      intro w hw
      exact e.injective ((e.apply_symm_apply w).trans (he_out w hw).symm)
    have hsymm_in : ∀ w, w ∈ K_loc → e.symm w ∈ K_loc := by
      intro w hw
      by_contra hnot
      have h1 : e (e.symm w) = e.symm w := he_out (e.symm w) hnot
      rw [e.apply_symm_apply] at h1
      exact hnot (h1 ▸ hw)
    have hsymm_cd : ContDiff ℝ ∞ (e.symm : Space d → Space d) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      let w := e.symm y
      have hwy : ψt w = y := e.apply_symm_apply y
      have hfd_inj : Function.Injective (fderiv ℝ ψt w) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hfd_eq : fderiv ℝ ψt w =
            ContinuousLinearMap.id ℝ (Space d) + fderiv ℝ (fun u => t • V_rad u) w :=
          ((hasFDerivAt_id w).add ((hV_cd.differentiable (by simp) w).const_smul t).hasFDerivAt).fderiv
        have hv' : v = -(fderiv ℝ (fun u => t • V_rad u) w v) := by
          have : v + fderiv ℝ (fun u => t • V_rad u) w v = 0 := by
            simpa [hfd_eq] using hv
          exact eq_neg_of_add_eq_zero_left this
        have hbd : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
          calc ‖v‖ = ‖fderiv ℝ (fun u => t • V_rad u) w v‖ := by
                conv_lhs => rw [hv']
                rw [norm_neg]
            _ ≤ ‖fderiv ℝ (fun u => t • V_rad u) w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right (hΨ_half t ht w) (norm_nonneg _)
        exact norm_eq_zero.mp (by linarith [norm_nonneg v])
      have hfd_bij : Function.Bijective (fderiv ℝ ψt w) :=
        ⟨hfd_inj, LinearMap.injective_iff_surjective.mp hfd_inj⟩
      let L : Space d ≃L[ℝ] Space d :=
        (LinearEquiv.ofBijective (fderiv ℝ ψt w).toLinearMap hfd_bij).toContinuousLinearEquiv
      have hhas : HasFDerivAt ψt (L : Space d →L[ℝ] Space d) w := by
        have heq : (L : Space d →L[ℝ] Space d) = fderiv ℝ ψt w := by ext v; rfl
        rw [heq]
        exact (hψt_cd.differentiable (by simp) w).hasFDerivAt
      have hne0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      let loc := hψt_cd.contDiffAt.toOpenPartialHomeomorph ψt hhas hne0
      have hloc_tgt : y ∈ loc.target := by
        rw [← hwy]
        exact hψt_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hhas hne0
      have hloc_cd : ContDiffAt ℝ ∞ loc.symm y := by
        rw [← hwy]
        exact hψt_cd.contDiffAt.to_localInverse hhas hne0
      have hev : (e.symm : Space d → Space d) =ᶠ[𝓝 y] loc.symm := by
        filter_upwards [loc.open_target.mem_nhds hloc_tgt] with u hu
        exact hinj ((e.apply_symm_apply u).trans (loc.right_inv hu).symm)
      exact hloc_cd.congr_of_eventuallyEq hev
    exact ⟨e, rfl, hsymm_cd, he_out, he_in, hsymm_out, hsymm_in⟩
  -- Step 4: Global manifold diffeomorphisms φ_t supported in K_M = ez.symm '' K_loc
  let K_M : Set M := ez.symm '' K_loc
  have hK_M_comp : IsCompact K_M :=
    hK_loc_comp.image_of_continuousOn (ez.continuousOn_invFun.mono hK_loc_sub_tgt)
  have hK_M_closed : IsClosed K_M := hK_M_comp.isClosed
  have hK_M_sub_src : K_M ⊆ ez.source := by
    rintro _ ⟨w, hw, rfl⟩
    exact ez.map_target (hK_loc_sub_tgt hw)
  have hK_M_disj_orb : Disjoint K_M orbSet := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ horb
    exact (hρ_sub (hK_loc_sub_ρ hw)).2 horb
  let φ_raw : ℝ → M → M := fun t x => if x ∈ ez.source then ez.symm (Ψ (t, ez x)) else x
  have hφ_raw_out : ∀ (t : ℝ) (x : M), x ∉ K_M → φ_raw t x = x := by
    intro t x hx
    by_cases hxs : x ∈ ez.source
    · have hex_out : ez x ∉ K_loc := by
        intro hmem
        exact hx ⟨ez x, hmem, ez.left_inv hxs⟩
      simp only [φ_raw, if_pos hxs, Ψ, hV_zero_out (ez x) hex_out, smul_zero, add_zero,
        ez.left_inv hxs]
    · simp only [φ_raw, if_neg hxs]
  have hφ_diffeo : ∀ t : ℝ, |t| < t_max →
      ∃ φ_d : Diffeomorphism d M r, (φ_d.equiv : M → M) = φ_raw t := by
    intro t ht
    obtain ⟨e, he_eq, he_symm_cd, he_out, he_in, hsymm_out, hsymm_in⟩ := hψ_equiv t ht
    have he_tgt : ∀ w ∈ ez.target, e w ∈ ez.target := by
      intro w hw
      by_cases hk : w ∈ K_loc
      · exact hK_loc_sub_tgt (he_in w hk)
      · rw [he_out w hk]; exact hw
    have hsymm_tgt : ∀ w ∈ ez.target, e.symm w ∈ ez.target := by
      intro w hw
      by_cases hk : w ∈ K_loc
      · exact hK_loc_sub_tgt (hsymm_in w hk)
      · rw [hsymm_out w hk]; exact hw
    let invFun : M → M := fun x => if x ∈ ez.source then ez.symm (e.symm (ez x)) else x
    have hto_eq : ∀ x, φ_raw t x = if x ∈ ez.source then ez.symm (e (ez x)) else x := by
      intro x; simp [φ_raw, he_eq]
    have hleft : Function.LeftInverse invFun (φ_raw t) := by
      intro x
      rw [hto_eq]
      by_cases hxs : x ∈ ez.source
      · rw [if_pos hxs]
        have hew : e (ez x) ∈ ez.target := he_tgt (ez x) (ez.map_source hxs)
        simp only [invFun, if_pos (ez.map_target hew), ez.right_inv hew, e.symm_apply_apply,
          ez.left_inv hxs]
      · simp only [invFun, if_neg hxs]
    have hright : Function.RightInverse invFun (φ_raw t) := by
      intro x
      rw [hto_eq]
      by_cases hxs : x ∈ ez.source
      · simp only [invFun, if_pos hxs]
        have hew : e.symm (ez x) ∈ ez.target := hsymm_tgt (ez x) (ez.map_source hxs)
        rw [if_pos (ez.map_target hew), ez.right_inv hew, e.apply_symm_apply, ez.left_inv hxs]
      · simp only [invFun, if_neg hxs]
    let eq_φ : M ≃ M := ⟨φ_raw t, invFun, hleft, hright⟩
    have hφ_cd : ContMDiff (Model d) (Model d) r (φ_raw t) := by
      intro x
      by_cases hxs : x ∈ ez.source
      · have h1 : ContMDiffAt (Model d) (Model d) ∞ (ez : M → Space d) x :=
          (contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt (ez.open_source.mem_nhds hxs)
        have h2 : ContMDiffAt (Model d) (Model d) ∞ (fun w => Ψ (t, w)) (ez x) :=
          contMDiffAt_iff_contDiffAt.mpr
            ((hΨ_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
        have h3 : ContMDiffAt (Model d) (Model d) ∞ (ez.symm : Space d → M) (Ψ (t, ez x)) := by
          have hmem : Ψ (t, ez x) ∈ ez.target := by
            have he_val : Ψ (t, ez x) = e (ez x) := (congrFun he_eq (ez x)).symm
            rw [he_val]
            exact he_tgt (ez x) (ez.map_source hxs)
          exact (contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt
            (ez.open_target.mem_nhds hmem)
        have hcomp : ContMDiffAt (Model d) (Model d) r (fun y => ez.symm (Ψ (t, ez y))) x :=
          (h3.comp x (h2.comp x h1)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hev : φ_raw t =ᶠ[𝓝 x] fun y => ez.symm (Ψ (t, ez y)) := by
          filter_upwards [ez.open_source.mem_nhds hxs] with y hy
          simp [φ_raw, if_pos hy]
        exact hcomp.congr_of_eventuallyEq hev
      · have hx_out : x ∉ K_M := fun h => hxs (hK_M_sub_src h)
        have hev : φ_raw t =ᶠ[𝓝 x] id := by
          filter_upwards [hK_M_closed.isOpen_compl.mem_nhds hx_out] with y hy
          exact hφ_raw_out t y hy
        exact contMDiffAt_id.congr_of_eventuallyEq hev
    have hinv_cd : ContMDiff (Model d) (Model d) r invFun := by
      intro x
      by_cases hxs : x ∈ ez.source
      · have h1 : ContMDiffAt (Model d) (Model d) ∞ (ez : M → Space d) x :=
          (contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt (ez.open_source.mem_nhds hxs)
        have h2 : ContMDiffAt (Model d) (Model d) ∞ (e.symm : Space d → Space d) (ez x) :=
          contMDiffAt_iff_contDiffAt.mpr he_symm_cd.contDiffAt
        have h3 : ContMDiffAt (Model d) (Model d) ∞ (ez.symm : Space d → M) (e.symm (ez x)) :=
          (contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt
            (ez.open_target.mem_nhds (hsymm_tgt (ez x) (ez.map_source hxs)))
        have hcomp : ContMDiffAt (Model d) (Model d) r (fun y => ez.symm (e.symm (ez y))) x :=
          (h3.comp x (h2.comp x h1)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hev : invFun =ᶠ[𝓝 x] fun y => ez.symm (e.symm (ez y)) := by
          filter_upwards [ez.open_source.mem_nhds hxs] with y hy
          simp [invFun, if_pos hy]
        exact hcomp.congr_of_eventuallyEq hev
      · have hx_out : x ∉ K_M := fun h => hxs (hK_M_sub_src h)
        have hev : invFun =ᶠ[𝓝 x] id := by
          filter_upwards [hK_M_closed.isOpen_compl.mem_nhds hx_out] with y hy
          by_cases hys : y ∈ ez.source
          · have hey_out : ez y ∉ K_loc := fun hm => hy ⟨ez y, hm, ez.left_inv hys⟩
            simp only [invFun, if_pos hys, hsymm_out (ez y) hey_out, ez.left_inv hys, id_eq]
          · simp only [invFun, if_neg hys, id_eq]
        exact contMDiffAt_id.congr_of_eventuallyEq hev
    exact ⟨⟨eq_φ, hφ_cd, hinv_cd⟩, rfl⟩
  -- Step 5: Joint C^r smoothness of H(t, y) = A.embed (q (φ_raw t (A.retract y))) on (-t_max, t_max) × A.neighborhood
  let Ω : Set (ℝ × Space e) := Set.Ioo (-t_max) t_max ×ˢ A.neighborhood
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod A.openNeighborhood
  let H : ℝ × Space e → Space e := fun p => A.embed (q.equiv (φ_raw p.1 (A.retract p.2)))
  have hH_cd : ContDiffOn ℝ r H Ω := by
    intro ⟨t, y⟩ ⟨ht_mem, hy_mem⟩
    have ht_abs : |t| < t_max := abs_lt.mpr ht_mem
    obtain ⟨e_loc, he_eq, _, he_out, he_in, _, _⟩ := hψ_equiv t ht_abs
    have hH_at : ContDiffAt ℝ r H (t, y) := by
      by_cases hys : A.retract y ∈ ez.source
      · let U_nb : Set (ℝ × Space e) :=
          Set.Ioo (-t_max) t_max ×ˢ (A.neighborhood ∩ A.retract ⁻¹' ez.source)
        have hU_nb_open : IsOpen U_nb :=
          isOpen_Ioo.prod (A.smoothRetract.continuousOn.isOpen_inter_preimage
            A.openNeighborhood ez.open_source)
        have hty_U : (t, y) ∈ U_nb := ⟨ht_mem, hy_mem, hys⟩
        have hret_at : ContMDiffAt (Model e) (Model d) ∞ A.retract y :=
          A.smoothRetract.contMDiffAt (A.openNeighborhood.mem_nhds hy_mem)
        have hez_at : ContMDiffAt (Model d) (Model d) ∞ (ez : M → Space d) (A.retract y) :=
          (contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt (ez.open_source.mem_nhds hys)
        let g_rz : Space e → Space d := fun w => ez (A.retract w)
        have hret_ez : ContDiffAt ℝ ∞ g_rz y :=
          contMDiffAt_iff_contDiffAt.mp (hez_at.comp y hret_at)
        have hret_snd : ContDiffAt ℝ ∞ (g_rz ∘ Prod.snd) (t, y) :=
          ContDiffAt.comp (g := g_rz) (f := Prod.snd) (t, y) hret_ez contDiffAt_snd
        have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Space e => (p.1, ez (A.retract p.2))) (t, y) :=
          contDiffAt_fst.prodMk hret_snd
        have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × Space e => Ψ (p.1, ez (A.retract p.2))) (t, y) :=
          hΨ_cd.contDiffAt.comp (t, y) h1
        have hΨ_mem : Ψ (t, ez (A.retract y)) ∈ ez.target := by
          have he_val : Ψ (t, ez (A.retract y)) = e_loc (ez (A.retract y)) :=
            (congrFun he_eq (ez (A.retract y))).symm
          rw [he_val]
          by_cases hk : ez (A.retract y) ∈ K_loc
          · exact hK_loc_sub_tgt (he_in _ hk)
          · rw [he_out _ hk]; exact ez.map_source hys
        have h3 : ContMDiffAt (Model d) (Model d) ∞ (ez.symm : Space d → M) (Ψ (t, ez (A.retract y))) :=
          (contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt (ez.open_target.mem_nhds hΨ_mem)
        have h4 : ContMDiffAt (Model d) (Model e) r (A.embed ∘ q.equiv)
            (ez.symm (Ψ (t, ez (A.retract y)))) :=
          (A.embedding.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp _
            q.smooth.contMDiffAt
        have h5 : ContDiffAt ℝ r (fun p : ℝ × Space e => A.embed (q.equiv (ez.symm (Ψ (p.1, ez (A.retract p.2)))))) (t, y) := by
          let g_emb : Space d → Space e := fun w => A.embed (q.equiv (ez.symm w))
          have h43 : ContDiffAt ℝ r g_emb (Ψ (t, ez (A.retract y))) :=
            contMDiffAt_iff_contDiffAt.mp (h4.comp _ (h3.of_le (WithTop.coe_le_coe.mpr le_top)))
          have h2r : ContDiffAt ℝ r (fun p : ℝ × Space e => Ψ (p.1, ez (A.retract p.2))) (t, y) :=
            h2.of_le (WithTop.coe_le_coe.mpr le_top)
          exact ContDiffAt.comp (g := g_emb) (f := fun p : ℝ × Space e => Ψ (p.1, ez (A.retract p.2))) (t, y) h43 h2r
        have hev : H =ᶠ[𝓝 (t, y)] fun p : ℝ × Space e =>
            A.embed (q.equiv (ez.symm (Ψ (p.1, ez (A.retract p.2))))) := by
          filter_upwards [hU_nb_open.mem_nhds hty_U] with p hp
          have hps : A.retract p.2 ∈ ez.source := hp.2.2
          simp only [H, φ_raw, if_pos hps]
        exact h5.congr_of_eventuallyEq hev
      · have hy_out : A.retract y ∉ K_M := fun h => hys (hK_M_sub_src h)
        let U_nb : Set (ℝ × Space e) :=
          Set.Ioo (-t_max) t_max ×ˢ (A.neighborhood ∩ A.retract ⁻¹' K_Mᶜ)
        have hU_nb_open : IsOpen U_nb :=
          isOpen_Ioo.prod (A.smoothRetract.continuousOn.isOpen_inter_preimage
            A.openNeighborhood hK_M_closed.isOpen_compl)
        have hty_U : (t, y) ∈ U_nb := ⟨ht_mem, hy_mem, hy_out⟩
        have hq_cd : ContDiffAt ℝ r (fun p : ℝ × Space e => A.embed (q.equiv (A.retract p.2))) (t, y) :=
          ((contDiffOn_embed_comp_retract A q.smooth).contDiffAt
            (A.openNeighborhood.mem_nhds hy_mem)).comp (t, y)
            (contDiffAt_snd.of_le (WithTop.coe_le_coe.mpr le_top))
        have hev : H =ᶠ[𝓝 (t, y)] fun p : ℝ × Space e => A.embed (q.equiv (A.retract p.2)) := by
          filter_upwards [hU_nb_open.mem_nhds hty_U] with p hp
          simp only [H, hφ_raw_out p.1 (A.retract p.2) hp.2.2]
        exact hq_cd.congr_of_eventuallyEq hev
    exact hH_at.contDiffWithinAt
  -- Step 6: Extract small t0 ∈ (0, t_max) so A.Close k δ q.equiv (q ∘ φ_raw t) for all |t| < t0
  have hderiv_inr : ∀ (t : ℝ), |t| < t_max → ∀ (y : Space e), y ∈ A.neighborhood →
      ∀ (j : ℕ), j ≤ k →
        iteratedFDeriv ℝ j (fun w => H (t, w)) y =
          (iteratedFDerivWithin ℝ j H Ω (t, y)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space e)) := by
    intro t ht y hy j hjk
    have ht_mem : t ∈ Set.Ioo (-t_max) t_max := abs_lt.mp ht
    have hjr : (j : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (le_trans (Nat.cast_le.mpr hjk) hk)
    let shift : ℝ × Space e → ℝ × Space e := fun p => (t, (0 : Space e)) + p
    let Ω_t : Set (ℝ × Space e) := shift ⁻¹' Ω
    have hΩ_t_open : IsOpen Ω_t := hΩ_open.preimage (continuous_const.add continuous_id)
    have h0y_mem : ((0 : ℝ), y) ∈ Ω_t := by
      change (t, (0 : Space e)) + (0, y) ∈ Ω
      simpa [Ω] using ⟨ht_mem, hy⟩
    have hH_shift_cd : ContDiffOn ℝ r (H ∘ shift) Ω_t :=
      hH_cd.comp (contDiff_const.add contDiff_id).contDiffOn (fun p hp => hp)
    have hpre_eq : (ContinuousLinearMap.inr ℝ ℝ (Space e)) ⁻¹' Ω_t = A.neighborhood := by
      ext w
      change (t, (0 : Space e)) + (0, w) ∈ Ω ↔ w ∈ A.neighborhood
      simp [Ω, ht_mem]
    have hfun_eq : (fun w => H (t, w)) = (H ∘ shift) ∘ ContinuousLinearMap.inr ℝ ℝ (Space e) := by
      funext w
      change H (t, w) = H ((t, (0 : Space e)) + (0, w))
      simp
    rw [hfun_eq, ← iteratedFDerivWithin_of_isOpen j A.openNeighborhood hy, ← hpre_eq]
    rw [(ContinuousLinearMap.inr ℝ ℝ (Space e)).iteratedFDerivWithin_comp_right hH_shift_cd
      hΩ_t_open.uniqueDiffOn (by rw [hpre_eq]; exact A.openNeighborhood.uniqueDiffOn)
      h0y_mem hjr]
    congr 1
    change iteratedFDerivWithin ℝ j (H ∘ shift) Ω_t (0, y) = iteratedFDerivWithin ℝ j H Ω (t, y)
    rw [iteratedFDerivWithin_of_isOpen j hΩ_t_open h0y_mem,
      iteratedFDerivWithin_of_isOpen j hΩ_open ⟨ht_mem, hy⟩]
    change iteratedFDeriv ℝ j (fun p => H ((t, (0 : Space e)) + p)) (0, y) = iteratedFDeriv ℝ j H (t, y)
    rw [iteratedFDeriv_comp_add_left]
    simp
  have hsmall_j : ∀ j : ℕ, j ≤ k →
      ∃ tj : ℝ, 0 < tj ∧ tj ≤ t_max ∧
        ∀ t : ℝ, |t| < tj → ∀ x : M,
          ‖iteratedFDeriv ℝ j (A.embed ∘ (q.equiv ∘ φ_raw t) ∘ A.retract) (A.embed x) -
            iteratedFDeriv ℝ j (A.embed ∘ q.equiv ∘ A.retract) (A.embed x)‖ < δ := by
    intro j hjk
    have hjr : (j : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (le_trans (Nat.cast_le.mpr hjk) hk)
    have hcont_H : ContinuousOn (iteratedFDerivWithin ℝ j H Ω) Ω :=
      hH_cd.continuousOn_iteratedFDerivWithin hjr hΩ_open.uniqueDiffOn
    let g_err : ℝ × M → ℝ := fun p =>
      ‖iteratedFDerivWithin ℝ j H Ω (p.1, A.embed p.2) -
        iteratedFDerivWithin ℝ j H Ω (0, A.embed p.2)‖
    have hg_cont : ContinuousOn g_err (Set.Ioo (-t_max) t_max ×ˢ Set.univ) := by
      have h1 : ContinuousOn (fun p : ℝ × M => iteratedFDerivWithin ℝ j H Ω (p.1, A.embed p.2))
          (Set.Ioo (-t_max) t_max ×ˢ Set.univ) :=
        hcont_H.comp (continuousOn_fst.prodMk (A.embedding.contMDiff.continuous.continuousOn.comp continuousOn_snd (fun _ _ => mem_univ _)))
          (fun p hp => ⟨hp.1, A.imageInNeighborhood ⟨p.2, rfl⟩⟩)
      have h2 : ContinuousOn (fun p : ℝ × M => iteratedFDerivWithin ℝ j H Ω (0, A.embed p.2))
          (Set.Ioo (-t_max) t_max ×ˢ Set.univ) :=
        hcont_H.comp (continuousOn_const.prodMk (A.embedding.contMDiff.continuous.continuousOn.comp continuousOn_snd (fun _ _ => mem_univ _)))
          (fun p _ => ⟨⟨neg_lt_zero.mpr ht_max_pos, ht_max_pos⟩, A.imageInNeighborhood ⟨p.2, rfl⟩⟩)
      exact (h1.sub h2).norm
    have hcover : ∀ x : M, ∃ (rx : ℝ) (Ux : Set M),
        0 < rx ∧ rx ≤ t_max ∧ IsOpen Ux ∧ x ∈ Ux ∧
        ∀ t : ℝ, |t| < rx → ∀ y ∈ Ux, g_err (t, y) < δ := by
      intro x
      have h0_mem : ((0 : ℝ), x) ∈ Set.Ioo (-t_max) t_max ×ˢ Set.univ :=
        ⟨⟨neg_lt_zero.mpr ht_max_pos, ht_max_pos⟩, mem_univ x⟩
      have hcont_at : ContinuousAt g_err (0, x) :=
        hg_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds h0_mem)
      have hg0 : g_err (0, x) < δ := by simp [g_err, hδ]
      have hnhds : g_err ⁻¹' Set.Iio δ ∈ 𝓝 ((0 : ℝ), x) :=
        hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hg0)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨I, hI, U, hU, hsub⟩ := hnhds
      obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp hI
      obtain ⟨Ux, hUx_sub, hUx_open, hxU⟩ := mem_nhds_iff.mp hU
      refine ⟨min r1 t_max, Ux, lt_min hr1_pos ht_max_pos, min_le_right _ _, hUx_open, hxU, ?_⟩
      intro t ht y hy
      have htI : t ∈ I := hr1_sub (by simpa [Metric.mem_ball, Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _))
      exact hsub (Set.mk_mem_prod htI (hUx_sub hy))
    choose rx Ux hrx_pos hrx_le hUx_open hxUx hUx_bd using hcover
    obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open
      (fun x _ => mem_iUnion.mpr ⟨x, hxUx x⟩)
    have hS_ne : S.Nonempty := by
      obtain ⟨x0⟩ := ‹Nonempty M›
      obtain ⟨s, hsS, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ x0))
      exact ⟨s, hsS⟩
    let tj : ℝ := S.inf' hS_ne rx
    have htj_pos : 0 < tj := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => hrx_pos s
    have htj_le : tj ≤ t_max := by
      obtain ⟨s, hsS⟩ := hS_ne
      exact (Finset.inf'_le rx hsS).trans (hrx_le s)
    refine ⟨tj, htj_pos, htj_le, fun t ht x => ?_⟩
    obtain ⟨s, hsS, hxs⟩ := mem_iUnion₂.mp (hS_cov (mem_univ x))
    have ht_lt_s : |t| < rx s := lt_of_lt_of_le ht (Finset.inf'_le rx hsS)
    have ht_lt_max : |t| < t_max := lt_of_lt_of_le ht htj_le
    have h0_lt_max : |(0 : ℝ)| < t_max := by simpa using ht_max_pos
    have hH0 : (fun w => H (0, w)) = A.embed ∘ q.equiv ∘ A.retract := by
      funext w
      change A.embed (q.equiv (φ_raw 0 (A.retract w))) = A.embed (q.equiv (A.retract w))
      by_cases hs : A.retract w ∈ ez.source
      · simp [φ_raw, if_pos hs, Ψ, ez.left_inv hs]
      · simp [φ_raw, if_neg hs]
    have hHt : (fun w => H (t, w)) = A.embed ∘ (q.equiv ∘ φ_raw t) ∘ A.retract := rfl
    rw [← hHt, ← hH0,
      hderiv_inr t ht_lt_max (A.embed x) (A.imageInNeighborhood ⟨x, rfl⟩) j hjk,
      hderiv_inr 0 h0_lt_max (A.embed x) (A.imageInNeighborhood ⟨x, rfl⟩) j hjk]
    have hsub_map :
        (iteratedFDerivWithin ℝ j H Ω (t, A.embed x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space e)) -
        (iteratedFDerivWithin ℝ j H Ω (0, A.embed x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space e)) =
        (iteratedFDerivWithin ℝ j H Ω (t, A.embed x) -
          iteratedFDerivWithin ℝ j H Ω (0, A.embed x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space e)) := by
      ext v; simp
    rw [hsub_map]
    exact (norm_compContinuousLinearMap_inr_le _).trans_lt (hUx_bd s t ht_lt_s x hxs)
  choose tj htj_pos htj_le htj_bd using hsmall_j
  have hrange_ne : (Finset.range (k + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  let t0 : ℝ := (Finset.range (k + 1)).inf' hrange_ne
    (fun j => if hj : j ≤ k then tj j hj else t_max)
  have ht0_pos : 0 < t0 := by
    refine (Finset.lt_inf'_iff hrange_ne).mpr fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hjk, ↓reduceDIte]
    exact htj_pos j hjk
  have ht0_le_max : t0 ≤ t_max := by
    have h0mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
    have h1 := Finset.inf'_le (fun j => if hj : j ≤ k then tj j hj else t_max) h0mem
    simp only [Nat.zero_le, ↓reduceDIte] at h1
    exact h1.trans (htj_le 0 (Nat.zero_le k))
  -- Step 7: Pick t ∈ (0, t0) avoiding eigenvalues of L = D(ez ∘ q^[m] ∘ ez.symm)(ez z)
  let G0 : Space d → Space d := ez ∘ (q.equiv^[m]) ∘ ez.symm
  let L0 : Space d →L[ℝ] Space d := fderiv ℝ G0 c
  obtain ⟨t, ht_pos, ht_lt0, hnondeg⟩ := exists_small_pos_nondeg L0 ht0_pos
  have ht_abs : |t| < t_max := by
    rw [abs_of_pos ht_pos]
    exact lt_of_lt_of_le ht_lt0 ht0_le_max
  obtain ⟨φ_d, hφ_d_eq⟩ := hφ_diffeo t ht_abs
  let q' : Diffeomorphism d M r :=
    { equiv := φ_d.equiv.trans q.equiv
      smooth := q.smooth.comp φ_d.smooth
      smoothInverse := φ_d.smoothInverse.comp q.smoothInverse }
  have hq'_coe : (q'.equiv : M → M) = q.equiv ∘ φ_raw t := by
    funext x
    change q.equiv (φ_d.equiv x) = q.equiv (φ_raw t x)
    rw [hφ_d_eq]
  -- Check A.Close k δ q.equiv q'.equiv
  have hclose : A.Close k δ q.equiv q'.equiv := by
    intro x j hjk
    rw [hq'_coe, norm_sub_rev]
    have ht_lt_j : |t| < tj j hjk := by
      rw [abs_of_pos ht_pos]
      have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
      have hle := Finset.inf'_le (fun i => if hi : i ≤ k then tj i hi else t_max) hmem
      simp only [hjk, ↓reduceDIte] at hle
      exact lt_of_lt_of_le ht_lt0 hle
    exact htj_bd j hjk t ht_lt_j x
  -- Step 8: Show (q'.equiv^[m]) =ᶠ[𝓝 z] (q.equiv^[m]) ∘ φ_raw t, hence periodic and non-degenerate!
  have hφ_z : φ_raw t z = z := by
    simp [φ_raw, Ψ, V_rad, c, ez.left_inv (mem_chart_source _ z)]
  have hiter_ev : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      (q'.equiv^[i] : M → M) =ᶠ[𝓝 z] (q.equiv^[i] : M → M) ∘ φ_raw t := by
    intro i hi1 him
    induction i with
    | zero => omega
    | succ i ih =>
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · exact Filter.EventuallyEq.of_eq hq'_coe
      · have ih' := ih hi_pos (Nat.le_of_succ_le him)
        have hi_lt_m : i < m := Nat.lt_of_succ_le him
        have hqi_orb : (q.equiv^[i]) z ∈ orbSet :=
          mem_iUnion₂.mpr ⟨i, Finset.mem_Ioo.mpr ⟨hi_pos, hi_lt_m⟩, Set.mem_singleton _⟩
        have hqi_out : (q.equiv^[i]) z ∉ K_M :=
          Set.disjoint_right.mp hK_M_disj_orb hqi_orb
        have hcont : ContinuousAt (fun x => (q.equiv^[i]) (φ_raw t x)) z := by
          have hq_cont : Continuous (q.equiv^[i] : M → M) := q.smooth.continuous.iterate i
          have hφ_cont : Continuous (φ_raw t) := hφ_d_eq ▸ φ_d.smooth.continuous
          exact (hq_cont.comp hφ_cont).continuousAt
        have hval : (q.equiv^[i]) (φ_raw t z) ∉ K_M := by rwa [hφ_z]
        have hnhds : {x | (q.equiv^[i]) (φ_raw t x) ∉ K_M} ∈ 𝓝 z :=
          hcont.preimage_mem_nhds (hK_M_closed.isOpen_compl.mem_nhds hval)
        filter_upwards [ih', hnhds] with x hx_eq hx_out
        simp only [Function.comp_apply, Function.iterate_succ_apply']
        rw [hx_eq]
        change q.equiv (φ_d.equiv ((q.equiv^[i]) (φ_raw t x))) = q.equiv ((q.equiv^[i]) (φ_raw t x))
        rw [hφ_d_eq, hφ_raw_out t _ hx_out]
  have hm_ev : (q'.equiv^[m] : M → M) =ᶠ[𝓝 z] (q.equiv^[m] : M → M) ∘ φ_raw t :=
    hiter_ev m hm_pos le_rfl
  have hq'_per : (q'.equiv^[m]) z = z := by
    have := hm_ev.self_of_nhds
    simpa [Function.comp_apply, hφ_z, hm_per] using this
  -- Compute fderiv of ez ∘ q'^[m] ∘ ez.symm at c = ez z
  have hG_ev : (ez ∘ (q'.equiv^[m]) ∘ ez.symm) =ᶠ[𝓝 c]
      G0 ∘ (fun w => Ψ (t, w)) := by
    have hcont_symm : ContinuousAt (ez.symm : Space d → M) c :=
      (ez.continuousOn_invFun.continuousAt (ez.open_target.mem_nhds (ez.map_source (mem_chart_source _ z))))
    have h1 : ∀ᶠ w in 𝓝 c, (q'.equiv^[m]) (ez.symm w) = (q.equiv^[m]) (φ_raw t (ez.symm w)) :=
      hcont_symm.eventually (by rwa [ez.left_inv (mem_chart_source _ z)])
    have h2 : ∀ᶠ w in 𝓝 c, w ∈ ez.target :=
      ez.open_target.mem_nhds (ez.map_source (mem_chart_source _ z))
    filter_upwards [h1, h2] with w hw1 hw2
    have hs : ez.symm w ∈ ez.source := ez.map_target hw2
    simp only [Function.comp_apply, G0, hw1, φ_raw, if_pos hs, ez.right_inv hw2]
  have hψ_at_c : (fun w => Ψ (t, w)) =ᶠ[𝓝 c] (fun w => c + (1 + t) • (w - c)) := by
    filter_upwards [Metric.ball_mem_nhds c (show 0 < ρ / 4 by positivity)] with w hw
    have hbw : b w = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    simp only [Ψ, V_rad, hbw, one_smul]
    rw [add_smul, one_smul]
    abel
  have hψ_has : HasFDerivAt (fun w => Ψ (t, w)) ((1 + t) • ContinuousLinearMap.id ℝ (Space d)) c := by
    have haff : HasFDerivAt (fun w => c + (1 + t) • (w - c))
        ((1 + t) • ContinuousLinearMap.id ℝ (Space d)) c :=
      (((hasFDerivAt_id c).sub_const c).const_smul (1 + t)).const_add c
    exact haff.congr_of_eventuallyEq hψ_at_c
  have hG0_diff : DifferentiableAt ℝ G0 c := by
    have hr_ne : (r : WithTop ℕ∞) ≠ 0 := by
      have h1 : (1 : ℕ∞) ≤ r := le_trans (by norm_num) hr
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (WithTop.coe_le_coe.mpr h1))
    have hqm_cd : ContMDiff (Model d) (Model d) r (q.equiv^[m] : M → M) := by
      clear hm_ev hq'_per hG_ev hiter_ev
      induction m with
      | zero => exact contMDiff_id
      | succ n ih =>
        rw [Function.iterate_succ']
        exact q.smooth.comp ih
    have h1 : ContMDiffAt (Model d) (Model d) r (ez.symm : Space d → M) c :=
      ((contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt
        (ez.open_target.mem_nhds (ez.map_source (mem_chart_source _ z)))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContMDiffAt (Model d) (Model d) r (q.equiv^[m] : M → M) (ez.symm c) :=
      hqm_cd.contMDiffAt
    have h3 : ContMDiffAt (Model d) (Model d) r (ez : M → Space d) ((q.equiv^[m]) (ez.symm c)) := by
      have heq : (q.equiv^[m]) (ez.symm c) = z := by
        rw [ez.left_inv (mem_chart_source _ z), hm_per]
      rw [heq]
      exact ((contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt
        (ez.open_source.mem_nhds (mem_chart_source _ z))).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp c (h2.comp c h1))).differentiableAt hr_ne
  have hfd_eq : fderiv ℝ (ez ∘ (q'.equiv^[m]) ∘ ez.symm) c = (1 + t) • L0 := by
    rw [hG_ev.fderiv_eq]
    have hψc : Ψ (t, c) = c := by simp [Ψ, V_rad]
    have hG0_at : HasFDerivAt G0 L0 (Ψ (t, c)) := by
      rw [hψc]; exact hG0_diff.hasFDerivAt
    have hcomp := (hG0_at.comp c hψ_has).fderiv
    rw [hcomp]
    ext v
    simp [L0]
  refine ⟨q', m, hclose, hm_pos, hq'_per, ?_⟩
  change Function.Injective (fderiv ℝ (ez ∘ (q'.equiv^[m]) ∘ ez.symm) c - ContinuousLinearMap.id ℝ (Space d))
  rw [hfd_eq]
  exact hnondeg

end PieceC

/-! ### Piece D: Persistence of non-degenerate periodic points under C^1 perturbations -/

section PieceD

variable {d e : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M]

omit [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (Model d) ∞ M] in
private lemma contMDiff_iterate {n : WithTop ℕ∞} {f : M → M}
    (hf : ContMDiff (Model d) (Model d) n f) (k : ℕ) :
    ContMDiff (Model d) (Model d) n (f^[k]) := by
  induction k with
  | zero => exact contMDiff_id
  | succ k ih => rw [Function.iterate_succ']; exact hf.comp ih

omit [T2Space M] [IsManifold (Model d) ∞ M] in
private lemma c1_comp_close_both (A : AmbientModel d e M) {f0 g0 : M → M}
    (hf0 : ContMDiff (Model d) (Model d) 2 f0) (hg0 : ContMDiff (Model d) (Model d) 1 g0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {f g : M → M},
      ContMDiff (Model d) (Model d) 1 f → ContMDiff (Model d) (Model d) 1 g →
      A.Close 1 δ f0 f → A.Close 1 δ g0 g →
      A.Close 1 η (f0 ∘ g0) (f ∘ g) := by
  let Φ0 : Space e → Space e := A.embed ∘ f0 ∘ A.retract
  have hΦ0 : ContDiffOn ℝ 2 Φ0 A.neighborhood := contDiffOn_embed_comp_retract A hf0
  obtain ⟨δ1, hδ1_pos, hleft⟩ := c1_comp_close_left A hΦ0 hg0 (half_pos hη)
  let hg0_amb : Space e → Space e := A.embed ∘ g0 ∘ A.retract
  have hg0_c1 : ContDiffOn ℝ 1 hg0_amb A.neighborhood := contDiffOn_embed_comp_retract A hg0
  have hg0_cont : Continuous (fun x : M => ‖fderiv ℝ hg0_amb (A.embed x)‖) := by
    have hc : ContinuousOn (fderivWithin ℝ hg0_amb A.neighborhood) A.neighborhood :=
      hg0_c1.continuousOn_fderivWithin A.openNeighborhood.uniqueDiffOn le_rfl
    have hc' : ContinuousOn (fderiv ℝ hg0_amb) A.neighborhood :=
      hc.congr fun y hy => (fderivWithin_of_isOpen A.openNeighborhood hy).symm
    exact (hc'.comp_continuous A.embedding.contMDiff.continuous fun x => A.imageInNeighborhood ⟨x, rfl⟩).norm
  obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg0_cont.continuousOn
  let Mg : ℝ := ‖fderiv ℝ hg0_amb (A.embed x0)‖
  have hMg_nn : 0 ≤ Mg := ContinuousLinearMap.opNorm_nonneg _
  have hMg_le : ∀ x : M, ‖fderiv ℝ hg0_amb (A.embed x)‖ ≤ Mg := fun x => hx0 (mem_univ x)
  let δ : ℝ := min (min δ1 1) (η / (2 * (Mg + 2)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos one_pos) (by positivity)
  have hδ_le1 : δ ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_eta : δ * (Mg + 1) < η / 2 := by
    have h1 : δ ≤ η / (2 * (Mg + 2)) := min_le_right _ _
    have h2 : (η / (2 * (Mg + 2))) * (Mg + 1) < η / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_lt h2
  refine ⟨δ, hδ_pos, fun {f g} hf hg hcf hcg x j hj => ?_⟩
  have hcg1 : A.Close 1 δ1 g0 g := fun w i hi => lt_of_lt_of_le (hcg w i hi) hδ_le1
  have hpart1 := hleft hg hcg1 x j hj
  have hEq1 : Φ0 ∘ A.embed ∘ g ∘ A.retract = A.embed ∘ (f0 ∘ g) ∘ A.retract := by
    funext y
    change A.embed (f0 (A.retract (A.embed (g (A.retract y))))) = A.embed (f0 (g (A.retract y)))
    rw [A.leftInverse]
  have hEq2 : Φ0 ∘ A.embed ∘ g0 ∘ A.retract = A.embed ∘ (f0 ∘ g0) ∘ A.retract := by
    funext y
    change A.embed (f0 (A.retract (A.embed (g0 (A.retract y))))) = A.embed (f0 (g0 (A.retract y)))
    rw [A.leftInverse]
  rw [hEq1, hEq2, norm_sub_rev] at hpart1
  -- Now bound A.embed ∘ (f0 ∘ g) ∘ A.retract vs A.embed ∘ (f ∘ g) ∘ A.retract
  have hpart2 :
      ‖iteratedFDeriv ℝ j (A.embed ∘ (f0 ∘ g) ∘ A.retract) (A.embed x) -
        iteratedFDeriv ℝ j (A.embed ∘ (f ∘ g) ∘ A.retract) (A.embed x)‖ < η / 2 := by
    let hf_amb : Space e → Space e := A.embed ∘ f ∘ A.retract
    let hg_amb : Space e → Space e := A.embed ∘ g ∘ A.retract
    have hf_c1 : ContDiffOn ℝ 1 hf_amb A.neighborhood := contDiffOn_embed_comp_retract A hf
    have hg_c1 : ContDiffOn ℝ 1 hg_amb A.neighborhood := contDiffOn_embed_comp_retract A hg
    have hfg_eq : A.embed ∘ (f ∘ g) ∘ A.retract = hf_amb ∘ hg_amb := by
      funext y
      change A.embed (f (g (A.retract y))) = A.embed (f (A.retract (A.embed (g (A.retract y)))))
      rw [A.leftInverse]
    have hf0g_eq : A.embed ∘ (f0 ∘ g) ∘ A.retract = Φ0 ∘ hg_amb := by
      funext y
      change A.embed (f0 (g (A.retract y))) = A.embed (f0 (A.retract (A.embed (g (A.retract y)))))
      rw [A.leftInverse]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero_sub]
      have h0 := hcf (g x) 0 (Nat.zero_le 1)
      rw [norm_iteratedFDeriv_zero_sub] at h0
      simp only [Function.comp_apply] at h0 ⊢
      rw [A.leftInverse] at h0 ⊢
      have hδ_lt_half : δ < η / 2 := by
        have h1 : 1 ≤ Mg + 1 := by linarith
        calc δ = δ * 1 := (mul_one δ).symm
          _ ≤ δ * (Mg + 1) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
          _ < η / 2 := hδ_le_eta
      exact h0.trans hδ_lt_half
    · rw [norm_iteratedFDeriv_one_sub, hf0g_eq, hfg_eq]
      have hdg_at : DifferentiableAt ℝ hg_amb (A.embed x) :=
        (hg_c1.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨x, rfl⟩))).differentiableAt (by norm_num)
      have hgx_mem : hg_amb (A.embed x) ∈ A.neighborhood := by
        simpa [hg_amb, A.leftInverse x] using A.imageInNeighborhood ⟨g x, rfl⟩
      have hdΦ0_at : DifferentiableAt ℝ Φ0 (hg_amb (A.embed x)) :=
        (hΦ0.contDiffAt (A.openNeighborhood.mem_nhds hgx_mem)).differentiableAt (by norm_num)
      have hdf_at : DifferentiableAt ℝ hf_amb (hg_amb (A.embed x)) :=
        (hf_c1.contDiffAt (A.openNeighborhood.mem_nhds hgx_mem)).differentiableAt (by norm_num)
      have hgx_val : hg_amb (A.embed x) = A.embed (g x) := by simp [hg_amb, A.leftInverse x]
      rw [fderiv_comp (A.embed x) hdΦ0_at hdg_at, fderiv_comp (A.embed x) hdf_at hdg_at, hgx_val]
      have hsub_comp :
          (fderiv ℝ Φ0 (A.embed (g x))).comp (fderiv ℝ hg_amb (A.embed x)) -
            (fderiv ℝ hf_amb (A.embed (g x))).comp (fderiv ℝ hg_amb (A.embed x)) =
          (fderiv ℝ Φ0 (A.embed (g x)) - fderiv ℝ hf_amb (A.embed (g x))).comp
            (fderiv ℝ hg_amb (A.embed x)) := by
        ext v; simp
      rw [hsub_comp]
      have hcf1 := hcf (g x) 1 le_rfl
      rw [norm_iteratedFDeriv_one_sub] at hcf1
      have hcg1' := hcg x 1 le_rfl
      rw [norm_iteratedFDeriv_one_sub] at hcg1'
      have hng_le : ‖fderiv ℝ hg_amb (A.embed x)‖ ≤ Mg + 1 := by
        have htr := norm_le_norm_add_norm_sub' (fderiv ℝ hg_amb (A.embed x)) (fderiv ℝ hg0_amb (A.embed x))
        rw [norm_sub_rev] at htr
        linarith [hMg_le x, hcg1', hδ_le_one]
      calc ‖(fderiv ℝ Φ0 (A.embed (g x)) - fderiv ℝ hf_amb (A.embed (g x))).comp
              (fderiv ℝ hg_amb (A.embed x))‖
          ≤ ‖fderiv ℝ Φ0 (A.embed (g x)) - fderiv ℝ hf_amb (A.embed (g x))‖ *
              ‖fderiv ℝ hg_amb (A.embed x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ δ * (Mg + 1) := mul_le_mul hcf1.le hng_le (norm_nonneg _) hδ_pos.le
        _ < η / 2 := hδ_le_eta
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (iteratedFDeriv ℝ j (A.embed ∘ (f0 ∘ g0) ∘ A.retract) (A.embed x))
    (iteratedFDeriv ℝ j (A.embed ∘ (f0 ∘ g) ∘ A.retract) (A.embed x))
    (iteratedFDeriv ℝ j (A.embed ∘ (f ∘ g) ∘ A.retract) (A.embed x))
  linarith

omit [T2Space M] [IsManifold (Model d) ∞ M] in
private lemma c1_iterate_close (A : AmbientModel d e M) {q0 : M → M}
    (hq0 : ContMDiff (Model d) (Model d) 2 q0) (n : ℕ) :
    ∀ {η : ℝ}, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {q : M → M}, ContMDiff (Model d) (Model d) 1 q →
        A.Close 1 δ q0 q → A.Close 1 η (q0^[n]) (q^[n]) := by
  induction n with
  | zero =>
    intro η hη
    refine ⟨1, one_pos, fun {q} _ _ x j _ => ?_⟩
    simp [hη]
  | succ n ih =>
    intro η hη
    have hq0n : ContMDiff (Model d) (Model d) 2 (q0^[n]) := contMDiff_iterate hq0 n
    obtain ⟨δ1, hδ1_pos, hcomp⟩ := c1_comp_close_both A hq0
      (hq0n.of_le (by norm_num)) hη
    obtain ⟨δ2, hδ2_pos, hiter⟩ := ih hδ1_pos
    refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun {q} hq hclose => ?_⟩
    have hqn : ContMDiff (Model d) (Model d) 1 (q^[n]) := contMDiff_iterate hq n
    have hc1 : A.Close 1 δ1 q0 q := fun x j hj => lt_of_lt_of_le (hclose x j hj) (min_le_left _ _)
    have hc2 : A.Close 1 δ2 q0 q := fun x j hj => lt_of_lt_of_le (hclose x j hj) (min_le_right _ _)
    rw [Function.iterate_succ', Function.iterate_succ']
    exact hcomp hq hqn hc1 (hiter hq hc2)

private lemma newton_fixed_point_ball {d : ℕ} {G0 G : Space d → Space d} {c : Space d} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hG0_c : G0 c = c) (L : Space d ≃L[ℝ] Space d)
    (hL : (L : Space d →L[ℝ] Space d) = fderiv ℝ G0 c - ContinuousLinearMap.id ℝ (Space d))
    (hG_diff_B : ∀ w ∈ closedBall c ρ, DifferentiableAt ℝ G w)
    (hG0_osc : ∀ w ∈ closedBall c ρ,
      ‖fderiv ℝ G0 w - fderiv ℝ G0 c‖ ≤ 1 / (4 * (‖(L.symm : Space d →L[ℝ] Space d)‖ + 1)))
    (hG_c_dist : ‖G c - G0 c‖ ≤ ρ / (4 * (‖(L.symm : Space d →L[ℝ] Space d)‖ + 1)))
    (hG_fderiv_close : ∀ w ∈ closedBall c ρ,
      ‖fderiv ℝ G w - fderiv ℝ G0 w‖ ≤ 1 / (4 * (‖(L.symm : Space d →L[ℝ] Space d)‖ + 1))) :
    ∃ w_star ∈ closedBall c ρ, G w_star = w_star := by
  let B_ρ : Set (Space d) := closedBall c ρ
  let K_L : ℝ := ‖(L.symm : Space d →L[ℝ] Space d)‖
  have hKL_nn : 0 ≤ K_L := ContinuousLinearMap.opNorm_nonneg _
  let T : Space d → Space d := fun w => w - L.symm (G w - w)
  have hT_diff : ∀ w ∈ B_ρ, DifferentiableAt ℝ T w := fun w hw =>
    differentiableAt_id.sub
      (L.symm.differentiableAt.comp w ((hG_diff_B w hw).sub differentiableAt_id))
  have hT_fderiv_le : ∀ w ∈ B_ρ, ‖fderiv ℝ T w‖ ≤ 1 / 2 := by
    intro w hw
    have hd_sub : HasFDerivAt (fun u => G u - u)
        (fderiv ℝ G w - ContinuousLinearMap.id ℝ (Space d)) w :=
      (hG_diff_B w hw).hasFDerivAt.sub (hasFDerivAt_id w)
    have hd_T : HasFDerivAt T
        (ContinuousLinearMap.id ℝ (Space d) -
          (L.symm : Space d →L[ℝ] Space d).comp (fderiv ℝ G w - ContinuousLinearMap.id ℝ (Space d))) w :=
      (hasFDerivAt_id w).sub (L.symm.hasFDerivAt.comp w hd_sub)
    rw [hd_T.fderiv]
    have hdecomp :
        ContinuousLinearMap.id ℝ (Space d) -
          (L.symm : Space d →L[ℝ] Space d).comp (fderiv ℝ G w - ContinuousLinearMap.id ℝ (Space d)) =
        -((L.symm : Space d →L[ℝ] Space d).comp
          ((fderiv ℝ G w - fderiv ℝ G0 w) + (fderiv ℝ G0 w - fderiv ℝ G0 c))) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hLv : (L : Space d →L[ℝ] Space d) v = fderiv ℝ G0 c v - v := by
        rw [hL]; rfl
      have hsymm_L : L.symm (fderiv ℝ G0 c v - v) = v := by
        rw [← hLv]
        exact L.symm_apply_apply v
      change v - L.symm ((fderiv ℝ G w) v - v) =
        -(L.symm (((fderiv ℝ G w) v - (fderiv ℝ G0 w) v) + ((fderiv ℝ G0 w) v - (fderiv ℝ G0 c) v)))
      have harg : (fderiv ℝ G w) v - v =
          ((fderiv ℝ G0 c) v - v) + (((fderiv ℝ G w) v - (fderiv ℝ G0 w) v) + ((fderiv ℝ G0 w) v - (fderiv ℝ G0 c) v)) := by
        abel
      rw [harg, map_add, hsymm_L]
      abel
    rw [hdecomp, norm_neg]
    calc ‖(L.symm : Space d →L[ℝ] Space d).comp
            ((fderiv ℝ G w - fderiv ℝ G0 w) + (fderiv ℝ G0 w - fderiv ℝ G0 c))‖
        ≤ K_L * ‖(fderiv ℝ G w - fderiv ℝ G0 w) + (fderiv ℝ G0 w - fderiv ℝ G0 c)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K_L * (1 / (4 * (K_L + 1)) + 1 / (4 * (K_L + 1))) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hG_fderiv_close w hw) (hG0_osc w hw))) hKL_nn
      _ ≤ 1 / 2 := by
          have h1 : 1 / (4 * (K_L + 1)) + 1 / (4 * (K_L + 1)) = 1 / (2 * (K_L + 1)) := by
            field_simp; ring
          rw [h1, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hT_lip : ∀ u ∈ B_ρ, ∀ v ∈ B_ρ, ‖T u - T v‖ ≤ (1 / 2) * ‖u - v‖ :=
    fun u hu v hv => Convex.norm_image_sub_le_of_norm_fderiv_le hT_diff hT_fderiv_le
      (convex_closedBall c ρ) hv hu
  have hT_maps : Set.MapsTo T B_ρ B_ρ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have hTc : ‖T c - c‖ ≤ ρ / 4 := by
      have heq : T c - c = -L.symm (G c - G0 c) := by
        simp [T, hG0_c]
      rw [heq, norm_neg]
      calc ‖(L.symm : Space d →L[ℝ] Space d) (G c - G0 c)‖
          ≤ K_L * ‖G c - G0 c‖ := ContinuousLinearMap.le_opNorm (L.symm : Space d →L[ℝ] Space d) (G c - G0 c)
        _ ≤ K_L * (ρ / (4 * (K_L + 1))) := mul_le_mul_of_nonneg_left hG_c_dist hKL_nn
        _ ≤ ρ / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hTwc : ‖T w - T c‖ ≤ (1 / 2) * ρ :=
      (hT_lip w hw c (mem_closedBall_self hρ_pos.le)).trans
        (mul_le_mul_of_nonneg_left hw (by norm_num))
    calc ‖T w - c‖ = ‖(T w - T c) + (T c - c)‖ := by congr 1; abel
      _ ≤ ‖T w - T c‖ + ‖T c - c‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ρ + ρ / 4 := add_le_add hTwc hTc
      _ ≤ ρ := by linarith
  have hT_con : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (hT_maps.restrict T B_ρ B_ρ) := by
    refine ⟨NNReal.coe_lt_coe.mp (by change (1 / 2 : ℝ) < 1; norm_num),
      LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    exact hT_lip u.1 u.2 v.1 v.2
  obtain ⟨w_star, hw_star_mem, hw_fix, _, _⟩ := hT_con.exists_fixedPoint'
    isClosed_closedBall.isComplete hT_maps (mem_closedBall_self hρ_pos.le) (edist_ne_top _ _)
  refine ⟨w_star, hw_star_mem, ?_⟩
  have h0 : L.symm (G w_star - w_star) = 0 := by
    have h1 : w_star - L.symm (G w_star - w_star) = w_star := hw_fix
    have h2 : w_star - (w_star - L.symm (G w_star - w_star)) = w_star - w_star :=
      congrArg (w_star - ·) h1
    simpa using h2
  exact sub_eq_zero.mp (L.symm.injective (h0.trans (map_zero _).symm))

private lemma exists_compact_sub_ball {e : ℕ} {K0 V : Set (Space e)}
    (hK0_comp : IsCompact K0) (hK0_ne : K0.Nonempty) (hV_open : IsOpen V) (hK0_sub : K0 ⊆ V) :
    ∃ (r_e : ℝ) (K1 : Set (Space e)), 0 < r_e ∧ IsCompact K1 ∧ K1.Nonempty ∧ K1 ⊆ V ∧
      ∀ y ∈ K0, closedBall y r_e ⊆ K1 := by
  have hball_K0 : ∀ y : K0, ∃ ry : ℝ, 0 < ry ∧ closedBall y.1 (2 * ry) ⊆ V := by
    intro y
    obtain ⟨r1, hr1, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hV_open.mem_nhds (hK0_sub y.2))
    exact ⟨r1 / 2, half_pos hr1, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub⟩
  choose rad_e hrad_e_pos hrad_e_sub using hball_K0
  obtain ⟨Se, hSe_cov⟩ := hK0_comp.elim_finite_subcover (fun y : K0 => ball y.1 (rad_e y))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hrad_e_pos ⟨y, hy⟩)⟩)
  obtain ⟨y0, hy0⟩ := hK0_ne
  have hSe_ne : Se.Nonempty := by
    obtain ⟨s, hsSe, _⟩ := mem_iUnion₂.mp (hSe_cov hy0)
    exact ⟨s, hsSe⟩
  let r_e : ℝ := Se.inf' hSe_ne rad_e
  have hr_e_pos : 0 < r_e := (Finset.lt_inf'_iff hSe_ne).mpr fun y _ => hrad_e_pos y
  let K1 : Set (Space e) := ⋃ y ∈ Se, closedBall y.1 (2 * rad_e y)
  have hK1_sub : K1 ⊆ V := by
    intro y hy
    obtain ⟨s, _, hys⟩ := mem_iUnion₂.mp hy
    exact hrad_e_sub s hys
  have hball_K1 : ∀ y ∈ K0, closedBall y r_e ⊆ K1 := by
    intro y hy z hz
    obtain ⟨s, hsSe, hys⟩ := mem_iUnion₂.mp (hSe_cov hy)
    refine mem_biUnion hsSe ?_
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hys
    have hr_le : r_e ≤ rad_e s := Finset.inf'_le rad_e hsSe
    linarith [dist_triangle z y s.1]
  exact ⟨r_e, K1, hr_e_pos, Se.isCompact_biUnion fun _ _ => isCompact_closedBall _ _,
    ⟨y0, hball_K1 y0 hy0 (mem_closedBall_self hr_e_pos.le)⟩, hK1_sub, hball_K1⟩

omit [T2Space M] in
private lemma chart_c1_close_of_ambient (A : AmbientModel d e M) (z : M)
    {F0 : M → M} (hF0_cd2 : ContMDiff (Model d) (Model d) 2 F0)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hB_tgt : closedBall (chartAt (Space d) z z) ρ ⊆ (chartAt (Space d) z).target)
    (hB_F0_src : ∀ w ∈ closedBall (chartAt (Space d) z z) ρ,
      F0 ((chartAt (Space d) z).symm w) ∈ (chartAt (Space d) z).source)
    {η0 η1 : ℝ} (hη0 : 0 < η0) (hη1 : 0 < η1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {F : M → M}, ContMDiff (Model d) (Model d) 1 F → A.Close 1 η F0 F →
      (∀ w ∈ closedBall (chartAt (Space d) z z) ρ,
        F ((chartAt (Space d) z).symm w) ∈ (chartAt (Space d) z).source) ∧
      (∀ w ∈ closedBall (chartAt (Space d) z z) ρ,
        DifferentiableAt ℝ (chartAt (Space d) z ∘ F ∘ (chartAt (Space d) z).symm) w) ∧
      ‖(chartAt (Space d) z ∘ F ∘ (chartAt (Space d) z).symm) (chartAt (Space d) z z) -
        (chartAt (Space d) z ∘ F0 ∘ (chartAt (Space d) z).symm) (chartAt (Space d) z z)‖ ≤ η0 ∧
      (∀ w ∈ closedBall (chartAt (Space d) z z) ρ,
        ‖fderiv ℝ (chartAt (Space d) z ∘ F ∘ (chartAt (Space d) z).symm) w -
          fderiv ℝ (chartAt (Space d) z ∘ F0 ∘ (chartAt (Space d) z).symm) w‖ ≤ η1) := by
  let ez := chartAt (Space d) z
  let c : Space d := ez z
  let B_ρ : Set (Space d) := closedBall c ρ
  have hB_ρ_comp : IsCompact B_ρ := isCompact_closedBall c ρ
  have hB_ρ_ne : B_ρ.Nonempty := ⟨c, mem_closedBall_self hρ_pos.le⟩
  let V_e : Set (Space e) := A.neighborhood ∩ A.retract ⁻¹' ez.source
  have hV_e_open : IsOpen V_e :=
    A.smoothRetract.continuousOn.isOpen_inter_preimage A.openNeighborhood ez.open_source
  let E_z : Space d → Space e := A.embed ∘ ez.symm
  let R_z : Space e → Space d := ez ∘ A.retract
  have hEz_cd : ContDiffOn ℝ ∞ E_z ez.target := by
    intro w hw
    have h1 : ContMDiffAt (Model d) (Model d) ∞ (ez.symm : Space d → M) w :=
      (contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt (ez.open_target.mem_nhds hw)
    have h2 : ContMDiffAt (Model d) (Model e) ∞ A.embed (ez.symm w) :=
      A.embedding.contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp w h1)).contDiffWithinAt
  have hRz_cd : ContDiffOn ℝ ∞ R_z V_e := by
    intro y hy
    have h1 : ContMDiffAt (Model e) (Model d) ∞ A.retract y :=
      A.smoothRetract.contMDiffAt (A.openNeighborhood.mem_nhds hy.1)
    have h2 : ContMDiffAt (Model d) (Model d) ∞ (ez : M → Space d) (A.retract y) :=
      (contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt (ez.open_source.mem_nhds hy.2)
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)).contDiffWithinAt
  let K0 : Set (Space e) := (A.embed ∘ F0 ∘ ez.symm) '' B_ρ
  have hK0_comp : IsCompact K0 := by
    have hcont : ContinuousOn (A.embed ∘ F0 ∘ ez.symm) B_ρ :=
      (A.embedding.contMDiff.continuous.comp hF0_cd2.continuous).continuousOn.comp
        (ez.continuousOn_invFun.mono hB_tgt) (fun _ _ => mem_univ _)
    exact hB_ρ_comp.image_of_continuousOn hcont
  have hK0_ne : K0.Nonempty := ⟨(A.embed ∘ F0 ∘ ez.symm) c, c, mem_closedBall_self hρ_pos.le, rfl⟩
  have hK0_sub : K0 ⊆ V_e := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨A.imageInNeighborhood ⟨F0 (ez.symm w), rfl⟩, by
      change A.retract (A.embed (F0 (ez.symm w))) ∈ ez.source
      rw [A.leftInverse]
      exact hB_F0_src w hw⟩
  obtain ⟨r_e, K1, hr_e_pos, hK1_comp, hK1_ne, hK1_sub, hball_K1⟩ :=
    exists_compact_sub_ball hK0_comp hK0_ne hV_e_open hK0_sub
  have hK0_ball_K1 : ∀ w ∈ B_ρ, closedBall (A.embed (F0 (ez.symm w))) r_e ⊆ K1 :=
    fun w hw => hball_K1 _ ⟨w, hw, rfl⟩
  have hRz_d1 : ContinuousOn (fun y => ‖fderiv ℝ R_z y‖) K1 := by
    have hc : ContinuousOn (fderivWithin ℝ R_z V_e) V_e :=
      hRz_cd.continuousOn_fderivWithin hV_e_open.uniqueDiffOn (WithTop.coe_le_coe.mpr le_top)
    have hc' : ContinuousOn (fderiv ℝ R_z) V_e :=
      hc.congr fun y hy => (fderivWithin_of_isOpen hV_e_open hy).symm
    exact (hc'.mono hK1_sub).norm
  have hRz_d2 : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ 2 R_z V_e y‖) K1 := by
    have hc : ContinuousOn (iteratedFDerivWithin ℝ 2 R_z V_e) V_e :=
      hRz_cd.continuousOn_iteratedFDerivWithin (m := 2) (WithTop.coe_le_coe.mpr le_top) hV_e_open.uniqueDiffOn
    exact (hc.mono hK1_sub).norm
  have hRz_d2_le : ∀ y ∈ V_e, ‖fderiv ℝ (fderiv ℝ R_z) y‖ ≤ ‖iteratedFDerivWithin ℝ 2 R_z V_e y‖ := by
    intro y hy
    rw [iteratedFDerivWithin_of_isOpen 2 hV_e_open hy]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
    have heq : fderiv ℝ (fderiv ℝ R_z) y v w = iteratedFDeriv ℝ 2 R_z y ![v, w] :=
      (iteratedFDeriv_two_apply R_z y ![v, w]).symm
    rw [heq]
    calc ‖iteratedFDeriv ℝ 2 R_z y ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 R_z y‖ * ∏ i : Fin 2, ‖(![v, w] : Fin 2 → Space e) i‖ :=
          (iteratedFDeriv ℝ 2 R_z y).le_opNorm ![v, w]
      _ = ‖iteratedFDeriv ℝ 2 R_z y‖ * ‖v‖ * ‖w‖ := by
          simp [Fin.prod_univ_two, mul_assoc]
  obtain ⟨y1, _, hy1⟩ := hK1_comp.exists_isMaxOn hK1_ne hRz_d1
  obtain ⟨y2, _, hy2⟩ := hK1_comp.exists_isMaxOn hK1_ne hRz_d2
  let M1 : ℝ := ‖fderiv ℝ R_z y1‖
  let M2 : ℝ := ‖iteratedFDerivWithin ℝ 2 R_z V_e y2‖
  have hM1_nn : 0 ≤ M1 := ContinuousLinearMap.opNorm_nonneg _
  have hM2_nn : 0 ≤ M2 := norm_nonneg _
  have hM1_le : ∀ y ∈ K1, ‖fderiv ℝ R_z y‖ ≤ M1 := fun y hy => hy1 hy
  have hM2_le : ∀ y ∈ K1, ‖fderiv ℝ (fderiv ℝ R_z) y‖ ≤ M2 :=
    fun y hy => (hRz_d2_le y (hK1_sub hy)).trans (hy2 hy)
  have hEz_d1 : ContinuousOn (fun w => ‖fderiv ℝ E_z w‖) B_ρ := by
    have hc : ContinuousOn (fderivWithin ℝ E_z ez.target) ez.target :=
      hEz_cd.continuousOn_fderivWithin ez.open_target.uniqueDiffOn (WithTop.coe_le_coe.mpr le_top)
    have hc' : ContinuousOn (fderiv ℝ E_z) ez.target :=
      hc.congr fun w hw => (fderivWithin_of_isOpen ez.open_target hw).symm
    exact (hc'.mono hB_tgt).norm
  obtain ⟨w_e, _, hw_e⟩ := hB_ρ_comp.exists_isMaxOn hB_ρ_ne hEz_d1
  let ME : ℝ := ‖fderiv ℝ E_z w_e‖
  have hME_nn : 0 ≤ ME := ContinuousLinearMap.opNorm_nonneg _
  have hME_le : ∀ w ∈ B_ρ, ‖fderiv ℝ E_z w‖ ≤ ME := fun w hw => hw_e hw
  let hF0_amb : Space e → Space e := A.embed ∘ F0 ∘ A.retract
  have hF0_c1 : ContDiffOn ℝ 1 hF0_amb A.neighborhood :=
    contDiffOn_embed_comp_retract A (hF0_cd2.of_le (by norm_num))
  have hF0_cont : Continuous (fun x : M => ‖fderiv ℝ hF0_amb (A.embed x)‖) := by
    have hc : ContinuousOn (fderivWithin ℝ hF0_amb A.neighborhood) A.neighborhood :=
      hF0_c1.continuousOn_fderivWithin A.openNeighborhood.uniqueDiffOn le_rfl
    have hc' : ContinuousOn (fderiv ℝ hF0_amb) A.neighborhood :=
      hc.congr fun y hy => (fderivWithin_of_isOpen A.openNeighborhood hy).symm
    exact (hc'.comp_continuous A.embedding.contMDiff.continuous fun x => A.imageInNeighborhood ⟨x, rfl⟩).norm
  obtain ⟨x_f0, _, hx_f0⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF0_cont.continuousOn
  let MF0 : ℝ := ‖fderiv ℝ hF0_amb (A.embed x_f0)‖
  have hMF0_nn : 0 ≤ MF0 := ContinuousLinearMap.opNorm_nonneg _
  have hMF0_le : ∀ x : M, ‖fderiv ℝ hF0_amb (A.embed x)‖ ≤ MF0 := fun x => hx_f0 (mem_univ x)
  let C_chart : ℝ := (M2 * (MF0 + r_e) + M1 + 1) * (ME + 1)
  have hC_chart_pos : 0 < C_chart := by positivity
  let η : ℝ := min r_e (min (η0 / (M1 + 1)) (η1 / C_chart))
  have hη_pos : 0 < η := lt_min hr_e_pos (lt_min (by positivity) (by positivity))
  refine ⟨η, hη_pos, fun {F} hF_cd1 hF_close => ?_⟩
  let hF_amb : Space e → Space e := A.embed ∘ F ∘ A.retract
  have hF_c1 : ContDiffOn ℝ 1 hF_amb A.neighborhood := contDiffOn_embed_comp_retract A hF_cd1
  let G0 : Space d → Space d := ez ∘ F0 ∘ ez.symm
  let G : Space d → Space d := ez ∘ F ∘ ez.symm
  have hF_in_ez : ∀ w ∈ B_ρ, A.embed (F (ez.symm w)) ∈ closedBall (A.embed (F0 (ez.symm w))) r_e := by
    intro w _
    rw [mem_closedBall, dist_eq_norm]
    have h0 := hF_close (ez.symm w) 0 (Nat.zero_le 1)
    rw [norm_iteratedFDeriv_zero_sub, norm_sub_rev] at h0
    simp only [Function.comp_apply] at h0
    rw [A.leftInverse] at h0
    exact h0.le.trans (min_le_left _ _)
  have hF_src : ∀ w ∈ B_ρ, F (ez.symm w) ∈ ez.source := by
    intro w hw
    have hmem := hK1_sub (hK0_ball_K1 w hw (hF_in_ez w hw))
    have := hmem.2
    change A.retract (A.embed (F (ez.symm w))) ∈ ez.source at this
    rwa [A.leftInverse] at this
  have hG_diff_B : ∀ w ∈ B_ρ, DifferentiableAt ℝ G w := by
    intro w hw
    have h1 : ContMDiffAt (Model d) (Model d) 1 (ez.symm : Space d → M) w :=
      (contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt (ez.open_target.mem_nhds (hB_tgt hw))
    have h2 : ContMDiffAt (Model d) (Model d) 1 F (ez.symm w) := hF_cd1.contMDiffAt
    have h3 : ContMDiffAt (Model d) (Model d) 1 (ez : M → Space d) (F (ez.symm w)) :=
      (contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt (ez.open_source.mem_nhds (hF_src w hw))
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp w (h2.comp w h1))).differentiableAt (by norm_num)
  have hG_c_dist : ‖G c - G0 c‖ ≤ η0 := by
    have hc_B : c ∈ B_ρ := mem_closedBall_self hρ_pos.le
    have hG_eq : G c = R_z (A.embed (F (ez.symm c))) := by
      change ez (F (ez.symm c)) = ez (A.retract (A.embed (F (ez.symm c))))
      rw [A.leftInverse]
    have hG0_eq : G0 c = R_z (A.embed (F0 (ez.symm c))) := by
      change ez (F0 (ez.symm c)) = ez (A.retract (A.embed (F0 (ez.symm c))))
      rw [A.leftInverse]
    rw [hG_eq, hG0_eq]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hRz_cd.contDiffAt (hV_e_open.mem_nhds (hK1_sub (hK0_ball_K1 c hc_B hy)))).differentiableAt (by simp))
      (fun y hy => hM1_le y (hK0_ball_K1 c hc_B hy)) (convex_closedBall _ _)
      (mem_closedBall_self hr_e_pos.le) (hF_in_ez c hc_B)
    have h0 := hF_close (ez.symm c) 0 (Nat.zero_le 1)
    rw [norm_iteratedFDeriv_zero_sub, norm_sub_rev] at h0
    simp only [Function.comp_apply] at h0
    rw [A.leftInverse] at h0
    have hη1' : η ≤ η0 / (M1 + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc ‖R_z (A.embed (F (ez.symm c))) - R_z (A.embed (F0 (ez.symm c)))‖
        ≤ M1 * ‖A.embed (F (ez.symm c)) - A.embed (F0 (ez.symm c))‖ := hmvt
      _ ≤ M1 * η := mul_le_mul_of_nonneg_left h0.le hM1_nn
      _ ≤ (M1 + 1) * (η0 / (M1 + 1)) := mul_le_mul (by linarith) hη1' hη_pos.le (by positivity)
      _ = η0 := by field_simp
  have hG_fderiv_close : ∀ w ∈ B_ρ, ‖fderiv ℝ G w - fderiv ℝ G0 w‖ ≤ η1 := by
    intro w hw
    have hG_eq : G = R_z ∘ (hF_amb ∘ E_z) := by
      funext u
      change ez (F (ez.symm u)) = ez (A.retract (A.embed (F (A.retract (A.embed (ez.symm u))))))
      rw [A.leftInverse, A.leftInverse]
    have hG0_eq : G0 = R_z ∘ (hF0_amb ∘ E_z) := by
      funext u
      change ez (F0 (ez.symm u)) = ez (A.retract (A.embed (F0 (A.retract (A.embed (ez.symm u))))))
      rw [A.leftInverse, A.leftInverse]
    have hdEz : DifferentiableAt ℝ E_z w :=
      (hEz_cd.contDiffAt (ez.open_target.mem_nhds (hB_tgt hw))).differentiableAt (by simp)
    have hEz_w : E_z w = A.embed (ez.symm w) := rfl
    have hdF : DifferentiableAt ℝ hF_amb (E_z w) :=
      (hF_c1.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨ez.symm w, rfl⟩))).differentiableAt (by norm_num)
    have hdF0 : DifferentiableAt ℝ hF0_amb (E_z w) :=
      (hF0_c1.contDiffAt (A.openNeighborhood.mem_nhds (A.imageInNeighborhood ⟨ez.symm w, rfl⟩))).differentiableAt (by norm_num)
    have hF_Ezw : hF_amb (E_z w) = A.embed (F (ez.symm w)) := by
      change A.embed (F (A.retract (A.embed (ez.symm w)))) = A.embed (F (ez.symm w))
      rw [A.leftInverse]
    have hF0_Ezw : hF0_amb (E_z w) = A.embed (F0 (ez.symm w)) := by
      change A.embed (F0 (A.retract (A.embed (ez.symm w)))) = A.embed (F0 (ez.symm w))
      rw [A.leftInverse]
    have hdRz_F : DifferentiableAt ℝ R_z (hF_amb (E_z w)) := by
      rw [hF_Ezw]
      exact (hRz_cd.contDiffAt (hV_e_open.mem_nhds (hK1_sub (hK0_ball_K1 w hw (hF_in_ez w hw))))).differentiableAt (by simp)
    have hdRz_F0 : DifferentiableAt ℝ R_z (hF0_amb (E_z w)) := by
      rw [hF0_Ezw]
      exact (hRz_cd.contDiffAt (hV_e_open.mem_nhds (hK1_sub (hK0_ball_K1 w hw (mem_closedBall_self hr_e_pos.le))))).differentiableAt (by simp)
    have hfd_G : fderiv ℝ G w =
        ((fderiv ℝ R_z (A.embed (F (ez.symm w)))).comp
          (fderiv ℝ hF_amb (A.embed (ez.symm w)))).comp (fderiv ℝ E_z w) := by
      rw [hG_eq, fderiv_comp w hdRz_F (hdF.comp w hdEz), fderiv_comp w hdF hdEz]
      simp only [Function.comp_apply]
      rw [hF_Ezw, hEz_w, ContinuousLinearMap.comp_assoc]
    have hfd_G0 : fderiv ℝ G0 w =
        ((fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
          (fderiv ℝ hF0_amb (A.embed (ez.symm w)))).comp (fderiv ℝ E_z w) := by
      rw [hG0_eq, fderiv_comp w hdRz_F0 (hdF0.comp w hdEz), fderiv_comp w hdF0 hdEz]
      simp only [Function.comp_apply]
      rw [hF0_Ezw, hEz_w, ContinuousLinearMap.comp_assoc]
    rw [hfd_G, hfd_G0]
    have hfactor :
        ((fderiv ℝ R_z (A.embed (F (ez.symm w)))).comp (fderiv ℝ hF_amb (A.embed (ez.symm w)))).comp (fderiv ℝ E_z w) -
        ((fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp (fderiv ℝ hF0_amb (A.embed (ez.symm w)))).comp (fderiv ℝ E_z w) =
        ((fderiv ℝ R_z (A.embed (F (ez.symm w))) - fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
            (fderiv ℝ hF_amb (A.embed (ez.symm w))) +
          (fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
            (fderiv ℝ hF_amb (A.embed (ez.symm w)) - fderiv ℝ hF0_amb (A.embed (ez.symm w)))).comp
          (fderiv ℝ E_z w) := by
      ext v; simp [sub_eq_add_neg]
    rw [hfactor]
    have h0 := hF_close (ez.symm w) 0 (Nat.zero_le 1)
    rw [norm_iteratedFDeriv_zero_sub, norm_sub_rev] at h0
    simp only [Function.comp_apply] at h0
    rw [A.leftInverse] at h0
    have h1 := hF_close (ez.symm w) 1 le_rfl
    rw [norm_iteratedFDeriv_one_sub, norm_sub_rev] at h1
    have hRz_lip : ‖fderiv ℝ R_z (A.embed (F (ez.symm w))) - fderiv ℝ R_z (A.embed (F0 (ez.symm w)))‖ ≤
        M2 * ‖A.embed (F (ez.symm w)) - A.embed (F0 (ez.symm w))‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => ?_)
        (fun y hy => hM2_le y (hK0_ball_K1 w hw hy)) (convex_closedBall _ _)
        (mem_closedBall_self hr_e_pos.le) (hF_in_ez w hw)
      have hd1 := (hRz_cd.contDiffAt (hV_e_open.mem_nhds (hK1_sub (hK0_ball_K1 w hw hy)))).fderiv_right (m := 1)
        (show (1 : WithTop ℕ∞) + 1 ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
      exact hd1.differentiableAt (by norm_num)
    have hF_norm : ‖fderiv ℝ hF_amb (A.embed (ez.symm w))‖ ≤ MF0 + r_e := by
      have htr := norm_le_norm_add_norm_sub' (fderiv ℝ hF_amb (A.embed (ez.symm w))) (fderiv ℝ hF0_amb (A.embed (ez.symm w)))
      linarith [hMF0_le (ez.symm w), h1, min_le_left r_e (min (η0 / (M1 + 1)) (η1 / C_chart))]
    have hterm1 : ‖(fderiv ℝ R_z (A.embed (F (ez.symm w))) - fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
          (fderiv ℝ hF_amb (A.embed (ez.symm w)))‖ ≤ M2 * (MF0 + r_e) * η := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hlip : ‖fderiv ℝ R_z (A.embed (F (ez.symm w))) - fderiv ℝ R_z (A.embed (F0 (ez.symm w)))‖ ≤ M2 * η :=
        hRz_lip.trans (mul_le_mul_of_nonneg_left h0.le hM2_nn)
      calc _ ≤ (M2 * η) * (MF0 + r_e) := mul_le_mul hlip hF_norm (norm_nonneg _) (mul_nonneg hM2_nn hη_pos.le)
        _ = M2 * (MF0 + r_e) * η := by ring
    have hterm2 : ‖(fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
          (fderiv ℝ hF_amb (A.embed (ez.symm w)) - fderiv ℝ hF0_amb (A.embed (ez.symm w)))‖ ≤ M1 * η := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul (hM1_le _ (hK0_ball_K1 w hw (mem_closedBall_self hr_e_pos.le))) h1.le
        (norm_nonneg _) hM1_nn
    have hη2 : η ≤ η1 / C_chart := le_trans (min_le_right _ _) (min_le_right _ _)
    calc ‖((fderiv ℝ R_z (A.embed (F (ez.symm w))) - fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
              (fderiv ℝ hF_amb (A.embed (ez.symm w))) +
            (fderiv ℝ R_z (A.embed (F0 (ez.symm w)))).comp
              (fderiv ℝ hF_amb (A.embed (ez.symm w)) - fderiv ℝ hF0_amb (A.embed (ez.symm w)))).comp
            (fderiv ℝ E_z w)‖
        ≤ (M2 * (MF0 + r_e) * η + M1 * η) * ME := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) (hME_le w hw)
            (norm_nonneg _) (by positivity)
      _ ≤ C_chart * η := by
          have : (M2 * (MF0 + r_e) * η + M1 * η) * ME = (M2 * (MF0 + r_e) + M1) * ME * η := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
          have h1' : M2 * (MF0 + r_e) + M1 ≤ M2 * (MF0 + r_e) + M1 + 1 := by linarith
          have h2' : ME ≤ ME + 1 := by linarith
          exact mul_le_mul h1' h2' hME_nn (by positivity)
      _ ≤ C_chart * (η1 / C_chart) := mul_le_mul_of_nonneg_left hη2 hC_chart_pos.le
      _ = η1 := by field_simp
  exact ⟨hF_src, hG_diff_B, hG_c_dist, hG_fderiv_close⟩

omit [T2Space M] in
/-- A non-degenerate periodic point of `q0` inside an open set `U` persists inside `U` for all
sufficiently `C^1`-close diffeomorphisms `q`. -/
lemma persist_periodic_of_nondeg (A : AmbientModel d e M) {r : ℕ∞} (hr : 2 ≤ r)
    (q0 : Diffeomorphism d M r) (U : Set M) (hU : IsOpen U)
    (z : M) (hzU : z ∈ U) (m : ℕ) (hm : 0 < m) (hper : (q0.equiv^[m]) z = z)
    (hnondeg : Function.Injective
      (fderiv ℝ (chartAt (Space d) z ∘ (q0.equiv^[m]) ∘ (chartAt (Space d) z).symm)
        (chartAt (Space d) z z) - ContinuousLinearMap.id ℝ (Space d))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Diffeomorphism d M r, A.Close 1 δ q0.equiv q.equiv →
      (U ∩ periodic q.equiv).Nonempty := by
  let ez := chartAt (Space d) z
  let c : Space d := ez z
  let F0 : M → M := q0.equiv^[m]
  have hF0_cd2 : ContMDiff (Model d) (Model d) 2 F0 :=
    contMDiff_iterate (q0.smooth.of_le (WithTop.coe_le_coe.mpr hr)) m
  let G0 : Space d → Space d := ez ∘ F0 ∘ ez.symm
  have hG0_c : G0 c = c := by
    simp [G0, c, ez.left_inv (mem_chart_source _ z), F0, hper]
  let D0 : Space d →L[ℝ] Space d := fderiv ℝ G0 c - ContinuousLinearMap.id ℝ (Space d)
  have hD0_bij : Function.Bijective D0 :=
    ⟨hnondeg, LinearMap.injective_iff_surjective.mp hnondeg⟩
  let L : Space d ≃L[ℝ] Space d :=
    (LinearEquiv.ofBijective D0.toLinearMap hD0_bij).toContinuousLinearEquiv
  have hL_eq : (L : Space d →L[ℝ] Space d) = fderiv ℝ G0 c - ContinuousLinearMap.id ℝ (Space d) :=
    ContinuousLinearMap.ext fun _ => rfl
  let K_L : ℝ := ‖(L.symm : Space d →L[ℝ] Space d)‖
  have hKL_nn : 0 ≤ K_L := ContinuousLinearMap.opNorm_nonneg _
  let W_dom : Set (Space d) := ez.target ∩ ez.symm ⁻¹' (U ∩ F0 ⁻¹' ez.source)
  have hW_dom_open : IsOpen W_dom :=
    ez.continuousOn_invFun.isOpen_inter_preimage ez.open_target
      (hU.inter (ez.open_source.preimage hF0_cd2.continuous))
  have hc_W : c ∈ W_dom :=
    ⟨ez.map_source (mem_chart_source _ z), by
      change ez.symm (ez z) ∈ U ∧ F0 (ez.symm (ez z)) ∈ ez.source
      rw [ez.left_inv (mem_chart_source _ z)]
      refine ⟨hzU, ?_⟩
      rw [show F0 z = z from hper]
      exact mem_chart_source _ z⟩
  have hG0_cd_W : ContDiffOn ℝ 2 G0 W_dom := by
    intro w hw
    have h1 : ContMDiffAt (Model d) (Model d) 2 (ez.symm : Space d → M) w :=
      (contMDiffOn_chart_symm (I := Model d) (x := z)).contMDiffAt (ez.open_target.mem_nhds hw.1)
    have h2 : ContMDiffAt (Model d) (Model d) 2 F0 (ez.symm w) := hF0_cd2.contMDiffAt
    have h3 : ContMDiffAt (Model d) (Model d) 2 (ez : M → Space d) (F0 (ez.symm w)) :=
      (contMDiffOn_chart (I := Model d) (x := z)).contMDiffAt (ez.open_source.mem_nhds hw.2.2)
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp w (h2.comp w h1))).contDiffWithinAt
  have hG0_fderiv_cont : ContinuousAt (fderiv ℝ G0) c := by
    have hc1 : ContinuousOn (fderivWithin ℝ G0 W_dom) W_dom :=
      hG0_cd_W.continuousOn_fderivWithin hW_dom_open.uniqueDiffOn (by norm_num)
    have hc2 : ContinuousOn (fderiv ℝ G0) W_dom :=
      hc1.congr fun w hw => (fderivWithin_of_isOpen hW_dom_open hw).symm
    exact hc2.continuousAt (hW_dom_open.mem_nhds hc_W)
  have hball_nhds : {w | w ∈ W_dom ∧ ‖fderiv ℝ G0 w - fderiv ℝ G0 c‖ < 1 / (4 * (K_L + 1))} ∈ 𝓝 c := by
    refine Filter.inter_mem (hW_dom_open.mem_nhds hc_W) ?_
    have hcont_n : ContinuousAt (fun w => ‖fderiv ℝ G0 w - fderiv ℝ G0 c‖) c :=
      (hG0_fderiv_cont.sub continuousAt_const).norm
    have h0 : ‖fderiv ℝ G0 c - fderiv ℝ G0 c‖ < 1 / (4 * (K_L + 1)) := by
      simp only [sub_self, norm_zero]
      positivity
    exact hcont_n.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hball_nhds
  have hB_ρ_W : closedBall c ρ ⊆ W_dom := fun w hw => (hρ_sub hw).1
  have hG0_osc : ∀ w ∈ closedBall c ρ, ‖fderiv ℝ G0 w - fderiv ℝ G0 c‖ ≤ 1 / (4 * (K_L + 1)) :=
    fun w hw => (hρ_sub hw).2.le
  obtain ⟨η, hη_pos, hchart⟩ := chart_c1_close_of_ambient A z hF0_cd2 hρ_pos
    (fun w hw => (hB_ρ_W hw).1) (fun w hw => (hB_ρ_W hw).2.2)
    (show 0 < ρ / (4 * (K_L + 1)) by positivity) (show 0 < 1 / (4 * (K_L + 1)) by positivity)
  obtain ⟨δ, hδ_pos, hiter⟩ := c1_iterate_close A
    (q0.smooth.of_le (WithTop.coe_le_coe.mpr hr)) m hη_pos
  refine ⟨δ, hδ_pos, fun q hq_close => ?_⟩
  let F : M → M := q.equiv^[m]
  have hF_cd1 : ContMDiff (Model d) (Model d) 1 F :=
    contMDiff_iterate (q.smooth.of_le (WithTop.coe_le_coe.mpr (le_trans (by norm_num) hr))) m
  have hF_close : A.Close 1 η F0 F :=
    hiter (q.smooth.of_le (WithTop.coe_le_coe.mpr (le_trans (by norm_num) hr))) hq_close
  obtain ⟨hF_src, hG_diff_B, hG_c_dist, hG_fderiv_close⟩ := hchart hF_cd1 hF_close
  obtain ⟨w_star, hw_star_mem, hG_fix⟩ := newton_fixed_point_ball hρ_pos hG0_c L hL_eq
    hG_diff_B hG0_osc hG_c_dist hG_fderiv_close
  let z_star : M := ez.symm w_star
  refine ⟨z_star, (hB_ρ_W hw_star_mem).2.1, m, hm, ?_⟩
  have hez_eq : ez ((q.equiv^[m]) z_star) = ez z_star := by
    change (ez ∘ F ∘ ez.symm) w_star = ez (ez.symm w_star)
    rw [hG_fix, ez.right_inv (hB_ρ_W hw_star_mem).1]
  have := congrArg ez.symm hez_eq
  rwa [ez.left_inv (hF_src w_star hw_star_mem), ez.left_inv (ez.map_target (hB_ρ_W hw_star_mem).1)] at this

end PieceD

/-! ### Piece E: Baire nested-balls assembly proving `H1` -/

section PieceE

variable {d e : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (Space d) M] [IsManifold (Model d) ∞ M]

omit [T2Space M] [IsManifold (Model d) ∞ M] in
private lemma close_uniform_gap (A : AmbientModel d e M) {r : ℕ∞}
    {f g : Diffeomorphism d M r} {k : ℕ} (hk : (k : ℕ∞) ≤ r) {ε : ℝ}
    (hclose : A.Close k ε f.equiv g.equiv) :
    ∃ M_dist : ℝ, M_dist < ε ∧
      ∀ (x : M) (j : ℕ), j ≤ k →
        ‖iteratedFDeriv ℝ j (A.embed ∘ f.equiv ∘ A.retract) (A.embed x) -
          iteratedFDeriv ℝ j (A.embed ∘ g.equiv ∘ A.retract) (A.embed x)‖ ≤ M_dist := by
  have hmax_j : ∀ j : ℕ, j ≤ k → ∃ mj : ℝ, mj < ε ∧
      ∀ x : M, ‖iteratedFDeriv ℝ j (A.embed ∘ f.equiv ∘ A.retract) (A.embed x) -
        iteratedFDeriv ℝ j (A.embed ∘ g.equiv ∘ A.retract) (A.embed x)‖ ≤ mj := by
    intro j hjk
    have hjr : (j : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (le_trans (Nat.cast_le.mpr hjk) hk)
    have hcf : ContinuousOn (iteratedFDerivWithin ℝ j (A.embed ∘ f.equiv ∘ A.retract) A.neighborhood) A.neighborhood :=
      (contDiffOn_embed_comp_retract A f.smooth).continuousOn_iteratedFDerivWithin hjr A.openNeighborhood.uniqueDiffOn
    have hcg : ContinuousOn (iteratedFDerivWithin ℝ j (A.embed ∘ g.equiv ∘ A.retract) A.neighborhood) A.neighborhood :=
      (contDiffOn_embed_comp_retract A g.smooth).continuousOn_iteratedFDerivWithin hjr A.openNeighborhood.uniqueDiffOn
    have hcf' : ContinuousOn (iteratedFDeriv ℝ j (A.embed ∘ f.equiv ∘ A.retract)) A.neighborhood :=
      hcf.congr fun y hy => (iteratedFDerivWithin_of_isOpen j A.openNeighborhood hy).symm
    have hcg' : ContinuousOn (iteratedFDeriv ℝ j (A.embed ∘ g.equiv ∘ A.retract)) A.neighborhood :=
      hcg.congr fun y hy => (iteratedFDerivWithin_of_isOpen j A.openNeighborhood hy).symm
    have hcont : Continuous (fun x : M =>
        ‖iteratedFDeriv ℝ j (A.embed ∘ f.equiv ∘ A.retract) (A.embed x) -
          iteratedFDeriv ℝ j (A.embed ∘ g.equiv ∘ A.retract) (A.embed x)‖) :=
      ((hcf'.sub hcg').comp_continuous A.embedding.contMDiff.continuous
        fun x => A.imageInNeighborhood ⟨x, rfl⟩).norm
    obtain ⟨xj, _, hxj⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
    exact ⟨_, hclose xj j hjk, fun x => hxj (mem_univ x)⟩
  choose mj hmj_lt hmj_le using hmax_j
  have hrange_ne : (Finset.range (k + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  let M_dist : ℝ := (Finset.range (k + 1)).sup' hrange_ne
    (fun j => if hj : j ≤ k then mj j hj else 0)
  refine ⟨M_dist, ?_, ?_⟩
  · refine (Finset.sup'_lt_iff hrange_ne).mpr fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hjk, ↓reduceDIte]
    exact hmj_lt j hjk
  · intro x j hjk
    have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
    have hle := Finset.le_sup' (fun i => if hi : i ≤ k then mj i hi else 0) hmem
    simp only [hjk, ↓reduceDIte] at hle
    exact (hmj_le j hjk x).trans hle

theorem H1_proof : OMA.R_opg_c_r_stability_conjecture_R1_H2_R1_H1_R1.H1 := by
  classical
  intro d e _ _ M _ _ _ _ _ _ A r hr f k ε hk hε
  -- Step 1: Enumerate a countable topological basis B : ℕ → Set M
  have : SecondCountableTopology M := A.embedding.isEmbedding.secondCountableTopology
  let cb := TopologicalSpace.countableBasis M
  have hcb_basis : TopologicalSpace.IsTopologicalBasis cb :=
    TopologicalSpace.isBasis_countableBasis M
  have hcb_count : cb.Countable := TopologicalSpace.countable_countableBasis M
  have hcb_ne : cb.Nonempty := by
    obtain ⟨x0⟩ := ‹Nonempty M›
    obtain ⟨U, hU_cb, _, _⟩ := hcb_basis.exists_subset_of_mem_open (mem_univ x0) isOpen_univ
    exact ⟨U, hU_cb⟩
  obtain ⟨B, hB_range⟩ := hcb_count.exists_eq_range hcb_ne
  have hB_open : ∀ n : ℕ, IsOpen (B n) := fun n =>
    hcb_basis.isOpen (hB_range ▸ mem_range_self n)
  have hB_basis : ∀ (W : Set M) (x : M), IsOpen W → x ∈ W → ∃ n : ℕ, x ∈ B n ∧ B n ⊆ W := by
    intro W x hW hxW
    obtain ⟨U, hU_cb, hxU, hUW⟩ := hcb_basis.exists_subset_of_mem_open hxW hW
    rw [hB_range] at hU_cb
    obtain ⟨n, rfl⟩ := hU_cb
    exact ⟨n, hxU, hUW⟩
  -- Step 2: Cofinal monotone sequence k_seq : ℕ → ℕ bounded by r with k ≤ k_seq n and 1 ≤ k_seq n
  have hk_seq_ex : ∃ k_seq : ℕ → ℕ,
      (∀ n, (k_seq n : ℕ∞) ≤ r) ∧ Monotone k_seq ∧
      (∀ j : ℕ, (j : ℕ∞) ≤ r → ∃ N, j ≤ k_seq N) ∧
      (∀ n, k ≤ k_seq n) ∧ (∀ n, 1 ≤ k_seq n) := by
    cases r with
    | top =>
      refine ⟨fun n => max (max k 1) n, fun _ => le_top,
        fun a b hab => max_le_max_left _ hab,
        fun j _ => ⟨j, le_max_right _ _⟩,
        fun _ => le_trans (le_max_left _ _) (le_max_left _ _),
        fun _ => le_trans (le_max_right _ _) (le_max_left _ _)⟩
    | coe R =>
      have hkR : k ≤ R := Nat.cast_le.mp hk
      have h2R : 2 ≤ R := Nat.cast_le.mp hr
      refine ⟨fun _ => R, fun _ => le_rfl, fun _ _ _ => le_rfl,
        fun j hj => ⟨0, Nat.cast_le.mp hj⟩,
        fun _ => hkR, fun _ => le_trans (by norm_num) h2R⟩
  obtain ⟨k_seq, hk_le, hk_mono, hk_cof, hk_ge_k, hk_ge_1⟩ := hk_seq_ex
  -- Step 3: C^1 diffeomorphism radius δ_diff around f
  obtain ⟨δ_diff, hδ_diff_pos, hclose_diff⟩ := close_is_diffeomorphism A hr f
  -- Step 4: Inductively construct (g_n, ε_n) along the basis B n
  let StepState := Diffeomorphism d M r × {η : ℝ // 0 < η}
  let P_pred : ℕ → StepState → Prop := fun n st =>
    ∃ q : Diffeomorphism d M r,
      A.Close (k_seq n) (st.2.1 / 2) st.1.equiv q.equiv ∧ (B n ∩ periodic q.equiv).Nonempty
  have hstep_choice : ∀ (n : ℕ) (st : StepState),
      ∃ st' : StepState,
        A.Close (k_seq n) (st.2.1 / 2) st.1.equiv st'.1.equiv ∧
        st'.2.1 ≤ st.2.1 / 4 ∧
        (P_pred n st → ∀ g : Diffeomorphism d M r, A.Close 1 st'.2.1 st'.1.equiv g.equiv →
          (B n ∩ periodic g.equiv).Nonempty) ∧
        (¬ P_pred n st → st'.1 = st.1 ∧ st'.2.1 = st.2.1 / 4) := by
    intro n st
    by_cases hP : P_pred n st
    · have hP_saved : P_pred n st := hP
      obtain ⟨q, hq_close, z, hzB, hz_per⟩ := hP
      obtain ⟨M_dist, hM_lt, hM_le⟩ := close_uniform_gap A (hk_le n) hq_close
      let gap : ℝ := st.2.1 / 2 - M_dist
      have hgap_pos : 0 < gap := sub_pos.mpr hM_lt
      obtain ⟨q', m, hq'_close, hm_pos, hq'_per, hq'_nondeg⟩ :=
        perturb_periodic_nondeg A hr q z hz_per (k_seq n) (hk_le n) gap hgap_pos
      obtain ⟨δ_p, hδ_p_pos, hpersist⟩ :=
        persist_periodic_of_nondeg A hr q' (B n) (hB_open n) z hzB m hm_pos hq'_per hq'_nondeg
      let ε' : ℝ := min (st.2.1 / 4) δ_p
      have hε'_pos : 0 < ε' := lt_min (by linarith [st.2.2]) hδ_p_pos
      refine ⟨(q', ⟨ε', hε'_pos⟩), ?_, min_le_left _ _, ?_, fun hnot => (hnot hP_saved).elim⟩
      · intro x j hjk
        have h1 := hM_le x j hjk
        have h2 := hq'_close x j hjk
        dsimp only [gap] at h2
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (iteratedFDeriv ℝ j (A.embed ∘ st.1.equiv ∘ A.retract) (A.embed x))
          (iteratedFDeriv ℝ j (A.embed ∘ q.equiv ∘ A.retract) (A.embed x))
          (iteratedFDeriv ℝ j (A.embed ∘ q'.equiv ∘ A.retract) (A.embed x))
        dsimp only
        linarith
      · intro _ g hg_close
        exact hpersist g fun x j hj => lt_of_lt_of_le (hg_close x j hj) (min_le_right _ _)
    · refine ⟨(st.1, ⟨st.2.1 / 4, by linarith [st.2.2]⟩), ?_, le_rfl,
        fun h => (hP h).elim, fun _ => ⟨rfl, rfl⟩⟩
      intro x j _
      simp [half_pos st.2.2]
  choose next_st hnext_close hnext_quarter hnext_yes hnext_no using hstep_choice
  let seq : ℕ → StepState := Nat.rec (f, ⟨min ε δ_diff, lt_min hε hδ_diff_pos⟩) next_st
  let g_seq : ℕ → Diffeomorphism d M r := fun n => (seq n).1
  let ε_seq : ℕ → ℝ := fun n => (seq n).2.1
  have hε_pos : ∀ n, 0 < ε_seq n := fun n => (seq n).2.2
  have hε_quarter : ∀ n, ε_seq (n + 1) ≤ ε_seq n / 4 := fun n => hnext_quarter n (seq n)
  have hε_geom : ∀ m i : ℕ, ε_seq (m + i) ≤ ε_seq m * ((1 / 4 : ℝ) ^ i) := by
    intro m i
    induction i with
    | zero => simp
    | succ i ih =>
      calc ε_seq (m + (i + 1)) = ε_seq ((m + i) + 1) := by rw [add_assoc]
        _ ≤ ε_seq (m + i) / 4 := hε_quarter (m + i)
        _ ≤ (ε_seq m * (1 / 4 : ℝ) ^ i) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = ε_seq m * (1 / 4 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
  let δ_seq : ℕ → ℝ := fun n => ε_seq n / 2
  have hδ_pos : ∀ n, 0 < δ_seq n := fun n => half_pos (hε_pos n)
  have hδ_sum : Summable δ_seq := by
    refine Summable.of_nonneg_of_le (fun n => (hδ_pos n).le) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (ε_seq 0 / 2))
    have h1 := hε_geom 0 n
    simp only [zero_add] at h1
    change ε_seq n / 2 ≤ (ε_seq 0 / 2) * (1 / 4 : ℝ) ^ n
    linarith
  have htail_le : ∀ m : ℕ, (∑' i, δ_seq (m + i)) ≤ (2 / 3) * ε_seq m := by
    intro m
    have hsum_geom : Summable (fun i : ℕ => (ε_seq m / 2) * (1 / 4 : ℝ) ^ i) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
    have hsum_shift : Summable (fun i : ℕ => δ_seq (m + i)) :=
      hδ_sum.comp_injective (add_right_injective m)
    have hle : (∑' i, δ_seq (m + i)) ≤ ∑' i : ℕ, (ε_seq m / 2) * (1 / 4 : ℝ) ^ i :=
      hsum_shift.tsum_le_tsum (fun i => by
        change ε_seq (m + i) / 2 ≤ (ε_seq m / 2) * (1 / 4 : ℝ) ^ i
        linarith [hε_geom m i]) hsum_geom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)] at hle
    linarith
  -- Step 5: Extract smooth limit g_lim via Piece A and upgrade to Diffeomorphism via Piece B
  obtain ⟨g_lim, hg_lim_cd, hg_lim_bd⟩ := ambient_limit_smooth A g_seq k_seq δ_seq
    hk_le hk_mono hk_cof hδ_pos hδ_sum (fun n => hnext_close n (seq n))
  have hg_close_f : A.Close (k_seq 0) (ε_seq 0) f.equiv g_lim := by
    intro x j hj
    have h1 := hg_lim_bd 0 j hj x
    simp only [zero_add] at h1
    have h2 : (∑' i, δ_seq i) ≤ (2 / 3) * ε_seq 0 := by simpa using htail_le 0
    have h3 : (2 / 3) * ε_seq 0 < ε_seq 0 := by linarith [hε_pos 0]
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hg_close_diff : A.Close 1 δ_diff f.equiv g_lim := fun x j hj =>
    lt_of_lt_of_le (hg_close_f x j (hj.trans (hk_ge_1 0))) (min_le_right ε δ_diff)
  obtain ⟨g, hg_eq⟩ := hclose_diff hg_lim_cd hg_close_diff
  -- Step 6: Verify A.Close k ε f.equiv g.equiv and the gap persistence property
  refine ⟨g, ?_, ?_⟩
  · intro x j hj
    rw [hg_eq]
    exact lt_of_lt_of_le (hg_close_f x j (hj.trans (hk_ge_k 0))) (min_le_left ε δ_diff)
  · intro x hx_nclos
    obtain ⟨n, hxBn, hBn_sub⟩ :=
      hB_basis (closure (periodic g.equiv))ᶜ x isClosed_closure.isOpen_compl hx_nclos
    have hBn_disj_g : Disjoint (B n) (periodic g.equiv) := by
      rw [Set.disjoint_left]
      intro y hyB hy_per
      exact hBn_sub hyB (subset_closure hy_per)
    have hnotP : ¬ P_pred n (seq n) := by
      intro hP
      have hg_close_succ : A.Close 1 (ε_seq (n + 1)) (g_seq (n + 1)).equiv g.equiv := by
        intro w j hj
        rw [hg_eq, norm_sub_rev]
        have h1 := hg_lim_bd (n + 1) j (hj.trans (hk_ge_1 (n + 1))) w
        have h2 := htail_le (n + 1)
        have h3 : (2 / 3) * ε_seq (n + 1) < ε_seq (n + 1) := by linarith [hε_pos (n + 1)]
        exact lt_of_le_of_lt (h1.trans h2) h3
      have hne := hnext_yes n (seq n) hP g hg_close_succ
      obtain ⟨y, hyB, hyP⟩ := hne
      exact Set.disjoint_left.mp hBn_disj_g hyB hyP
    obtain ⟨hg_same, hε_same⟩ := hnext_no n (seq n) hnotP
    refine ⟨B n, k_seq n, ε_seq n / 4, hB_open n, hxBn, hk_le n, by linarith [hε_pos n], ?_⟩
    intro q hq_close
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : (B n ∩ periodic q.equiv).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    apply hnotP
    refine ⟨q, ?_, hne'⟩
    intro w j hjk
    have hgn_g : ‖iteratedFDeriv ℝ j (A.embed ∘ (g_seq n).equiv ∘ A.retract) (A.embed w) -
        iteratedFDeriv ℝ j (A.embed ∘ g.equiv ∘ A.retract) (A.embed w)‖ ≤ ε_seq n / 6 := by
      rw [hg_eq, norm_sub_rev]
      have h1 := hg_lim_bd (n + 1) j (hjk.trans (hk_mono (Nat.le_succ n))) w
      have h2 := htail_le (n + 1)
      have hgs : g_seq (n + 1) = g_seq n := hg_same
      have hes : ε_seq (n + 1) = ε_seq n / 4 := hε_same
      rw [hgs] at h1
      rw [hes] at h2
      linarith
    have hg_q := hq_close w j hjk
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (iteratedFDeriv ℝ j (A.embed ∘ (g_seq n).equiv ∘ A.retract) (A.embed w))
      (iteratedFDeriv ℝ j (A.embed ∘ g.equiv ∘ A.retract) (A.embed w))
      (iteratedFDeriv ℝ j (A.embed ∘ q.equiv ∘ A.retract) (A.embed w))
    linarith [hε_pos n]

end PieceE

end
end CRStabilityH1Proof

theorem OMA.solution : OMA.R_opg_c_r_stability_conjecture_R1_H2_R1_H1_R1.H1 :=
  CRStabilityH1Proof.H1_proof
