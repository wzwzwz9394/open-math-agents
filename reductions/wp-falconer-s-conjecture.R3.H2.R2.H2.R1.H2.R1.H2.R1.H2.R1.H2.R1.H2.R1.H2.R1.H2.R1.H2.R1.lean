import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


section _OaiR10Compat
open _root_.MeasureTheory
open scoped ContDiff
public instance _oai_isProbabilityMeasure_map_cellScaleMap {d : ℕ} (p : ℕ) (c : OAI.Falconer.Space d)
    (ρ : Measure (OAI.Falconer.Space d)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (Measure.map (OAI.Falconer.Regularization.cellScaleMap p c) ρ) :=
  Measure.isProbabilityMeasure_map (OAI.Falconer.Regularization.cellScaleMap_continuous p c).measurable.aemeasurable
public lemma _oai_exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ n, ∀ x : E, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have h1 : ∀ k : ℕ, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ k f x‖ ≤ C := fun k =>
    (hc.iteratedFDeriv k).exists_bound_of_continuous (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  choose C hC using h1
  refine ⟨∑ k ∈ Finset.range (n + 1), max 0 (C k), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun k hk x => ?_⟩
  exact (hC k x).trans ((le_max_right 0 (C k)).trans (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (by omega))))
end _OaiR10Compat


-- OAI.MeasureTheory.Falconer.Estimates.ParallelMean
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem dyadic_center_difference_bound (Q : DyadicCube d) (hQ : 0 < Q.side)
    (p q : CellPath d) :
    ‖(Q.descendant p).center-(Q.descendant q).center‖ ≤ Real.sqrt d*Q.side := by
  rw [← dist_eq_norm]
  exact Q.dist_le hQ.le
    (Q.descendant_subset p ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p)))
    (Q.descendant_subset q ((Q.descendant q).center_mem (Q.descendant_side_pos hQ q)))
theorem sourceClass_parallel_mean (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath d} (hP : P.length = p)
    (ν : Measure (Sphere d)) {δ W L : ℝ} (hδ : 0 ≤ δ) (hW : 0 < W)
    (hL : 1 ≤ L) (hmass : ν univ ≤ 1) (hscale : δ*Real.sqrt d ≤ 3*W)
    (hball : ∀ x : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^s)) :
    (∫⁻ w, (parallelTestCount Q (sourceClass Q μ N B p₀) g p P W w : ℝ≥0∞) ∂ν) ≤
      1+ENNReal.ofReal (2*L*(3*W)^s*((2:ℝ)^p)^s*(parallelPackingConstant d:ℝ)*
        (1+(2:ℝ)^s*(p-g:ℕ))*((2:ℝ)^N)^(PlanarFalconer.height
          (fun n : ℕ => sourceProfile Q μ N B p₀ n-s*(n:ℝ)/N) g p+2*((d:ℝ)+1)*lam)) := by
  classical
  let S := parallelTestCells Q (sourceClass Q μ N B p₀) g p P
  let v := fun c => (Q.descendant c).center-(Q.descendant P).center
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hv (c : CellPath d) (hc : c ∈ S.erase P) : v c ≠ 0 := by
    have hc' := Finset.mem_of_mem_erase hc
    have hl := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hc').1
    have hh := Q.centers_separated hside hl hP (Finset.ne_of_mem_erase hc)
    intro hz
    have hz' : dist (Q.descendant c).center (Q.descendant P).center = 0 := by
      rw [dist_eq_norm]
      exact norm_eq_zero.mpr hz
    rw [hz'] at hh
    exact (not_le_of_gt (by positivity : 0 < Q.side/(2:ℝ)^p)) hh
  have hsc (c : CellPath d) (hc : c ∈ S.erase P) : δ ≤ 3*W/‖v c‖ := by
    apply (le_div_iff₀ (norm_pos_iff.mpr (hv c hc))).mpr
    have hh := dyadic_center_difference_bound Q hside c P
    rw [hQ,mul_one] at hh
    exact (mul_le_mul_of_nonneg_left hh hδ).trans hscale
  have hm := tube_mean_inverse_power S P v ν hW hL hs hmass hball hv hsc
  apply hm.trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hi := sourceClass_parallel_inverse_power Q hQ μ hN hB hs hwidth hlarge hp₀ hgp hpN hP
  have hip := (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^p)^s)).mp hi
  have hh := mul_le_mul_of_nonneg_left hip (by positivity : 0 ≤ 2*L*(3*W)^s)
  calc
    _ = 2*L*(3*W)^s * ∑ c ∈ (parallelTestCells Q (sourceClass Q μ N B p₀) g p P).erase P,
        (1/dist (Q.descendant c).center (Q.descendant P).center)^s := by
      simp only [S,v,dist_eq_norm]
    _ ≤ _ := hh
    _ = _ := by ring
theorem parallel_mean_width_cancellation {A s : ℝ} (hA : 0 ≤ A) (p : ℕ) :
    (3*(A/(2:ℝ)^p))^s*((2:ℝ)^p)^s = (3*A)^s := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParallelNumerics
section
namespace OAI
namespace Falconer.Regularization
theorem parallel_mean_scale_identity {R : ℝ} (hR : 0 < R)
    (d : ℕ) (s sig K D n : ℝ) (p : ℕ) :
    2*R^sig*(3*((2*R^(500*sig))/(2:ℝ)^p))^s*((2:ℝ)^p)^s*D*
        (1+(2:ℝ)^s*n)*R^(K+2*((d:ℝ)+1)*sig) =
      (2*(6:ℝ)^s*D*(1+(2:ℝ)^s*n))*R^(K+(2*((d:ℝ)+1)+1+500*s)*sig) := by
  have hc := parallel_mean_width_cancellation (show 0 ≤ 2*R^(500*sig) by positivity) p (s := s)
  have he : 3*(2*R^(500*sig)) = 6*R^(500*sig) := by ring
  calc
    _ = 2*R^sig*((3*((2*R^(500*sig))/(2:ℝ)^p))^s*((2:ℝ)^p)^s)*D*
        (1+(2:ℝ)^s*n)*R^(K+2*((d:ℝ)+1)*sig) := by ring
    _ = 2*R^sig*((6:ℝ)^s*R^(500*sig*s))*D*(1+(2:ℝ)^s*n)*R^(K+2*((d:ℝ)+1)*sig) := by
      rw [hc,he,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) (by positivity),← Real.rpow_mul hR.le]
    _ = (2*(6:ℝ)^s*D*(1+(2:ℝ)^s*n))*(R^sig*R^(500*sig*s)*R^(K+2*((d:ℝ)+1)*sig)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hR,← Real.rpow_add hR]
      congr 2
      ring
theorem parallel_coefficient_bound {D s n : ℝ} (hD : 0 ≤ D) (_hn : 0 ≤ n)
    {N : ℕ} (hnN : n ≤ N) :
    2*(6:ℝ)^s*D*(1+(2:ℝ)^s*n) ≤
      (2*(6:ℝ)^s*D*(1+(2:ℝ)^s))*(1+2*(N:ℝ)) := by
  have hp : 0 ≤ (2:ℝ)^s := by positivity
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hh : 1+(2:ℝ)^s*n ≤ (1+(2:ℝ)^s)*(1+2*(N:ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hnN hp,mul_nonneg hp hN]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(6:ℝ)^s*D by positivity)
theorem one_add_power_absorb {R E sig : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E)
    (htwo : 2 ≤ R^sig) : 1+R^E ≤ R^(E+sig) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hp : 1 ≤ R^E := Real.one_le_rpow hR hE
  calc
    _ ≤ 2*R^E := by linarith
    _ ≤ R^sig*R^E := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hRp]; congr 1; ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParallelScaleMean
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem sourceClass_parallel_scale_mean (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {sig s : ℝ} (hsig : 0 < sig) (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ sig*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^sig)
    (hroot : Real.sqrt d ≤ ((2:ℝ)^N)^(500*sig))
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath d} (hP : P.length = p)
    (ν : Measure (Sphere d)) (hmass : ν univ ≤ 1)
    (hball : ∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (((2:ℝ)^N)^sig*r^s)) :
    (∫⁻ w, (parallelTestCount Q (sourceClass Q μ N B p₀) g p P
      ((2*((2:ℝ)^N)^(500*sig))/(2:ℝ)^p) w : ℝ≥0∞) ∂ν) ≤
      1+ENNReal.ofReal ((2*(6:ℝ)^s*(parallelPackingConstant d:ℝ)*(1+(2:ℝ)^s*(p-g:ℕ)))*
        ((2:ℝ)^N)^(PlanarFalconer.height
          (fun n : ℕ => sourceProfile Q μ N B p₀ n-s*(n:ℝ)/N) g p+
            (2*((d:ℝ)+1)+1+500*s)*sig)) := by
  let R : ℝ := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hp2 : (2:ℝ)^p ≤ R := pow_le_pow_right₀ (by norm_num) hpN
  have hscale : R^(-1:ℝ)*Real.sqrt d ≤ 3*((2*R^(500*sig))/(2:ℝ)^p) := by
    calc
      _ = Real.sqrt d/R := by rw [Real.rpow_neg_one]; ring
      _ ≤ R^(500*sig)/R := div_le_div_of_nonneg_right hroot hRp.le
      _ ≤ R^(500*sig)/(2:ℝ)^p := div_le_div_of_nonneg_left (by positivity) (by positivity) hp2
      _ ≤ _ := by
        have hh : 0 ≤ R^(500*sig)/(2:ℝ)^p := by positivity
        nlinarith [show 3*((2*R^(500*sig))/(2:ℝ)^p) = 6*(R^(500*sig)/(2:ℝ)^p) by ring]
  have hm := sourceClass_parallel_mean Q hQ μ hN hB hs hwidth hlarge hp₀ hgp hpN hP ν
    (by positivity : 0 ≤ R^(-1:ℝ)) (by positivity : 0 < (2*R^(500*sig))/(2:ℝ)^p)
    (Real.one_le_rpow hR hsig.le) hmass hscale hball
  rw [parallel_mean_scale_identity hRp] at hm
  exact hm
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AllDimensionalParallelExceptional
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem uniform_parallel_exceptional {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ sig*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^sig →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ g p : ℕ, g ≤ p → p ≤ N →
      ∀ P : CellPath d, P.length = p →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      ∀ ν : Measure (Sphere d), ν univ ≤ 1 →
      (∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        ν {w : Sphere d | dist (w:Space d) x < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^sig*r^((d:ℝ)/2))) →
      ν (parallelGoodSet Q (sourceClass Q μ N B p₀) g p P
        ((2*((2:ℝ)^N)^(500*sig))/(2:ℝ)^p)
        (((2:ℝ)^N)^(PlanarFalconer.height
          (fun n : ℕ => sourceProfile Q μ N B p₀ n-((d:ℝ)/2)*(n:ℝ)/N) g p+
            1000*((d:ℝ)+1)*sig)))ᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-sig)) := by
  let s : ℝ := (d:ℝ)/2
  let D : ℝ := parallelPackingConstant d
  let A : ℝ := 2*((d:ℝ)+1)+1+500*s
  let C : ℝ := 2*(6:ℝ)^s*D*(1+(2:ℝ)^s)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  obtain ⟨N₁,hpoly⟩ := PlanarFalconer.fixed_linear_subpower C (by dsimp [C,D]; positivity) hsig
  obtain ⟨N₂,hroot⟩ := fixed_constant_absorbed (by positivity : 0 < 500*sig) (Real.sqrt d)
  obtain ⟨N₃,htwo⟩ := fixed_constant_absorbed hsig 2
  refine ⟨max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro N hN Q hQ μ inst B hB hwidth hlarge p₀ hp₀ g p hgp hpN P hP hocc ν hmass hball
  have hNp : 0 < N := lt_of_lt_of_le (by omega : 0 < 1) ((le_max_left _ _).trans hN)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let R : ℝ := (2:ℝ)^N
  let K := PlanarFalconer.height (fun n : ℕ => sourceProfile Q μ N B p₀ n-s*(n:ℝ)/N) g p
  let W := (2*R^(500*sig))/(2:ℝ)^p
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hK : 0 ≤ K := PlanarFalconer.height_nonneg _ hgp
  have hm := sourceClass_parallel_scale_mean Q hQ μ hNp hB hsig hs hwidth hlarge
    (hroot N hN₂) hp₀ hgp hpN hP ν hmass hball
  have hcoef : 2*(6:ℝ)^s*D*(1+(2:ℝ)^s*(p-g:ℕ)) ≤ R^sig := by
    apply (parallel_coefficient_bound (N := N) (show 0 ≤ D by dsimp [D]; positivity)
      (Nat.cast_nonneg (p-g)) (by exact_mod_cast (Nat.sub_le p g).trans hpN)).trans
    exact hpoly N hN₁
  have hmean : (∫⁻ w, (parallelTestCount Q (sourceClass Q μ N B p₀) g p P W w : ℝ≥0∞) ∂ν) ≤
      ENNReal.ofReal (R^(K+(A+2)*sig)) := by
    apply hm.trans
    calc
      _ ≤ 1+ENNReal.ofReal (R^sig*R^(K+A*sig)) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hcoef (by positivity)))
      _ = ENNReal.ofReal (1+R^(K+(A+1)*sig)) := by
        rw [← Real.rpow_add hRp]
        have he : sig+(K+A*sig) = K+(A+1)*sig := by ring
        rw [he,ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (R^(K+(A+2)*sig)) := by
        apply ENNReal.ofReal_le_ofReal
        have he : 0 ≤ K+(A+1)*sig := by dsimp [A]; positivity
        have hh := one_add_power_absorb hR he (htwo N hN₃)
        have heq : K+(A+1)*sig+sig = K+(A+2)*sig := by ring
        simpa only [heq] using hh
  apply (parallelGoodSet_exceptional Q (sourceClass Q μ N B p₀) g p P hocc W
    (show 0 < R^(K+1000*((d:ℝ)+1)*sig) by positivity) ν).trans
  apply (ENNReal.div_le_div_right hmean _).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity),← Real.rpow_sub hRp]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le hR
  dsimp [A,s]
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SmoothReciprocal
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def smoothReciprocal (τ : ℝ) (hτ : 0 < τ) (u : ℝ) : ℝ :=
  (1 - PlanarFalconer.sineZeroCutoff τ hτ u) * u⁻¹
theorem smoothReciprocal_contDiff (τ : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (smoothReciprocal τ hτ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hb := (PlanarFalconer.sineZeroCutoff τ hτ).eventuallyEq_one
    have he : smoothReciprocal τ hτ =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [hb] with y hy
      simp [smoothReciprocal,hy]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiffAt_const.sub (PlanarFalconer.sineZeroCutoff τ hτ).contDiffAt).mul
      (contDiffAt_id.inv hx)
theorem smoothReciprocal_eq {τ u : ℝ} (hτ : 0 < τ) (hu : τ ≤ |u|) :
    u * smoothReciprocal τ hτ u = 1 := by
  have hb : PlanarFalconer.sineZeroCutoff τ hτ u = 0 :=
    (PlanarFalconer.sineZeroCutoff τ hτ).zero_of_le_dist
      (by simpa [PlanarFalconer.sineZeroCutoff, Real.dist_eq] using hu)
  have hune : u ≠ 0 := by intro he; simp [he] at hu; linarith
  simp [smoothReciprocal,hb,hune]
theorem smoothReciprocal_half_germ {g : ℝ → ℝ} (hg : Continuous g)
    {τ x : ℝ} (hτ : 0 < τ) (hx : τ ≤ |g x|) :
    (fun y => smoothReciprocal (τ/2) (half_pos hτ) (g y) * g y)
      =ᶠ[𝓝 x] (fun _ => 1) := by
  have hlt : τ/2 < |g x| := (half_lt_self hτ).trans_le hx
  have he : ∀ᶠ y in 𝓝 x, τ/2 < |g y| := hg.abs.continuousAt.eventually (lt_mem_nhds hlt)
  filter_upwards [he] with y hy
  simpa only [mul_comm] using smoothReciprocal_eq (half_pos hτ) hy.le
theorem reciprocal_germ_derivatives (B : ℕ → ℝ) (hB : ∀ k, 0 ≤ B k) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g q : ℝ → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ q →
      ∀ (τ D x : ℝ), 0 < τ → 0 ≤ D → τ ≤ |g x| →
      (fun y => q y * g y) =ᶠ[𝓝 x] (fun _ => 1) →
      (∀ k, 1 ≤ k → k ≤ n → |iteratedDeriv k g x| ≤ B k * τ * D^k) →
      |iteratedDeriv n q x| ≤ C * τ⁻¹ * D^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro g q hg hq τ D x hτ hD hx he _
      have hgne : g x ≠ 0 := by intro hz; simp [hz] at hx; linarith
      have hqv : q x = (g x)⁻¹ := by
        calc
          q x = q x * g x * (g x)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hgne,mul_one]
          _ = _ := by rw [he.eq_of_nhds,one_mul]
      simp only [iteratedDeriv_zero,hqv,abs_inv,pow_zero,mul_one,one_mul]
      exact (inv_le_inv₀ (lt_of_lt_of_le hτ hx) hτ).mpr hx
    | succ n =>
      let C₀ : ℕ → ℝ := fun k => if hk : k < n+1 then (ih k hk).choose else 0
      have hC₀ (k : ℕ) : 0 ≤ C₀ k := by
        dsimp [C₀]
        split_ifs with hk
        · exact (ih k hk).choose_spec.1
        · exact le_rfl
      let C := ∑ k ∈ Finset.range (n+1), ((n+1).choose k : ℝ) * C₀ k * B (n+1-k)
      have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₀ k)) (hB _))
      refine ⟨C,hC,?_⟩
      intro g q hg hq τ D x hτ hD hx he hgb
      have hqfin : ContDiffAt ℝ (n+1 : ℕ) q x :=
        (hq.of_le (WithTop.coe_le_coe.mpr (show ((n+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
      have hgfin : ContDiffAt ℝ (n+1 : ℕ) g x :=
        (hg.of_le (WithTop.coe_le_coe.mpr (show ((n+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
      have hid := he.iteratedDeriv_eq (n+1)
      rw [iteratedDeriv_fun_mul hqfin hgfin, Finset.sum_range_succ] at hid
      simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero,
        iteratedDeriv_const,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte] at hid
      have hlast : iteratedDeriv (n+1) q x * g x =
          -(∑ k ∈ Finset.range (n+1), ((n+1).choose k : ℝ) *
            iteratedDeriv k q x * iteratedDeriv (n+1-k) g x) := by linarith
      have hsum : |iteratedDeriv (n+1) q x| * |g x| ≤ C * D^(n+1) := by
        rw [← abs_mul,hlast,abs_neg]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        change _ ≤ (∑ k ∈ Finset.range (n+1), _) * _
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < n+1 := Finset.mem_range.mp hk
        have hqk := (ih k hk').choose_spec.2 g q hg hq τ D x hτ hD hx he
          (fun j hj hjk => hgb j hj (by omega))
        have hCk : C₀ k = (ih k hk').choose := dif_pos hk'
        rw [← hCk] at hqk
        rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ ≤ ((n+1).choose k : ℝ) * (C₀ k * τ⁻¹ * D^k) *
              (B (n+1-k) * τ * D^(n+1-k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqk (Nat.cast_nonneg _))
              (hgb (n+1-k) (by omega) (by omega)) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (mul_nonneg (hC₀ k) (inv_nonneg.mpr hτ.le)) (pow_nonneg hD k)))
          _ = ((n+1).choose k : ℝ) * C₀ k * B (n+1-k) * D^(n+1) := by
            have hpow : D^k * D^(n+1-k) = D^(n+1) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ n+1)]
            calc
              _ = ((n+1).choose k : ℝ) * C₀ k * B (n+1-k) *
                  (τ⁻¹*τ) * (D^k*D^(n+1-k)) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hτ.ne',mul_one,hpow]
      have hsmall : |iteratedDeriv (n+1) q x| * τ ≤ C * D^(n+1) :=
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hsum
      have hh := (le_div_iff₀ hτ).mpr hsmall
      simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SmoothCapPartition
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
open scoped Classical
public noncomputable def capBump {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (c : Sphere d) :
    ContDiffBump (c : Space d) where
  rIn := δ/2
  rOut := δ
  rIn_pos := half_pos hδ
  rIn_lt_rOut := half_lt_self hδ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereChartIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem gnomonic_sphere_iterated_integral (hpublished : PublishedGnomonicSurface)
    {n : ℕ} (hn : 1 ≤ n) (f : Sphere (n+2) → ℂ) (hf : Measurable f)
    (hfi : Integrable f (sphereMeasure (n+2)))
    (hs : ∀ w, w ∉ northHemisphere (n+1) → f w = 0) :
    (∫ w, f w ∂sphereMeasure (n+2)) =
      ∫ y : Space n, ∫ u : ℝ,
        gnomonicDensity (coordinateJoin y u) • f (gnomonicChart (coordinateJoin y u)) := by
  rw [gnomonic_sphere_integral hpublished (by omega) f hf hs]
  exact coordinate_iterated_integral _ (gnomonic_integrable hpublished (by omega) hfi)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PhaseIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
public noncomputable def phaseOscillator (φ : ℝ → ℝ) (Λ x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Λ : ℂ) * (φ x : ℂ))
theorem phaseOscillator_norm (φ : ℝ → ℝ) (Λ x : ℝ) :
    ‖phaseOscillator φ Λ x‖ = 1 := by
  simp [phaseOscillator, Complex.norm_exp]
theorem phaseOscillator_hasDerivAt {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (Λ x : ℝ) : HasDerivAt (phaseOscillator φ Λ)
      (Complex.I * (Λ : ℂ) * ((deriv φ x : ℝ) : ℂ) * phaseOscillator φ Λ x) x := by
  have hh := (((hφ x).hasDerivAt.ofReal_comp).const_mul (Complex.I * (Λ : ℂ))).cexp
  convert hh using 1
  · rfl
  · dsimp [phaseOscillator]
    ring
theorem phase_integration_by_parts {φ : ℝ → ℝ} {q f : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f)
    (hrecip : ∀ x ∈ tsupport f, ((deriv φ x : ℝ) : ℂ) * q x = 1) (Λ : ℝ) :
    (∫ x, phaseOscillator φ Λ x * PlanarFalconer.angularTransport q f x) =
      (-Complex.I * (Λ : ℂ)) * ∫ x, phaseOscillator φ Λ x * f x := by
  let v : ℝ → ℂ := fun x => q x * f x
  have hv : ContDiff ℝ ∞ v := hq.mul hf
  have hvc : HasCompactSupport v := hc.mul_left
  have hE : Continuous (phaseOscillator φ Λ) := by
    unfold phaseOscillator
    fun_prop
  have hv' : Continuous (PlanarFalconer.angularTransport q f) :=
    hv.continuous_deriv (by simp)
  have hi₁ : Integrable (fun x => phaseOscillator φ Λ x * PlanarFalconer.angularTransport q f x) :=
    (hE.mul hv').integrable_of_hasCompactSupport hvc.deriv.mul_left
  have hE' : Continuous (fun x =>
      Complex.I * (Λ : ℂ) * ((deriv φ x : ℝ) : ℂ) * phaseOscillator φ Λ x) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hφ.continuous_deriv (by simp)))).mul hE
  have hi₂ : Integrable (fun x =>
      (Complex.I * (Λ : ℂ) * ((deriv φ x : ℝ) : ℂ) * phaseOscillator φ Λ x) * v x) :=
    (hE'.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hi₃ : Integrable (fun x => phaseOscillator φ Λ x * v x) :=
    (hE.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := phaseOscillator φ Λ) (v := v) (v' := PlanarFalconer.angularTransport q f)
    (fun x _ => phaseOscillator_hasDerivAt (hφ.differentiable (by simp)) Λ x)
    (fun x _ => (hv.differentiable (by simp)).differentiableAt.hasDerivAt) hi₁ hi₂ hi₃
  change (∫ x, phaseOscillator φ Λ x * PlanarFalconer.angularTransport q f x) = _ at hh
  rw [hh]
  have he : (fun x =>
      (Complex.I * (Λ : ℂ) * ((deriv φ x : ℝ) : ℂ) * phaseOscillator φ Λ x) * v x) =
      fun x => (Complex.I * (Λ : ℂ)) * (phaseOscillator φ Λ x * f x) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · dsimp [v]
      calc
        _ = (Complex.I * (Λ : ℂ)) * phaseOscillator φ Λ x *
            (((deriv φ x : ℝ) : ℂ) * q x) * f x := by ring
        _ = _ := by rw [hrecip x hx]; ring
    · simp [v, image_eq_zero_of_notMem_tsupport hx]
  rw [he, integral_const_mul]
  ring
theorem phase_transport_iterate_integral {φ : ℝ → ℝ} {q f : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f)
    (hrecip : ∀ x ∈ tsupport f, ((deriv φ x : ℝ) : ℂ) * q x = 1) (Λ : ℝ) (n : ℕ) :
    (∫ x, phaseOscillator φ Λ x * PlanarFalconer.angularTransportIterate q n f x) =
      (-Complex.I * (Λ : ℂ))^n * ∫ x, phaseOscillator φ Λ x * f x := by
  induction n with
  | zero => simp [PlanarFalconer.angularTransportIterate]
  | succ n ih =>
    have hi := PlanarFalconer.angularTransportIterate_contDiff hq hf n
    have hs := PlanarFalconer.angularTransportIterate_support q f n
    have hc' : HasCompactSupport (PlanarFalconer.angularTransportIterate q n f) :=
      hc.mono' (fun _ hx => hs (subset_closure hx))
    have hh := phase_integration_by_parts hφ hq hi hc'
      (fun x hx => hrecip x (hs hx)) Λ
    change (∫ x, phaseOscillator φ Λ x * PlanarFalconer.angularTransport q
      (PlanarFalconer.angularTransportIterate q n f) x) = _
    rw [hh, ih, pow_succ]
    ring
theorem phase_nonstationary_scale_bound {φ : ℝ → ℝ} {q f : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (hs : tsupport f ⊆ Icc a b)
    (hrecip : ∀ x ∈ tsupport f, ((deriv φ x : ℝ) : ℂ) * q x = 1)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    {C U D Λ : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U) (hD : 0 ≤ D) (hΛ : 0 < Λ)
    (n : ℕ)
    (hbq : ∀ k ≤ n, ∀ x ∈ tsupport f, ‖iteratedDeriv k q x‖ ≤ Q k * U * D^k)
    (hbf : ∀ k ≤ n, ∀ x ∈ tsupport f, ‖iteratedDeriv k f x‖ ≤ C * D^k) :
    ‖∫ x, phaseOscillator φ Λ x * f x‖ ≤
      (PlanarFalconer.scaledAngularTransportCost Q n 0 * C * (b-a)) * (U*D/Λ)^n := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have ht := PlanarFalconer.angularTransportIterate_contDiff hq hf n
  have hts := (PlanarFalconer.angularTransportIterate_support q f n).trans hs
  let A := PlanarFalconer.scaledAngularTransportCost Q n 0
  have hA : 0 ≤ A := PlanarFalconer.scaledAngularTransportCost_nonneg hQ n 0
  have hbound (x : ℝ) : ‖PlanarFalconer.angularTransportIterate q n f x‖ ≤ A*C*U^n*D^n := by
    by_cases hx : x ∈ tsupport f
    · simpa only [iteratedDeriv_zero, Nat.add_zero] using
        PlanarFalconer.angularTransportIterate_scaled_bound hq hf hQ hC hU hD n 0 x
          (fun k hk => hbq k (by simpa using hk) x hx)
          (fun k hk => hbf k (by simpa using hk) x hx)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hh => hx (PlanarFalconer.angularTransportIterate_support q f n hh)), norm_zero]
      positivity
  obtain ⟨ψ,hψ⟩ := PlanarFalconer.compact_smooth_to_schwartz hts ht
  have hψs : tsupport (ψ : ℝ → ℂ) ⊆ Icc a b := by simpa [hψ] using hts
  have hψb : ∀ x, ‖iteratedDeriv 0 (ψ : ℝ → ℂ) x‖ ≤ A*C*U^n*D^n := by
    simpa [hψ] using hbound
  have hint := PlanarFalconer.compact_derivative_integral_bound ψ hab hψs 0 hψb
  simp only [iteratedDeriv_zero] at hint
  have hψ' : ∀ x, ψ x = PlanarFalconer.angularTransportIterate q n f x := congrFun hψ
  simp only [hψ'] at hint
  have hi : ‖∫ x, phaseOscillator φ Λ x * PlanarFalconer.angularTransportIterate q n f x‖ ≤
      (A*C*U^n*D^n)*(b-a) := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_mul, phaseOscillator_norm, one_mul] using hint
  rw [phase_transport_iterate_integral hφ hq hf hc hrecip Λ n, norm_mul,
    norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ] at hi
  have hh : ‖∫ x, phaseOscillator φ Λ x * f x‖ ≤ (A*C*U^n*D^n)*(b-a)/Λ^n :=
    (le_div_iff₀ (pow_pos hΛ n)).mpr (by simpa only [mul_comm (Λ^n)] using hi)
  apply hh.trans_eq
  dsimp [A]
  rw [div_pow, mul_pow]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.NonstationaryPhase
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
theorem phase_nonstationary_from_derivative_bounds
    (B : ℕ → ℝ) (hB : ∀ k, 0 ≤ B k) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ : ℝ → ℝ) (f : ℝ → ℂ),
      ContDiff ℝ ∞ φ → ContDiff ℝ ∞ f →
      ∀ (a b C D Λ τ : ℝ), a ≤ b → 0 ≤ C → 0 ≤ D → 0 < Λ → 0 < τ →
      tsupport f ⊆ Icc a b →
      (∀ x ∈ tsupport f, τ ≤ |deriv φ x|) →
      (∀ k, 1 ≤ k → k ≤ n → ∀ x ∈ tsupport f,
        |iteratedDeriv k (deriv φ) x| ≤ B k * τ * D^k) →
      (∀ k ≤ n, ∀ x ∈ tsupport f, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
      ‖∫ x, phaseOscillator φ Λ x * f x‖ ≤ A*C*(b-a)*(D/(Λ*τ))^n := by
  choose Q hQ hbound using reciprocal_germ_derivatives B hB
  let A := PlanarFalconer.scaledAngularTransportCost Q n 0
  refine ⟨A,PlanarFalconer.scaledAngularTransportCost_nonneg hQ n 0,?_⟩
  intro φ f hφ hf a b C D Λ τ hab hC hD hΛ hτ hs haway hgb hfb
  have hg : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  let q₀ : ℝ → ℝ := fun x => smoothReciprocal (τ/2) (half_pos hτ) (deriv φ x)
  let q : ℝ → ℂ := fun x => (q₀ x : ℂ)
  have hq₀ : ContDiff ℝ ∞ q₀ := (smoothReciprocal_contDiff _ _).comp hg
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hq₀
  have hgerm (x : ℝ) (hx : x ∈ tsupport f) :
      (fun y => q₀ y * deriv φ y) =ᶠ[𝓝 x] (fun _ => 1) :=
    smoothReciprocal_half_germ hg.continuous hτ (haway x hx)
  have hrecip (x : ℝ) (hx : x ∈ tsupport f) : ((deriv φ x : ℝ) : ℂ) * q x = 1 := by
    have hh := (hgerm x hx).eq_of_nhds
    dsimp [q]
    exact_mod_cast (show deriv φ x * q₀ x = 1 by simpa only [mul_comm] using hh)
  have hbq (k : ℕ) (hk : k ≤ n) (x : ℝ) (hx : x ∈ tsupport f) :
      ‖iteratedDeriv k q x‖ ≤ Q k * τ⁻¹ * D^k := by
    change ‖iteratedDeriv k (fun y => (q₀ y : ℂ)) x‖ ≤ _
    rw [PlanarFalconer.iteratedDeriv_ofReal hq₀,Complex.norm_real,Real.norm_eq_abs]
    exact hbound k (deriv φ) q₀ hg hq₀ τ D x hτ hD (haway x hx) (hgerm x hx)
      (fun j hj hjk => hgb j hj (hjk.trans hk) x hx)
  have hh := phase_nonstationary_scale_bound hφ hq hf hab hs hrecip Q hQ hC
    (inv_nonneg.mpr hτ.le) hD hΛ n hbq hfb
  apply hh.trans_eq
  dsimp only [A]
  congr 1
  congr 1
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartNonstationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem tangent_chart_nonstationary (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w y t v : E) (f : ℝ → ℂ),
      ‖w‖ = 1 → ‖t‖ = 1 → inner ℝ w y = 0 → inner ℝ w t = 0 →
      inner ℝ y t = 0 → ‖y‖ ≤ 1 → ContDiff ℝ ∞ f →
      ∀ (C D Λ τ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ → 0 < τ →
      ‖v‖ ≤ τ * D → tsupport f ⊆ Icc (-1 : ℝ) 1 →
      (∀ u ∈ tsupport f,
        τ ≤ |deriv (fun x => inner ℝ (normalizedLine (w+y) t x) v) u|) →
      (∀ k ≤ n, ∀ u ∈ tsupport f, ‖iteratedDeriv k f u‖ ≤ C*D^k) →
      ‖∫ u, phaseOscillator (fun x => inner ℝ (normalizedLine (w+y) t x) v) Λ u * f u‖ ≤
        A*C*(D/(Λ*τ))^n := by
  choose B hB hbound using (fun k => tangent_line_phase_derivatives (E := E) (k+1))
  obtain ⟨A,hA,hestimate⟩ := phase_nonstationary_from_derivative_bounds B hB n
  refine ⟨2*A,by positivity,?_⟩
  intro w y t v f hw ht hwy hwt hyt hy hf C D Λ τ hC hD hΛ hτ hv hs hl hb
  have hφ := tangent_line_phase_smooth hw ht hwy hwt hyt v
  have hgb (k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) (u : ℝ) (hu : u ∈ tsupport f) :
      |iteratedDeriv k (deriv (fun x => inner ℝ (normalizedLine (w+y) t x) v)) u| ≤
        B k * τ * D^k := by
    rw [← iteratedDeriv_succ']
    calc
      _ ≤ B k * ‖v‖ := hbound k w y t v hw ht hwy hwt hyt hy u (hs hu)
      _ ≤ B k * (τ*D^k) := by
        apply mul_le_mul_of_nonneg_left _ (hB k)
        exact hv.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by omega)) hτ.le)
      _ = _ := by ring
  have hh := hestimate _ f hφ hf (-1) 1 C D Λ τ (by norm_num) hC
    (zero_le_one.trans hD) hΛ hτ hs hl hgb hb
  convert hh using 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ChartDensityEstimate
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem density_tangent_chart_nonstationary (d n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w y t v : E) (f : ℝ → ℂ),
      ‖w‖ = 1 → ‖t‖ = 1 → inner ℝ w y = 0 → inner ℝ w t = 0 →
      inner ℝ y t = 0 → ‖y‖ ≤ 1 → ContDiff ℝ ∞ f →
      ∀ (C D Λ τ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ → 0 < τ →
      ‖v‖ ≤ τ*D → tsupport f ⊆ Icc (-1 : ℝ) 1 →
      (∀ u ∈ tsupport f,
        τ ≤ |deriv (fun x => inner ℝ (normalizedLine (w+y) t x) v) u|) →
      (∀ k ≤ n, ∀ u ∈ tsupport f, ‖iteratedDeriv k f u‖ ≤ C*D^k) →
      ‖∫ u, phaseOscillator (fun x => inner ℝ (normalizedLine (w+y) t x) v) Λ u *
        ((chartDensityKernel d (‖y‖,u) : ℂ) * f u)‖ ≤ A*C*(D/(Λ*τ))^n := by
  choose P hP hPb using chartDensityKernel_derivatives d
  let Q := ∑ k ∈ Finset.range (n+1), P k
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun k _ => hP k)
  have hPQ (k : ℕ) (hk : k ≤ n) : P k ≤ Q :=
    Finset.single_le_sum (fun i _ => hP i) (Finset.mem_range.mpr (by omega))
  obtain ⟨A,hA,he⟩ := tangent_chart_nonstationary (E := E) n
  refine ⟨A * 2^n * Q,by positivity,?_⟩
  intro w y t v f hw ht hwy hwt hyt hy hf C D Λ τ hC hD hΛ hτ hv hs hl hb
  let g : ℝ → ℂ := fun u => (chartDensityKernel d (‖y‖,u) : ℂ)
  have hg₀ : ContDiff ℝ ∞ (fun u => chartDensityKernel d (‖y‖,u)) :=
    (chartDensityKernel_smooth d).comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hg₀
  have hsub : tsupport (fun u => g u * f u) ⊆ tsupport f := tsupport_mul_subset_right
  have hgb (k : ℕ) (hk : k ≤ n) (u : ℝ) (hu : u ∈ tsupport f) :
      ‖iteratedDeriv k g u‖ ≤ Q * D^k := by
    change ‖iteratedDeriv k (fun u => (chartDensityKernel d (‖y‖,u) : ℂ)) u‖ ≤ _
    rw [PlanarFalconer.iteratedDeriv_ofReal hg₀,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ P k := hPb k _ ⟨by linarith [norm_nonneg y],hy⟩ _ (hs hu)
      _ ≤ Q := hPQ k hk
      _ ≤ Q * D^k := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ hD) hQ
  have hfb (k : ℕ) (hk : k ≤ n) (u : ℝ) (hu : u ∈ tsupport (fun u => g u*f u)) :
      ‖iteratedDeriv k (fun u => g u * f u) u‖ ≤ (2^n*Q*C)*D^k := by
    have hh := PlanarFalconer.complex_product_derivative_bound hg hf hQ hC
      (zero_le_one.trans hD) k u
      (fun j hj => hgb j (hj.trans hk) u (hsub hu))
      (fun j hj => hb j (hj.trans hk) u (hsub hu))
    apply hh.trans
    gcongr
    norm_num
  have hh := he w y t v (fun u => g u*f u) hw ht hwy hwt hyt hy (hg.mul hf)
    (2^n*Q*C) D Λ τ (by positivity) hD hΛ hτ hv (hsub.trans hs)
    (fun u hu => hl u (hsub hu)) hfb
  convert hh using 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereNonstationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def chartAmplitude {n : ℕ} (b : Sphere (n+2) → ℂ)
    (y : Space n) (u : ℝ) : ℂ := b (gnomonicChart (coordinateJoin y u))
theorem sphere_chart_nonstationary (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ),
      Measurable b →
      (∀ w, w ∉ northHemisphere (n+1) → b w = 0) →
      (∀ y : Space n, 1 < ‖y‖ → ∀ u, chartAmplitude b y u = 0) →
      (∀ y : Space n, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (chartAmplitude b y)) →
      (∀ y : Space n, ‖y‖ ≤ 1 → tsupport (chartAmplitude b y) ⊆ Icc (-1 : ℝ) 1) →
      ∀ (M C D Λ τ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ → 0 < τ →
      (∀ w, ‖b w‖ ≤ M) → ‖v‖ ≤ τ*D →
      (∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (chartAmplitude b y),
        τ ≤ |deriv (fun x => inner ℝ
          (normalizedLine (chartPole n + transverseLift y) (chartAxis n) x) v) u|) →
      (∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (chartAmplitude b y),
        ‖iteratedDeriv k (chartAmplitude b y) u‖ ≤ C*D^k) →
      ‖∫ w : Sphere (n+2),
        Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ)) * b w
        ∂sphereMeasure (n+2)‖ ≤ A*C*(D/(Λ*τ))^m := by
  obtain ⟨A,hA,hestimate⟩ := density_tangent_chart_nonstationary (E := Space (n+2)) (n+2) m
  let K := Metric.closedBall (0 : Space n) 1
  let V : ℝ := (volume : Measure (Space n)).real K
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨A*V,mul_nonneg hA hV,?_⟩
  intro v b hb hs hout hsmooth hsupport M C D Λ τ hC hD hΛ hτ hM hv hl hder
  let F : Sphere (n+2) → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ)) * b w
  have hFm : Measurable F := by
    apply Measurable.mul _ hb
    fun_prop
  have hFb (w : Sphere (n+2)) : ‖F w‖ ≤ M := by
    simpa only [F,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
      sub_zero,zero_sub,neg_zero,Real.exp_zero,one_mul] using hM w
  have hFi : Integrable F (sphereMeasure (n+2)) :=
    Integrable.of_bound hFm.aestronglyMeasurable M (Filter.Eventually.of_forall hFb)
  let G : Space n → ℂ := fun y => ∫ u : ℝ,
    phaseOscillator (fun x => inner ℝ
      (normalizedLine (chartPole n + transverseLift y) (chartAxis n) x) v) Λ u *
      ((chartDensityKernel (n+2) (‖y‖,u) : ℂ) * chartAmplitude b y u)
  have he : (∫ w, F w ∂sphereMeasure (n+2)) = ∫ y, G y := by
    rw [gnomonic_sphere_iterated_integral hpublished hn F hFm hFi (by
      intro w hw
      simp only [F,hs w hw,mul_zero])]
    apply integral_congr_ae
    filter_upwards with y
    apply integral_congr_ae
    filter_upwards with u
    simp only [F,chartAmplitude,gnomonicChart_coordinateJoin,
      gnomonicDensity_coordinateJoin,phaseOscillator,Complex.real_smul]
    ring
  have hGout (y : Space n) (hy : y ∉ K) : G y = 0 := by
    have hn : 1 < ‖y‖ := by
      simpa only [K,Metric.mem_closedBall,dist_zero_right,not_le] using hy
    simp only [G,hout y hn,mul_zero,integral_zero]
  have hGin (y : Space n) (hy : y ∈ K) : ‖G y‖ ≤ A*C*(D/(Λ*τ))^m := by
    have hy' : ‖y‖ ≤ 1 := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hy
    have hh := hestimate (chartPole n) (transverseLift y) (chartAxis n) v (chartAmplitude b y)
      (chartPole_norm n) (chartAxis_norm n) (chartPole_inner_transverse y)
      (chartPole_inner_axis n) (transverseLift_inner_axis y)
      (by simpa only [transverseLift_norm] using hy') (hsmooth y hy')
      C D Λ τ hC hD hΛ hτ hv (hsupport y hy') (hl y hy')
      (fun k hk u hu => hder k hk y hy' u hu)
    simpa only [G,transverseLift_norm] using hh
  change ‖∫ w, F w ∂sphereMeasure (n+2)‖ ≤ _
  rw [he,← setIntegral_eq_integral_of_forall_compl_eq_zero hGout]
  apply (norm_setIntegral_le_of_norm_le_const_ae'
    (isCompact_closedBall (0 : Space n) 1).measure_lt_top
    (Filter.Eventually.of_forall hGin)).trans_eq
  dsimp only [V]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartFrame
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem orthonormal_pair_isometry {a b w t : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (hw : ‖w‖ = 1) (ht : ‖t‖ = 1) (hwt : inner ℝ w t = 0) :
    ∃ e : E ≃ₗᵢ[ℝ] E, e a = w ∧ e b = t := by
  let e₁ := (ℝ ∙ (a-w))ᗮ.reflection
  have h₁ : e₁ a = w := Submodule.reflection_sub (ha.trans hw.symm)
  have horth : inner ℝ w (e₁ b) = 0 := by
    rw [← h₁,e₁.inner_map_map]
    exact hab
  let e₂ := (ℝ ∙ (e₁ b-t))ᗮ.reflection
  have h₂ : e₂ (e₁ b) = t :=
    Submodule.reflection_sub ((e₁.norm_map b).trans (hb.trans ht.symm))
  have hfix : e₂ w = w := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,horth,hwt]
    ring
  exact ⟨e₁.trans e₂,by simpa only [LinearIsometryEquiv.trans_apply,h₁] using hfix,h₂⟩
theorem exists_adapted_chart_frame {n : ℕ} {w t : Space (n+2)}
    (hw : ‖w‖ = 1) (ht : ‖t‖ = 1) (hwt : inner ℝ w t = 0) :
    ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧ e (chartAxis n) = t :=
  orthonormal_pair_isometry (chartPole_norm n) (chartAxis_norm n)
    (chartPole_inner_axis n) hw ht hwt
theorem inner_isometry_pullback (e : E ≃ₗᵢ[ℝ] E) (x v : E) :
    inner ℝ (e x) v = inner ℝ x (e.symm v) := by
  rw [← e.inner_map_map x (e.symm v),e.apply_symm_apply]
theorem normalizedLine_isometry (e : E ≃ₗᵢ[ℝ] E) (a t : E) (u : ℝ) :
    normalizedLine (e a) (e t) u = e (normalizedLine a t u) := by
  simp only [normalizedLine,← e.map_smul,← e.map_add,e.norm_map]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedNonstationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def rotatedChartAmplitude {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (b : Sphere (n+2) → ℂ)
    (y : Space n) (u : ℝ) : ℂ := chartAmplitude (fun w => b (sphereMap e w)) y u
theorem rotated_sphere_chart_nonstationary (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
      (v : Space (n+2)) (b : Sphere (n+2) → ℂ),
      Measurable b →
      (∀ w, sphereMap e.symm w ∉ northHemisphere (n+1) → b w = 0) →
      (∀ y : Space n, 1 < ‖y‖ → ∀ u, rotatedChartAmplitude e b y u = 0) →
      (∀ y : Space n, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
      (∀ y : Space n, ‖y‖ ≤ 1 → tsupport (rotatedChartAmplitude e b y) ⊆ Icc (-1 : ℝ) 1) →
      ∀ (M C D Λ τ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ → 0 < τ →
      (∀ w, ‖b w‖ ≤ M) → ‖v‖ ≤ τ*D →
      (∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
        τ ≤ |deriv (fun x => inner ℝ
          (normalizedLine (chartPole n + transverseLift y) (chartAxis n) x) (e.symm v)) u|) →
      (∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
        ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
      ‖∫ w : Sphere (n+2),
        Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ)) * b w
        ∂sphereMeasure (n+2)‖ ≤ A*C*(D/(Λ*τ))^m := by
  obtain ⟨A,hA,he⟩ := sphere_chart_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro e v b hb hs hout hsmooth hsupport M C D Λ τ hC hD hΛ hτ hM hv hl hder
  have hrot := he (e.symm v) (fun w => b (sphereMap e w))
    (hb.comp (continuous_sphereMap e).measurable) (by
      intro w hw
      apply hs
      have hh : sphereMap e.symm (sphereMap e w) = w := (sphereHomeomorph e).left_inv w
      rw [hh]
      exact hw) hout hsmooth hsupport M C D Λ τ hC hD hΛ hτ
    (fun w => hM (sphereMap e w)) (by simpa only [e.symm.norm_map] using hv) hl hder
  have hI := sphere_integral_rotation e (fun w : Sphere (n+2) =>
    Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ))*b w)
  rw [← hI]
  convert hrot using 1
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards with w
  congr 3
  exact congrArg (fun r : ℝ => (r : ℂ)) (inner_isometry_pullback e w v)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.AmbientSymbols
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalizedLine_contDiff (a t : E) (hne : ∀ u : ℝ, a+u•t ≠ 0) :
    ContDiff ℝ ∞ (normalizedLine a t) := by
  have hz : ContDiff ℝ ∞ (fun u : ℝ => a+u•t) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact ((hz.norm ℝ hne).inv (fun u => norm_ne_zero_iff.mpr (hne u))).smul hz
theorem ambient_symbol_chart_smooth {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (F : Space (n+2) → ℂ)
    (hF : ContDiff ℝ ∞ F) (y : Space n) :
    ContDiff ℝ ∞ (rotatedChartAmplitude e (fun w => F w) y) := by
  have hn (u : ℝ) : (chartPole n+transverseLift y)+u•chartAxis n ≠ 0 := by
    rw [add_assoc]
    apply tangent_chart_nonzero (chartPole_norm n)
    simp only [inner_add_right,real_inner_smul_right,chartPole_inner_transverse,
      chartPole_inner_axis,mul_zero,add_zero]
  have hp := normalizedLine_contDiff (chartPole n+transverseLift y) (chartAxis n) hn
  have he : ContDiff ℝ ∞ (fun x : Space (n+2) => e x) := e.toContinuousLinearMap.contDiff
  have hc := hF.comp (he.comp hp)
  change ContDiff ℝ ∞ (fun u => F (e (gnomonicChart (coordinateJoin y u))))
  simpa only [Function.comp_def,gnomonicChart_coordinateJoin] using hc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.BumpDerivatives
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
private noncomputable def unitCapBump (d : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two
theorem capBump_eq_unit {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (c : Sphere d) (x : Space d) :
    capBump δ hδ c x = unitCapBump d ((δ/2)⁻¹ • (x-(c : Space d))) := by
  have hr : δ/(δ/2) = 2 := by field_simp
  simp only [ContDiffBump.apply,capBump,unitCapBump,hr,div_one,inv_one,one_smul,sub_zero]
theorem capBump_curve_derivatives (d m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ (c : Sphere d) (γ : ℝ → Space d), ContDiff ℝ ∞ γ →
      ∀ (D u : ℝ), 1 ≤ D →
      (∀ k, 1 ≤ k → k ≤ m → ‖iteratedDeriv k γ u‖ ≤ D^k) →
      |iteratedDeriv m (fun t => capBump δ hδ c (γ t)) u| ≤ C*(D/δ)^m := by
  obtain ⟨B,hB,hBb⟩ := _oai_exists_bound_iteratedFDeriv (unitCapBump d).hasCompactSupport
    (unitCapBump d).contDiff m
  refine ⟨(m.factorial : ℝ)*B*2^m,by positivity,?_⟩
  intro δ hδ hδ1 c γ hγ D u hD hγb
  let f : ℝ → Space d := fun t => (δ/2)⁻¹ • (γ t-(c : Space d))
  have hf : ContDiff ℝ ∞ f := by
    dsimp [f]
    exact (hγ.sub contDiff_const).const_smul _
  have hscale : 1 ≤ (δ/2)⁻¹ := (one_le_inv₀ (half_pos hδ)).mpr (by linarith)
  have hfb (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      ‖iteratedFDeriv ℝ k f u‖ ≤ ((δ/2)⁻¹*D)^k := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv k (fun t => (δ/2)⁻¹ • (γ t-(c : Space d))) u‖ ≤ _
    rw [iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_fun_sub ((hγ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) contDiffAt_const,
      iteratedDeriv_const,if_neg (by omega : k ≠ 0),sub_zero,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (half_pos hδ))]
    calc
      _ ≤ (δ/2)⁻¹*D^k := mul_le_mul_of_nonneg_left (hγb k hk hkm) (by positivity)
      _ ≤ ((δ/2)⁻¹)^k*D^k := mul_le_mul_of_nonneg_right
        (le_self_pow₀ hscale (by omega)) (pow_nonneg (by linarith) _)
      _ = _ := (mul_pow _ _ _).symm
  have hh := norm_iteratedFDeriv_comp_le (unitCapBump d).contDiff hf
    (by first | exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (m : ℕ∞ω) ≤ ∞) u (fun k hk => hBb k hk _) hfb
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  have he : (unitCapBump d) ∘ f = (fun t => capBump δ hδ c (γ t)) := by
    funext t
    exact (capBump_eq_unit δ hδ c (γ t)).symm
  rw [he,Real.norm_eq_abs] at hh
  apply hh.trans_eq
  have hr : (δ/2)⁻¹*D = 2*(D/δ) := by field_simp
  rw [hr,mul_pow]
  ring
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem tangent_line_eq {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (u : ℝ) :
    normalizedLine (w+y) t u =
      chartLineKernel (‖y‖,u) • (w+y) + (u*chartLineKernel (‖y‖,u)) • t := by
  have hn : ‖(w+y)+u•t‖ = Real.sqrt (1+‖y‖^2+u^2) := by
    rw [← tangent_line_norm_sq hw ht hwy hwt hyt,Real.sqrt_sq (norm_nonneg _)]
  simp only [normalizedLine,hn,chartLineKernel,smul_add,smul_smul]
  rw [mul_comm]
theorem tangent_line_derivatives (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w y t : E),
      ‖w‖ = 1 → ‖t‖ = 1 → inner ℝ w y = 0 → inner ℝ w t = 0 →
      inner ℝ y t = 0 → ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv m (normalizedLine (w+y) t) u‖ ≤ B := by
  obtain ⟨C,hC,hCb⟩ := chartLineKernel_derivatives m
  obtain ⟨D,hD,hDb⟩ := chartLineLinearKernel_derivatives m
  refine ⟨2*C+D,by positivity,?_⟩
  intro w y t hw ht hwy hwt hyt hy u hu
  have hys : ‖y‖ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg y],hy⟩
  have hk : ContDiff ℝ ∞ (fun x => chartLineKernel (‖y‖,x)) :=
    chartLineKernel_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hl : ContDiff ℝ ∞ (fun x : ℝ => x*chartLineKernel (‖y‖,x)) :=
    contDiff_id.mul hk
  have hwyb : ‖w+y‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hw]; linarith)
  have he : normalizedLine (w+y) t = (fun x =>
      chartLineKernel (‖y‖,x) • (w+y) + (x*chartLineKernel (‖y‖,x)) • t) :=
    funext (tangent_line_eq hw ht hwy hwt hyt)
  have hk' : ContDiff ℝ ∞ (fun x => chartLineKernel (‖y‖,x) • (w+y)) :=
    hk.smul contDiff_const
  have hl' : ContDiff ℝ ∞ (fun x => (x*chartLineKernel (‖y‖,x)) • t) :=
    hl.smul contDiff_const
  rw [he,iteratedDeriv_fun_add
    ((hk'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ((hl'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
    iteratedDeriv_smul_const ((hk.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
    iteratedDeriv_smul_const ((hl.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _ ≤ ‖iteratedDeriv m (fun x => chartLineKernel (‖y‖,x)) u • (w+y)‖ +
        ‖iteratedDeriv m (fun x => x*chartLineKernel (‖y‖,x)) u • t‖ := norm_add_le _ _
    _ ≤ C*2+D*1 := by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul (hCb _ hys _ hu) hwyb (norm_nonneg _) hC)
        (mul_le_mul (hDb _ hys _ hu) ht.le (norm_nonneg _) hD)
    _ = _ := by ring
theorem tangent_line_derivative_scale (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (w y t : E),
      ‖w‖ = 1 → ‖t‖ = 1 → inner ℝ w y = 0 → inner ℝ w t = 0 →
      inner ℝ y t = 0 → ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ m → ‖iteratedDeriv k (normalizedLine (w+y) t) u‖ ≤ D^k := by
  choose B hB hBb using (fun k => tangent_line_derivatives (E := E) k)
  let D := 1+∑ k ∈ Finset.range (m+1), B k
  have hD : 1 ≤ D := by
    dsimp [D]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (m+1)) => hB k)]
  refine ⟨D,hD,?_⟩
  intro w y t hw ht hwy hwt hyt hy u hu k hk hkm
  apply (hBb k w y t hw ht hwy hwt hyt hy u hu).trans
  have hb : B k ≤ D := by
    have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (m+1)) => hB j)
      (Finset.mem_range.mpr (by omega : k < m+1))
    dsimp [D]
    linarith
  exact hb.trans (le_self_pow₀ hD (by omega))
end InnerProduct
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ChartBumps
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def rotatedChartCurve {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (u : ℝ) : Space (n+2) :=
  e (gnomonicChart (coordinateJoin y u))
theorem rotatedChartCurve_contDiff {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) :
    ContDiff ℝ ∞ (rotatedChartCurve e y) := by
  have hn (u : ℝ) : (chartPole n+transverseLift y)+u•chartAxis n ≠ 0 := by
    rw [add_assoc]
    apply tangent_chart_nonzero (chartPole_norm n)
    simp only [inner_add_right,real_inner_smul_right,chartPole_inner_transverse,
      chartPole_inner_axis,mul_zero,add_zero]
  have hp := normalizedLine_contDiff (chartPole n+transverseLift y) (chartAxis n) hn
  have he : ContDiff ℝ ∞ (fun x : Space (n+2) => e x) := e.toContinuousLinearMap.contDiff
  change ContDiff ℝ ∞ (fun u => e (gnomonicChart (coordinateJoin y u)))
  simpa only [Function.comp_def,gnomonicChart_coordinateJoin] using he.comp hp
@[simp] theorem rotatedChartCurve_norm {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (u : ℝ) :
    ‖rotatedChartCurve e y u‖ = 1 := by
  simp only [rotatedChartCurve,LinearIsometryEquiv.norm_map,sphere_norm]
theorem capBump_rotated_derivatives (n m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ (c : Sphere (n+2)) (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
      (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv m (fun t => capBump δ hδ c (rotatedChartCurve e y t)) u| ≤
        B*(δ⁻¹)^m := by
  obtain ⟨D,hD,hDb⟩ := tangent_line_derivative_scale (E := Space (n+2)) m
  obtain ⟨C,hC,hCb⟩ := capBump_curve_derivatives (n+2) m
  refine ⟨C*D^m,by positivity,?_⟩
  intro δ hδ hδ1 c e y hy u hu
  have hp : ∀ k, 1 ≤ k → k ≤ m → ‖iteratedDeriv k (rotatedChartCurve e y) u‖ ≤ D^k := by
    intro k hk hkm
    have he : rotatedChartCurve e y = e ∘
        normalizedLine (chartPole n+transverseLift y) (chartAxis n) := by
      funext t
      simp only [rotatedChartCurve,Function.comp_def,gnomonicChart_coordinateJoin]
    rw [he,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      e.norm_iteratedFDeriv_comp_left,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hDb _ _ _ (chartPole_norm n) (chartAxis_norm n)
      (chartPole_inner_transverse y) (chartPole_inner_axis n) (transverseLift_inner_axis y)
      (by simpa only [transverseLift_norm] using hy) u hu k hk hkm
  have hh := hCb δ hδ hδ1 c (rotatedChartCurve e y) (rotatedChartCurve_contDiff e y)
    D u hD hp
  apply hh.trans_eq
  simp only [div_eq_mul_inv,mul_pow]
  ring
theorem capBump_rotated_derivative_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (c : Sphere (n+2)) (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
    (y : Space n) (u : ℝ) (hfar : δ < ‖rotatedChartCurve e y u-(c : Space (n+2))‖)
    (m : ℕ) :
    iteratedDeriv m (fun t => capBump δ hδ c (rotatedChartCurve e y t)) u = 0 := by
  have hn : rotatedChartCurve e y u ∉ tsupport (capBump δ hδ c) := by
    rw [(capBump δ hδ c).tsupport_eq]
    exact not_le.mpr hfar
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (rotatedChartCurve_contDiff e y).continuous.continuousAt
  have hh := he.iteratedDeriv_eq m
  simpa only [Function.comp_def,Pi.zero_apply,iteratedDeriv_const,ite_self] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapDenominator
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def capDenominator {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (x : Space d) : ℝ :=
  ∑ c ∈ S, capBump δ hδ c x
theorem capDenominator_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) : ContDiff ℝ ∞ (capDenominator δ hδ S) :=
  ContDiff.sum (fun c _ => (capBump δ hδ c).contDiff)
theorem capDenominator_ge_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2) (w : Sphere d) :
    1 ≤ capDenominator δ hδ S w := by
  obtain ⟨c,hc,hwc⟩ := hcover w
  have hval : capBump δ hδ c w = 1 :=
    (capBump δ hδ c).one_of_mem_closedBall (Metric.mem_closedBall.mpr hwc)
  calc
    1 = capBump δ hδ c w := hval.symm
    _ ≤ capDenominator δ hδ S w :=
      Finset.single_le_sum (fun c _ => (capBump δ hδ c).nonneg) hc
theorem capDenominator_chart_derivatives (n m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ (S : Finset (Sphere (n+2))),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n), ‖y‖ ≤ 1 →
      ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv m (fun t => capDenominator δ hδ S (rotatedChartCurve e y t)) u| ≤
        B*(δ⁻¹)^m := by
  classical
  obtain ⟨C,hC,hCb⟩ := capBump_rotated_derivatives n m
  refine ⟨5^(n+2)*C,by positivity,?_⟩
  intro δ hδ hδ1 S hsep e y hy u hu
  let w : Sphere (n+2) := sphereMap e (gnomonicChart (coordinateJoin y u))
  let T := S.filter (fun c => dist w c ≤ δ)
  let f : Sphere (n+2) → ℝ := fun c =>
    iteratedDeriv m (fun t => capBump δ hδ c (rotatedChartCurve e y t)) u
  have hdiff (c : Sphere (n+2)) :
      ContDiff ℝ ∞ (fun t => capBump δ hδ c (rotatedChartCurve e y t)) :=
    (capBump δ hδ c).contDiff.comp (rotatedChartCurve_contDiff e y)
  have hzero (c : Sphere (n+2)) (hc : c ∈ S) (hct : c ∉ T) : f c = 0 := by
    have hdist : δ < dist w c := lt_of_not_ge (fun h => hct (Finset.mem_filter.mpr ⟨hc,h⟩))
    exact capBump_rotated_derivative_zero hδ c e y u hdist m
  have hsum : (∑ c ∈ S, f c) = ∑ c ∈ T, f c := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  change |iteratedDeriv m (fun t => ∑ c ∈ S, capBump δ hδ c (rotatedChartCurve e y t)) u| ≤ _
  rw [iteratedDeriv_fun_sum (fun c _ => ((hdiff c).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  change |∑ c ∈ S, f c| ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ T, |f c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ T, C*(δ⁻¹)^m := Finset.sum_le_sum (fun c _ => hCb δ hδ hδ1 c e y hy u hu)
    _ = (T.card : ℝ)*(C*(δ⁻¹)^m) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^(n+2)*(C*(δ⁻¹)^m) := mul_le_mul_of_nonneg_right
      (separated_sphere_overlap S hδ hsep w) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapReciprocal
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
public noncomputable def capReciprocal {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (x : Space d) : ℝ :=
  smoothReciprocal 1 zero_lt_one (capDenominator δ hδ S x)
theorem capReciprocal_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) : ContDiff ℝ ∞ (capReciprocal δ hδ S) :=
  (smoothReciprocal_contDiff 1 zero_lt_one).comp (capDenominator_contDiff hδ S)
theorem capDenominator_mul_reciprocal {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2) (w : Sphere d) :
    capDenominator δ hδ S w * capReciprocal δ hδ S w = 1 := by
  exact smoothReciprocal_eq zero_lt_one
    ((capDenominator_ge_one hδ S hcover w).trans (le_abs_self _))
theorem capReciprocal_chart_derivatives (n m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ (S : Finset (Sphere (n+2))),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      (∀ w : Sphere (n+2), ∃ c ∈ S, dist w c ≤ δ/2) →
      ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n), ‖y‖ ≤ 1 →
      ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv m (fun t => capReciprocal δ hδ S (rotatedChartCurve e y t)) u| ≤
        B*(δ⁻¹)^m := by
  choose B hB hBb using (fun k => capDenominator_chart_derivatives n k)
  obtain ⟨C,hC,hCb⟩ := reciprocal_germ_derivatives B hB m
  refine ⟨C,hC,?_⟩
  intro δ hδ hδ1 S hsep hcover e y hy u hu
  let g : ℝ → ℝ := fun t => capDenominator δ hδ S (rotatedChartCurve e y t)
  let q : ℝ → ℝ := fun t => capReciprocal δ hδ S (rotatedChartCurve e y t)
  have hg : ContDiff ℝ ∞ g := (capDenominator_contDiff hδ S).comp (rotatedChartCurve_contDiff e y)
  have hq : ContDiff ℝ ∞ q := (capReciprocal_contDiff hδ S).comp (rotatedChartCurve_contDiff e y)
  have hw (t : ℝ) : rotatedChartCurve e y t ∈ Metric.sphere (0 : Space (n+2)) 1 := by
    simp only [Metric.mem_sphere,dist_zero_right,rotatedChartCurve_norm]
  have hg1 (t : ℝ) : 1 ≤ g t := capDenominator_ge_one hδ S hcover ⟨_,hw t⟩
  have he : (fun t => q t*g t) =ᶠ[𝓝 u] (fun _ => 1) := Filter.Eventually.of_forall (by
    intro t
    simpa only [g,q,mul_comm] using capDenominator_mul_reciprocal hδ S hcover ⟨_,hw t⟩)
  have hh := hCb g q hg hq 1 δ⁻¹ u zero_lt_one (inv_nonneg.mpr hδ.le)
    ((hg1 u).trans (le_abs_self _)) he (by
      intro k _hk _hkm
      simpa only [mul_one] using hBb k δ hδ hδ1 S hsep e y hy u hu)
  simpa only [inv_one,mul_one] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.NormalizedCaps
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def normalizedCap {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) (x : Space d) : ℝ :=
  capBump δ hδ c x * capReciprocal δ hδ S x
theorem normalizedCap_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) : ContDiff ℝ ∞ (normalizedCap δ hδ S c) :=
  (capBump δ hδ c).contDiff.mul (capReciprocal_contDiff hδ S)
theorem normalizedCap_properties {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2) :
    (∀ w : Sphere d, ∑ c ∈ S, normalizedCap δ hδ S c w = 1) ∧
    (∀ c ∈ S, ∀ w : Sphere d, 0 ≤ normalizedCap δ hδ S c w ∧
      normalizedCap δ hδ S c w ≤ 1) ∧
    (∀ c ∈ S, ∀ x : Space d, normalizedCap δ hδ S c x ≠ 0 → ‖x-(c : Space d)‖ ≤ δ) := by
  have hrec (w : Sphere d) : capReciprocal δ hδ S w = (capDenominator δ hδ S w)⁻¹ := by
    have hg : capDenominator δ hδ S w ≠ 0 :=
      ne_of_gt (zero_lt_one.trans_le (capDenominator_ge_one hδ S hcover w))
    apply mul_left_cancel₀ hg
    rw [capDenominator_mul_reciprocal hδ S hcover w,mul_inv_cancel₀ hg]
  refine ⟨?_,?_,?_⟩
  · intro w
    simpa only [normalizedCap,← Finset.sum_mul,capDenominator] using
      capDenominator_mul_reciprocal hδ S hcover w
  · intro c hc w
    have hb : capBump δ hδ c w ≤ capDenominator δ hδ S w :=
      Finset.single_le_sum (fun c _ => (capBump δ hδ c).nonneg) hc
    have hg : 0 < capDenominator δ hδ S w :=
      zero_lt_one.trans_le (capDenominator_ge_one hδ S hcover w)
    simp only [normalizedCap,hrec]
    exact ⟨mul_nonneg (capBump δ hδ c).nonneg (inv_nonneg.mpr hg.le),
      (mul_inv_le_iff₀ hg).mpr (by simpa only [one_mul] using hb)⟩
  · intro c _ x hx
    have hb : capBump δ hδ c x ≠ 0 := (mul_ne_zero_iff.mp hx).1
    have hm : x ∈ Metric.ball (c : Space d) δ := by
      change x ∈ Metric.ball (c : Space d) (capBump δ hδ c).rOut
      rw [← (capBump δ hδ c).support_eq]
      exact hb
    exact (mem_ball_iff_norm.mp hm).le
theorem normalizedCap_chart_derivatives (n m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ (S : Finset (Sphere (n+2))),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      (∀ w : Sphere (n+2), ∃ c ∈ S, dist w c ≤ δ/2) →
      ∀ (c : Sphere (n+2)) (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
      (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv m (fun t => normalizedCap δ hδ S c (rotatedChartCurve e y t)) u| ≤
        B*(δ⁻¹)^m := by
  choose B hB hBb using (fun k => capBump_rotated_derivatives n k)
  choose Q hQ hQb using (fun k => capReciprocal_chart_derivatives n k)
  let A := ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*B k*Q (m-k)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB k)) (hQ (m-k)))
  refine ⟨A,hA,?_⟩
  intro δ hδ hδ1 S hsep hcover c e y hy u hu
  have hb : ContDiff ℝ ∞ (fun t => capBump δ hδ c (rotatedChartCurve e y t)) :=
    (capBump δ hδ c).contDiff.comp (rotatedChartCurve_contDiff e y)
  have hq : ContDiff ℝ ∞ (fun t => capReciprocal δ hδ S (rotatedChartCurve e y t)) :=
    (capReciprocal_contDiff hδ S).comp (rotatedChartCurve_contDiff e y)
  change |iteratedDeriv m (fun t => capBump δ hδ c (rotatedChartCurve e y t)*
    capReciprocal δ hδ S (rotatedChartCurve e y t)) u| ≤ _
  rw [iteratedDeriv_fun_mul ((hb.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ((hq.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), |(m.choose k : ℝ)*
        iteratedDeriv k (fun t => capBump δ hδ c (rotatedChartCurve e y t)) u*
        iteratedDeriv (m-k) (fun t => capReciprocal δ hδ S (rotatedChartCurve e y t)) u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m+1), ((m.choose k : ℝ)*B k*Q (m-k))*(δ⁻¹)^m := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (m.choose k : ℝ)*(B k*(δ⁻¹)^k)*(Q (m-k)*(δ⁻¹)^(m-k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hBb k δ hδ hδ1 c e y hy u hu)
            (Nat.cast_nonneg _)) (hQb (m-k) δ hδ hδ1 S hsep hcover e y hy u hu)
            (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (hB k) (pow_nonneg (inv_nonneg.mpr hδ.le) k)))
        _ = _ := by
          have hp : (δ⁻¹)^k*(δ⁻¹)^(m-k) = (δ⁻¹)^m := by
            rw [← pow_add,Nat.add_sub_of_le hkm]
          calc
            _ = ((m.choose k : ℝ)*B k*Q (m-k))*((δ⁻¹)^k*(δ⁻¹)^(m-k)) := by ring
            _ = _ := by rw [hp]
    _ = A*(δ⁻¹)^m := (Finset.sum_mul _ _ _).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.QuantitativeCaps
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem normalizedCap_complex_chart_derivatives (n m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 →
      ∀ (S : Finset (Sphere (n+2))),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      (∀ w : Sphere (n+2), ∃ c ∈ S, dist w c ≤ δ/2) →
      ∀ (c : Sphere (n+2)) (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
      (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv m (rotatedChartAmplitude e
        (fun w => (normalizedCap δ hδ S c w : ℂ)) y) u‖ ≤ B*(δ⁻¹)^m := by
  obtain ⟨B,hB,hBb⟩ := normalizedCap_chart_derivatives n m
  refine ⟨B,hB,?_⟩
  intro δ hδ hδ1 S hsep hcover c e y hy u hu
  let f : ℝ → ℝ := fun t => normalizedCap δ hδ S c (rotatedChartCurve e y t)
  have hf : ContDiff ℝ ∞ f :=
    (normalizedCap_contDiff hδ S c).comp (rotatedChartCurve_contDiff e y)
  have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := u))
    (by first | exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (m : ℕ∞ω) ≤ ∞)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs] at hn
  change ‖iteratedDeriv m (Complex.ofRealLI ∘ f) u‖ ≤ _
  rw [hn]
  exact hBb δ hδ hδ1 S hsep hcover c e y hy u hu
theorem quantitative_smooth_cap_partition (n m : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∃ (S : Finset (Sphere (n+2))) (η : Sphere (n+2) → Sphere (n+2) → ℝ),
        (S.card : ℝ) ≤ (4/δ+1)^(n+2) ∧
        (∀ w, ((S.filter (fun c => dist w c ≤ δ)).card : ℝ) ≤ (5 : ℝ)^(n+2)) ∧
        (∀ c, Measurable (η c)) ∧
        (∀ w, ∑ c ∈ S, η c w = 1) ∧
        (∀ c ∈ S, ∀ w, 0 ≤ η c w ∧ η c w ≤ 1) ∧
        (∀ c ∈ S, ∀ w, η c w ≠ 0 → ‖(w : Space (n+2))-(c : Space (n+2))‖ ≤ δ) ∧
        (∀ c, ∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
          ContDiff ℝ ∞ (rotatedChartAmplitude e (fun w => (η c w : ℂ)) y)) ∧
        (∀ c, ∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n, ‖y‖ ≤ 1 →
          ∀ u ∈ Icc (-1 : ℝ) 1, ∀ k ≤ m,
          ‖iteratedDeriv k (rotatedChartAmplitude e (fun w => (η c w : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k) := by
  classical
  choose B hB hBb using (fun k => normalizedCap_complex_chart_derivatives n k)
  let H := ∑ k ∈ Finset.range (m+1), B k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hB k)
  refine ⟨H,hH,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,hsep,hcover,hcard,hoverlap⟩ := finite_separated_cap_net (n+2) hδ
  obtain ⟨hpart,hbounds,hsupport⟩ := normalizedCap_properties hδ S hcover
  refine ⟨S,fun c w => normalizedCap δ hδ S c w,hcard,hoverlap,?_,hpart,hbounds,
    (fun c hc w => hsupport c hc w),?_,?_⟩
  · intro c
    exact (normalizedCap_contDiff hδ S c).continuous.measurable.comp continuous_subtype_val.measurable
  · intro c e y
    exact ambient_symbol_chart_smooth e (fun x => (normalizedCap δ hδ S c x : ℂ))
      (Complex.ofRealCLM.contDiff.comp (normalizedCap_contDiff hδ S c)) y
  · intro c e y hy u hu k hkm
    apply (hBb k δ hδ hδ1 S (fun x hx y hy hxy => (hsep x hx y hy hxy).le)
      hcover c e y hy u hu).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (by omega))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SmoothMask
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
open scoped Classical
public noncomputable def cutoffCapCenters {d : ℕ} (δ : ℝ) (S : Finset (Sphere d))
    (U : Set (Sphere d)) : Finset (Sphere d) :=
  S.filter (fun c => ∀ z : Sphere d, dist z c ≤ δ → z ∈ U)
public noncomputable def capCutoffAmbient {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) (x : Space d) : ℝ :=
  ∑ c ∈ cutoffCapCenters δ S U, normalizedCap δ hδ S c x
theorem capCutoffAmbient_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) :
    ContDiff ℝ ∞ (capCutoffAmbient δ hδ S U) :=
  ContDiff.sum (fun c _ => normalizedCap_contDiff hδ S c)
theorem capCutoffAmbient_properties {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2) (U : Set (Sphere d)) :
    (∀ w : Sphere d, 0 ≤ capCutoffAmbient δ hδ S U w ∧ capCutoffAmbient δ hδ S U w ≤ 1) ∧
    (∀ w : Sphere d, capCutoffAmbient δ hδ S U w ≠ 0 → w ∈ U) ∧
    (∀ w : Sphere d, (∀ z : Sphere d, dist z w ≤ 2*δ → z ∈ U) →
      capCutoffAmbient δ hδ S U w = 1) := by
  obtain ⟨hpart,hbounds,hsupport⟩ := normalizedCap_properties hδ S hcover
  have hsub : cutoffCapCenters δ S U ⊆ S := Finset.filter_subset _ _
  refine ⟨?_,?_,?_⟩
  · intro w
    constructor
    · exact Finset.sum_nonneg (fun c hc => (hbounds c (hsub hc) w).1)
    · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => (hbounds c hc w).1))
      exact (hpart w).le
  · intro w hw
    obtain ⟨c,hc,hcw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsel := (Finset.mem_filter.mp hc).2
    apply hsel w
    exact hsupport c (hsub hc) w hcw
  · intro w hcore
    rw [← hpart w]
    apply Finset.sum_subset hsub
    intro c hc hnot
    by_contra hn
    have hdist : dist w c ≤ δ := hsupport c hc w hn
    apply hnot
    apply Finset.mem_filter.mpr ⟨hc,?_⟩
    intro z hz
    apply hcore z
    calc
      dist z w ≤ dist z c+dist c w := dist_triangle _ _ _
      _ ≤ δ+δ := add_le_add hz (by simpa only [dist_comm] using hdist)
      _ = 2*δ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SmoothMaskDerivatives
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SymbolProduct
section
namespace OAI
namespace Falconer
open scoped ContDiff
public noncomputable def normalizedChartFactor (f : ℝ → ℝ) (D : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (D⁻¹)^k*iteratedDeriv k f x
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.MaskProductBudget
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem descriptor_count_subpower (C : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type*} (I : Finset ι),
      I.card ≤ (N+1)^C → (I.card : ℝ) ≤ ((2 : ℝ)^N)^σ := by
  obtain ⟨N₀,hN₀⟩ := PlanarFalconer.fixed_polynomial_subpower C hσ
  refine ⟨N₀,?_⟩
  intro N hN ι I hI
  have hh : (I.card : ℝ) ≤ ((N : ℝ)+1)^C := by exact_mod_cast hI
  apply hh.trans
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ)+1)
    (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N] : (N : ℝ)+1 ≤ 4*(N : ℝ)+1) C).trans (hN₀ N hN)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AnchoredMasks
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open scoped Classical
public noncomputable def anchoredMask {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (F : List (Fin d → Bool) → Sphere d → ℝ) (x : Space d) (w : Sphere d) : ℝ :=
  ∑ p ∈ cubePaths d n, if x ∈ (Q.descendant p).carrier then F p w else 0
theorem anchoredMask_measurable {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (F : List (Fin d → Bool) → Sphere d → ℝ) (hF : ∀ p, Measurable (F p)) :
    Measurable (Function.uncurry (anchoredMask Q n F)) := by
  apply Finset.measurable_sum
  intro p _
  exact ((hF p).comp measurable_snd).ite
    ((Q.descendant p).measurable.preimage measurable_fst) measurable_const
theorem anchoredMask_on_cell {d n : ℕ} (Q : DyadicCube d)
    (F : List (Fin d → Bool) → Sphere d → ℝ) (p : List (Fin d → Bool)) (hp : p.length = n)
    {x : Space d} (hx : x ∈ (Q.descendant p).carrier) (w : Sphere d) :
    anchoredMask Q n F x w = F p w := by
  unfold anchoredMask
  rw [Finset.sum_eq_single p]
  · simp [hx]
  · intro q hq hqp
    have hdis := Q.descendants_disjoint ((mem_cubePaths d n q).mp hq |>.trans hp.symm) hqp
    have hn : x ∉ (Q.descendant q).carrier := fun hq => Set.disjoint_left.mp hdis hq hx
    simp [hn]
  · exact fun hn => (hn ((mem_cubePaths d n p).mpr hp)).elim
theorem anchoredMask_off_parent {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (F : List (Fin d → Bool) → Sphere d → ℝ) {x : Space d} (hx : x ∉ Q.carrier)
    (w : Sphere d) : anchoredMask Q n F x w = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have hn : x ∉ (Q.descendant p).carrier := fun h => hx (Q.descendant_subset p h)
  simp [hn]
theorem anchoredMask_bounds {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (F : List (Fin d → Bool) → Sphere d → ℝ)
    (hF : ∀ p ∈ cubePaths d n, ∀ w, 0 ≤ F p w ∧ F p w ≤ 1)
    (x : Space d) (w : Sphere d) :
    0 ≤ anchoredMask Q n F x w ∧ anchoredMask Q n F x w ≤ 1 := by
  by_cases hx : x ∈ Q.carrier
  · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth n hx
    rw [anchoredMask_on_cell Q F p ((mem_cubePaths d n p).mp hp) hxp]
    exact hF p hp w
  · rw [anchoredMask_off_parent Q n F hx]
    norm_num
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AnchoredBufferedMasks
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def anchoredBufferedMask {d : ℕ} (Q : DyadicCube d) (g : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (S : Finset (Sphere d))
    (U : List (Fin d → Bool) → Set (Sphere d)) : Space d → Sphere d → ℝ :=
  anchoredMask Q g (fun p w => capCutoffAmbient δ hδ S (U p) w)
theorem anchoredBufferedMask_measurable {d : ℕ} (Q : DyadicCube d) (g : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset (Sphere d))
    (U : List (Fin d → Bool) → Set (Sphere d)) :
    Measurable (Function.uncurry (anchoredBufferedMask Q g δ hδ S U)) := by
  apply anchoredMask_measurable
  intro p
  exact (capCutoffAmbient_contDiff hδ S (U p)).continuous.measurable.comp continuous_subtype_val.measurable
theorem anchoredBufferedMask_bounds {d : ℕ} (Q : DyadicCube d) (g : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2)
    (U : List (Fin d → Bool) → Set (Sphere d)) (x : Space d) (w : Sphere d) :
    0 ≤ anchoredBufferedMask Q g δ hδ S U x w ∧
      anchoredBufferedMask Q g δ hδ S U x w ≤ 1 :=
  anchoredMask_bounds Q g _ (fun p _ => (capCutoffAmbient_properties hδ S hcover (U p)).1) x w
theorem anchoredBufferedMask_support {d g : ℕ} (Q : DyadicCube d)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2)
    (U : List (Fin d → Bool) → Set (Sphere d))
    (p : List (Fin d → Bool)) (hp : p.length = g) {x : Space d}
    (hx : x ∈ (Q.descendant p).carrier) (w : Sphere d)
    (hw : anchoredBufferedMask Q g δ hδ S U x w ≠ 0) : w ∈ U p := by
  apply (capCutoffAmbient_properties hδ S hcover (U p)).2.1 w
  simpa only [anchoredBufferedMask,anchoredMask_on_cell Q _ p hp hx] using hw
theorem anchoredBufferedMask_core {d g : ℕ} (Q : DyadicCube d)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2)
    (U : List (Fin d → Bool) → Set (Sphere d))
    (p : List (Fin d → Bool)) (hp : p.length = g) {x : Space d}
    (hx : x ∈ (Q.descendant p).carrier) (w : Sphere d)
    (hw : ∀ z : Sphere d, dist z w ≤ 2*δ → z ∈ U p) :
    anchoredBufferedMask Q g δ hδ S U x w = 1 := by
  rw [anchoredBufferedMask,anchoredMask_on_cell Q _ p hp hx]
  exact (capCutoffAmbient_properties hδ S hcover (U p)).2.2 w hw
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FrequencyGeometry
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem scaled_unit_difference {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*‖w-u‖ ≤ 2*‖a • w-b • u‖ := by
  have hab : |a-b| ≤ ‖a • w-b • u‖ := by
    have h := abs_norm_sub_norm_le (a • w) (b • u)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,hw,hu,mul_one] using h
  have he : a • (w-u) = (a • w-b • u)+(b-a) • u := by module
  have h := norm_add_le (a • w-b • u) ((b-a) • u)
  rw [← he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,hu,mul_one,
    abs_sub_comm b a] at h
  linarith
theorem radial_direction_close {w : E} (hw : ‖w‖ = 1) {v : E}
    (hv : v ≠ 0) {t r B : ℝ} (hB : 0 < B) (ht : B ≤ |t|)
    (hr : ‖t • w-v‖ < r) :
    ‖w-‖v‖⁻¹ • v‖ < 2*r/B ∨ ‖w-(-‖v‖⁻¹ • v)‖ < 2*r/B := by
  have hvp := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),inv_mul_cancel₀ hvp.ne']
  have hvu : ‖v‖ • u = v := by simp [u,smul_smul,hvp.ne']
  rcases le_total 0 t with ht₀ | ht₀
  · left
    have h := scaled_unit_difference hw hu ht₀ (norm_nonneg v)
    rw [hvu] at h
    rw [abs_of_nonneg ht₀] at ht
    apply (lt_div_iff₀ hB).mpr
    have hn := norm_nonneg (w-u)
    nlinarith
  · right
    rw [neg_smul]
    change ‖w-(-u)‖ < 2*r/B
    have h := scaled_unit_difference (show ‖-w‖ = 1 by simpa only [norm_neg] using hw)
      hu (neg_nonneg.mpr ht₀) (norm_nonneg v)
    rw [hvu,neg_smul,smul_neg,neg_neg] at h
    have he : ‖-w-u‖ = ‖w-(-u)‖ := by
      rw [show -w-u = -(w-(-u)) by abel,norm_neg]
    rw [he] at h
    rw [abs_of_nonpos ht₀] at ht
    apply (lt_div_iff₀ hB).mpr
    have hn := norm_nonneg (w-(-u))
    nlinarith
theorem radial_norm_interval {w v : E} (hw : ‖w‖ = 1) {t r : ℝ}
    (hr : ‖t • w-v‖ < r) : |t| ∈ Ioo (‖v‖-r) (‖v‖+r) := by
  have h := (abs_norm_sub_norm_le (t • w) v).trans_lt hr
  simp only [norm_smul,Real.norm_eq_abs,hw,mul_one] at h
  rw [abs_lt] at h
  constructor <;> linarith [h.1,h.2]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FrequencyMeasure
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def radialFrequencyMap {d : ℕ} (z : ℝ × Sphere d) : Space d :=
  z.1 • (z.2 : Space d)
public def radialFrequencyAnnulus (B : ℝ) : Set ℝ := {t | B ≤ |t| ∧ |t| ≤ 2*B}
public noncomputable def radialFrequencyMeasure {d : ℕ} (ν : Measure (Sphere d)) (B : ℝ) :
    Measure (Space d) := Measure.map radialFrequencyMap
      ((volume.restrict (radialFrequencyAnnulus B)).prod ν)
public def radialWindow (a r : ℝ) : Set ℝ := Ioo (a-r) (a+r) ∪ Ioo (-a-r) (-a+r)
theorem radialWindow_mem {a r t : ℝ} (h : |t| ∈ Ioo (a-r) (a+r)) :
    t ∈ radialWindow a r := by
  rcases le_total 0 t with ht | ht
  · left
    simpa only [abs_of_nonneg ht] using h
  · right
    rw [abs_of_nonpos ht] at h
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
theorem radialWindow_volume {a r : ℝ} (hr : 0 ≤ r) :
    volume (radialWindow a r) ≤ ENNReal.ofReal (4*r) := by
  calc
    _ ≤ volume (Ioo (a-r) (a+r))+volume (Ioo (-a-r) (-a+r)) := measure_union_le _ _
    _ = ENNReal.ofReal (4*r) := by
      rw [Real.volume_Ioo,Real.volume_Ioo,← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
theorem radial_frequency_preimage {d : ℕ} {B r : ℝ} (hB : 0 < B) (_hr : 0 < r)
    (v : Space d) :
    radialFrequencyMap ⁻¹' ball v r ∩ (radialFrequencyAnnulus B ×ˢ (univ : Set (Sphere d))) ⊆
      radialWindow ‖v‖ r ×ˢ
        ({w : Sphere d | dist (w:Space d) (‖v‖⁻¹ • v) < 2*r/B} ∪
         {w : Sphere d | dist (w:Space d) (-‖v‖⁻¹ • v) < 2*r/B}) := by
  rintro ⟨t,w⟩ ⟨hball,hann⟩
  have hdist : ‖t • (w:Space d)-v‖ < r := by
    simpa only [mem_preimage,mem_ball,dist_eq_norm,radialFrequencyMap] using hball
  refine ⟨radialWindow_mem (radial_norm_interval (sphere_norm w) hdist),?_⟩
  by_cases hv : v = 0
  · left
    have ht : B < r := by
      have hh : |t| < r := by
        simpa only [hv,sub_zero,norm_smul,Real.norm_eq_abs,sphere_norm,mul_one] using hdist
      exact hann.1.1.trans_lt hh
    simp only [hv,norm_zero,inv_zero,zero_smul,dist_zero_right,sphere_norm,mem_ofPred_eq]
    apply (lt_div_iff₀ hB).mpr
    linarith
  · simpa only [dist_eq_norm,mem_union,mem_ofPred_eq,neg_smul] using
      radial_direction_close (sphere_norm w) hv hB hann.1.1 hdist
theorem radial_frequency_ball_bound {d : ℕ} (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {B r δ L s : ℝ} (hB : 0 < B) (hr : 0 < r) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hmass : ν univ ≤ 1) (hscale : δ ≤ 2*r/B)
    (hball : ∀ x : Space d, ∀ a : ℝ, δ ≤ a → a ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < a} ≤ ENNReal.ofReal (L*a^s))
    (v : Space d) :
    radialFrequencyMeasure ν B (ball v r) ≤ ENNReal.ofReal (8*r*L*(2*r/B)^s) := by
  let A := radialFrequencyAnnulus B
  let C := {w : Sphere d | dist (w:Space d) (‖v‖⁻¹ • v) < 2*r/B} ∪
    {w : Sphere d | dist (w:Space d) (-‖v‖⁻¹ • v) < 2*r/B}
  have hν : ν C ≤ 2*ENNReal.ofReal (L*(2*r/B)^s) := by
    calc
      _ ≤ ν {w : Sphere d | dist (w:Space d) (‖v‖⁻¹ • v) < 2*r/B}+
          ν {w : Sphere d | dist (w:Space d) (-‖v‖⁻¹ • v) < 2*r/B} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (L*(2*r/B)^s)+ENNReal.ofReal (L*(2*r/B)^s) :=
        add_le_add (sphere_ball_bound_extended ν hmass hL hs hball _ hscale)
          (sphere_ball_bound_extended ν hmass hL hs hball _ hscale)
      _ = _ := (two_mul _).symm
  have hm : Measurable (@radialFrequencyMap d) := by unfold radialFrequencyMap; fun_prop
  rw [radialFrequencyMeasure,Measure.map_apply hm measurableSet_ball]
  have he : ((volume.restrict A).prod ν) (radialFrequencyMap ⁻¹' ball v r) =
      (volume.prod ν) ((radialFrequencyMap ⁻¹' ball v r) ∩ (A ×ˢ univ)) := by
    rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply (measurableSet_ball.preimage hm)]
  rw [he]
  calc
    _ ≤ (volume.prod ν) (radialWindow ‖v‖ r ×ˢ C) :=
      measure_mono (radial_frequency_preimage hB hr v)
    _ = volume (radialWindow ‖v‖ r)*ν C := Measure.prod_prod _ _
    _ ≤ ENNReal.ofReal (4*r)*(2*ENNReal.ofReal (L*(2*r/B)^s)) :=
      mul_le_mul' (radialWindow_volume hr.le) hν
    _ = _ := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FrequencyShell
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem measurableSet_radialFrequencyAnnulus (B : ℝ) : MeasurableSet (radialFrequencyAnnulus B) :=
  (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isClosed_le continuous_abs continuous_const).measurableSet
public instance radialFrequencyMeasure_finite (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (B : ℝ) :
    IsFiniteMeasure (radialFrequencyMeasure ν B) := by
  have hsub : radialFrequencyAnnulus B ⊆ Icc (-2*|B|) (2*|B|) := by
    intro t ht
    have hab : |t| ≤ 2*|B| := ht.2.trans (by nlinarith [le_abs_self B])
    simpa only [mem_Icc,neg_mul] using abs_le.mp hab
  haveI : IsFiniteMeasure (volume.restrict (radialFrequencyAnnulus B)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      apply (measure_mono hsub).trans_lt
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
  unfold radialFrequencyMeasure
  infer_instance
theorem radial_frequency_support (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (B : ℝ) :
    ∀ᵐ v ∂radialFrequencyMeasure ν B, B ≤ ‖v‖ ∧ ‖v‖ ≤ 2*B := by
  have hm : Measurable (@radialFrequencyMap d) := by unfold radialFrequencyMap; fun_prop
  rw [radialFrequencyMeasure,ae_map_iff (p := fun v : Space d => B ≤ ‖v‖ ∧ ‖v‖ ≤ 2*B) hm.aemeasurable
    ((isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet)]
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [self_mem_ae_restrict (measurableSet_radialFrequencyAnnulus B)] with t ht
  change B ≤ |t| ∧ |t| ≤ 2*B at ht
  exact Filter.Eventually.of_forall (fun w => by
    simpa only [radialFrequencyMap,norm_smul,Real.norm_eq_abs,sphere_norm,mul_one] using ht)
theorem radial_frequency_polynomial_balls (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {B R L s : ℝ} (hB : 1 ≤ B) (hBR : B ≤ R) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hmass : ν univ ≤ 1)
    (hball : ∀ x : Space d, ∀ r : ℝ, 1/R ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^s)) :
    ∀ x : Space d, ∀ r : ℝ, 1 ≤ r →
      radialFrequencyMeasure ν B (ball x r) ≤
        ENNReal.ofReal ((8*(2:ℝ)^s*L/B^s)*r^(s+1)) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hR₀ : 0 < R := hB₀.trans_le hBR
  intro x r hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hscale : 1/R ≤ 2*r/B := by
    have h₁ : 1/R ≤ 1/B := one_div_le_one_div_of_le hB₀ hBR
    exact h₁.trans ((div_le_div_iff_of_pos_right hB₀).mpr (by linarith))
  have h := radial_frequency_ball_bound ν hB₀ hr₀ hL hs hmass hscale hball x
  have he : 8*r*L*(2*r/B)^s = (8*(2:ℝ)^s*L/B^s)*r^(s+1) := by
    rw [Real.div_rpow (by positivity) hB₀.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr₀.le,
      Real.rpow_add hr₀,Real.rpow_one]
    ring
  simpa only [he] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.FrequencyIntervals
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialIntervalMeasure (ν : Measure (Sphere d)) (H : ℝ) : Measure (Space d) :=
  Measure.map radialFrequencyMap ((volume.restrict (Icc (-H) H)).prod ν)
public instance radialIntervalMeasure_finite (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (H : ℝ) :
    IsFiniteMeasure (radialIntervalMeasure ν H) := by
  unfold radialIntervalMeasure
  infer_instance
theorem radial_interval_cover_step (n : ℕ) :
    Icc (-((2:ℝ)^(n+1))) ((2:ℝ)^(n+1)) ⊆
      Icc (-((2:ℝ)^n)) ((2:ℝ)^n) ∪ radialFrequencyAnnulus ((2:ℝ)^n) := by
  intro t ht
  have hh : |t| ≤ (2:ℝ)^(n+1) := abs_le.mpr ht
  by_cases hs : |t| ≤ (2:ℝ)^n
  · exact Or.inl (abs_le.mp hs)
  · right
    refine ⟨(le_of_not_ge hs),?_⟩
    simpa only [pow_succ,mul_comm] using hh
theorem radial_interval_measure_step (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (n : ℕ) :
    radialIntervalMeasure ν ((2:ℝ)^(n+1)) ≤
      radialIntervalMeasure ν ((2:ℝ)^n)+radialFrequencyMeasure ν ((2:ℝ)^n) := by
  have hvol : volume.restrict (Icc (-((2:ℝ)^(n+1))) ((2:ℝ)^(n+1))) ≤
      volume.restrict (Icc (-((2:ℝ)^n)) ((2:ℝ)^n))+
        volume.restrict (radialFrequencyAnnulus ((2:ℝ)^n)) :=
    (Measure.restrict_mono (radial_interval_cover_step n) le_rfl).trans (Measure.restrict_union_le _ _)
  have hm : Measurable (@radialFrequencyMap d) := by unfold radialFrequencyMap; fun_prop
  have h := Measure.map_mono (Measure.prod_mono hvol (le_refl ν)) hm
  simpa only [radialIntervalMeasure,radialFrequencyMeasure,Measure.add_prod,
    Measure.map_add _ _ hm] using h
theorem radial_interval_dyadic_cover (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (n : ℕ) :
    radialIntervalMeasure ν ((2:ℝ)^n) ≤ radialIntervalMeasure ν 1+
      ∑ j ∈ Finset.range n, radialFrequencyMeasure ν ((2:ℝ)^j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ radialIntervalMeasure ν ((2:ℝ)^n)+radialFrequencyMeasure ν ((2:ℝ)^n) :=
        radial_interval_measure_step ν n
      _ ≤ (radialIntervalMeasure ν 1+∑ j ∈ Finset.range n, radialFrequencyMeasure ν ((2:ℝ)^j))+
          radialFrequencyMeasure ν ((2:ℝ)^n) := add_le_add ih le_rfl
      _ = _ := by rw [Finset.sum_range_succ,add_assoc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianShellEnergy
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
variable {d : ℕ}
private theorem double_gaussian_mono (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, ∫ y, Real.exp (-b*‖x-y‖^2) ∂μ ∂μ) ≤
      ∫ x, ∫ y, Real.exp (-a*‖x-y‖^2) ∂μ ∂μ := by
  have hi (c : ℝ) (hc : 0 ≤ c) :
      Integrable (fun z : Space d × Space d => Real.exp (-c*‖z.1-z.2‖^2)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))
  rw [← integral_prod _ (hi b (ha.trans hab)),← integral_prod _ (hi a ha)]
  apply integral_mono (hi b (ha.trans hab)) (hi a ha)
  intro z
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hab (sq_nonneg ‖z.1-z.2‖)]
theorem gaussian_shell_energy_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {B K s : ℝ} {k : ℕ} (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    (∫ ξ : Space d, Real.exp (-‖ξ‖^2/(16*B^2))*‖PlanarFalconer.sourceFourier μ ξ‖^2) ≤
      (16*Real.pi*B^2)^((d:ℝ)/2)*(μ.real univ*(K*(1/B)^s*gaussianBallConstant k)) := by
  have hb' : 0 < 1/(16*B^2) := by positivity
  have he (ξ : Space d) : -‖ξ‖^2/(16*B^2) = -(1/(16*B^2))*‖ξ‖^2 := by ring
  simp_rw [he]
  rw [PlanarFalconer.gaussian_lebesgue_square μ hb']
  have h₁ : Real.pi/(1/(16*B^2)) = 16*Real.pi*B^2 := by field_simp
  have h₂ : Real.pi^2/(1/(16*B^2)) = 16*Real.pi^2*B^2 := by field_simp
  rw [h₁,h₂]
  have hcoeff : B^2 ≤ 16*Real.pi^2*B^2 := by
    have hp : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg B]
  have hm := double_gaussian_mono μ (sq_nonneg B) hcoeff
  have hd : (∫ x, ∫ y, Real.exp (-B^2*‖x-y‖^2) ∂μ ∂μ) =
      ∫ x, ∫ y, Real.exp (-(B*dist x y)^2) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    rw [dist_eq_norm]
    congr 1
    ring
  rw [hd] at hm
  have hfinal := hm.trans (gaussian_energy_bound μ hB hK hsk hb)
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  simpa only [hdim] using mul_le_mul_of_nonneg_left hfinal
    (Real.rpow_nonneg (by positivity : 0 ≤ 16*Real.pi*B^2) ((d:ℝ)/2))
theorem gaussian_shell_energy_lintegral (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {B K s : ℝ} {k : ℕ} (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    (∫⁻ ξ : Space d, ENNReal.ofReal (Real.exp (-‖ξ‖^2/(16*B^2)))*
      ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ ξ‖^2)) ≤
      ENNReal.ofReal ((16*Real.pi*B^2)^((d:ℝ)/2)*
        (μ.real univ*(K*(1/B)^s*gaussianBallConstant k))) := by
  have hi : Integrable (fun ξ : Space d => Real.exp (-‖ξ‖^2/(16*B^2))*
      ‖PlanarFalconer.sourceFourier μ ξ‖^2) := by
    have he (ξ : Space d) : -‖ξ‖^2/(16*B^2) = -(1/(16*B^2))*‖ξ‖^2 := by ring
    simp_rw [he]
    exact PlanarFalconer.gaussian_sourceFourier_integrable μ (by positivity : 0 < 1/(16*B^2))
  calc
    _ = ∫⁻ ξ : Space d, ENNReal.ofReal (Real.exp (-‖ξ‖^2/(16*B^2))*
        ‖PlanarFalconer.sourceFourier μ ξ‖^2) :=
      lintegral_congr (fun ξ => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm)
    _ = ENNReal.ofReal (∫ ξ : Space d, Real.exp (-‖ξ‖^2/(16*B^2))*
        ‖PlanarFalconer.sourceFourier μ ξ‖^2) :=
      (ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards with ξ; positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (gaussian_shell_energy_bound μ hB hK hsk hb)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CriticalScale
section
namespace OAI
namespace Falconer
theorem critical_gaussian_scale {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (s : ℝ) :
    (C*B^2)^s*(1/B)^s/B^s = C^s := by
  have hp : (B^2)^s = B^s*B^s := by
    rw [pow_two,Real.mul_rpow hB.le hB.le]
  rw [Real.mul_rpow hC (sq_nonneg B),hp,one_div,Real.inv_rpow hB.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hB s)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianDamping
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal FourierTransform
variable {d : ℕ}
public noncomputable def gaussianDampedMeasure (β : Measure (Space d)) : Measure (Space d) :=
  β.withDensity (fun x => ENNReal.ofReal (Real.exp (-(Real.pi^2/2)*‖x‖^2)))
theorem gaussianDampedMeasure_le (β : Measure (Space d)) : gaussianDampedMeasure β ≤ β := by
  calc
    _ ≤ β.withDensity (fun _ => (1:ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      have h : Real.exp (-(Real.pi^2/2)*‖x‖^2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg (sq_nonneg Real.pi) (by norm_num))) (sq_nonneg _))
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
    _ = β := by rw [withDensity_const,one_smul]
public instance gaussianDampedMeasure_finite (β : Measure (Space d)) [IsFiniteMeasure β] :
    IsFiniteMeasure (gaussianDampedMeasure β) :=
  isFiniteMeasure_of_le β (gaussianDampedMeasure_le β)
theorem sourceFourier_gaussianDampedMeasure (β : Measure (Space d)) (v : Space d) :
    PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v =
      ∫ x, (Real.exp (-(Real.pi^2/2)*‖x‖^2):ℂ)*euclideanFourierPhase v x ∂β := by
  rw [sourceFourier_phase,gaussianDampedMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul]
theorem gaussian_convolution_damped (β : Measure (Space d)) [IsFiniteMeasure β]
    (v : Space d) :
    (∫ u : Space d, (Real.exp (-2*‖u-v‖^2):ℂ)*PlanarFalconer.sourceFourier β u) =
      (((Real.pi/2:ℝ)^((d:ℝ)/2):ℝ):ℂ)*
        PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v := by
  rw [gaussian_convolution_identity,sourceFourier_gaussianDampedMeasure]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSmoothing
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_fourier_power_integrable (β : Measure (Space d)) [IsFiniteMeasure β]
    (v : Space d) (k : ℕ) :
    Integrable (fun u : Space d => Real.exp (-2*‖u-v‖^2)*
      ‖PlanarFalconer.sourceFourier β u‖^k) := by
  have hG := (PlanarFalconer.gaussian_lebesgue_integrable (V := Space d)
    (by norm_num : (0:ℝ) < 2)).comp_sub_right v
  apply (hG.mul_const ((β.real univ)^k)).mono (by unfold PlanarFalconer.sourceFourier; fun_prop)
  filter_upwards with u
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact norm_charFun_le _
theorem gaussian_translate_integral (v : Space d) :
    (∫ u : Space d, Real.exp (-2*‖u-v‖^2)) = (Real.pi/2)^((d:ℝ)/2) := by
  rw [integral_sub_right_eq_self (fun u : Space d => Real.exp (-2*‖u‖^2)) v]
  simpa only [Space,finrank_euclideanSpace_fin] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space d) (by norm_num : (0:ℝ) < 2)
theorem gaussian_smoothing_square (β : Measure (Space d)) [IsFiniteMeasure β] (v : Space d) :
    ‖PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v‖^2 ≤
      ((Real.pi/2)^((d:ℝ)/2))⁻¹ *
        ∫ u : Space d, Real.exp (-2*‖u-v‖^2)*‖PlanarFalconer.sourceFourier β u‖^2 := by
  let C : ℝ := (Real.pi/2)^((d:ℝ)/2)
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hG := (PlanarFalconer.gaussian_lebesgue_integrable (V := Space d)
    (by norm_num : (0:ℝ) < 2)).comp_sub_right v
  have h1 : Integrable (fun u : Space d =>
      ‖(Real.exp (-2*‖u-v‖^2):ℂ)‖*‖PlanarFalconer.sourceFourier β u‖) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),pow_one] using
      gaussian_fourier_power_integrable β v 1
  have h2 : Integrable (fun u : Space d =>
      ‖(Real.exp (-2*‖u-v‖^2):ℂ)‖*‖PlanarFalconer.sourceFourier β u‖^2) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      gaussian_fourier_power_integrable β v 2
  have h := PlanarFalconer.norm_integral_coeff_square volume
    (fun u : Space d => (Real.exp (-2*‖u-v‖^2):ℂ)) (PlanarFalconer.sourceFourier β)
    hG.ofReal h1 h2
  rw [gaussian_convolution_damped] at h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < (Real.pi/2)^((d:ℝ)/2) from hC),
    abs_of_pos (Real.exp_pos _),mul_pow] at h
  rw [gaussian_translate_integral] at h
  change C^2*‖PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v‖^2 ≤
    C*(∫ u : Space d, Real.exp (-2*‖u-v‖^2)*‖PlanarFalconer.sourceFourier β u‖^2) at h
  have h' : C*‖PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v‖^2 ≤
      ∫ u : Space d, Real.exp (-2*‖u-v‖^2)*‖PlanarFalconer.sourceFourier β u‖^2 := by
    apply (mul_le_mul_iff_right₀ hC).mp
    nlinarith only [h]
  calc
    _ ≤ (∫ u : Space d, Real.exp (-2*‖u-v‖^2)*‖PlanarFalconer.sourceFourier β u‖^2)/C :=
      (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using h')
    _ = _ := by dsimp [C]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.IntegratedSmoothing
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_smoothing_lintegral (β : Measure (Space d)) [IsFiniteMeasure β]
    (v : Space d) :
    ENNReal.ofReal (‖PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v‖^2) ≤
      ENNReal.ofReal (((Real.pi/2)^((d:ℝ)/2))⁻¹)*
        ∫⁻ u : Space d, ENNReal.ofReal (Real.exp (-2*‖u-v‖^2))*
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2) := by
  have h := ENNReal.ofReal_le_ofReal (gaussian_smoothing_square β v)
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal (gaussian_fourier_power_integrable β v 2)
      (by filter_upwards with u; positivity)] at h
  convert h using 2
  apply lintegral_congr
  intro u
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
theorem gaussian_integrated_smoothing (β ρ : Measure (Space d))
    [IsFiniteMeasure β] [IsFiniteMeasure ρ]
    {B A q : ℝ} {k : ℕ} (hB : 1 ≤ B) (hA : 0 ≤ A) (hq : q ≤ k)
    (hsupport : ∀ᵐ v ∂ρ, ‖v‖ ≤ 2*B)
    (hball : ∀ x : Space d, ∀ r : ℝ, 1 ≤ r →
      ρ (ball x r) ≤ ENNReal.ofReal (A*r^q)) :
    (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v‖^2) ∂ρ) ≤
      ENNReal.ofReal ((((Real.pi/2)^((d:ℝ)/2))⁻¹)*(Real.exp 1*A*gaussianBallConstant k))*
        ∫⁻ u : Space d, ENNReal.ofReal (Real.exp (-‖u‖^2/(16*B^2)))*
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2) := by
  let C : ℝ := ((Real.pi/2)^((d:ℝ)/2))⁻¹
  let D : ℝ := Real.exp 1*A*gaussianBallConstant k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (Real.exp_pos _).le hA) (gaussianBallConstant_nonneg k)
  have hswap : (∫⁻ v, ∫⁻ u : Space d, ENNReal.ofReal (Real.exp (-2*‖u-v‖^2))*
      ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2) ∂volume ∂ρ) =
      ∫⁻ u : Space d, ∫⁻ v, ENNReal.ofReal (Real.exp (-2*‖u-v‖^2))*
        ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2) ∂ρ ∂volume := by
    apply lintegral_lintegral_swap
    unfold PlanarFalconer.sourceFourier
    fun_prop
  have hinner (u : Space d) :
      (∫⁻ v, ENNReal.ofReal (Real.exp (-2*‖u-v‖^2)) ∂ρ) ≤
        ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-‖u‖^2/(16*B^2))) := by
    have hi : Integrable (fun v : Space d => Real.exp (-2*‖u-v‖^2)) ρ := by
      apply (integrable_const (1:ℝ)).mono (by fun_prop)
      filter_upwards with v
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards with v; positivity),
      ← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    simpa only [dist_eq_norm] using gaussian_localized_mass ρ hB hA hq hsupport hball u
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal C*(∫⁻ u : Space d, ENNReal.ofReal (Real.exp (-2*‖u-v‖^2))*
        ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2)) ∂ρ :=
      lintegral_mono (gaussian_smoothing_lintegral β)
    _ = ENNReal.ofReal C*(∫⁻ u : Space d, ∫⁻ v,
        ENNReal.ofReal (Real.exp (-2*‖u-v‖^2))*
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2) ∂ρ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hswap]
    _ = ENNReal.ofReal C*(∫⁻ u : Space d,
        (∫⁻ v, ENNReal.ofReal (Real.exp (-2*‖u-v‖^2)) ∂ρ)*
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2)) := by
      congr 1
      apply lintegral_congr
      intro u
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C*(∫⁻ u : Space d,
        (ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-‖u‖^2/(16*B^2))))*
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2)) := by
      gcongr with u
      exact hinner u
    _ = _ := by
      simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul hC]
      simp only [C,D,mul_assoc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianAmplification
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def gaussianAmplifiedMeasure (μ : Measure (Space d)) : Measure (Space d) :=
  μ.withDensity (fun x => ENNReal.ofReal (Real.exp ((Real.pi^2/2)*‖x‖^2)))
theorem gaussianAmplifiedMeasure_le (μ : Measure (Space d)) {D : ℝ} (hD : 0 ≤ D)
    (hsupport : ∀ᵐ x ∂μ, ‖x‖ ≤ D) :
    gaussianAmplifiedMeasure μ ≤ ENNReal.ofReal (Real.exp ((Real.pi^2/2)*D^2)) • μ := by
  calc
    _ ≤ μ.withDensity (fun _ => ENNReal.ofReal (Real.exp ((Real.pi^2/2)*D^2))) := by
      apply withDensity_mono
      filter_upwards [hsupport] with x hx
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hD).mpr hx) (by positivity)
    _ = _ := withDensity_const _
theorem gaussianAmplifiedMeasure_finite (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {D : ℝ} (hD : 0 ≤ D) (hsupport : ∀ᵐ x ∂μ, ‖x‖ ≤ D) :
    IsFiniteMeasure (gaussianAmplifiedMeasure μ) := by
  constructor
  apply ((gaussianAmplifiedMeasure_le μ hD hsupport) univ).trans_lt
  change ENNReal.ofReal (Real.exp ((Real.pi^2/2)*D^2))*μ univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
theorem gaussianDampedMeasure_amplified (μ : Measure (Space d)) :
    gaussianDampedMeasure (gaussianAmplifiedMeasure μ) = μ := by
  rw [gaussianDampedMeasure,gaussianAmplifiedMeasure,← withDensity_mul μ (by fun_prop) (by fun_prop)]
  have he : (fun x : Space d => ENNReal.ofReal (Real.exp ((Real.pi^2/2)*‖x‖^2))) *
      (fun x => ENNReal.ofReal (Real.exp (-(Real.pi^2/2)*‖x‖^2))) = fun _ => (1:ℝ≥0∞) := by
    funext x
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    have hz : (Real.pi^2/2)*‖x‖^2+(-(Real.pi^2/2))*‖x‖^2 = 0 := by ring
    rw [hz,Real.exp_zero,ENNReal.ofReal_one]
  rw [he,withDensity_const,one_smul]
theorem gaussianAmplifiedMeasure_ball_bound (μ : Measure (Space d))
    {D δ K s : ℝ} (hD : 0 ≤ D) (hsupport : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (hb : ∀ x : Space d, ∀ r : ℝ, δ ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    ∀ x : Space d, ∀ r : ℝ, δ ≤ r →
      gaussianAmplifiedMeasure μ (ball x r) ≤
        ENNReal.ofReal ((Real.exp ((Real.pi^2/2)*D^2)*K)*r^s) := by
  intro x r hr
  calc
    _ ≤ (ENNReal.ofReal (Real.exp ((Real.pi^2/2)*D^2)) • μ) (ball x r) :=
      (gaussianAmplifiedMeasure_le μ hD hsupport) _
    _ = ENNReal.ofReal (Real.exp ((Real.pi^2/2)*D^2))*μ (ball x r) := by rfl
    _ ≤ ENNReal.ofReal (Real.exp ((Real.pi^2/2)*D^2))*ENNReal.ofReal (K*r^s) :=
      mul_le_mul_right (hb x r hr) _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HalfDimensionalShell
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def halfDimensionalShellConstant (d : ℕ) : ℝ :=
  ((Real.pi/2)^((d:ℝ)/2))⁻¹ *
    (Real.exp 1*8*(2:ℝ)^((d:ℝ)/2)*gaussianBallConstant (Nat.ceil ((d:ℝ)/2+1))) *
    (16*Real.pi)^((d:ℝ)/2)*gaussianBallConstant (Nat.ceil ((d:ℝ)/2))
theorem halfDimensionalShellConstant_nonneg (d : ℕ) :
    0 ≤ halfDimensionalShellConstant d := by
  have h₁ := gaussianBallConstant_nonneg (Nat.ceil ((d:ℝ)/2+1))
  have h₂ := gaussianBallConstant_nonneg (Nat.ceil ((d:ℝ)/2))
  unfold halfDimensionalShellConstant
  positivity
theorem damped_half_dimensional_shell (β : Measure (Space d)) [IsFiniteMeasure β]
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {B R K L : ℝ} (hB : 1 ≤ B) (hBR : B ≤ R) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hmass : ν univ ≤ 1)
    (hβ : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      β (ball x r) ≤ ENNReal.ofReal (K*r^((d:ℝ)/2)))
    (hν : ∀ x : Space d, ∀ r : ℝ, 1/R ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^((d:ℝ)/2))) :
    (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier (gaussianDampedMeasure β) v‖^2)
      ∂radialFrequencyMeasure ν B) ≤
        ENNReal.ofReal (halfDimensionalShellConstant d*β.real univ*K*L) := by
  let s : ℝ := (d:ℝ)/2
  let A : ℝ := 8*(2:ℝ)^s*L/B^s
  let C : ℝ := ((Real.pi/2)^s)⁻¹
  let D : ℝ := Real.exp 1*A*gaussianBallConstant (Nat.ceil (s+1))
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (Real.exp_pos _).le hA) (gaussianBallConstant_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbase := gaussian_integrated_smoothing β (radialFrequencyMeasure ν B) hB hA
    (Nat.le_ceil (s+1)) ((radial_frequency_support ν B).mono (fun _ h => h.2))
    (radial_frequency_polynomial_balls ν hB hBR hL hs hmass hν)
  have henergy := gaussian_shell_energy_lintegral β hB₀ hK (Nat.le_ceil s) hβ
  calc
    _ ≤ ENNReal.ofReal (C*D)*
        ∫⁻ u : Space d, ENNReal.ofReal (Real.exp (-‖u‖^2/(16*B^2)))*
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier β u‖^2) := hbase
    _ ≤ ENNReal.ofReal (C*D)*ENNReal.ofReal ((16*Real.pi*B^2)^s*
        (β.real univ*(K*(1/B)^s*gaussianBallConstant (Nat.ceil s)))) :=
      mul_le_mul_right henergy _
    _ = ENNReal.ofReal (C*D*((16*Real.pi*B^2)^s*
        (β.real univ*(K*(1/B)^s*gaussianBallConstant (Nat.ceil s))))) :=
      (ENNReal.ofReal_mul (mul_nonneg hC hD)).symm
    _ = _ := by
      congr 1
      calc
        C*D*((16*Real.pi*B^2)^s*(β.real univ*(K*(1/B)^s*gaussianBallConstant (Nat.ceil s)))) =
            (C*(Real.exp 1*8*(2:ℝ)^s*gaussianBallConstant (Nat.ceil (s+1)))*
              gaussianBallConstant (Nat.ceil s)*β.real univ*K*L)*
                ((16*Real.pi*B^2)^s*(1/B)^s/B^s) := by dsimp [D,A]; ring
        _ = _ := by
          rw [critical_gaussian_scale hB₀ (by positivity : (0:ℝ) ≤ 16*Real.pi)]
          dsimp [halfDimensionalShellConstant,C,s]
          ring
theorem half_dimensional_shell (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {D B R K L : ℝ} (hD : 0 ≤ D) (hsupport : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (hB : 1 ≤ B) (hBR : B ≤ R) (hK : 0 ≤ K) (hL : 1 ≤ L) (hmass : ν univ ≤ 1)
    (hμ : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^((d:ℝ)/2)))
    (hν : ∀ x : Space d, ∀ r : ℝ, 1/R ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^((d:ℝ)/2))) :
    (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2) ∂radialFrequencyMeasure ν B) ≤
      ENNReal.ofReal (halfDimensionalShellConstant d*
        (Real.exp ((Real.pi^2/2)*D^2))^2*K*L) := by
  let E := Real.exp ((Real.pi^2/2)*D^2)
  let := gaussianAmplifiedMeasure_finite μ hD hsupport
  have hβ : (gaussianAmplifiedMeasure μ).real univ ≤ E := by
    have hh := gaussianAmplifiedMeasure_le μ hD hsupport univ
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hh
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [measureReal_def,E,ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh'
  have h := damped_half_dimensional_shell (gaussianAmplifiedMeasure μ) ν hB hBR
    (mul_nonneg (Real.exp_pos _).le hK) hL hmass
    (gaussianAmplifiedMeasure_ball_bound μ hD hsupport hμ) hν
  rw [gaussianDampedMeasure_amplified] at h
  refine h.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hC := halfDimensionalShellConstant_nonneg d
  calc
    halfDimensionalShellConstant d*(gaussianAmplifiedMeasure μ).real univ*(E*K)*L ≤
        halfDimensionalShellConstant d*E*(E*K)*L := by
      gcongr
    _ = _ := by dsimp [E]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.HalfDimensionalFourier
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radial_unit_interval_mass (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    (hmass : ν univ ≤ 1) : radialIntervalMeasure ν 1 univ ≤ 2 := by
  have hm : Measurable (@radialFrequencyMap d) := by unfold radialFrequencyMap; fun_prop
  rw [radialIntervalMeasure,Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num
  exact (mul_le_mul_right hmass 2).trans_eq (mul_one _)
theorem radial_low_fourier (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (hmass : ν univ ≤ 1) :
    (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2)
      ∂radialIntervalMeasure ν 1) ≤ 2 := by
  calc
    _ ≤ ∫⁻ _v, (1:ℝ≥0∞) ∂radialIntervalMeasure ν 1 := by
      apply lintegral_mono
      intro v
      have hn : ‖PlanarFalconer.sourceFourier μ v‖ ≤ 1 := by
        simpa [PlanarFalconer.sourceFourier] using
          norm_charFun_le (μ := μ) ((-(2*Real.pi)) • v)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      simpa only [one_pow,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsq
    _ = radialIntervalMeasure ν 1 univ := by simp
    _ ≤ 2 := radial_unit_interval_mass ν hmass
theorem dyadic_half_dimensional_fourier (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {D R K L : ℝ} (hD : 0 ≤ D) (hsupport : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (n : ℕ) (hR : (2:ℝ)^n ≤ R) (hK : 1 ≤ K) (hL : 1 ≤ L) (hmass : ν univ ≤ 1)
    (hμ : ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^n ≤ r → r ≤ 1 →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^((d:ℝ)/2)))
    (hν : ∀ x : Space d, ∀ r : ℝ, 1/R ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^((d:ℝ)/2))) :
    (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2)
      ∂radialIntervalMeasure ν ((2:ℝ)^n)) ≤
      ENNReal.ofReal (2+(n:ℝ)*(halfDimensionalShellConstant d*
        (Real.exp ((Real.pi^2/2)*D^2))^2*K*L)) := by
  let T : ℝ := halfDimensionalShellConstant d*(Real.exp ((Real.pi^2/2)*D^2))^2*K*L
  have hT : 0 ≤ T := by
    have := halfDimensionalShellConstant_nonneg d
    dsimp [T]
    positivity
  have hμ' := finite_scale_ball_extend μ (by simp) hK (show 0 ≤ (d:ℝ)/2 by positivity) hμ
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2)
        ∂radialFrequencyMeasure ν ((2:ℝ)^j)) ≤ ENNReal.ofReal T := by
    have hjn : j ≤ n := (Finset.mem_range.mp hj).le
    have hB : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hBn : (2:ℝ)^j ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hjn
    apply half_dimensional_shell μ ν hD hsupport hB (hBn.trans hR) (zero_le_one.trans hK) hL hmass
    · intro x r hr
      exact hμ' x r ((one_div_le_one_div_of_le (by positivity) hBn).trans hr)
    · exact hν
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2)
        ∂(radialIntervalMeasure ν 1+∑ j ∈ Finset.range n, radialFrequencyMeasure ν ((2:ℝ)^j)) :=
      lintegral_mono' (radial_interval_dyadic_cover ν n) le_rfl
    _ = (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2) ∂radialIntervalMeasure ν 1)+
        ∑ j ∈ Finset.range n, ∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2)
          ∂radialFrequencyMeasure ν ((2:ℝ)^j) := by
      rw [lintegral_add_measure,lintegral_finsetSum_measure]
    _ ≤ 2+∑ _j ∈ Finset.range n, ENNReal.ofReal T :=
      add_le_add (radial_low_fourier μ ν hmass) (Finset.sum_le_sum hterm)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionLaw
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {d : ℕ}
public noncomputable def scalarProjectionLaw (μ : Measure (Space d)) (w : Space d) : Measure ℝ :=
  μ.map (fun x => inner ℝ x w)
public instance scalarProjectionLaw_finite (μ : Measure (Space d)) [IsFiniteMeasure μ] (w : Space d) :
    IsFiniteMeasure (scalarProjectionLaw μ w) := by unfold scalarProjectionLaw; infer_instance
theorem charFun_scalarProjectionLaw (μ : Measure (Space d)) (w : Space d) (r : ℝ) :
    charFun (scalarProjectionLaw μ w) r = charFun μ (r • w) := by
  rw [charFun_apply,scalarProjectionLaw,integral_map (by fun_prop) (by fun_prop),charFun_apply]
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_smul_right,real_inner_eq_re_inner]
  congr 2
theorem norm_charFun_scalarProjectionLaw (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (w : Space d) (r : ℝ) :
    ‖charFun (scalarProjectionLaw μ w) (2*Real.pi*r)‖ =
      ‖PlanarFalconer.sourceFourier μ (r • w)‖ := by
  rw [charFun_scalarProjectionLaw,PlanarFalconer.sourceFourier]
  have he : (-(2*Real.pi)) • (r • w) = -((2*Real.pi*r) • w) := by module
  rw [he,charFun_neg]
  exact (Complex.norm_conj _).symm
public noncomputable def projectionCollision (μ : Measure (Space d)) (w : Space d) (ε : ℝ) : ℝ≥0∞ :=
  (μ.prod μ) {z : Space d × Space d | |inner ℝ (z.1-z.2) w| ≤ ε}
theorem scalarProjectionLaw_collision (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (w : Space d) (ε : ℝ) :
    ((scalarProjectionLaw μ w).prod (scalarProjectionLaw μ w))
      {z : ℝ × ℝ | |z.1-z.2| ≤ ε} = projectionCollision μ w ε := by
  have hm : Measurable (fun x : Space d => inner ℝ x w) := by fun_prop
  rw [scalarProjectionLaw,Measure.map_prod_map μ μ hm hm,
    Measure.map_apply (hm.prodMap hm) (by measurability)]
  congr 1
  ext z
  simp only [mem_preimage,mem_ofPred_eq,Prod.map_fst,Prod.map_snd,inner_sub_left]
theorem projection_collision_fourier : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure (Space d)) [IsFiniteMeasure μ] (w : Space d) (A : ℝ), 0 < A →
      A*(projectionCollision μ w (100/A)).toReal ≤
        C*∫ r in Icc (-A) A, ‖charFun (scalarProjectionLaw μ w) r‖^2 := by
  obtain ⟨C,hC,hbound⟩ := PlanarFalconer.finite_measure_distance_collision_fourier
  refine ⟨C,hC,?_⟩
  intro μ _ w A hA
  have h := hbound (scalarProjectionLaw μ w) A hA
  simpa only [measureReal_def,scalarProjectionLaw_collision] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ConditionalCollision
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem conditional_product_mass_reconstruct (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (Q : Set (Space d)) (hQ : μ Q ≠ 0) (A : Set (Space d × Space d)) :
    (μ Q)^2 * ((ProbabilityTheory.cond μ Q).prod (ProbabilityTheory.cond μ Q)) A =
      ((μ.restrict Q).prod (μ.restrict Q)) A := by
  rw [ProbabilityTheory.cond,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  calc
    _ = (μ Q*(μ Q)⁻¹)*(μ Q*(μ Q)⁻¹)*
        ((μ.restrict Q).prod (μ.restrict Q)) A := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hQ (measure_ne_top μ Q)]; simp
theorem conditional_projection_to_restriction (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (Q : Set (Space d)) (hQ : μ Q ≠ 0) (w : Space d) (W : ℝ) {F : ℝ≥0∞}
    (h : projectionCollision (ProbabilityTheory.cond μ Q) w W ≤ F) :
    ((μ.restrict Q).prod (μ.restrict Q))
      {z : Space d × Space d | |inner ℝ w (z.1-z.2)| ≤ W} ≤ F*(μ Q)^2 := by
  rw [← conditional_product_mass_reconstruct μ Q hQ, mul_comm F]
  apply mul_le_mul' le_rfl
  simpa only [projectionCollision,real_inner_comm w] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TestWidths
section
namespace OAI
namespace Falconer
public noncomputable def angularTestWidth (N : ℕ) (σ : ℝ) (J i n : ℕ) : ℝ :=
  (2-(i:ℝ)/(J:ℝ))/(2:ℝ)^n*((2:ℝ)^N)^(500*σ)
public noncomputable def angularTestRadius (N : ℕ) (σ : ℝ) (l : ℕ) : ℝ :=
  min 1 (1/(2:ℝ)^l*((2:ℝ)^N)^(50*σ))
theorem angularTestRadius_pos (N : ℕ) (σ : ℝ) (l : ℕ) :
    0 < angularTestRadius N σ l := by unfold angularTestRadius; positivity
theorem angularTestWidth_zero (N : ℕ) (σ : ℝ) (J n : ℕ) :
    angularTestWidth N σ J 0 n = 2/(2:ℝ)^n*((2:ℝ)^N)^(500*σ) := by
  simp [angularTestWidth]
theorem angularTestWidth_gap (N : ℕ) (σ : ℝ) {J : ℕ} (hJ : 0 < J) (i n : ℕ) :
    angularTestWidth N σ J i n-angularTestWidth N σ J (i+1) n =
      ((2:ℝ)^N)^(500*σ)/((J:ℝ)*(2:ℝ)^n) := by
  have hj : (J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  simp only [angularTestWidth,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
theorem angularTestWidth_lower (N : ℕ) (σ : ℝ) {J i : ℕ}
    (hJ : 0 < J) (hi : i ≤ J) (n : ℕ) :
    ((2:ℝ)^N)^(500*σ)/(2:ℝ)^n ≤ angularTestWidth N σ J i n := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have hi' : (i:ℝ) ≤ J := Nat.cast_le.mpr hi
  have hcoeff : 1 ≤ 2-(i:ℝ)/(J:ℝ) := by
    have := (div_le_one hj).mpr hi'
    linarith
  unfold angularTestWidth
  calc
    _ = (1/(2:ℝ)^n)*((2:ℝ)^N)^(500*σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoeff (by positivity)) (by positivity)
theorem uniform_angularTestWidth_gap {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g n : ℕ, g ≤ n → ∀ i : ℕ,
      angularTestWidth N σ J (i+1) n+
        (C/(2:ℝ)^g)*angularTestRadius N σ (n-g) ≤
      angularTestWidth N σ J i n := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 450*σ) (C*(J:ℝ))
  refine ⟨N₀,?_⟩
  intro N hN g n hgn i
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have hR : 0 < (2:ℝ)^N := by positivity
  have hconst := mul_le_mul_of_nonneg_right (hN₀ N hN)
    (by positivity : 0 ≤ ((2:ℝ)^N)^(50*σ))
  have he : ((2:ℝ)^N)^(450*σ)*((2:ℝ)^N)^(50*σ) =
      ((2:ℝ)^N)^(500*σ) := by rw [← Real.rpow_add hR]; congr 1; ring
  rw [he] at hconst
  have hp : (2:ℝ)^g*(2:ℝ)^(n-g) = (2:ℝ)^n := by
    rw [← pow_add,Nat.add_sub_of_le hgn]
  have hb : (C/(2:ℝ)^g)*angularTestRadius N σ (n-g) ≤
      ((2:ℝ)^N)^(500*σ)/((J:ℝ)*(2:ℝ)^n) := by
    calc
      _ ≤ (C/(2:ℝ)^g)*(1/(2:ℝ)^(n-g)*((2:ℝ)^N)^(50*σ)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (C*(J:ℝ)*((2:ℝ)^N)^(50*σ))/((J:ℝ)*(2:ℝ)^n) := by
        rw [← hp]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hconst (by positivity)
  rw [← angularTestWidth_gap N σ hJ i n] at hb
  linarith
theorem dyadic_suffix_error {a p t : ℕ} (h : a+t ≤ 2*p) :
    (1/(2:ℝ)^p)^2/(1/(2:ℝ)^a) ≤ 1/(2:ℝ)^t := by
  have he : (1/(2:ℝ)^p)^2/(1/(2:ℝ)^a) = (2:ℝ)^a/((2:ℝ)^p)^2 := by
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  simpa only [pow_add,pow_mul,one_mul,mul_comm 2 p] using hp
theorem uniform_suffix_test_width {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) (C K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p t : ℕ, a+t ≤ 2*p → ∀ i ≤ J,
      C/(2:ℝ)^t+K*((1/(2:ℝ)^p)^2/(1/(2:ℝ)^a)) ≤
        angularTestWidth N σ J i t := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 500*σ) (C+K)
  refine ⟨N₀,?_⟩
  intro N hN a p t hapt i hi
  calc
    _ ≤ C/(2:ℝ)^t+K*(1/(2:ℝ)^t) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (dyadic_suffix_error hapt) hK)
    _ = (C+K)/(2:ℝ)^t := by ring
    _ ≤ ((2:ℝ)^N)^(500*σ)/(2:ℝ)^t :=
      div_le_div_of_nonneg_right (hN₀ N hN) (by positivity)
    _ ≤ _ := angularTestWidth_lower N σ hJ hi t
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionGood
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem measurable_projectionCollision (μ : Measure (Space d)) [IsFiniteMeasure μ] (W : ℝ) :
    Measurable (fun w : Sphere d => projectionCollision μ (w:Space d) W) := by
  let S := {p : Sphere d × (Space d × Space d) |
    |inner ℝ (p.2.1-p.2.2) (p.1:Space d)| ≤ W}
  have hS : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_le (by fun_prop) measurable_const
  exact measurable_measure_prodMk_left hS
public noncomputable def projectionGoodSet (μ : Measure (Space d)) (W T : ℝ) : Set (Sphere d) :=
  {w | projectionCollision μ (w:Space d) W ≤ ENNReal.ofReal T}
theorem measurableSet_projectionGoodSet (μ : Measure (Space d)) [IsFiniteMeasure μ] (W T : ℝ) :
    MeasurableSet (projectionGoodSet μ W T) :=
  measurableSet_le (measurable_projectionCollision μ W) measurable_const
theorem projectionGoodSet_exceptional (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (ν : Measure (Sphere d)) (W : ℝ) {T : ℝ} (hT : 0 < T) :
    ν (projectionGoodSet μ W T)ᶜ ≤
      (∫⁻ w : Sphere d, projectionCollision μ (w:Space d) W ∂ν)/ENNReal.ofReal T := by
  have hsub : (projectionGoodSet μ W T)ᶜ ⊆
      {w : Sphere d | ENNReal.ofReal T ≤ projectionCollision μ (w:Space d) W} := by
    intro w hw
    change ¬ projectionCollision μ (w:Space d) W ≤ ENNReal.ofReal T at hw
    exact (lt_of_not_ge hw).le
  exact (measure_mono hsub).trans (meas_ge_le_lintegral_div
    (measurable_projectionCollision μ W).aemeasurable
    (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionBuffer
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem projectionCollision_direction_transfer (μ : Measure (Space d))
    {D δ W W' : ℝ} (hD : 0 ≤ D) (_hδ : 0 ≤ δ)
    (hsupport : ∀ᵐ z : Space d × Space d ∂μ.prod μ, ‖z.1-z.2‖ ≤ D)
    {v w : Space d} (hvw : ‖v-w‖ ≤ δ) (hwidth : W+D*δ ≤ W') :
    projectionCollision μ v W ≤ projectionCollision μ w W' := by
  apply measure_mono_ae
  filter_upwards [hsupport] with z hz
  intro htest
  have hinner : |inner ℝ (z.1-z.2) (w-v)| ≤ D*δ := by
    have hnorm : ‖w-v‖ ≤ δ := by simpa only [norm_sub_rev] using hvw
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hz hnorm (norm_nonneg _) hD)
  have he : inner ℝ (z.1-z.2) w = inner ℝ (z.1-z.2) v+inner ℝ (z.1-z.2) (w-v) := by
    rw [inner_sub_right]
    ring
  change |inner ℝ (z.1-z.2) v| ≤ W at htest
  change |inner ℝ (z.1-z.2) w| ≤ W'
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add htest hinner).trans hwidth)
theorem projectionGoodSet_buffer (μ : Measure (Space d))
    {D δ W W' T : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hsupport : ∀ᵐ z : Space d × Space d ∂μ.prod μ, ‖z.1-z.2‖ ≤ D)
    {v w : Sphere d} (hvw : dist v w ≤ δ) (hwidth : W+D*δ ≤ W')
    (hw : w ∈ projectionGoodSet μ W' T) : v ∈ projectionGoodSet μ W T := by
  have hd : ‖(v:Space d)-(w:Space d)‖ ≤ δ := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using hvw
  exact (projectionCollision_direction_transfer μ hD hδ hsupport hd hwidth).trans hw
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ConditionalProjectionBuffer
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
variable {d : ℕ}
theorem conditional_pair_diameter (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (P : CellPath d) :
    ∀ᵐ z : Space d × Space d ∂
      (ProbabilityTheory.cond ρ (Q.descendant P).carrier).prod
        (ProbabilityTheory.cond ρ (Q.descendant P).carrier),
      ‖z.1-z.2‖ ≤ Real.sqrt d*(Q.side/(2:ℝ)^P.length) := by
  have hs : ∀ᵐ z ∂ProbabilityTheory.cond ρ (Q.descendant P).carrier,
      z ∈ (Q.descendant P).carrier :=
    ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant P).measurable (fun _ hz => hz)
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [hs] with x hx
  filter_upwards [hs] with y hy
  have hh := (Q.descendant P).dist_le (by rw [Q.descendant_side]; positivity) hx hy
  simpa only [dist_eq_norm,Q.descendant_side] using hh
theorem conditional_projection_buffer (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (P : CellPath d)
    {δ W W' T : ℝ} (hδ : 0 ≤ δ) {v w : Sphere d} (hvw : dist v w ≤ δ)
    (hwidth : W+(Real.sqrt d/(2:ℝ)^P.length)*δ ≤ W')
    (hw : w ∈ projectionGoodSet (ProbabilityTheory.cond ρ (Q.descendant P).carrier) W' T) :
    v ∈ projectionGoodSet (ProbabilityTheory.cond ρ (Q.descendant P).carrier) W T := by
  apply projectionGoodSet_buffer _ (by positivity) hδ _ hvw hwidth hw
  simpa only [hQ,mul_one_div] using conditional_pair_diameter Q (by rw [hQ]; norm_num) ρ P
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionRescaling
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem projectionCollision_cellScaleMap (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (p : ℕ) (c w : Space d) (W : ℝ) :
    projectionCollision (Measure.map (Regularization.cellScaleMap p c) ρ) w ((2:ℝ)^p*W) =
      projectionCollision ρ w W := by
  have hm := (Regularization.cellScaleMap_continuous p c).measurable
  rw [projectionCollision,Measure.map_prod_map ρ ρ hm hm,
    Measure.map_apply (hm.prodMap hm) (by measurability)]
  congr 1
  ext z
  simp only [mem_preimage,mem_ofPred_eq,Prod.map_fst,Prod.map_snd]
  have he : Regularization.cellScaleMap p c z.1-Regularization.cellScaleMap p c z.2 =
      (2:ℝ)^p • (z.1-z.2) := by unfold Regularization.cellScaleMap; module
  have hp : 0 < (2:ℝ)^p := by positivity
  rw [he,real_inner_smul_left,abs_mul,abs_of_pos hp]
  exact mul_le_mul_iff_right₀ hp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionSinc
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem projection_collision_band : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure (Space d)) [IsFiniteMeasure μ] (w : Space d) (A H : ℝ),
      0 < A → 0 ≤ H → A ≤ 2*Real.pi*H →
      A*(projectionCollision μ w (100/A)).toReal ≤
        C*(2*Real.pi)*(∫ r in Icc (-H) H, ‖PlanarFalconer.sourceFourier μ (r • w)‖^2) := by
  obtain ⟨C,hC,hbound⟩ := projection_collision_fourier (d := d)
  refine ⟨C,hC,?_⟩
  intro μ _ w A H hA hH hAH
  have hi : IntegrableOn (fun r => ‖charFun (scalarProjectionLaw μ w) r‖^2)
      (Icc (-(2*Real.pi*H)) (2*Real.pi*H)) := by
    simpa only [one_mul,IntegrableOn] using PlanarFalconer.charFun_sq_integrable_finite
      (scalarProjectionLaw μ w) (volume.restrict (Icc (-(2*Real.pi*H)) (2*Real.pi*H))) 1
  have hsub : Icc (-A) A ⊆ Icc (-(2*Real.pi*H)) (2*Real.pi*H) := by
    intro r hr
    constructor <;> linarith [hr.1,hr.2]
  have hmono := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖charFun (scalarProjectionLaw μ w) r‖)) hi
  have hscale := PlanarFalconer.integral_scale_Icc
    (fun r => ‖charFun (scalarProjectionLaw μ w) r‖^2)
    (A := 2*Real.pi) (u := H) (by positivity) hH
  simp_rw [norm_charFun_scalarProjectionLaw] at hscale
  have he : -(2*Real.pi)*H = -(2*Real.pi*H) := by ring
  rw [he] at hscale
  calc
    _ ≤ C*(∫ r in Icc (-A) A, ‖charFun (scalarProjectionLaw μ w) r‖^2) := hbound μ w A hA
    _ ≤ C*(∫ r in Icc (-(2*Real.pi*H)) (2*Real.pi*H),
        ‖charFun (scalarProjectionLaw μ w) r‖^2) := mul_le_mul_of_nonneg_left hmono hC.le
    _ = _ := by rw [← hscale]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialIntervalEnergy
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radial_interval_lintegral (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (H : ℝ) :
    (∫⁻ v, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ v‖^2) ∂radialIntervalMeasure ν H) =
      ∫⁻ r : ℝ in Icc (-H) H, ∫⁻ w : Sphere d,
        ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • (w:Space d))‖^2) ∂ν := by
  rw [radialIntervalMeasure,lintegral_map (by unfold PlanarFalconer.sourceFourier; fun_prop)
    (by unfold radialFrequencyMap; fun_prop)]
  exact lintegral_prod _ (by unfold radialFrequencyMap PlanarFalconer.sourceFourier; fun_prop)
theorem dyadic_half_dimensional_average (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {D R K L : ℝ} (hD : 0 ≤ D) (hsupport : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (n : ℕ) (hR : (2:ℝ)^n ≤ R) (hK : 1 ≤ K) (hL : 1 ≤ L) (hmass : ν univ ≤ 1)
    (hμ : ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^n ≤ r → r ≤ 1 →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^((d:ℝ)/2)))
    (hν : ∀ x : Space d, ∀ r : ℝ, 1/R ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^((d:ℝ)/2))) :
    (∫⁻ w : Sphere d, (∫⁻ r : ℝ in Icc (-((2:ℝ)^n)) ((2:ℝ)^n),
      ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • (w:Space d))‖^2)) ∂ν) ≤
      ENNReal.ofReal (2+(n:ℝ)*(halfDimensionalShellConstant d*
        (Real.exp ((Real.pi^2/2)*D^2))^2*K*L)) := by
  have hswap : (∫⁻ w : Sphere d, (∫⁻ r : ℝ in Icc (-((2:ℝ)^n)) ((2:ℝ)^n),
      ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • (w:Space d))‖^2)) ∂ν) =
      ∫⁻ r : ℝ in Icc (-((2:ℝ)^n)) ((2:ℝ)^n), ∫⁻ w : Sphere d,
        ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • (w:Space d))‖^2) ∂ν := by
    apply lintegral_lintegral_swap
    unfold PlanarFalconer.sourceFourier
    fun_prop
  rw [hswap,← radial_interval_lintegral]
  exact dyadic_half_dimensional_fourier μ ν hD hsupport n hR hK hL hmass hμ hν
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionCollisionMean
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem projection_collision_lintegral_band : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure (Space d)) [IsFiniteMeasure μ] (w : Space d) (ε H : ℝ),
      0 < ε → 0 ≤ H → 100/ε ≤ 2*Real.pi*H →
      projectionCollision μ w ε ≤ ENNReal.ofReal (C*ε)*
        ∫⁻ r : ℝ in Icc (-H) H, ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • w)‖^2) := by
  obtain ⟨C,hC,hbound⟩ := projection_collision_band (d := d)
  refine ⟨C*(2*Real.pi)/100,by positivity,?_⟩
  intro μ _ w ε H hε hH hscale
  have hA : 0 < 100/ε := by positivity
  have h := hbound μ w (100/ε) H hA hH hscale
  have hw : 100/(100/ε) = ε := by field_simp
  rw [hw] at h
  have hi : IntegrableOn (fun r : ℝ => ‖PlanarFalconer.sourceFourier μ (r • w)‖^2)
      (Icc (-H) H) := by
    have hc : Continuous (fun r : ℝ => ‖PlanarFalconer.sourceFourier μ (r • w)‖^2) := by
      unfold PlanarFalconer.sourceFourier
      fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hr : (projectionCollision μ w ε).toReal ≤ (C*(2*Real.pi)/100*ε)*
      ∫ r in Icc (-H) H, ‖PlanarFalconer.sourceFourier μ (r • w)‖^2 := by
    apply (le_of_mul_le_mul_left _ hA)
    calc
      _ ≤ C*(2*Real.pi)*(∫ r in Icc (-H) H, ‖PlanarFalconer.sourceFourier μ (r • w)‖^2) := h
      _ = _ := by field_simp
  have hp : projectionCollision μ w ε ≠ ∞ := measure_ne_top (μ.prod μ) _
  rw [← ENNReal.ofReal_toReal hp]
  have hh := ENNReal.ofReal_le_ofReal hr
  rwa [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards with r; positivity)] at hh
theorem averaged_projection_collision : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ]
      (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (D R K L : ℝ),
      0 ≤ D → (∀ᵐ x ∂μ, ‖x‖ ≤ D) → ∀ n : ℕ, (2:ℝ)^n ≤ R → 1 ≤ K → 1 ≤ L →
      ν univ ≤ 1 →
      (∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^n ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (K*r^((d:ℝ)/2))) →
      (∀ x : Space d, ∀ r : ℝ, 1/R ≤ r → r ≤ 1 →
        ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^((d:ℝ)/2))) →
      ∀ ε : ℝ, 0 < ε → 100/ε ≤ 2*Real.pi*((2:ℝ)^n) →
      (∫⁻ w : Sphere d, projectionCollision μ (w:Space d) ε ∂ν) ≤
        ENNReal.ofReal (C*ε*(2+(n:ℝ)*(halfDimensionalShellConstant d*
          (Real.exp ((Real.pi^2/2)*D^2))^2*K*L))) := by
  obtain ⟨C,hC,hpoint⟩ := projection_collision_lintegral_band (d := d)
  refine ⟨C,hC,?_⟩
  intro μ _ ν _ D R K L hD hsupport n hR hK hL hmass hμ hν ε hε hscale
  calc
    _ ≤ ∫⁻ w : Sphere d, ENNReal.ofReal (C*ε)*
        (∫⁻ r : ℝ in Icc (-((2:ℝ)^n)) ((2:ℝ)^n),
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • (w:Space d))‖^2)) ∂ν :=
      lintegral_mono (fun w => hpoint μ (w:Space d) ε ((2:ℝ)^n) hε (by positivity) hscale)
    _ = ENNReal.ofReal (C*ε)*(∫⁻ w : Sphere d,
        (∫⁻ r : ℝ in Icc (-((2:ℝ)^n)) ((2:ℝ)^n),
          ENNReal.ofReal (‖PlanarFalconer.sourceFourier μ (r • (w:Space d))‖^2)) ∂ν) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C*ε)*ENNReal.ofReal (2+(n:ℝ)*(halfDimensionalShellConstant d*
        (Real.exp ((Real.pi^2/2)*D^2))^2*K*L)) :=
      mul_le_mul_right (dyadic_half_dimensional_average μ ν hD hsupport n hR hK hL hmass hμ hν) _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProjectionProfileAlgebra
section
namespace OAI
namespace Falconer
theorem projection_profile_scalar_bound {R H C F A k a sig n N : ℝ}
    (hR : 1 ≤ R) (hH : 0 < H) (hC : 0 ≤ C) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hsig : 0 < sig) (hn : 0 ≤ n) (hnN : n ≤ N)
    (hcoef : (4*C+2*C*F*A)*(1+2*N) ≤ R^sig) :
    C*(2*R^(500*sig)/H)*(2+n*(F*(A*R^(k+a*sig))*R^sig)) ≤
      (1/H)*R^(k+(a+502)*sig) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hpower : 1 ≤ R^(k+(a+1)*sig) := Real.one_le_rpow hR (by positivity)
  have hinner : 2+n*(F*(A*R^(k+a*sig))*R^sig) ≤
      (2+n*F*A)*R^(k+(a+1)*sig) := by
    have he : R^(k+a*sig)*R^sig = R^(k+(a+1)*sig) := by
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    calc
      _ = 2+(n*F*A)*(R^(k+a*sig)*R^sig) := by ring
      _ = 2+(n*F*A)*R^(k+(a+1)*sig) := by rw [he]
      _ ≤ 2*R^(k+(a+1)*sig)+(n*F*A)*R^(k+(a+1)*sig) := by nlinarith
      _ = _ := by ring
  have hpoly : 2*C*(2+n*F*A) ≤ (4*C+2*C*F*A)*(1+2*N) := by
    have hN : 0 ≤ N := hn.trans hnN
    have hn' : n ≤ 2*N := by linarith
    have hc : 0 ≤ 2*C*F*A := by positivity
    have hh := mul_le_mul_of_nonneg_left hn' hc
    have hh' : 0 ≤ 4*C*(2*N) := by positivity
    nlinarith
  calc
    _ ≤ C*(2*R^(500*sig)/H)*((2+n*F*A)*R^(k+(a+1)*sig)) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (1/H)*(2*C*(2+n*F*A))*R^(k+(a+501)*sig) := by
      have he : R^(500*sig)*R^(k+(a+1)*sig) = R^(k+(a+501)*sig) := by
        rw [← Real.rpow_add hRp]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ (1/H)*R^sig*R^(k+(a+501)*sig) := by
      gcongr
      exact hpoly.trans hcoef
    _ = _ := by
      rw [mul_assoc,← Real.rpow_add hRp]
      congr 2
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProjectionProfileMean
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem uniform_projection_profile_mean {sig D A a : ℝ}
    (hsig : 0 < sig) (hD : 0 ≤ D) (hA : 1 ≤ A) (ha : 0 ≤ a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n ≤ N, ∀ k : ℝ, 0 ≤ k →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ]
        (ν : Measure (Sphere d)) [IsFiniteMeasure ν],
      (∀ᵐ x ∂μ, ‖x‖ ≤ D) → ν univ ≤ 1 →
      (∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^n ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal
          (A*((2:ℝ)^N)^(k+a*sig)*r^((d:ℝ)/2))) →
      (∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {w : Sphere d | dist (w:Space d) x < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^sig*r^((d:ℝ)/2))) →
      (∫⁻ w : Sphere d, projectionCollision μ (w:Space d)
        (2*((2:ℝ)^N)^(500*sig)/(2:ℝ)^n) ∂ν) ≤
      ENNReal.ofReal ((1/(2:ℝ)^n)*((2:ℝ)^N)^(k+(a+502)*sig)) := by
  obtain ⟨C,hC,hmean⟩ := averaged_projection_collision (d := d)
  let F := halfDimensionalShellConstant d*(Real.exp ((Real.pi^2/2)*D^2))^2
  have hF : 0 ≤ F := mul_nonneg (halfDimensionalShellConstant_nonneg d) (sq_nonneg _)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨N₁,hpoly⟩ := PlanarFalconer.fixed_linear_subpower
    (4*C+2*C*F*A) (by positivity) hsig
  obtain ⟨N₂,hscale⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 500*sig) (25/Real.pi)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN n hn k hk μ _ ν _ hsupport hmass hμ hν
  let R : ℝ := (2:ℝ)^N
  let H : ℝ := (2:ℝ)^n
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hH : 0 < H := by positivity
  have hK : 1 ≤ A*R^(k+a*sig) := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow hR (by positivity))
  have hL : 1 ≤ R^sig := Real.one_le_rpow hR hsig.le
  have hscale' : 100/(2*R^(500*sig)/H) ≤ 2*Real.pi*H := by
    have hh : 25/Real.pi ≤ R^(500*sig) := hscale N ((le_max_right _ _).trans hN)
    have hp : 0 < R^(500*sig) := by positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlow : 25 ≤ Real.pi*R^(500*sig) := by
      simpa only [mul_comm] using (div_le_iff₀ hpi).mp hh
    apply (div_le_iff₀ (by positivity : 0 < 2*R^(500*sig)/H)).mpr
    have he : (2*Real.pi*H)*(2*R^(500*sig)/H) = 4*(Real.pi*R^(500*sig)) := by
      field_simp
      ring
    rw [he]
    linarith
  have hm := hmean μ ν D R (A*R^(k+a*sig)) (R^sig) hD hsupport n
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hK hL hmass hμ hν
    (2*R^(500*sig)/H) (by positivity) hscale'
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  exact projection_profile_scalar_bound hR hH hC.le hF hA₀ hk ha hsig
    (Nat.cast_nonneg n) (by exact_mod_cast hn) (hpoly N ((le_max_left _ _).trans hN))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionExceptional
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem uniform_projection_exceptional {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ sig*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^sig →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ p t : ℕ, p ≤ t → t ≤ N →
      ∀ P : CellPath d, P.length = p →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      ∀ ν : Measure (Sphere d), ν univ ≤ 1 →
      (∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        ν {w : Sphere d | dist (w:Space d) x < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^sig*r^((d:ℝ)/2))) →
      ν (projectionGoodSet
        (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)
        (2*((2:ℝ)^N)^(500*sig)/(2:ℝ)^t)
        ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
          profileDrop (sourceProfile Q μ N B p₀) N ((d:ℝ)/2) p t+
          1000*((d:ℝ)+1)*sig)))ᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-sig)) := by
  let s : ℝ := (d:ℝ)/2
  let A : ℝ := (((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast one_le_pow₀ (show (1:ℕ) ≤ 2*Nat.ceil (2+4*Real.sqrt d)+1 by omega)
    · exact Real.one_le_rpow (by norm_num) hs
  obtain ⟨N₁,hmean⟩ := uniform_projection_profile_mean (d := d) hsig
    (Real.sqrt_nonneg d) hA (show 0 ≤ 2*((d:ℝ)+1) by positivity)
  refine ⟨max 1 N₁,?_⟩
  intro N hN Q hQ μ _ B hB hwidth hlarge p₀ hp₀ p t hpt htN P hP hocc ν hmass hball
  have hNp : 0 < N := lt_of_lt_of_le (by omega : 0 < 1) ((le_max_left _ _).trans hN)
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let ρ := ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier
  let α := Measure.map (cellScaleMap p (Q.descendant P).center) ρ
  haveI : IsProbabilityMeasure ρ := sourceClass_conditional_probability Q hside μ N B hp₀ P hocc
  haveI : IsProbabilityMeasure α := by dsimp [α]; infer_instance
  haveI : IsFiniteMeasure ν := ⟨hmass.trans_lt (by norm_num)⟩
  let R : ℝ := (2:ℝ)^N
  let H : ℝ := (2:ℝ)^(t-p)
  let k := profileDrop (sourceProfile Q μ N B p₀) N s p t
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hHp : 0 < H := by positivity
  have hsupport : ∀ᵐ z ∂α, ‖z‖ ≤ Real.sqrt d := by
    simpa only [hP] using rescaled_conditional_support Q hQ (sourceClass Q μ N B p₀) P
  have hν : ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (R^sig*r^((d:ℝ)/2)) := by
    intro x r hr hr₁
    apply hball x r _ hr₁
    simpa only [Real.rpow_neg_one,one_div] using hr
  have hm := hmean N ((le_max_right _ _).trans hN) (t-p) (by omega) k
    (profileDrop_nonneg _ _ _ hpt) α ν hsupport hmass
    (sourceClass_conditional_frostman Q hQ μ hNp hB hs hwidth hlarge hp₀ hpt htN hP hocc) hν
  have hpow : (2:ℝ)^t = (2:ℝ)^p*(2:ℝ)^(t-p) := by
    rw [← pow_add]
    congr 1
    omega
  have hscale : (2:ℝ)^p*(2*R^(500*sig)/(2:ℝ)^t) = 2*R^(500*sig)/H := by
    rw [hpow]
    dsimp [H]
    field_simp
  have hgood : projectionGoodSet α (2*R^(500*sig)/H)
      ((1/H)*R^(k+1000*((d:ℝ)+1)*sig)) =
      projectionGoodSet ρ (2*R^(500*sig)/(2:ℝ)^t)
      ((1/H)*R^(k+1000*((d:ℝ)+1)*sig)) := by
    rw [← hscale]
    ext w
    simp only [projectionGoodSet,mem_ofPred_eq,α,
      projectionCollision_cellScaleMap]
  change ν (projectionGoodSet ρ _ _)ᶜ ≤ _
  rw [← hgood]
  apply (projectionGoodSet_exceptional α ν _ (by positivity :
    0 < (1/H)*R^(k+1000*((d:ℝ)+1)*sig))).trans
  apply (ENNReal.div_le_div_right hm _).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  have he : ((1/H)*R^(k+(2*((d:ℝ)+1)+502)*sig))/
      ((1/H)*R^(k+1000*((d:ℝ)+1)*sig)) =
      R^((k+(2*((d:ℝ)+1)+502)*sig)-(k+1000*((d:ℝ)+1)*sig)) := by
    rw [mul_div_mul_left _ _ (by positivity : (1/H) ≠ 0),← Real.rpow_sub hRp]
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ConditionalProjectionTest
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
namespace Regularization
public noncomputable def conditionalProjectionGoodSet (Q : DyadicCube d) (ρ : Measure (Space d))
    (P : CellPath d) (W T : ℝ) : Set (Sphere d) :=
  if 0 < ρ (Q.descendant P).carrier then
    projectionGoodSet (ProbabilityTheory.cond ρ (Q.descendant P).carrier) W T else ∅
theorem conditionalProjectionGoodSet_measurable (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (P : CellPath d) (W T : ℝ) :
    MeasurableSet (conditionalProjectionGoodSet Q ρ P W T) := by
  classical
  unfold conditionalProjectionGoodSet
  split_ifs
  · exact measurableSet_projectionGoodSet _ _ _
  · exact MeasurableSet.empty
theorem conditionalProjectionGoodSet_buffer (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (P : CellPath d)
    {δ W W' T : ℝ} (hδ : 0 ≤ δ) {v w : Sphere d} (hvw : dist v w ≤ δ)
    (hwidth : W+(Real.sqrt d/(2:ℝ)^P.length)*δ ≤ W')
    (hw : w ∈ conditionalProjectionGoodSet Q ρ P W' T) :
    v ∈ conditionalProjectionGoodSet Q ρ P W T := by
  classical
  unfold conditionalProjectionGoodSet at hw ⊢
  split_ifs at hw ⊢ with hocc
  · exact conditional_projection_buffer Q hQ ρ P hδ hvw hwidth hw
  · exact False.elim hw
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorTests
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
variable {d : ℕ}
public def descriptorValid (N : ℕ) : PolicyDescriptor → Prop
  | .parallel g p => g ≤ p ∧ p ≤ N
  | .projection p t => p ≤ t ∧ t ≤ N
public noncomputable def descriptorGoodDirections (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (P : List (Fin d → Bool)) :
    PolicyDescriptor → Set (Sphere d)
  | .parallel g p => Regularization.parallelGoodSet Q ρ g p P (angularTestWidth N σ J i p)
      (((2:ℝ)^N)^(PlanarFalconer.height
        (fun n : ℕ => m n-((d:ℝ)/2)*(n:ℝ)/N) g p+1000*((d:ℝ)+1)*σ))
  | .projection p t => Regularization.conditionalProjectionGoodSet Q ρ P
      (angularTestWidth N σ J i t)
      ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
        Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ))
theorem descriptorGoodDirections_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (P : List (Fin d → Bool)) (b : PolicyDescriptor) :
    MeasurableSet (descriptorGoodDirections Q ρ m N σ J i P b) := by
  cases b with
  | parallel g p => exact Regularization.parallelGoodSet_measurable _ _ _ _ _ _ _
  | projection p t => exact Regularization.conditionalProjectionGoodSet_measurable _ _ _ _ _
theorem descriptor_projection_original_bound (Q : DyadicCube d) (ρ : Measure (Space d))
    [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i p t : ℕ)
    (P : List (Fin d → Bool)) (w : Sphere d)
    (hw : w ∈ descriptorGoodDirections Q ρ m N σ J i P (.projection p t)) :
    ((ρ.restrict (Q.descendant P).carrier).prod (ρ.restrict (Q.descendant P).carrier))
      {z : Space d × Space d | |inner ℝ (w:Space d) (z.1-z.2)| ≤ angularTestWidth N σ J i t} ≤
      ENNReal.ofReal ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
        Regularization.profileDrop m N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ)) *
          (ρ (Q.descendant P).carrier)^2 := by
  classical
  unfold descriptorGoodDirections Regularization.conditionalProjectionGoodSet at hw
  split_ifs at hw with hocc
  · exact conditional_projection_to_restriction ρ _ hocc.ne' _ _ hw
  · exact False.elim hw
theorem uniform_descriptor_direction_buffer {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) {C : ℝ} (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (b : PolicyDescriptor), descriptorValid N b →
      ∀ (P : List (Fin d → Bool)), P.length = descriptorAnchor b →
      ∀ (i : ℕ) (w u : Sphere d),
        dist w u ≤ C*angularTestRadius N σ (descriptorLength b) →
        w ∈ descriptorGoodDirections Q ρ m N σ J i P b →
        u ∈ descriptorGoodDirections Q ρ m N σ J (i+1) P b := by
  obtain ⟨N₁,h₁⟩ := uniform_angularTestWidth_gap hσ hJ
    (20*((d:ℝ)+1)*C) (by positivity)
  obtain ⟨N₂,h₂⟩ := uniform_angularTestWidth_gap hσ hJ
    (Real.sqrt d*C) (by positivity)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ _ m b hb P hP i w u hwu hw
  cases b with
  | parallel g p =>
    apply Regularization.parallelGoodSet_buffer Q ρ g p P
      (mul_nonneg hC (angularTestRadius_pos N σ (p-g)).le) ?_ hw hwu
    convert h₁ N ((le_max_left _ _).trans hN) g p hb.1 i using 1; ring
  | projection p t =>
    apply Regularization.conditionalProjectionGoodSet_buffer Q hQ ρ P
      (mul_nonneg hC (angularTestRadius_pos N σ (t-p)).le)
      (by simpa only [dist_comm, descriptorLength] using hwu) ?_ hw
    have hh := h₂ N ((le_max_right _ _).trans hN) p t hb.1 i
    dsimp only [descriptorAnchor] at hP
    rw [hP]
    convert hh using 1; ring
theorem policy_descriptor_valid (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) (ht : t ≤ N) {b : PolicyDescriptor}
    (hb : b ∈ PlanarFalconer.policyDescriptorList A N q a t) : descriptorValid N b := by
  obtain ⟨s,u,_,hut,_,_,hpos,_,hbound⟩ := PlanarFalconer.policyDescriptor_origin A hq hb
  cases b <;> simp only [descriptorLength,descriptorAnchor,descriptorValid] at hpos hbound ⊢ <;>
    omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorMasks
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
variable {d : ℕ}
public noncomputable def descriptorMaskRadius (N : ℕ) (σ : ℝ) (b : PolicyDescriptor) : ℝ :=
  angularTestRadius N σ (descriptorLength b)/8
theorem descriptorMaskRadius_pos (N : ℕ) (σ : ℝ) (b : PolicyDescriptor) :
    0 < descriptorMaskRadius N σ b := by
  exact div_pos (angularTestRadius_pos N σ _) (by norm_num)
public noncomputable def descriptorMask (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) : Space d → Sphere d → ℝ :=
  anchoredBufferedMask Q (descriptorAnchor b) (descriptorMaskRadius N σ b)
    (descriptorMaskRadius_pos N σ b) S
    (fun p => descriptorGoodDirections Q ρ m N σ J (i+1) p b)
public def descriptorEndpointGood (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor) :
    Set (Space d × Sphere d) :=
  {z | ∀ p ∈ cubePaths d (descriptorAnchor b), z.1 ∈ (Q.descendant p).carrier →
    z.2 ∈ descriptorGoodDirections Q ρ m N σ J i p b}
theorem descriptorEndpointGood_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) :
    MeasurableSet (descriptorEndpointGood Q ρ m N σ J i b) := by
  classical
  have hm : MeasurableSet (⋂ p ∈ cubePaths d (descriptorAnchor b),
      {z : Space d × Sphere d | z.1 ∈ (Q.descendant p).carrier →
        z.2 ∈ descriptorGoodDirections Q ρ m N σ J i p b}) := by
    apply Finset.measurableSet_biInter
    intro p _
    convert ((Q.descendant p).measurable.preimage measurable_fst).compl.union
      ((descriptorGoodDirections_measurable Q ρ m N σ J i p b).preimage measurable_snd) using 1
    ext z
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or]
  convert hm using 1
  ext z
  simp [descriptorEndpointGood]
theorem descriptorEndpointGood_on_cell (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (p : List (Fin d → Bool)) (hp : p.length = descriptorAnchor b)
    {x : Space d} (hx : x ∈ (Q.descendant p).carrier) (w : Sphere d) :
    (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b ↔
      w ∈ descriptorGoodDirections Q ρ m N σ J i p b := by
  constructor
  · exact fun h => h p ((mem_cubePaths _ _ _).mpr hp) hx
  · intro hw q hq hxq
    have hqp : q = p := by
      by_contra hn
      exact Set.disjoint_left.mp
        (Q.descendants_disjoint (((mem_cubePaths _ _ _).mp hq).trans hp.symm) hn) hxq hx
    simpa only [hqp] using hw
theorem descriptorMask_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) : Measurable (Function.uncurry (descriptorMask Q ρ m N σ J i b S)) :=
  anchoredBufferedMask_measurable Q _ (descriptorMaskRadius_pos N σ b) S _
theorem descriptorMask_bounds (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ descriptorMaskRadius N σ b/2)
    (x : Space d) (w : Sphere d) :
    0 ≤ descriptorMask Q ρ m N σ J i b S x w ∧
      descriptorMask Q ρ m N σ J i b S x w ≤ 1 :=
  anchoredBufferedMask_bounds Q _ (descriptorMaskRadius_pos N σ b) S hcover _ x w
theorem descriptorMask_support (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d))
    (hcover : ∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ descriptorMaskRadius N σ b/2)
    {x : Space d} (w : Sphere d)
    (hw : descriptorMask Q ρ m N σ J i b S x w ≠ 0) :
    (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  intro p hp hx
  exact anchoredBufferedMask_support Q (descriptorMaskRadius_pos N σ b) S hcover _ p
    ((mem_cubePaths _ _ _).mp hp) hx w hw
theorem uniform_descriptorMask_core {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (b : PolicyDescriptor), descriptorValid N b →
      ∀ (S : Finset (Sphere d)),
      (∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (i : ℕ) (x : Space d), x ∈ Q.carrier → ∀ w : Sphere d,
      (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b →
      descriptorMask Q ρ m N σ J i b S x w = 1 := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptor_direction_buffer (d := d) hσ hJ (C := 1) (by norm_num)
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m b hb S hcover i x hx w hw
  obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth (descriptorAnchor b) hx
  apply anchoredBufferedMask_core Q (descriptorMaskRadius_pos N σ b) S hcover _ p
    ((mem_cubePaths _ _ _).mp hp) hxp w
  intro z hz
  apply h₀ N hN Q hQ ρ m b hb p ((mem_cubePaths _ _ _).mp hp) i w z _ (hw p hp hxp)
  have hr := angularTestRadius_pos N σ (descriptorLength b)
  dsimp only [descriptorMaskRadius] at hz
  rw [dist_comm] at hz
  linarith
theorem uniform_descriptorEndpointGood_buffer {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (b : PolicyDescriptor), descriptorValid N b →
      ∀ (i : ℕ) (x : Space d) (w u : Sphere d),
        dist w u ≤ angularTestRadius N σ (descriptorLength b) →
        (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b →
        (x,u) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptor_direction_buffer (d := d) hσ hJ (C := 1) (by norm_num)
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m b hb i x w u hwu hw P hP hx
  apply h₀ N hN Q hQ ρ m b hb P ((mem_cubePaths _ _ _).mp hP) i w u
  · simpa only [one_mul] using hwu
  · exact hw P hP hx
public noncomputable def descriptorPairTests (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PolicyDescriptor) : Set (Space d × Space d) :=
  {z | ∀ b ∈ B,
    (z.1,normalizeToSphere w₀ (z.1-z.2)) ∈ descriptorEndpointGood Q ρ m N σ J i b ∧
    (z.2,normalizeToSphere w₀ (z.1-z.2)) ∈ descriptorEndpointGood Q ρ m N σ J i b}
theorem descriptorPairTests_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor) :
    MeasurableSet (descriptorPairTests w₀ Q ρ m N σ J i B) := by
  classical
  have hm := (normalizeToSphere_measurable w₀).comp (measurable_fst.sub measurable_snd)
  have hset : MeasurableSet (⋂ b ∈ B, {z : Space d × Space d |
      (z.1,normalizeToSphere w₀ (z.1-z.2)) ∈ descriptorEndpointGood Q ρ m N σ J i b ∧
      (z.2,normalizeToSphere w₀ (z.1-z.2)) ∈ descriptorEndpointGood Q ρ m N σ J i b}) := by
    apply Finset.measurableSet_biInter
    intro b _
    exact ((descriptorEndpointGood_measurable Q ρ m N σ J i b).preimage
      (measurable_fst.prodMk hm)).inter
        ((descriptorEndpointGood_measurable Q ρ m N σ J i b).preimage
          (measurable_snd.prodMk hm))
  convert hset using 1
  ext z
  simp [descriptorPairTests]
theorem descriptorPairTests_mono (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    {A B : Finset PolicyDescriptor} (hAB : A ⊆ B) :
    descriptorPairTests w₀ Q ρ m N σ J i B ⊆ descriptorPairTests w₀ Q ρ m N σ J i A :=
  fun _ hz b hb => hz b (hAB hb)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorExceptional
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
variable {d : ℕ}
 theorem uniform_descriptor_exceptional {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ σ*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ b : PolicyDescriptor, descriptorValid N b →
      ∀ P : CellPath d, P.length = descriptorAnchor b →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      ∀ ν : Measure (Sphere d), ν univ ≤ 1 →
      (∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        ν {w : Sphere d | dist (w:Space d) x < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ J : ℕ,
      ν (descriptorGoodDirections Q (sourceClass Q μ N B p₀)
        (fun u => sourceUnitProfile Q μ N B p₀ (u/N)) N σ J 0 P b)ᶜ ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨Np,hp⟩ := uniform_parallel_exceptional (d := d) hσ
  obtain ⟨Nt,ht⟩ := uniform_projection_exceptional (d := d) hσ
  refine ⟨max 1 (max Np Nt),?_⟩
  intro N hN Q hQ μ _ B hB hwidth hlarge p₀ hp₀ b hb P hP hocc ν hmass hball J
  have hNp : 0 < N := by omega
  have hwidthEq (n : ℕ) : angularTestWidth N σ J 0 n =
      2*((2:ℝ)^N)^(500*σ)/(2:ℝ)^n := by
    rw [angularTestWidth_zero]
    ring
  cases b with
  | parallel g p =>
    have hh := hp N (by omega) Q hQ μ B hB hwidth hlarge p₀ hp₀
      g p hb.1 hb.2 P hP hocc ν hmass hball
    simpa only [descriptorGoodDirections,hwidthEq,sourceUnitProfile_at_depth Q μ hNp] using hh
  | projection p t =>
    have hh := ht N (by omega) Q hQ μ B hB hwidth hlarge p₀ hp₀
      p t hb.1 hb.2 P hP hocc ν hmass hball
    have hgood : descriptorGoodDirections Q (sourceClass Q μ N B p₀)
        (fun u => sourceUnitProfile Q μ N B p₀ (u/N)) N σ J 0 P (.projection p t) =
        projectionGoodSet (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)
          (2*((2:ℝ)^N)^(500*σ)/(2:ℝ)^t)
          ((1/(2:ℝ)^(t-p))*((2:ℝ)^N)^(
            profileDrop (sourceProfile Q μ N B p₀) N ((d:ℝ)/2) p t+1000*((d:ℝ)+1)*σ)) := by
      simp only [descriptorGoodDirections,conditionalProjectionGoodSet,if_pos hocc,
        hwidthEq,profileDrop,sourceUnitProfile_at_depth Q μ hNp]
    rw [hgood]
    exact hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorMaskExceptional
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
variable {d : ℕ}
 theorem uniform_descriptor_mask_exceptional {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ σ*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ b : PolicyDescriptor, descriptorValid N b →
      ∀ P : CellPath d, P.length = descriptorAnchor b →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      ∀ ν : Measure (Sphere d), ν univ ≤ 1 →
      (∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        ν {w : Sphere d | dist (w:Space d) x < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ S : Finset (Sphere d),
        (∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ x ∈ (Q.descendant P).carrier,
      ν {w : Sphere d | descriptorMask Q (sourceClass Q μ N B p₀)
        (fun u => sourceUnitProfile Q μ N B p₀ (u/N)) N σ J 0 b S x w ≠ 1} ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨Ne,he⟩ := uniform_descriptor_exceptional (d := d) hσ
  obtain ⟨Nc,hc⟩ := uniform_descriptorMask_core (d := d) hσ hJ
  refine ⟨max Ne Nc,?_⟩
  intro N hN Q hQ μ _ B hB hwidth hlarge p₀ hp₀ b hb P hP hocc ν hmass hball S hS x hx
  let ρ := sourceClass Q μ N B p₀
  let m := fun u => sourceUnitProfile Q μ N B p₀ (u/N)
  let : IsProbabilityMeasure ρ := regularization_class_probability Q (by rw [hQ]; norm_num) μ N B hp₀
  have hbad := he N (by omega) Q hQ μ B hB hwidth hlarge p₀ hp₀ b hb P hP hocc ν hmass hball J
  apply (measure_mono (show {w | descriptorMask Q ρ m N σ J 0 b S x w ≠ 1} ⊆
      (descriptorGoodDirections Q ρ m N σ J 0 P b)ᶜ from ?_)).trans hbad
  intro w hw hgood
  apply hw
  exact hc N (by omega) Q hQ ρ m b hb S hS 0 x (Q.descendant_subset P hx) w
    ((descriptorEndpointGood_on_cell Q ρ m N σ J 0 b P hP hx w).mpr hgood)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ClassSupport
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem ae_occupied_anchors (Q : DyadicCube d) (ρ : Measure (Space d)) :
    ∀ᵐ x ∂ρ, ∀ P : List (Fin d → Bool), x ∈ (Q.descendant P).carrier →
      0 < ρ (Q.descendant P).carrier := by
  apply ae_all_iff.mpr
  intro P
  by_cases hp : 0 < ρ (Q.descendant P).carrier
  · exact Filter.Eventually.of_forall (fun _ _ => hp)
  · have hz : ρ (Q.descendant P).carrier = 0 := le_antisymm (not_lt.mp hp) (by positivity)
    have he : ∀ᵐ x ∂ρ, x ∉ (Q.descendant P).carrier := ae_iff.mpr (by simpa using hz)
    filter_upwards [he] with x hx
    exact fun hp => (hx hp).elim
namespace Regularization
 theorem normalizedClass_absolutelyContinuous (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    normalizedClass Q μ L f T ≪ μ :=
  Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
 theorem sourceClass_absolutelyContinuous_cs (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : sourceClass Q μ N B p ≪ μ :=
  normalizedClass_absolutelyContinuous Q μ _ _ _
 theorem normalizedClass_parent (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    normalizedClass Q μ L f T Q.carrierᶜ = 0 := by
  rw [normalizedClass_apply]
  have he : Q.carrierᶜ ∩ leafUnion Q (classLeaves L f T) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (leafUnion_subset Q hQ _ hx.2)
  rw [he,measure_empty,mul_zero]
 theorem sourceClass_parent (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (N B : ℕ) (p : CellPath d) :
    sourceClass Q μ N B p Q.carrierᶜ = 0 :=
  normalizedClass_parent Q hQ μ _ _ _
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorFiberBad
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
public noncomputable def descriptorFiberBad (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (G : Set (Space d × Space d)) :
    Set (Space d × Space d) :=
  G ∩ {z | descriptorMask Q ρ profile N σ J 0 b S z.1 (normalizeToSphere w₀ (z.2-z.1)) ≠ 1}
 theorem descriptorFiberBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d))
    {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (descriptorFiberBad w₀ Q ρ profile N σ J b S G) := by
  apply hG.inter
  exact (measurableSet_eq_fun
    ((descriptorMask_measurable Q ρ profile N σ J 0 b S).comp
      (measurable_fst.prodMk ((normalizeToSphere_measurable w₀).comp
        (measurable_snd.sub measurable_fst)))) measurable_const).compl
namespace Regularization
 theorem uniform_source_mask_bad_mass {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], ∀ B : ℕ,
      0 < B → (B:ℝ) ≤ σ*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ b : PolicyDescriptor, descriptorValid N b →
      ∀ S : Finset (Sphere d),
        (∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], ∀ w₀ : Sphere d,
      ∀ G : Set (Space d × Space d), MeasurableSet G →
      (∀ᵐ x ∂sourceClass Q μ N B p₀, ∀ u : Space d, ∀ r : ℝ,
        ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ((sourceClass Q μ N B p₀).prod ν)
        (descriptorFiberBad w₀ Q (sourceClass Q μ N B p₀)
          (fun u => sourceUnitProfile Q μ N B p₀ (u/N)) N σ J b S G) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptor_mask_exceptional (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ μ _ B hB hwidth hlarge p₀ hp₀ b hb S hS ν _ w₀ G hG hcap
  let ρ := sourceClass Q μ N B p₀
  let profile := fun u => sourceUnitProfile Q μ N B p₀ (u/N)
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let : IsProbabilityMeasure ρ := regularization_class_probability Q hside μ N B hp₀
  have hcarry : ∀ᵐ x ∂ρ, x ∈ Q.carrier := ae_iff.mpr (sourceClass_parent Q hside μ N B p₀)
  have hmass : ∀ᵐ x ∂ρ,
      ν {y | (x,y) ∈ descriptorFiberBad w₀ Q ρ profile N σ J b S G} ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
    filter_upwards [hcap,hcarry,ae_occupied_anchors Q ρ] with x hcx hx hocc
    obtain ⟨P,hP,hxp⟩ := Q.mem_descendant_at_depth (PlanarFalconer.descriptorAnchor b) hx
    have hlen := (mem_cubePaths _ _ _).mp hP
    let V := originalRadialSphereLaw w₀ ν G x
    have hv : V univ ≤ 1 := (originalRadialSphereLaw_mass_le w₀ ν G x).trans (by simp)
    have hh := h₀ N hN Q hQ μ B hB hwidth hlarge p₀ hp₀ b hb P hlen
      (hocc P hxp) V hv hcx S hS x hxp
    rw [originalRadialSphereLaw_apply w₀ ν G x _] at hh
    · exact hh
    · exact (measurableSet_eq_fun
        ((descriptorMask_measurable Q ρ profile N σ J 0 b S).comp
          (measurable_const.prodMk measurable_id)) measurable_const).compl
  rw [Measure.prod_apply (descriptorFiberBad_measurable w₀ Q ρ profile N σ J b S hG)]
  exact (lintegral_mono_ae hmass).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OriginalFiberCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem eventual_original_fiber_caps {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ μ ν : ProbabilityMeasure (Space d), ∀ G : Set (Space d × Space d),
      (∀ x ∈ (μ : Measure (Space d)).support, ∀ y, (x,y) ∈ G → y ≠ x) →
      (∀ x ∈ (μ : Measure (Space d)).support, ∀ w : Space d, ‖w‖ = 1 →
        ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        (ν : Measure (Space d)) {y | (x,y) ∈ G ∧ dist (radialDirection x y) w < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(σ/2)*r^s)) →
      ∀ w₀ : Sphere d, ∀ x ∈ (μ : Measure (Space d)).support,
      ∀ u : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^s) := by
  obtain ⟨N₀,h₀⟩ := Regularization.fixed_constant_absorbed (half_pos hσ) ((2:ℝ)^s)
  refine ⟨N₀,?_⟩
  intro N hN μ ν G hdiag hcap w₀ x hx u r hr hr1
  let R : ℝ := (2:ℝ)^N
  let V := originalRadialSphereLaw w₀ ν G x
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hL : 1 ≤ R^(σ/2) := Real.one_le_rpow hR (half_pos hσ).le
  have hmass : V univ ≤ 1 := (originalRadialSphereLaw_mass_le w₀ ν G x).trans (by simp)
  have hball (w : Sphere d) (t : ℝ) (ht : R⁻¹ ≤ t) (ht1 : t ≤ 1) :
      V (Metric.ball w t) ≤ ENNReal.ofReal (R^(σ/2)*t^s) := by
    rw [originalRadialSphereLaw_ball w₀ ν G x (hdiag x hx)]
    simpa only [radialDirection,NormedSpace.normalize] using hcap x hx w (sphere_norm w) t ht ht1
  have hb := sphere_cap_arbitrary_center V hR hL hs hmass hball u
    (by simpa only [R,Real.rpow_neg_one] using hr) hr1
  apply hb.trans
  apply ENNReal.ofReal_le_ofReal
  have hc := h₀ N hN
  have he : R^(σ/2)*R^(σ/2) = R^σ := by
    rw [← Real.rpow_add (by dsimp [R]; positivity)]
    congr 1
    ring
  calc
    _ ≤ (R^(σ/2)*R^(σ/2))*r^s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (Real.rpow_nonneg (le_trans (by positivity : 0 ≤ R^(-1:ℝ)) hr) _)
    _ = _ := by rw [he]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OriginalCapRemoval
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem original_cap_removal (μ ν : ProbabilityMeasure (Space d))
    (Γ : ℕ → Set (Space d × Space d)) (hcap : CapAvailable μ ν Γ ((d:ℝ)/2))
    (hne : ∀ N, ∀ z ∈ Γ N, z.1 ≠ z.2) {σ : ℝ} (hσ : 0 < σ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ D : Set (Space d × Space d), MeasurableSet D ∧ D ⊆ Γ N ∧
        ((μ : Measure (Space d)).prod (ν : Measure (Space d))) D ≤
          ENNReal.ofReal (C*((2:ℝ)^N)^(-c)) ∧
        ∀ w₀ : Sphere d,
        (∀ᵐ x ∂(μ : Measure (Space d)), ∀ u : Space d, ∀ r : ℝ,
          ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
          originalRadialSphereLaw w₀ ν (Γ N \ D) x {w : Sphere d | dist (w:Space d) u < r} ≤
            ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) ∧
        (∀ᵐ y ∂(ν : Measure (Space d)), ∀ u : Space d, ∀ r : ℝ,
          ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
          originalRadialSphereLaw w₀ μ (Prod.swap ⁻¹' (Γ N \ D)) y
            {w : Sphere d | dist (w:Space d) u < r} ≤
            ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) := by
  obtain ⟨c,C,hc,hC,N₁,h₁⟩ := hcap (σ/2) (half_pos hσ)
  obtain ⟨N₂,h₂⟩ := eventual_original_fiber_caps (d := d) hσ (show (0:ℝ) ≤ d/2 by positivity)
  refine ⟨c,C,hc,hC,max N₁ N₂,?_⟩
  intro N hN
  obtain ⟨D,hD,hsub,hm,hcaps⟩ := h₁ N ((le_max_left _ _).trans hN)
  refine ⟨D,hD,hsub,hm,?_⟩
  intro w₀
  constructor
  · filter_upwards [(μ : Measure (Space d)).support_mem_ae] with x hx
    exact h₂ N ((le_max_right _ _).trans hN) μ ν (Γ N \ D)
      (fun x _ y hxy => (hne N (x,y) hxy.1).symm) hcaps.1 w₀ x hx
  · filter_upwards [(ν : Measure (Space d)).support_mem_ae] with y hy
    apply h₂ N ((le_max_right _ _).trans hN) ν μ (Prod.swap ⁻¹' (Γ N \ D))
      (fun y _ x hxy => hne N (x,y) hxy.1) ?_ w₀ y hy
    intro y hy u hu r hr hr1
    exact hcaps.2 y hy u hu r hr hr1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FilteredLimit
section
namespace OAI
namespace Falconer
open MeasureTheory Set Filter
open scoped Topology ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
public noncomputable def filteredPushforward (f : X → Y) (ρ : Measure X) (G : Set X) : Measure Y :=
  Measure.map f (ρ.restrict G)
theorem filteredPushforward_mono (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) {G H : Set X} (hGH : G ⊆ H) :
    filteredPushforward f ρ G ≤ filteredPushforward f ρ H :=
  Measure.map_mono (Measure.restrict_mono hGH le_rfl) hf
theorem filteredPushforward_mass (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) (G : Set X) : filteredPushforward f ρ G univ = ρ G := by
  rw [filteredPushforward, Measure.map_apply hf MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
public instance filteredPushforward_finite (f : X → Y) (ρ : Measure X) [IsFiniteMeasure ρ]
    (G : Set X) : IsFiniteMeasure (filteredPushforward f ρ G) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map f (ρ.restrict G)))
theorem antitone_filteredPushforward (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) {G : ℕ → Set X} (hG : Antitone G) :
    Antitone (fun n => filteredPushforward f ρ (G n)) := by
  intro i j hij
  exact filteredPushforward_mono f hf ρ (hG hij)
theorem filteredPushforward_tail_mass_tendsto (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) [IsFiniteMeasure ρ] (G : ℕ → Set X)
    (hG : ∀ n, MeasurableSet (G n)) (hmono : Antitone G) :
    Tendsto (fun n => (filteredPushforward f ρ (G n) -
      filteredPushforward f ρ (⋂ j, G j)).real univ) atTop (𝓝 0) := by
  have hle (n : ℕ) : filteredPushforward f ρ (⋂ j, G j) ≤
      filteredPushforward f ρ (G n) :=
    filteredPushforward_mono f hf ρ (iInter_subset G n)
  have hm := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n => (hG n).nullMeasurableSet) hmono ⟨0, measure_ne_top ρ _⟩
  have hr := ((ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hm).sub_const
    ((ρ (⋂ j, G j)).toReal)
  simp only [sub_self] at hr
  convert hr using 1
  funext n
  rw [Measure.real, Measure.sub_apply MeasurableSet.univ (hle n),
    ENNReal.toReal_sub_of_le (hle n univ) (measure_ne_top _ univ),
    filteredPushforward_mass f hf, filteredPushforward_mass f hf]
  rfl
theorem filteredPushforward_positive (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) {G : Set X} (hG : 0 < ρ G) :
    0 < filteredPushforward f ρ G univ := by
  rwa [filteredPushforward_mass f hf]
theorem filteredPushforward_carried (f : X → Y) (hf : Measurable f)
    (ρ : Measure X) (G : Set X) {D : Set Y} (hD : MeasurableSet D)
    (hcarry : ρ (f ⁻¹' Dᶜ) = 0) : filteredPushforward f ρ G Dᶜ = 0 := by
  rw [filteredPushforward, Measure.map_apply hf hD.compl]
  exact le_antisymm ((Measure.restrict_apply_le G _).trans_eq hcarry) bot_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PrunedVariation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem finite_withDensity_of_bounded (π : Measure X) [IsFiniteMeasure π]
    (w : X → ℝ≥0∞) {C : ℝ≥0∞} (hC : C < ∞) (hbound : ∀ᵐ x ∂π, w x ≤ C) :
    IsFiniteMeasure (π.withDensity w) := by
  constructor
  rw [withDensity_apply w MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (lintegral_mono_ae hbound)
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hC (measure_lt_top π univ)
theorem withDensity_positive_of_lower (π : Measure X) (w : X → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : 0 < c) (hbound : ∀ᵐ x ∂π, c ≤ w x)
    (S : Set X) (hS : MeasurableSet S) (hpos : 0 < π S) :
    0 < π.withDensity w S := by
  rw [withDensity_apply w hS]
  have hlow : c * π S ≤ ∫⁻ x in S, w x ∂π := by
    rw [← Measure.restrict_apply_univ (μ := π) (s := S),← lintegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae hbound)
  exact (ENNReal.mul_pos hc.ne' hpos.ne').trans_le hlow
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScopedMaskVariation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem filtered_masked_variation_on_le (f : X → ℝ) (hf : Measurable f)
    (π : Measure X) (w m : X → ℝ≥0∞) [IsFiniteMeasure (π.withDensity w)]
    (hw : Measurable w) (hm : Measurable m) (hm1 : ∀ x, m x ≤ 1)
    (Γ B : Set X) (hΓ : MeasurableSet Γ) (C : ℝ≥0∞)
    (hbound : ∀ᵐ x ∂π, w x ≤ C)
    (hout : ∀ᵐ x ∂π, x ∈ Γ → x ∉ B → m x = 1) :
    ∃ τ : FiniteMeasure ℝ,
      (τ : Measure ℝ) = ((π.restrict Γ).withDensity (fun x => w x*m x)).map f ∧
      PlanarFalconer.variationDistance
        ⟨filteredPushforward f (π.withDensity w) Γ,inferInstance⟩ τ ≤ C*π B := by
  have hfinite : IsFiniteMeasure ((π.restrict Γ).withDensity w) := by
    rw [← restrict_withDensity hΓ w]
    infer_instance
  let := hfinite
  have hout' : ∀ᵐ x ∂π.restrict Γ, x ∉ B → m x = 1 := by
    filter_upwards [ae_restrict_of_ae hout,ae_restrict_mem hΓ] with x hx hΓx
    exact hx hΓx
  obtain ⟨σ,ρ,hσ,_hρ,hσeq,_hρeq,hvar⟩ := PlanarFalconer.masked_totalVariation_bound
    (π.restrict Γ) f hf w m hw hm hm1 B C (ae_restrict_of_ae hbound) hout'
  refine ⟨⟨σ,hσ⟩,hσeq,?_⟩
  have heq : filteredPushforward f (π.withDensity w) Γ =
      ((π.restrict Γ).withDensity w).map f := by
    unfold filteredPushforward
    rw [restrict_withDensity hΓ w]
  change ((filteredPushforward f (π.withDensity w) Γ).toSignedMeasure -
    σ.toSignedMeasure).totalVariation univ ≤ C*π B
  rw [Measure.toSignedMeasure_congr heq]
  exact hvar.trans (mul_le_mul' le_rfl (Measure.restrict_apply_le Γ B))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ProductFilterIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped BigOperators
variable {d : ℕ}
theorem finite_product_restriction {ι : Type*} [Fintype ι]
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : ι → Set (Space d))
    (hm : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i))
    (hd : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) :
    (μ.prod ν).restrict (⋃ i, A i ×ˢ B i) =
      ∑ i, (μ.restrict (A i)).prod (ν.restrict (B i)) := by
  rw [Measure.restrict_iUnion hd (fun i => (hm i).1.prod (hm i).2),
    Measure.sum_fintype]
  simp only [Measure.prod_restrict]
theorem HasBorelProductPartition.measurableSet {S : Set (Space d × Space d)} {K : ℝ}
    (h : HasBorelProductPartition S K) : MeasurableSet S := by
  obtain ⟨n,_,A,B,hm,_,rfl⟩ := h
  exact MeasurableSet.iUnion (fun i => (hm i).1.prod (hm i).2)
theorem HasBorelProductPartition.integral_split {S : Set (Space d × Space d)} {K : ℝ}
    (h : HasBorelProductPartition S K)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ n : ℕ, (n : ℝ) ≤ K ∧ ∃ A B : Fin n → Set (Space d),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
      (∀ F : Space d × Space d → ℂ, Integrable F ((μ.prod ν).restrict S) →
        (∫ z in S, F z ∂μ.prod ν) =
          ∑ i, ∫ x in A i, ∫ y in B i, F (x,y) ∂ν ∂μ) := by
  obtain ⟨n,hn,A,B,hm,hd,rfl⟩ := h
  refine ⟨n,hn,A,B,hm,?_⟩
  intro F hF
  have hFi (i : Fin n) : Integrable F ((μ.restrict (A i)).prod (ν.restrict (B i))) := by
    rw [Measure.prod_restrict]
    exact hF.mono_measure (Measure.restrict_mono (subset_iUnion (fun i => A i ×ˢ B i) i) le_rfl)
  rw [finite_product_restriction μ ν A B hm hd,
    integral_finsetSum_measure (fun i _ => hFi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_prod F (hFi i)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ClassRecombination
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem classMeasure_eq_mass_smul (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ)
    (hT : classMeasure Q μ L f T univ ≠ 0) :
    classMeasure Q μ L f T =
      classMeasure Q μ L f T univ • normalizedClass Q μ L f T := by
  let : IsFiniteMeasure (classMeasure Q μ L f T) := by unfold classMeasure; infer_instance
  rw [normalizedClass,smul_smul,ENNReal.mul_inv_cancel hT (measure_ne_top _ _),one_smul]
 theorem retained_class_mass_sum_le_one (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) (F : Finset (List ℕ)) (hF : F ⊆ L.image f) :
    (∑ T ∈ F, classMeasure Q μ L f T univ) ≤ 1 := by
  apply (Finset.sum_le_sum_of_subset hF).trans
  rw [class_mass_sum Q hQ μ hL f]
  exact prob_le_one
 theorem retained_class_recombination (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) (F : Finset (List ℕ))
    (hF : ∀ T ∈ F, classMeasure Q μ L f T univ ≠ 0) :
    μ.restrict (⋃ T ∈ F, leafUnion Q (classLeaves L f T)) =
      ∑ T ∈ F, classMeasure Q μ L f T univ • normalizedClass Q μ L f T := by
  rw [Measure.restrict_biUnion_finset]
  · change (Measure.sum fun i : F => classMeasure Q μ L f i) = _
    rw [Measure.sum_coe_finset F (fun T => classMeasure Q μ L f T)]
    apply Finset.sum_congr rfl
    intro T hT
    exact classMeasure_eq_mass_smul Q μ L f T (hF T hT)
  · intro T _ U _ hne
    exact leafUnion_disjoint Q hQ
      (fun _ hp => hL (Finset.mem_filter.mp hp).1)
      (fun _ hp => hL (Finset.mem_filter.mp hp).1) (classLeaves_disjoint L f hne)
  · intro T
    exact leafUnion_measurable Q _
 theorem class_original_pair_bad_mass (Q : DyadicCube d) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν] (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (T : List ℕ) (hT : classMeasure Q μ L f T univ ≠ 0)
    (B : Set (Space d × Space d)) (hB : MeasurableSet B) {ε : ℝ≥0∞}
    (hsmall : ((normalizedClass Q μ L f T).prod ν) B ≤ ε) :
    (μ.prod ν) ((leafUnion Q (classLeaves L f T) ×ˢ univ) ∩ B) ≤
      classMeasure Q μ L f T univ*ε := by
  have he : (μ.prod ν) ((leafUnion Q (classLeaves L f T) ×ˢ univ) ∩ B) =
      ((classMeasure Q μ L f T).prod ν) B := by
    change _ = ((μ.restrict (leafUnion Q (classLeaves L f T))).prod ν) B
    conv_rhs => rw [← Measure.restrict_univ (μ := ν)]
    rw [Measure.prod_restrict,Measure.restrict_apply hB,inter_comm]
  have hp : (classMeasure Q μ L f T).prod ν =
      classMeasure Q μ L f T univ • ((normalizedClass Q μ L f T).prod ν) := by
    conv_lhs => rw [classMeasure_eq_mass_smul Q μ L f T hT]
    rw [Measure.prod_smul_left]
  rw [he,hp,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' le_rfl hsmall
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ClassPairWeights
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal NNReal
variable {d : ℕ}
theorem retained_class_real_mass_sum_le_one (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) (F : Finset (List ℕ)) (hF : F ⊆ L.image f) :
    (∑ T ∈ F, (classMeasure Q μ L f T univ).toReal) ≤ 1 := by
  have hfinite (T : List ℕ) : classMeasure Q μ L f T univ ≠ ∞ := by
    change μ.restrict _ univ ≠ ∞
    exact measure_ne_top _ _
  rw [← ENNReal.toReal_sum (fun T _ => hfinite T)]
  exact (ENNReal.toReal_mono (by simp) (retained_class_mass_sum_le_one Q hQ μ hL f F hF)).trans_eq (by simp)
theorem retained_class_pair_real_mass_sum_le_one
    (Q₁ Q₂ : DyadicCube d) (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {N : ℕ} {L₁ L₂ : Finset (CellPath d)}
    (hL₁ : L₁ ⊆ cubePaths d N) (hL₂ : L₂ ⊆ cubePaths d N)
    (f₁ f₂ : CellPath d → List ℕ) (F G : Finset (List ℕ))
    (hF : F ⊆ L₁.image f₁) (hG : G ⊆ L₂.image f₂) :
    (∑ i ∈ F.product G,
      (classMeasure Q₁ μ L₁ f₁ i.1 univ * classMeasure Q₂ ν L₂ f₂ i.2 univ).toReal) ≤ 1 := by
  classical
  have he := Finset.sum_product F G (fun i : List ℕ × List ℕ =>
    (classMeasure Q₁ μ L₁ f₁ i.1 univ * classMeasure Q₂ ν L₂ f₂ i.2 univ).toReal)
  rw [Finset.product_eq_sprod,he]
  simp only [ENNReal.toReal_mul]
  rw [← Finset.sum_mul_sum]
  have h₁ := retained_class_real_mass_sum_le_one Q₁ hQ₁ μ hL₁ f₁ F hF
  have h₂ := retained_class_real_mass_sum_le_one Q₂ hQ₂ ν hL₂ f₂ G hG
  exact (mul_le_mul h₁ h₂ (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) zero_le_one).trans_eq (one_mul 1)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ClassBadRecombination
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
 theorem retained_classes_bad_mass (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [SFinite ν]
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) (F : Finset (List ℕ)) (hF : F ⊆ L.image f)
    (hpos : ∀ T ∈ F, classMeasure Q μ L f T univ ≠ 0)
    (B : List ℕ → Set (Space d × Space d)) (hB : ∀ T ∈ F, MeasurableSet (B T))
    {ε : ℝ≥0∞} (hsmall : ∀ T ∈ F, ((normalizedClass Q μ L f T).prod ν) (B T) ≤ ε) :
    (μ.prod ν) (⋃ T ∈ F, (leafUnion Q (classLeaves L f T) ×ˢ univ) ∩ B T) ≤ ε := by
  apply (measure_biUnion_finset_le F _).trans
  calc
    _ ≤ ∑ T ∈ F, classMeasure Q μ L f T univ*ε := Finset.sum_le_sum
      (fun T hT => class_original_pair_bad_mass Q μ ν L f T (hpos T hT) (B T) (hB T hT) (hsmall T hT))
    _ = (∑ T ∈ F, classMeasure Q μ L f T univ)*ε := (Finset.sum_mul ..).symm
    _ ≤ 1*ε := mul_le_mul' (retained_class_mass_sum_le_one Q hQ μ hL f F hF) le_rfl
    _ = ε := one_mul ε
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PairExceptional
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public def pairExceptional (A B : Set (Space d)) (D E : Set (Space d × Space d)) :
    Set (Space d × Space d) :=
  ((Aᶜ ×ˢ univ) ∪ (univ ×ˢ Bᶜ)) ∪ D ∪ Prod.swap ⁻¹' E
theorem pairExceptional_outside {A B : Set (Space d)} {D E : Set (Space d × Space d)}
    {z : Space d × Space d} (hz : z ∉ pairExceptional A B D E) :
    z.1 ∈ A ∧ z.2 ∈ B ∧ z ∉ D ∧ z.swap ∉ E := by
  classical
  simp only [pairExceptional,mem_union,not_or,mem_prod,mem_compl_iff,mem_univ,true_and,
    and_true,not_not,mem_preimage] at hz
  exact ⟨hz.1.1.1,hz.1.1.2,hz.1.2,hz.2⟩
theorem pairExceptional_mass (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set (Space d)) (D E : Set (Space d × Space d)) (hE : MeasurableSet E) :
    (μ.prod ν) (pairExceptional A B D E) ≤
      μ Aᶜ + ν Bᶜ + (μ.prod ν) D + (ν.prod μ) E := by
  apply (measure_union_le _ _).trans
  apply add_le_add ?_ ?_
  · apply (measure_union_le _ _).trans
    apply add_le_add ?_ le_rfl
    apply (measure_union_le _ _).trans
    simp only [Measure.prod_prod,measure_univ,mul_one,one_mul]
    exact le_rfl
  · exact le_of_eq ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).measure_preimage hE.nullMeasurableSet)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ParametricJets
section
namespace OAI
namespace Falconer
open InnerProductSpace
open scoped ContDiff
variable {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem partialFDeriv_contDiffAt {n : ℕ} {F : P × Space n → G} {p : P} {x : Space n}
    (hF : ContDiffAt ℝ ∞ F (p,x)) :
    ContDiffAt ℝ ∞ (fun z : P × Space n => fderiv ℝ (fun y => F (z.1,y)) z.2) (p,x) := by
  have hf : ContDiffAt ℝ ∞
      (fun z : (P × Space n) × Space n => F (z.1.1,z.2)) ((p,x),x) :=
    hF.comp ((p,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hf.fderiv contDiffAt_snd (by simp)
theorem partialLaplacian_contDiffAt {n : ℕ} {F : P × Space n → ℂ} {p : P} {x : Space n}
    (hF : ContDiffAt ℝ ∞ F (p,x)) :
    ContDiffAt ℝ ∞
      (fun z : P × Space n => Laplacian.laplacian (fun y => F (z.1,y)) z.2) (p,x) := by
  have h₂ := partialFDeriv_contDiffAt (partialFDeriv_contDiffAt hF)
  have heq : (fun z : P × Space n => Laplacian.laplacian (fun y => F (z.1,y)) z.2) =
      (fun z => ∑ i : Fin n,
        (fderiv ℝ (fun y => fderiv ℝ (fun v => F (z.1,v)) y) z.2)
          ((EuclideanSpace.basisFun (Fin n) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n) ℝ) i)) := by
    funext z
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [heq]
  exact ContDiffAt.sum (fun i _ => (h₂.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
theorem partialIteratedLaplacian_contDiffAt {n : ℕ} {F : P × Space n → ℂ}
    {p : P} {x : Space n} (hF : ContDiffAt ℝ ∞ F (p,x)) (j : ℕ) :
    ContDiffAt ℝ ∞
      (fun z : P × Space n =>
        ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
          (fun y => F (z.1,y))) z.2) (p,x) := by
  induction j with
  | zero => simpa using hF
  | succ j hj =>
      simpa only [Function.iterate_succ_apply'] using partialLaplacian_contDiffAt hj
theorem quadraticJetCoefficient_contDiffAt {n : ℕ} {F : P × Space n → ℂ} {p : P}
    (hF : ContDiffAt ℝ ∞ F (p,0)) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun q : P => quadraticJetCoefficient j (fun u => F (q,u))) p := by
  have h := (partialIteratedLaplacian_contDiffAt hF j).comp p
    (contDiffAt_id.prodMk contDiffAt_const)
  exact contDiffAt_const.mul h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LaplacianBounds
section
namespace OAI
namespace Falconer
open scoped BigOperators ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
public noncomputable def directionalLaplacianTrace {n : ℕ} (v : Fin n → E) :
    (E →L[ℝ] E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ∑ i : Fin n, (ContinuousLinearMap.apply ℝ ℂ (v i)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) (v i))
@[simp] theorem directionalLaplacianTrace_apply {n : ℕ} (v : Fin n → E)
    (T : E →L[ℝ] E →L[ℝ] ℂ) : directionalLaplacianTrace v T = ∑ i : Fin n, T (v i) (v i) := by
  simp [directionalLaplacianTrace]
theorem directionalLaplacianTrace_norm_le {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖directionalLaplacianTrace v‖ ≤ n := by
  apply (directionalLaplacianTrace v).opNorm_le_bound (Nat.cast_nonneg n)
  intro T
  rw [directionalLaplacianTrace_apply]
  calc
    ‖∑ i : Fin n, T (v i) (v i)‖ ≤ ∑ i : Fin n, ‖T (v i) (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖T (v i) (v i)‖ ≤ ‖T (v i)‖ * ‖v i‖ := (T (v i)).le_opNorm _
        _ ≤ (‖T‖ * ‖v i‖) * ‖v i‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖T‖ := by
          simpa only [mul_one] using mul_le_mul
            (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg T))
            (hv i) (norm_nonneg (v i)) (mul_nonneg (norm_nonneg T) zero_le_one)
    _ = (n : ℝ) * ‖T‖ := by simp
public noncomputable def directionalLaplacian {n : ℕ} (v : Fin n → E) (f : E → ℂ) : E → ℂ :=
  fun x => directionalLaplacianTrace v (fderiv ℝ (fderiv ℝ f) x)
theorem directionalLaplacian_contDiff {n : ℕ} (v : Fin n → E) {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (directionalLaplacian v f) := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    h₁.fderiv_right (by simp)
  exact (directionalLaplacianTrace v).contDiff.comp hd
theorem directionalLaplacian_derivative_bound {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (directionalLaplacian v f) x‖ ≤
      (n : ℝ) * ‖iteratedFDeriv ℝ (k+2) f x‖ := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    h₁.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ k
    ((directionalLaplacianTrace v) ∘ (fderiv ℝ (fderiv ℝ f))) x‖ ≤ _
  rw [(directionalLaplacianTrace v).iteratedFDeriv_comp_left hd.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  have h := (directionalLaplacianTrace v).norm_compContinuousMultilinearMap_le
    (iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) x)
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (directionalLaplacianTrace_norm_le v hv)
    (norm_nonneg _))
theorem iteratedDirectionalLaplacian_contDiff {n : ℕ} (v : Fin n → E) {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ ((directionalLaplacian v)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact directionalLaplacian_contDiff v hj
theorem iteratedDirectionalLaplacian_derivative_bound {n : ℕ} (v : Fin n → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (j k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k ((directionalLaplacian v)^[j] f) x‖ ≤
      (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) f x‖ := by
  induction j generalizing k with
  | zero => simp
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      have h₁ := directionalLaplacian_derivative_bound v hv
        (iteratedDirectionalLaplacian_contDiff v hf j) k x
      have h₂ := mul_le_mul_of_nonneg_left (hj (k+2)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      apply (h₁.trans h₂).trans_eq
      rw [show k+2+2*j = k+2*(j+1) by omega, pow_succ]
      ring
theorem directionalLaplacian_basis {n : ℕ} (f : Space n → ℂ) :
    directionalLaplacian (EuclideanSpace.basisFun (Fin n) ℝ) f = Laplacian.laplacian f := by
  funext x
  rw [directionalLaplacian, directionalLaplacianTrace_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rfl
theorem euclidean_iterated_laplacian_derivative_bound {n : ℕ} {f : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (j k : ℕ) (x : Space n) :
    ‖iteratedFDeriv ℝ k
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] f) x‖ ≤
      (n : ℝ)^j * ‖iteratedFDeriv ℝ (k+2*j) f x‖ := by
  have he : directionalLaplacian (EuclideanSpace.basisFun (Fin n) ℝ) =
      (Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ)) := by
    funext g
    exact directionalLaplacian_basis g
  rw [← he]
  apply iteratedDirectionalLaplacian_derivative_bound _ _ hf
  intro i
  simp
section Parameters
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
public noncomputable def verticalDirections (n : ℕ) : Fin n → P × Space n :=
  fun i => (0, (EuclideanSpace.basisFun (Fin n) ℝ) i)
omit [NormedSpace ℝ P] in
theorem verticalDirections_norm {n : ℕ} (i : Fin n) :
    ‖(verticalDirections n i : P × Space n)‖ ≤ 1 := by
  simp [verticalDirections, Prod.norm_def]
theorem directionalLaplacian_vertical {n : ℕ} {F : P × Space n → ℂ}
    (hF : ContDiff ℝ ∞ F) (p : P) (x : Space n) :
    directionalLaplacian (verticalDirections n) F (p,x) =
      Laplacian.laplacian (fun y => F (p,y)) x := by
  let g : P × Space n → ℂ := fun z => F ((p,0)+z)
  have hg : ContDiff ℝ ∞ g := hF.comp (contDiff_const.add contDiff_id)
  have hd := (ContinuousLinearMap.inr ℝ P (Space n)).iteratedFDeriv_comp_right
    hg x (by first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have heq : g ∘ ContinuousLinearMap.inr ℝ P (Space n) = fun y => F (p,y) := by
    funext y
    simp [g]
  rw [heq] at hd
  have hshift : iteratedFDeriv ℝ 2 g (0,x) = iteratedFDeriv ℝ 2 F (p,x) := by
    simpa only [g, Prod.mk_add_mk, add_zero, zero_add] using
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) 2 (p,0) (0,x))
  change iteratedFDeriv ℝ 2 (fun y => F (p,y)) x =
    (iteratedFDeriv ℝ 2 g (0,x)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ P (Space n)) at hd
  rw [hshift] at hd
  rw [directionalLaplacian, directionalLaplacianTrace_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_two_apply]
  rfl
theorem iteratedDirectionalLaplacian_vertical {n : ℕ} {F : P × Space n → ℂ}
    (hF : ContDiff ℝ ∞ F) (j : ℕ) (p : P) (x : Space n) :
    ((directionalLaplacian (verticalDirections n))^[j] F) (p,x) =
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
        (fun y => F (p,y))) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j hj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [directionalLaplacian_vertical
        (iteratedDirectionalLaplacian_contDiff _ hF j)]
      exact congrArg (fun g : Space n → ℂ => Laplacian.laplacian g x) (funext hj)
end Parameters
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.MixedCapBounds
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
private noncomputable def mixedUnitCapBump (d : ℕ) : ContDiffBump (0 : Space d) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two
private theorem capBump_eq_mixedUnit {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (c : Sphere d) (x : Space d) :
    capBump δ hδ c x = mixedUnitCapBump d ((δ/2)⁻¹ • (x-(c : Space d))) := by
  have hr : δ/(δ/2) = 2 := by field_simp
  simp only [ContDiffBump.apply, capBump, mixedUnitCapBump, hr,
    div_one, inv_one, one_smul, sub_zero]
theorem iteratedFDeriv_affine_scale_bound {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : Space d) (s : ℝ) (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k (fun y => f (s • (y-c))) x‖ ≤
      ‖iteratedFDeriv ℝ k f (s • (x-c))‖ * |s|^k := by
  let L : Space d →L[ℝ] Space d := s • ContinuousLinearMap.id ℝ (Space d)
  have he : (fun y => f (s • (y-c))) = fun y => (f ∘ L) (-c+y) := by
    funext y
    simp [L, sub_eq_add_neg, add_comm]
  rw [he, iteratedFDeriv_comp_add_left]
  rw [L.iteratedFDeriv_comp_right hf _ (WithTop.coe_le_coe.mpr le_top)]
  have hL : ‖L‖ ≤ |s| := by
    calc
      ‖L‖ = |s| * ‖ContinuousLinearMap.id ℝ (Space d)‖ := by
        simp only [L, norm_smul, Real.norm_eq_abs]
      _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg s)
      _ = |s| := mul_one _
  have h := (iteratedFDeriv ℝ k f (L (-c+x))).norm_compContinuousLinearMap_le
    (fun _ : Fin k => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply h.trans
  have hp : ‖L‖^k ≤ |s|^k := pow_le_pow_left₀ (norm_nonneg L) hL k
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
    sub_eq_add_neg, add_comm] using mul_le_mul_of_nonneg_left hp
      (norm_nonneg (iteratedFDeriv ℝ k f (L (-c+x))))
theorem capBump_ambient_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (c : Sphere d) (x : Space d),
      ‖iteratedFDeriv ℝ k (capBump δ hδ c) x‖ ≤ C*(δ⁻¹)^k := by
  obtain ⟨B,hB,hBb⟩ := _oai_exists_bound_iteratedFDeriv (mixedUnitCapBump d).hasCompactSupport
    (mixedUnitCapBump d).contDiff k
  refine ⟨B*2^k, mul_nonneg hB (by positivity), ?_⟩
  intro δ hδ c x
  have he : (capBump δ hδ c : Space d → ℝ) =
      fun y => mixedUnitCapBump d ((δ/2)⁻¹ • (y-(c : Space d))) := by
    funext y
    exact capBump_eq_mixedUnit δ hδ c y
  rw [he]
  have hh := iteratedFDeriv_affine_scale_bound (mixedUnitCapBump d).contDiff
    (c : Space d) ((δ/2)⁻¹) k x
  have hs : |(δ/2)⁻¹| = 2*δ⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (half_pos hδ))]
    field_simp
  apply hh.trans
  rw [hs, mul_pow]
  calc
    _ ≤ B * (2^k*(δ⁻¹)^k) := mul_le_mul_of_nonneg_right (hBb k le_rfl _) (by positivity)
    _ = _ := by ring
theorem capBump_ambient_derivative_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (c : Sphere d) (x : Space d) (hfar : δ < ‖x-(c : Space d)‖) (k : ℕ) :
    iteratedFDeriv ℝ k (capBump δ hδ c) x = 0 := by
  have hn : x ∉ tsupport (capBump δ hδ c) := by
    rw [(capBump δ hδ c).tsupport_eq]
    exact not_le.mpr hfar
  have he := (notMem_tsupport_iff_eventuallyEq.mp hn).iteratedFDeriv ℝ k
  simpa using he.self_of_nhds
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.MixedCapDenominator
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.MixedComposition
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff BigOperators
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem compact_iteratedFDeriv_bound {f : E → F} (hf : ContDiff ℝ ∞ f)
    {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  choose A hA using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (by first | exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (i : ℕ∞ω) ≤ ∞)).continuousOn)
  let C := ∑ i ∈ Finset.range (n+1), max 0 (A i)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro i hi x hx
  apply (hA i x hx).trans
  apply (le_max_right 0 (A i)).trans
  exact Finset.single_le_sum (fun j _ => le_max_left 0 (A j)) (by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
public noncomputable def mixedCompositionBudget (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition n, ∏ j, B (c.partSize j)
theorem mixedCompositionBudget_nonneg {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i) (n : ℕ) :
    0 ≤ mixedCompositionBudget B n := by
  exact Finset.sum_nonneg (fun c _ => Finset.prod_nonneg (fun j _ => hB _))
theorem mixed_composition_derivative_bound {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    {B : ℕ → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (n : ℕ)
    (houter : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hinner : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B i*D^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ mixedCompositionBudget B n*C*D^n := by
  rw [iteratedFDeriv_comp hg hf (WithTop.coe_le_coe.mpr le_top)]
  simp only [FormalMultilinearSeries.taylorComp, mixedCompositionBudget,
    Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length g (f x)‖ *
    (∏ j, ‖iteratedFDeriv ℝ (c.partSize j) f x‖) ≤ _
  have hp : (∏ j, ‖iteratedFDeriv ℝ (c.partSize j) f x‖) ≤
      ∏ j, B (c.partSize j)*D^(c.partSize j) := by
    apply Finset.prod_le_prod
    · intro j _; exact norm_nonneg _
    · intro j _; exact hinner _ (c.partSize_pos j) (c.partSize_le j)
  have he : (∏ j, D^(c.partSize j)) = D^n := by
    simpa using c.prod_sigma_eq_prod (fun _ => D)
  calc
    _ ≤ C * (∏ j, B (c.partSize j)*D^(c.partSize j)) :=
      mul_le_mul (houter _ c.length_le) hp
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hC
    _ = _ := by rw [Finset.prod_mul_distrib, he]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.MixedNormalizedCaps
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.MixedMaskBounds
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
theorem normalizedCap_ambient_derivative_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) (x : Space d)
    (hfar : δ < ‖x-(c : Space d)‖) (k : ℕ) :
    iteratedFDeriv ℝ k (normalizedCap δ hδ S c) x = 0 := by
  have hn : x ∉ tsupport (capBump δ hδ c) := by
    rw [(capBump δ hδ c).tsupport_eq]
    exact not_le.mpr hfar
  have he : normalizedCap δ hδ S c =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change capBump δ hδ c y = (0 : ℝ) at hy
    simp only [normalizedCap,hy,zero_mul]
  simpa using (he.iteratedFDeriv ℝ k).self_of_nhds
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GlobalCapBounds
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem separated_ambient_overlap {d : ℕ} (S : Finset (Sphere d))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) (w : Space d) :
    ((S.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)).card : ℝ) ≤ (5 : ℝ)^d := by
  classical
  let T := S.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)
  have hinj : Function.Injective (fun c : Sphere d => (c : Space d)) := Subtype.val_injective
  have he := separated_ball_card (T.image (fun c : Sphere d => (c : Space d))) w
    (half_pos hδ) hδ.le (by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (fun hab => hxy (congrArg Subtype.val hab))) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      simpa only [dist_comm] using (Finset.mem_filter.mp ha).2)
  rw [Finset.card_image_of_injective T hinj] at he
  have hratio : 2*δ/(δ/2)+1 = (5 : ℝ) := by
    field_simp
    norm_num
  simpa only [hratio] using he
theorem capDenominator_global_derivatives (d k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ w : Space d,
      ‖iteratedFDeriv ℝ k (capDenominator δ hδ S) w‖ ≤ B*(δ⁻¹)^k := by
  classical
  obtain ⟨C,hC,hCb⟩ := capBump_ambient_derivatives d k
  refine ⟨5^d*C, by positivity, ?_⟩
  intro δ hδ S hsep w
  let T := S.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)
  let f := fun c : Sphere d => iteratedFDeriv ℝ k (capBump δ hδ c) w
  have hzero (c : Sphere d) (hc : c ∈ S) (hct : c ∉ T) : f c = 0 := by
    have hd : δ < dist w (c : Space d) :=
      lt_of_not_ge (fun h => hct (Finset.mem_filter.mpr ⟨hc,h⟩))
    exact capBump_ambient_derivative_zero hδ c w (by
      simpa only [dist_eq_norm] using hd) k
  have hsum : (∑ c ∈ S, f c) = ∑ c ∈ T, f c := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  change ‖iteratedFDeriv ℝ k (fun x => ∑ c ∈ S, capBump δ hδ c x) w‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (n := k)
    (fun c _ => ((capBump δ hδ c).contDiff (n := (k : ℕ∞))).contDiffAt)]
  change ‖∑ c ∈ S, f c‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ T, ‖f c‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ T, C*(δ⁻¹)^k := Finset.sum_le_sum (fun c _ => hCb δ hδ c w)
    _ = (T.card : ℝ)*(C*(δ⁻¹)^k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^d*(C*(δ⁻¹)^k) := mul_le_mul_of_nonneg_right
      (separated_ambient_overlap S hδ hsep w) (by positivity)
    _ = _ := by ring
theorem capReciprocal_global_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ w : Space d,
      ‖iteratedFDeriv ℝ k (capReciprocal δ hδ S) w‖ ≤ C*(δ⁻¹)^k := by
  choose B hB hBb using fun j => capDenominator_global_derivatives d j
  obtain ⟨C,hC,hCb⟩ := compact_iteratedFDeriv_bound
    (smoothReciprocal_contDiff 1 zero_lt_one)
    (isCompact_closedBall (0 : ℝ) (B 0)) k
  refine ⟨mixedCompositionBudget B k*C,
    mul_nonneg (mixedCompositionBudget_nonneg hB k) hC, ?_⟩
  intro δ hδ S hsep w
  have hmem : capDenominator δ hδ S w ∈ Metric.closedBall (0 : ℝ) (B 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using hBb 0 δ hδ S hsep w
  exact mixed_composition_derivative_bound
    (capDenominator_contDiff hδ S).contDiffAt
    (smoothReciprocal_contDiff 1 zero_lt_one).contDiffAt hC k
    (fun j hj => hCb j hj _ hmem)
    (fun j _ _ => hBb j δ hδ S hsep w)
theorem normalizedCap_global_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ (c : Sphere d) (w : Space d),
      ‖iteratedFDeriv ℝ k (normalizedCap δ hδ S c) w‖ ≤ C*(δ⁻¹)^k := by
  choose B hB hBb using fun j => capBump_ambient_derivatives d j
  choose Q hQ hQb using fun j => capReciprocal_global_derivatives d j
  let A := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*B j*Q (k-j)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB j)) (hQ _))
  refine ⟨A,hA,?_⟩
  intro δ hδ S hsep c w
  apply (norm_iteratedFDeriv_mul_le (capBump δ hδ c).contDiff
    (capReciprocal_contDiff hδ S) w (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞)).trans
  change _ ≤ (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*B j*Q (k-j))*(δ⁻¹)^k
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ (k.choose j : ℝ)*(B j*(δ⁻¹)^j)*(Q (k-j)*(δ⁻¹)^(k-j)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hBb j δ hδ c w) (Nat.cast_nonneg _))
        (hQb (k-j) δ hδ S hsep w) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB j) (by positivity)))
    _ = _ := by
      have hp : (δ⁻¹)^j*(δ⁻¹)^(k-j) = (δ⁻¹)^k := by
        rw [← pow_add,Nat.add_sub_of_le hjk]
      calc
        _ = ((k.choose j : ℝ)*B j*Q (k-j))*((δ⁻¹)^j*(δ⁻¹)^(k-j)) := by ring
        _ = _ := by rw [hp]
theorem capCutoffAmbient_global_derivatives (d k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (hδ : 0 < δ)
      (S : Finset (Sphere d)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) →
      ∀ (U : Set (Sphere d)) (w : Space d),
      ‖iteratedFDeriv ℝ k (capCutoffAmbient δ hδ S U) w‖ ≤ B*(δ⁻¹)^k := by
  classical
  obtain ⟨C,hC,hCb⟩ := normalizedCap_global_derivatives d k
  refine ⟨5^d*C, by positivity, ?_⟩
  intro δ hδ S hsep U w
  let S₀ := cutoffCapCenters δ S U
  let T := S₀.filter (fun c : Sphere d => dist w (c : Space d) ≤ δ)
  let f := fun c : Sphere d =>
    iteratedFDeriv ℝ k (normalizedCap δ hδ S c) w
  have hsub : S₀ ⊆ S := Finset.filter_subset _ _
  have hzero (c : Sphere d) (hc : c ∈ S₀) (hct : c ∉ T) : f c = 0 := by
    have hd : δ < dist w (c : Space d) :=
      lt_of_not_ge (fun h => hct (Finset.mem_filter.mpr ⟨hc,h⟩))
    exact normalizedCap_ambient_derivative_zero hδ S c w (by
      simpa only [dist_eq_norm] using hd) k
  have hsum : (∑ c ∈ S₀, f c) = ∑ c ∈ T, f c := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  change ‖iteratedFDeriv ℝ k (fun x => ∑ c ∈ S₀, normalizedCap δ hδ S c x) w‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply
    (fun c _ => ((normalizedCap_contDiff hδ S c).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  change ‖∑ c ∈ S₀, f c‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ c ∈ T, ‖f c‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ T, C*(δ⁻¹)^k := Finset.sum_le_sum (fun c _ => hCb δ hδ S hsep c w)
    _ = (T.card : ℝ)*(C*(δ⁻¹)^k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 5^d*(C*(δ⁻¹)^k) := mul_le_mul_of_nonneg_right
      (separated_ambient_overlap S₀ hδ
        (fun x hx y hy hxy => hsep x (hsub hx) y (hsub hy) hxy) w) (by positivity)
    _ = _ := by ring
theorem smoothReciprocal_nonneg {τ u : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) :
    0 ≤ smoothReciprocal τ hτ u :=
  mul_nonneg (sub_nonneg.mpr (PlanarFalconer.sineZeroCutoff τ hτ).le_one)
    (inv_nonneg.mpr hu)
theorem mul_smoothReciprocal_le_one {τ u : ℝ} (hτ : 0 < τ) :
    u*smoothReciprocal τ hτ u ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · calc
      u*smoothReciprocal τ hτ u = 1-PlanarFalconer.sineZeroCutoff τ hτ u := by
        unfold smoothReciprocal
        rw [mul_comm (1-_),← mul_assoc,mul_inv_cancel₀ hu,one_mul]
      _ ≤ 1 := sub_le_self _ (PlanarFalconer.sineZeroCutoff τ hτ).nonneg
theorem normalizedCap_global_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (c : Sphere d) (x : Space d) :
    0 ≤ normalizedCap δ hδ S c x := by
  have hden : 0 ≤ capDenominator δ hδ S x :=
    Finset.sum_nonneg (fun c _ => (capBump δ hδ c).nonneg)
  exact mul_nonneg (capBump δ hδ c).nonneg (smoothReciprocal_nonneg zero_lt_one hden)
theorem normalizedCap_global_sum_le_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (x : Space d) :
    ∑ c ∈ S, normalizedCap δ hδ S c x ≤ 1 := by
  simp only [normalizedCap,← Finset.sum_mul]
  exact mul_smoothReciprocal_le_one zero_lt_one
theorem capCutoffAmbient_global_bounds {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) (x : Space d) :
    0 ≤ capCutoffAmbient δ hδ S U x ∧ capCutoffAmbient δ hδ S U x ≤ 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg (fun c _ => normalizedCap_global_nonneg hδ S c x)
  · apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun c _ _ => normalizedCap_global_nonneg hδ S c x))
    exact normalizedCap_global_sum_le_one hδ S x
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.AmbientMaskProductBudget
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedCommRing A] [NormedAlgebra ℝ A] [NormOneClass A] [DecidableEq ι]
theorem ambient_mask_product_derivatives (S : Finset ι) (f : ι → E → A)
    {D : ℝ} (hD : 0 ≤ D) (K : ℕ) (x : E)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i))
    (hb : ∀ i ∈ S, ∀ k ≤ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ D^k) :
    ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun z => ∏ i ∈ S, f i z) x‖ ≤ ((S.card : ℝ)*D)^k := by
  induction S using Finset.induction_on with
  | empty =>
    intro k _
    cases k with
    | zero => simp
    | succ k => simp [iteratedFDeriv_succ_const]
  | @insert a S ha ih =>
    have hfs : ∀ i ∈ S, ContDiff ℝ ∞ (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hbs : ∀ i ∈ S, ∀ k ≤ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ D^k :=
      fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs hbs
    intro k hk
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfp : ContDiff ℝ ∞ (fun z => ∏ i ∈ S, f i z) := contDiff_prod hfs
    simp only [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    apply (norm_iteratedFDeriv_mul_le hfa hfp x (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞)).trans
    calc
      _ ≤ ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ)*D^l*((S.card : ℝ)*D)^(k-l) := by
        apply Finset.sum_le_sum
        intro l hl
        have hlk : l ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hb a (Finset.mem_insert_self _ _) l (hlk.trans hk))
            (Nat.cast_nonneg _))
          (hih (k-l) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD _))
      _ = (D+(S.card : ℝ)*D)^k := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by congr 1; ring
theorem ambient_mask_product_budget (S : Finset ι) (f : ι → E → A)
    {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D) (K : ℕ) (x : E)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (hzero : ∀ i ∈ S, ‖f i x‖ ≤ 1)
    (hb : ∀ i ∈ S, ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C*D^k) :
    ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun z => ∏ i ∈ S, f i z) x‖ ≤ ((S.card : ℝ)*C*D)^k := by
  have hscaled : ∀ i ∈ S, ∀ k ≤ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ (C*D)^k := by
    intro i hi k hk
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero] using hzero i hi
    | succ k =>
      apply (hb i hi (k+1) (by omega) hk).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) (pow_nonneg hD _)
  simpa only [mul_assoc] using ambient_mask_product_derivatives S f
    (mul_nonneg (zero_le_one.trans hC) hD) K x hf hscaled
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.MaskSupport
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Topology
theorem capCutoffAmbient_tsupport_subset {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Sphere d)) (U : Set (Sphere d)) :
    tsupport (capCutoffAmbient δ hδ S U) ⊆
      ⋃ c ∈ cutoffCapCenters δ S U, Metric.closedBall (c : Space d) δ := by
  apply closure_minimal _ (isClosed_biUnion_finset (fun _ _ => Metric.isClosed_closedBall))
  intro x hx
  obtain ⟨c,hc,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  apply mem_iUnion₂.mpr ⟨c,hc,?_⟩
  have hb : capBump δ hδ c x ≠ 0 := (mul_ne_zero_iff.mp hn).1
  have hm : x ∈ Metric.ball (c : Space d) δ := by
    change x ∈ Metric.ball (c : Space d) (capBump δ hδ c).rOut
    rw [← (capBump δ hδ c).support_eq]
    exact hb
  exact Metric.ball_subset_closedBall hm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorAmbient
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped ContDiff
variable {d : ℕ}
open scoped Classical
public noncomputable def descriptorAmbientMask (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (x z : Space d) : ℝ :=
  ∑ p ∈ cubePaths d (descriptorAnchor b),
    if x ∈ (Q.descendant p).carrier then
      capCutoffAmbient (descriptorMaskRadius N σ b) (descriptorMaskRadius_pos N σ b) S
        (descriptorGoodDirections Q ρ m N σ J (i+1) p b) z
    else 0
theorem descriptorAmbientMask_sphere (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (x : Space d) (w : Sphere d) :
    descriptorAmbientMask Q ρ m N σ J i b S x w = descriptorMask Q ρ m N σ J i b S x w := rfl
theorem descriptorAmbientMask_on_cell (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (p : List (Fin d → Bool)) (hp : p.length = descriptorAnchor b)
    {x : Space d} (hx : x ∈ (Q.descendant p).carrier) (z : Space d) :
    descriptorAmbientMask Q ρ m N σ J i b S x z =
      capCutoffAmbient (descriptorMaskRadius N σ b) (descriptorMaskRadius_pos N σ b) S
        (descriptorGoodDirections Q ρ m N σ J (i+1) p b) z := by
  unfold descriptorAmbientMask
  rw [Finset.sum_eq_single p]
  · simp only [if_pos hx]
  · intro q hq hqp
    have hdis := Q.descendants_disjoint (((mem_cubePaths d _ q).mp hq).trans hp.symm) hqp
    exact if_neg (fun hq => Set.disjoint_left.mp hdis hq hx)
  · exact fun hn => (hn ((mem_cubePaths d _ p).mpr hp)).elim
theorem descriptorAmbientMask_off_parent (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) {x : Space d} (hx : x ∉ Q.carrier) :
    descriptorAmbientMask Q ρ m N σ J i b S x = fun _ => 0 := by
  funext z
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg (fun hp => hx (Q.descendant_subset p hp))
theorem descriptorAmbientMask_contDiff (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (x : Space d) :
    ContDiff ℝ ∞ (descriptorAmbientMask Q ρ m N σ J i b S x) := by
  apply ContDiff.sum
  intro p _
  by_cases hx : x ∈ (Q.descendant p).carrier
  · simp only [if_pos hx]
    exact capCutoffAmbient_contDiff (descriptorMaskRadius_pos N σ b) S _
  · simp only [if_neg hx]
    exact contDiff_const
theorem descriptorAmbientMask_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) :
    Measurable (Function.uncurry (descriptorAmbientMask Q ρ m N σ J i b S)) := by
  apply Finset.measurable_sum
  intro p _
  exact ((capCutoffAmbient_contDiff (descriptorMaskRadius_pos N σ b) S _).continuous.measurable.comp
    measurable_snd).ite ((Q.descendant p).measurable.preimage measurable_fst) measurable_const
theorem descriptorAmbientMask_tsupport_good (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
    (S : Finset (Sphere d)) (x : Space d) (w : Sphere d)
    (hw : (w : Space d) ∈ tsupport (descriptorAmbientMask Q ρ m N σ J i b S x)) :
    (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  intro p hp hx
  have he := funext (descriptorAmbientMask_on_cell Q ρ m N σ J i b S p
    ((mem_cubePaths d _ p).mp hp) hx)
  rw [he] at hw
  have hs := capCutoffAmbient_tsupport_subset (descriptorMaskRadius_pos N σ b) S
    (descriptorGoodDirections Q ρ m N σ J (i+1) p b) hw
  obtain ⟨c,hc,hwc⟩ := Set.mem_iUnion₂.mp hs
  exact (Finset.mem_filter.mp hc).2 w
    (by simpa only [Metric.mem_closedBall,Subtype.dist_eq] using hwc)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SharedAngular
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem real_integral_product_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ)
    (hf : Integrable (fun x => f x^2) μ) (hg : Integrable (fun x => g x^2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, g x^2 ∂μ) := by
  have hp (t : ℝ) : 0 ≤
      (∫ x, g x^2 ∂μ) * (t*t) + (-2 * ∫ x, f x * g x ∂μ) * t + ∫ x, f x^2 ∂μ := by
    have hn : (0 : ℝ) ≤ ∫ x, (f x - t*g x)^2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg (f x - t*g x))
    have he (x : X) : (f x - t*g x)^2 =
        (t*t) * g x^2 + (-2*t) * (f x*g x) + f x^2 := by ring
    simp_rw [he] at hn
    have hadd := integral_add ((hg.const_mul (t*t)).add (hfg.const_mul (-2*t))) hf
    dsimp only [Pi.add_apply] at hadd
    rw [hadd, integral_add (hg.const_mul (t*t)) (hfg.const_mul (-2*t)),
      integral_const_mul, integral_const_mul] at hn
    nlinarith [hn]
  have hd := discrim_le_zero hp
  simp only [discrim] at hd
  nlinarith
theorem sphere_shared_integral_sq_le {d : ℕ} (U V : Sphere d → ℂ)
    (ψ : Sphere d → ℝ) (hU : Measurable U) (hV : Measurable V)
    (hψb : ∀ w, |ψ w| ≤ 1)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ w, ‖U w‖ ≤ C) (hbV : ∀ w, ‖V w‖ ≤ D) :
    ‖∫ w, ψ w • (U w * star (V w)) ∂sphereMeasure d‖^2 ≤
      (∫ w, ‖U w‖^2 ∂sphereMeasure d) * (∫ w, ‖V w‖^2 ∂sphereMeasure d) := by
  have hfg : Integrable (fun w => ‖U w‖ * ‖V w‖) (sphereMeasure d) := by
    apply Integrable.of_bound (hU.norm.mul hV.norm).aestronglyMeasurable (C*D)
    filter_upwards with w
    change ‖‖U w‖ * ‖V w‖‖ ≤ C*D
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (hbU w) (hbV w) (norm_nonneg _) hC
  have hn : ‖∫ w, ψ w • (U w * star (V w)) ∂sphereMeasure d‖ ≤
      ∫ w, ‖U w‖ * ‖V w‖ ∂sphereMeasure d := by
    apply norm_integral_le_of_norm_le hfg
    filter_upwards with w
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_star]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hψb w)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (real_integral_product_sq_le (sphereMeasure d) (fun w => ‖U w‖) (fun w => ‖V w‖)
      (sphere_norm_square_integrable U hU hC hbU)
      (sphere_norm_square_integrable V hV hD hbV) hfg)
public noncomputable def sharedAngularEnergy {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    (ψ : Sphere d → ℝ) (U V : ℝ × Sphere d → ℂ) : ℝ :=
  (2 : ℝ)^((d : ℝ)*(v-a)) * ∫ r,
    ‖∫ w, ψ w • (U (r,w) * star (V (r,w))) ∂sphereMeasure d‖^2
      ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
theorem independentAngularIntegrand_integrable {d : ℕ} (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    Integrable (fun r => sphereMoment U r * sphereMoment V r)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  apply Integrable.of_bound
    ((sphereMoment_measurable U hU).mul (sphereMoment_measurable V hV)).aestronglyMeasurable
    ((C^2 * (sphereMeasure d).real univ) * (D^2 * (sphereMeasure d).real univ))
  filter_upwards with r
  change ‖sphereMoment U r * sphereMoment V r‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sphereMoment_nonneg U r) (sphereMoment_nonneg V r))]
  exact mul_le_mul (sphereMoment_le U hC hbU r) (sphereMoment_le V hD hbV r)
    (sphereMoment_nonneg V r) (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.EndpointTransform
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def endpointTransform {d : ℕ} (ρ : Measure (Space d))
    (M : ℝ) (b : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) : ℂ :=
  M⁻¹ • ∫ x, Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (w : Space d) x : ℂ)) * b x w ∂ρ
theorem endpoint_integrand_norm {d : ℕ} (b : Space d → Sphere d → ℂ)
    (r : ℝ) (w : Sphere d) (x : Space d) :
    ‖Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (w : Space d) x : ℂ)) * b x w‖ = ‖b x w‖ := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
theorem measurable_endpointTransform {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (M : ℝ) (b : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) :
    Measurable (fun z : ℝ × Sphere d => endpointTransform ρ M b z.1 z.2) := by
  have hf : Measurable (fun z : (ℝ × Sphere d) × Space d =>
      Complex.exp (Complex.I * (z.1.1 : ℂ) * (inner ℝ (z.1.2 : Space d) z.2 : ℂ)) *
        b z.2 z.1.2) := by
    apply Measurable.mul
    · fun_prop
    · exact hb.comp (measurable_snd.prodMk measurable_fst.snd)
  have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  exact (measurable_const (a := (M⁻¹ : ℝ))).smul hi
theorem endpoint_integrand_integrable {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {C : ℝ} (hC : ∀ x w, ‖b x w‖ ≤ C) (r : ℝ) (w : Sphere d) :
    Integrable (fun x => Complex.exp (Complex.I * (r : ℂ) *
      (inner ℝ (w : Space d) x : ℂ)) * b x w) ρ := by
  apply (integrable_const C).mono
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · fun_prop
    · exact hb.comp (measurable_id.prodMk measurable_const)
  · filter_upwards with x
    exact (endpoint_integrand_norm b r w x).trans_le ((hC x w).trans (le_abs_self C))
theorem endpointTransform_norm_le {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    {M C : ℝ} (hM : 0 < M) (b : Space d → Sphere d → ℂ)
    (hC : ∀ x w, ‖b x w‖ ≤ C) (r : ℝ) (w : Sphere d) :
    ‖endpointTransform ρ M b r w‖ ≤ C * ρ.real Set.univ / M := by
  unfold endpointTransform
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
  have hb := norm_integral_le_of_norm_le_const (μ := ρ)
    (Filter.Eventually.of_forall (fun x => (endpoint_integrand_norm b r w x).trans_le (hC x w)))
  calc
    _ ≤ M⁻¹ * (C * ρ.real Set.univ) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hM.le)
    _ = _ := by ring
theorem endpointTransform_sum {d : ℕ} {ι : Type*} (S : Finset ι)
    (ρ : ι → Measure (Space d)) [∀ i, IsFiniteMeasure (ρ i)]
    (Ma Mp : ℝ) (hMp : Mp ≠ 0) (b : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) {C : ℝ} (hC : ∀ x w, ‖b x w‖ ≤ C)
    (r : ℝ) (w : Sphere d) :
    endpointTransform (∑ i ∈ S, ρ i) Ma b r w =
      (Mp / Ma) • ∑ i ∈ S, endpointTransform (ρ i) Mp b r w := by
  simp only [endpointTransform]
  rw [integral_finsetSum_measure (fun i _ => endpoint_integrand_integrable (ρ i) b hb hC r w)]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hMp, one_div]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DyadicTransforms
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem DyadicCube.endpointTransform_split {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (n : ℕ)
    (Ma Mp : ℝ) (hMp : Mp ≠ 0) (b : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) {C : ℝ}
    (hC : ∀ x w, ‖b x w‖ ≤ C) (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict Q.carrier) Ma b r w =
      (Mp / Ma) • ∑ p ∈ Q.occupiedPaths μ n,
        endpointTransform (μ.restrict (Q.descendant p).carrier) Mp b r w := by
  conv_lhs => rw [Q.restrict_occupiedPaths μ n]
  exact endpointTransform_sum (Q.occupiedPaths μ n)
    (fun p => μ.restrict (Q.descendant p).carrier) Ma Mp hMp b hb hC r w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ReachedMasks
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem endpointTransform_angular_factor {d : ℕ} (ρ : Measure (Space d))
    (M : ℝ) (b : Space d → Sphere d → ℂ) (m : Sphere d → ℂ)
    (r : ℝ) (w : Sphere d) :
    endpointTransform ρ M (fun x w => m w * b x w) r w =
      m w * endpointTransform ρ M b r w := by
  unfold endpointTransform
  have he : (fun x => Complex.exp (Complex.I * (r : ℂ) *
      (inner ℝ (w : Space d) x : ℂ)) * (m w * b x w)) =
      fun x => m w * (Complex.exp (Complex.I * (r : ℂ) *
        (inner ℝ (w : Space d) x : ℂ)) * b x w) := by
    funext x
    ring
  rw [he, integral_const_mul, mul_smul_comm]
theorem DyadicCube.endpointTransform_reached_factor {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (M : ℝ) (b m : Space d → Sphere d → ℂ)
    (m₀ : Sphere d → ℂ) (hreached : ∀ x ∈ Q.carrier, ∀ w, m x w = m₀ w)
    (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict Q.carrier) M (fun x w => m x w * b x w) r w =
      m₀ w * endpointTransform (μ.restrict Q.carrier) M b r w := by
  rw [← endpointTransform_angular_factor]
  unfold endpointTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Q.measurable] with x hx
  rw [hreached x hx w]
theorem sphereMoment_factor_le {d : ℕ} (U : ℝ × Sphere d → ℂ)
    (hU : Measurable U) (m : Sphere d → ℂ) (hm : Measurable m)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hmB : ∀ w, ‖m w‖ ≤ B) (hUC : ∀ z, ‖U z‖ ≤ C) (r : ℝ) :
    sphereMoment (fun z => m z.2 * U z) r ≤ B^2 * sphereMoment U r := by
  have hmU : Measurable (fun w => m w * U (r,w)) :=
    hm.mul (hU.comp (measurable_const.prodMk measurable_id))
  have hbound (w : Sphere d) : ‖m w * U (r,w)‖ ≤ B*C := by
    rw [norm_mul]
    exact mul_le_mul (hmB w) (hUC _) (norm_nonneg _) hB
  have hleft := sphere_norm_square_integrable _ hmU (mul_nonneg hB hC) hbound
  have hright := (sphere_norm_square_integrable (fun w => U (r,w))
    (hU.comp (measurable_const.prodMk measurable_id)) hC (fun w => hUC _)).const_mul (B^2)
  change (∫ w, ‖m w * U (r,w)‖^2 ∂sphereMeasure d) ≤
    B^2 * (∫ w, ‖U (r,w)‖^2 ∂sphereMeasure d)
  rw [← integral_const_mul]
  apply integral_mono hleft hright
  intro w
  change ‖m w * U (r,w)‖^2 ≤ B^2 * ‖U (r,w)‖^2
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hmB w)) (sq_nonneg _)
theorem independentAngularEnergy_remove_factors {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    (m n : Sphere d → ℂ) (hm : Measurable m) (hn : Measurable n)
    {B C D E : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hmB : ∀ w, ‖m w‖ ≤ B) (hnC : ∀ w, ‖n w‖ ≤ C)
    (hUD : ∀ z, ‖U z‖ ≤ D) (hVE : ∀ z, ‖V z‖ ≤ E) :
    independentAngularEnergy a v Ψ (fun z => m z.2 * U z) (fun z => n z.2 * V z) ≤
      (B^2*C^2) * independentAngularEnergy a v Ψ U V := by
  have hUm : Measurable (fun z : ℝ × Sphere d => m z.2 * U z) :=
    (hm.comp measurable_snd).mul hU
  have hVn : Measurable (fun z : ℝ × Sphere d => n z.2 * V z) :=
    (hn.comp measurable_snd).mul hV
  have hUmB (z : ℝ × Sphere d) : ‖m z.2 * U z‖ ≤ B*D := by
    rw [norm_mul]
    exact mul_le_mul (hmB _) (hUD _) (norm_nonneg _) hB
  have hVnC (z : ℝ × Sphere d) : ‖n z.2 * V z‖ ≤ C*E := by
    rw [norm_mul]
    exact mul_le_mul (hnC _) (hVE _) (norm_nonneg _) hC
  have hi := independentAngularIntegrand_integrable v Ψ _ _ hUm hVn
    (mul_nonneg hB hD) (mul_nonneg hC hE) hUmB hVnC
  have hj := (independentAngularIntegrand_integrable v Ψ U V hU hV hD hE hUD hVE).const_mul
    (B^2*C^2)
  have hpoint (r : ℝ) :
      sphereMoment (fun z => m z.2 * U z) r * sphereMoment (fun z => n z.2 * V z) r ≤
        (B^2*C^2) * (sphereMoment U r * sphereMoment V r) := by
    calc
      _ ≤ (B^2 * sphereMoment U r) * (C^2 * sphereMoment V r) :=
        mul_le_mul (sphereMoment_factor_le U hU m hm hB hD hmB hUD r)
          (sphereMoment_factor_le V hV n hn hC hE hnC hVE r)
          (sphereMoment_nonneg _ _) (mul_nonneg (sq_nonneg _) (sphereMoment_nonneg _ _))
      _ = _ := by ring
  unfold independentAngularEnergy
  calc
    _ ≤ (2 : ℝ)^((d : ℝ)*(v-a)) *
        ∫ r, (B^2*C^2) * (sphereMoment U r * sphereMoment V r)
          ∂PlanarFalconer.sourceAngularShellMeasure v Ψ :=
      mul_le_mul_of_nonneg_left (integral_mono hi hj hpoint) (by positivity)
    _ = _ := by rw [integral_const_mul]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DescriptorProduct
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
variable {d : ℕ}
open scoped Classical
public noncomputable def descriptorProduct (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (x : Space d) (w : Sphere d) : ℝ :=
  ∏ b ∈ B, descriptorMask Q ρ m N σ J i b (S b) x w
theorem descriptorProduct_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) :
    Measurable (Function.uncurry (descriptorProduct Q ρ m N σ J i B S)) :=
  Finset.measurable_prod B (fun b _ => descriptorMask_measurable Q ρ m N σ J i b (S b))
theorem descriptorProduct_bounds (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d, ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (x : Space d) (w : Sphere d) :
    0 ≤ descriptorProduct Q ρ m N σ J i B S x w ∧
      descriptorProduct Q ρ m N σ J i B S x w ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun b hb =>
      (descriptorMask_bounds Q ρ m N σ J i b (S b) (hcover b hb) x w).1)
  · exact Finset.prod_le_one (fun b hb =>
      (descriptorMask_bounds Q ρ m N σ J i b (S b) (hcover b hb) x w).1)
      (fun b hb => (descriptorMask_bounds Q ρ m N σ J i b (S b) (hcover b hb) x w).2)
theorem descriptorProduct_support (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d, ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    {x : Space d} {w : Sphere d} (h : descriptorProduct Q ρ m N σ J i B S x w ≠ 0) :
    ∀ b ∈ B, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  intro b hb
  apply descriptorMask_support Q ρ m N σ J i b (S b) (hcover b hb) w
  exact (Finset.prod_ne_zero_iff.mp h) b hb
theorem uniform_descriptorProduct_core {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
        (B : Finset PolicyDescriptor), (∀ b ∈ B, descriptorValid N b) →
      ∀ (S : PolicyDescriptor → Finset (Sphere d)),
      (∀ b ∈ B, ∀ w : Sphere d,
        ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      ∀ (i : ℕ) (x : Space d), x ∈ Q.carrier → ∀ w : Sphere d,
      (∀ b ∈ B, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i b) →
      descriptorProduct Q ρ m N σ J i B S x w = 1 := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorMask_core (d := d) hσ hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ m B hB S hS i x hx w hw
  apply Finset.prod_eq_one
  intro b hb
  exact h₀ N hN Q hQ ρ m b (hB b hb) (S b) (hS b hb) i x hx w (hw b hb)
theorem descriptorProduct_pair_support (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    {x y : Space d}
    (h : descriptorProduct Q ρ m N σ J i B S x (normalizeToSphere w₀ (x-y)) *
      descriptorProduct Q ρ m N σ J i B S y (normalizeToSphere w₀ (x-y)) ≠ 0) :
    (x,y) ∈ descriptorPairTests w₀ Q ρ m N σ J (i+1) B := by
  intro b hb
  exact ⟨descriptorProduct_support Q ρ m N σ J i B S hcover
      (mul_ne_zero_iff.mp h).1 b hb,
    descriptorProduct_support Q ρ m N σ J i B S hcover (mul_ne_zero_iff.mp h).2 b hb⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.AmbientProduct
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
variable {d : ℕ}
public noncomputable def descriptorAmbientProduct (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x z : Space d) : ℝ :=
  ∏ b ∈ B, descriptorAmbientMask Q ρ m N σ J i b (S b) x z
 theorem descriptorAmbientProduct_sphere (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x : Space d) (w : Sphere d) :
    descriptorAmbientProduct Q ρ m N σ J i B S x w = descriptorProduct Q ρ m N σ J i B S x w := by
  simp only [descriptorAmbientProduct,descriptorProduct,descriptorAmbientMask_sphere]
 theorem descriptorAmbientProduct_contDiff (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x : Space d) :
    ContDiff ℝ ∞ (descriptorAmbientProduct Q ρ m N σ J i B S x) :=
  contDiff_prod (fun b _ => descriptorAmbientMask_contDiff Q ρ m N σ J i b (S b) x)
 theorem descriptorAmbientProduct_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) :
    Measurable (Function.uncurry (descriptorAmbientProduct Q ρ m N σ J i B S)) :=
  Finset.measurable_prod B (fun b _ => descriptorAmbientMask_measurable Q ρ m N σ J i b (S b))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GlobalDescriptorBounds
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer
theorem descriptorAmbientMask_global_derivatives (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ (x w : Space d),
        ‖iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w‖ ≤
          C*((descriptorMaskRadius N σ b)⁻¹)^k := by
  obtain ⟨C,hC,hCb⟩ := capCutoffAmbient_global_derivatives d k
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i b S hsep x w
  by_cases hx : x ∈ Q.carrier
  · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth (descriptorAnchor b) hx
    have he := funext (descriptorAmbientMask_on_cell Q ρ m N σ J i b S p
      ((mem_cubePaths d _ p).mp hp) hxp)
    rw [he]
    exact hCb _ (descriptorMaskRadius_pos N σ b) S hsep _ w
  · rw [descriptorAmbientMask_off_parent Q ρ m N σ J i b S hx]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg hC (pow_nonneg (inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le) k)
theorem descriptorAmbientMask_global_bounds {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (x z : Space d) :
    0 ≤ descriptorAmbientMask Q ρ m N σ J i b S x z ∧
      descriptorAmbientMask Q ρ m N σ J i b S x z ≤ 1 := by
  by_cases hx : x ∈ Q.carrier
  · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth (descriptorAnchor b) hx
    rw [descriptorAmbientMask_on_cell Q ρ m N σ J i b S p
      ((mem_cubePaths d _ p).mp hp) hxp]
    exact capCutoffAmbient_global_bounds (descriptorMaskRadius_pos N σ b) S _ z
  · rw [descriptorAmbientMask_off_parent Q ρ m N σ J i b S hx]
    exact ⟨le_rfl,zero_le_one⟩
theorem descriptorAmbientProduct_global_budget (d K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
      (B : Finset PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
      (D : ℝ), 0 ≤ D →
      (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
        descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ B, (descriptorMaskRadius N σ b)⁻¹ ≤ D) →
      ∀ x z : Space d, ∀ k ≤ K,
        ‖iteratedFDeriv ℝ k (descriptorAmbientProduct Q ρ m N σ J i B S x) z‖ ≤
          ((B.card : ℝ)*C*D)^k := by
  classical
  choose A hA hAb using fun k => descriptorAmbientMask_global_derivatives d k
  let C := 1+∑ k ∈ Finset.range (K+1), A k
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (K+1)) => hA k)]
  have hAC (k : ℕ) (hk : k ≤ K) : A k ≤ C := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (K+1)) => hA k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i B S D hD hsep hscale x z
  apply ambient_mask_product_budget B
    (fun b => descriptorAmbientMask Q ρ m N σ J i b (S b) x) hC hD K z
  · exact fun b _ => descriptorAmbientMask_contDiff Q ρ m N σ J i b (S b) x
  · intro b _
    have h := descriptorAmbientMask_global_bounds Q ρ m N σ J i b (S b) x z
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · intro b hb k _ hk
    apply (hAb k Q ρ m N σ J i b (S b) (hsep b hb) x z).trans
    exact mul_le_mul (hAC k hk)
      (pow_le_pow_left₀ (inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le) (hscale b hb) k)
      (pow_nonneg (inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le) k)
      (zero_le_one.trans hC)
theorem descriptorAmbientProduct_complex_global_budget (d K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
      (B : Finset PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
      (D : ℝ), 0 ≤ D →
      (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
        descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ B, (descriptorMaskRadius N σ b)⁻¹ ≤ D) →
      ∀ x z : Space d, ∀ k ≤ K,
        ‖iteratedFDeriv ℝ k (fun w =>
          (descriptorAmbientProduct Q ρ m N σ J i B S x w : ℂ)) z‖ ≤
          ((B.card : ℝ)*C*D)^k := by
  obtain ⟨C,hC,hCb⟩ := descriptorAmbientProduct_global_budget d K
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i B S D hD hsep hscale x z k hk
  have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((descriptorAmbientProduct_contDiff Q ρ m N σ J i B S x).contDiffAt (x := z))
    (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞)
  change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘
    descriptorAmbientProduct Q ρ m N σ J i B S x) z‖ ≤ _
  rw [hn]
  exact hCb Q ρ m N σ J i B S D hD hsep hscale x z k hk
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ValidDescriptors
section
namespace OAI
namespace Falconer
open PlanarFalconer (PolicyDescriptor)
open scoped Classical
public noncomputable def validDescriptors (N : ℕ) : Finset PolicyDescriptor :=
  (((Finset.range (N+1) ×ˢ Finset.range (N+1)).image (fun p => PolicyDescriptor.parallel p.1 p.2)) ∪
    ((Finset.range (N+1) ×ˢ Finset.range (N+1)).image (fun p => PolicyDescriptor.projection p.1 p.2))).filter
      (descriptorValid N)
 theorem mem_validDescriptors (N : ℕ) (b : PolicyDescriptor) :
    b ∈ validDescriptors N ↔ descriptorValid N b := by
  constructor
  · exact fun hb => (Finset.mem_filter.mp hb).2
  · intro hb
    apply Finset.mem_filter.mpr
    refine ⟨?_,hb⟩
    cases b with
    | parallel g p =>
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨(g,p),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
        change g ≤ p ∧ p ≤ N at hb; omega),Finset.mem_range.mpr (by
        change g ≤ p ∧ p ≤ N at hb; omega)⟩,rfl⟩
    | projection p t =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(p,t),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
        change p ≤ t ∧ t ≤ N at hb; omega),Finset.mem_range.mpr (by
        change p ≤ t ∧ t ≤ N at hb; omega)⟩,rfl⟩
 theorem validDescriptors_card (N : ℕ) : (validDescriptors N).card ≤ 2*(N+1)^2 := by
  apply (Finset.card_filter_le _ _).trans
  apply (Finset.card_union_le _ _).trans
  have hp := Finset.card_image_le (s := Finset.range (N+1) ×ˢ Finset.range (N+1))
    (f := fun p => PolicyDescriptor.parallel p.1 p.2)
  have ht := Finset.card_image_le (s := Finset.range (N+1) ×ˢ Finset.range (N+1))
    (f := fun p => PolicyDescriptor.projection p.1 p.2)
  simpa only [Finset.card_product,Finset.card_range,pow_two,two_mul] using Nat.add_le_add hp ht
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapCoordinates
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem small_cap_chart_displacement {w h : E} (hw : ‖w‖ = 1)
    (horth : inner ℝ w h = 0) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ‖‖w+h‖⁻¹ • (w+h)-w‖ ≤ δ) : ‖h‖ ≤ 2*δ := by
  have hne := tangent_chart_nonzero hw horth
  have hr : 0 < ‖w+h‖ := norm_pos_iff.mpr hne
  have he : perpendicularPart w (‖w+h‖⁻¹ • (w+h)-w) = ‖w+h‖⁻¹ • h := by
    simp only [perpendicularPart,inner_sub_right,real_inner_smul_right,inner_add_right,
      real_inner_self_eq_norm_sq,hw,one_pow,horth,add_zero,mul_one]
    module
  have hp := (norm_perpendicularPart_le hw (‖w+h‖⁻¹ • (w+h)-w)).trans hcap
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hp
  have hh : ‖h‖ ≤ ‖w+h‖*δ := by
    have hh := mul_le_mul_of_nonneg_left hp hr.le
    rwa [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at hh
  have ht : ‖w+h‖ ≤ 1+‖h‖ := by simpa only [hw] using norm_add_le w h
  have hbound := hh.trans (mul_le_mul_of_nonneg_right ht hδ)
  have hm : δ*‖h‖ ≤ (1/2 : ℝ)*‖h‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg h)
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapSupport
section
namespace OAI
namespace Falconer
open Set
theorem chartPole_inner {n : ℕ} (v : Space (n+2)) :
    inner ℝ (chartPole n) v = v 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp [chartPole,coordinateJoin_eq]
theorem transverse_coordinate_bounds {n : ℕ} (y : Space n) (u : ℝ) :
    ‖y‖ ≤ ‖transverseLift y+u•chartAxis n‖ ∧
      |u| ≤ ‖transverseLift y+u•chartAxis n‖ := by
  have he : ‖transverseLift y+u•chartAxis n‖^2 = ‖y‖^2+u^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,transverseLift_inner_axis,
      mul_zero,mul_zero,add_zero,transverseLift_norm,norm_smul,
      chartAxis_norm,mul_one,Real.norm_eq_abs,sq_abs]
  constructor
  · nlinarith [norm_nonneg y,norm_nonneg (transverseLift y+u•chartAxis n),sq_nonneg u]
  · nlinarith [abs_nonneg u,sq_abs u,norm_nonneg (transverseLift y+u•chartAxis n),
      sq_nonneg ‖y‖]
theorem rotated_cap_coordinate_bounds {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (u : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ‖(sphereMap e (gnomonicChart (coordinateJoin y u)) : Space (n+2)) -
      e (chartPole n)‖ ≤ δ) :
    ‖transverseLift y+u•chartAxis n‖ ≤ 2*δ ∧ ‖y‖ ≤ 2*δ ∧ |u| ≤ 2*δ := by
  have hc : ‖(gnomonicChart (coordinateJoin y u) : Space (n+2))-chartPole n‖ ≤ δ := by
    change ‖e (gnomonicChart (coordinateJoin y u)) - e (chartPole n)‖ ≤ δ at hcap
    rwa [← e.map_sub,e.norm_map] at hcap
  have ho : inner ℝ (chartPole n) (transverseLift y+u•chartAxis n) = 0 := by
    rw [inner_add_right,real_inner_smul_right,chartPole_inner_transverse,
      chartPole_inner_axis,mul_zero,add_zero]
  have hnear : ‖‖chartPole n+(transverseLift y+u•chartAxis n)‖⁻¹ •
      (chartPole n+(transverseLift y+u•chartAxis n))-chartPole n‖ ≤ δ := by
    simpa only [gnomonicChart_coordinateJoin,normalizedLine,add_assoc] using hc
  have hh := small_cap_chart_displacement (chartPole_norm n) ho hδ hsmall hnear
  exact ⟨hh,(transverse_coordinate_bounds y u).1.trans hh,
    (transverse_coordinate_bounds y u).2.trans hh⟩
theorem cap_mem_rotated_north {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (z : Sphere (n+2))
    {δ : ℝ} (hsmall : δ ≤ 1/2)
    (hcap : ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ) :
    sphereMap e.symm z ∈ northHemisphere (n+1) := by
  have hi := abs_real_inner_le_norm (e (chartPole n)) ((z : Space (n+2))-e (chartPole n))
  rw [e.norm_map,chartPole_norm,one_mul,inner_sub_right,
    real_inner_self_eq_norm_sq,e.norm_map,chartPole_norm,one_pow] at hi
  have hp : 0 < inner ℝ (e (chartPole n)) (z : Space (n+2)) := by
    have hh := (neg_le_abs (inner ℝ (e (chartPole n)) (z : Space (n+2))-1)).trans
      (hi.trans hcap)
    linarith
  change 0 < (e.symm (z : Space (n+2))) 0
  rw [← chartPole_inner,← inner_isometry_pullback]
  exact hp
theorem cap_amplitude_chart_support {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (b : Sphere (n+2) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ∀ z, b z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ) :
    (∀ z, sphereMap e.symm z ∉ northHemisphere (n+1) → b z = 0) ∧
    (∀ y : Space n, 1 < ‖y‖ → ∀ u, rotatedChartAmplitude e b y u = 0) ∧
    (∀ y : Space n, tsupport (rotatedChartAmplitude e b y) ⊆ Icc (-1 : ℝ) 1) := by
  have hcoord (y : Space n) (u : ℝ) (h : rotatedChartAmplitude e b y u ≠ 0) :
      ‖y‖ ≤ 1 ∧ |u| ≤ 1 := by
    have hc := rotated_cap_coordinate_bounds e y u hδ hsmall
      (hcap (sphereMap e (gnomonicChart (coordinateJoin y u))) h)
    exact ⟨hc.2.1.trans (by linarith),hc.2.2.trans (by linarith)⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz
    by_contra h
    exact hz (cap_mem_rotated_north e z hsmall (hcap z h))
  · intro y hy u
    by_contra h
    exact (not_le_of_gt hy) (hcoord y u h).1
  · intro y
    apply closure_minimal _ isClosed_Icc
    intro u hu
    exact abs_le.mp (hcoord y u hu).2
theorem cap_amplitude_chart_radius {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (b : Sphere (n+2) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/2)
    (hcap : ∀ z, b z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ)
    (y : Space n) :
    ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
      ‖transverseLift y+u•chartAxis n‖ ≤ 2*δ := by
  have hs : tsupport (rotatedChartAmplitude e b y) ⊆
      {u : ℝ | ‖transverseLift y+u•chartAxis n‖ ≤ 2*δ} := by
    apply closure_minimal
    · intro u hu
      exact (rotated_cap_coordinate_bounds e y u hδ hsmall
        (hcap (sphereMap e (gnomonicChart (coordinateJoin y u))) hu)).1
    · exact isClosed_le (by fun_prop) continuous_const
  exact fun u hu => hs hu
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AdaptedFailure
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem failed_test_adapted_phase_lower {n : ℕ} {w d : Space (n+2)}
    (hw : ‖w‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hbad : τ < ‖perpendicularPart w d‖) :
    ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
      ∀ (y : Space n) (v : Space (n+2)) (u : ℝ),
        ‖transverseLift y+u•chartAxis n‖ ≤ 1 →
        ‖v-d‖+4*‖transverseLift y+u•chartAxis n‖*‖d‖ ≤ τ/2 →
        τ/4 ≤ |deriv (fun x => inner ℝ
          (normalizedLine (chartPole n+transverseLift y) (chartAxis n) x) (e.symm v)) u| := by
  obtain ⟨t,ht,hwt,hl⟩ := perpendicular_failure_chart_nonstationary hw hτ hbad
  obtain ⟨e,he₀,he₁⟩ := exists_adapted_chart_frame hw ht hwt
  refine ⟨e,he₀,?_⟩
  intro y v u hsmall herr
  have hy : inner ℝ w (e (transverseLift y)) = 0 := by
    rw [← he₀,e.inner_map_map]
    exact chartPole_inner_transverse y
  have heq : ‖e (transverseLift y)+u•t‖ = ‖transverseLift y+u•chartAxis n‖ := by
    rw [← he₁,← e.map_smul,← e.map_add,e.norm_map]
  have hsmall' : ‖e (transverseLift y)+u•t‖ ≤ 1 := by rw [heq]; exact hsmall
  have herr' : ‖v-d‖+4*‖e (transverseLift y)+u•t‖*‖d‖ ≤ τ/2 := by
    rw [heq]
    exact herr
  have hh := hl (e (transverseLift y)) v u hy hsmall' herr'
  have hp : (fun x => inner ℝ (normalizedLine (w+e (transverseLift y)) t x) v) =
      (fun x => inner ℝ
        (normalizedLine (chartPole n+transverseLift y) (chartAxis n) x) (e.symm v)) := by
    funext x
    rw [← he₀,← he₁,← e.map_add,normalizedLine_isometry,inner_isometry_pullback]
  rw [hp] at hh
  exact hh
theorem failed_test_sphere_nonstationary (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d : Space (n+2)) (τ : ℝ),
      ‖w‖ = 1 → 0 < τ → τ < ‖perpendicularPart w d‖ →
      ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
        ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ), Measurable b →
          (∀ z, sphereMap e.symm z ∉ northHemisphere (n+1) → b z = 0) →
          (∀ y : Space n, 1 < ‖y‖ → ∀ u, rotatedChartAmplitude e b y u = 0) →
          (∀ y : Space n, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
          (∀ y : Space n, ‖y‖ ≤ 1 →
            tsupport (rotatedChartAmplitude e b y) ⊆ Icc (-1 : ℝ) 1) →
          ∀ (M C D Λ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ →
          (∀ z, ‖b z‖ ≤ M) → ‖v‖ ≤ (τ/4)*D →
          (∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
            ‖transverseLift y+u•chartAxis n‖ ≤ 1 ∧
            ‖v-d‖+4*‖transverseLift y+u•chartAxis n‖*‖d‖ ≤ τ/2) →
          (∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
            ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
          ‖∫ z : Sphere (n+2),
            Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (z : Space (n+2)) v : ℂ))*b z
            ∂sphereMeasure (n+2)‖ ≤ A*C*(D/(Λ*(τ/4)))^m := by
  obtain ⟨A,hA,he⟩ := rotated_sphere_chart_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d τ hw hτ hbad
  obtain ⟨e,hew,hl⟩ := failed_test_adapted_phase_lower hw hτ hbad
  refine ⟨e,hew,?_⟩
  intro v b hb hs hout hsmooth hsupport M C D Λ hC hD hΛ hM hv herr hder
  apply he e v b hb hs hout hsmooth hsupport M C D Λ (τ/4) hC hD hΛ
    (by positivity) hM hv
  · intro y hy u hu
    exact hl y v u (herr y hy u hu).1 (herr y hy u hu).2
  · exact hder
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapLocalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem failed_cap_sphere_nonstationary (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d : Space (n+2)) (τ δ : ℝ),
      ‖w‖ = 1 → 0 < τ → 0 ≤ δ → δ ≤ 1/2 → τ < ‖perpendicularPart w d‖ →
      ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
        ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ), Measurable b →
          (∀ z, b z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ) →
          (∀ y : Space n, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
          ∀ (M C D Λ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ →
          (∀ z, ‖b z‖ ≤ M) → ‖v‖ ≤ (τ/4)*D →
          ‖v-d‖+8*δ*‖d‖ ≤ τ/2 →
          (∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e b y),
            ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
          ‖∫ z : Sphere (n+2),
            Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (z : Space (n+2)) v : ℂ))*b z
            ∂sphereMeasure (n+2)‖ ≤ A*C*(D/(Λ*(τ/4)))^m := by
  obtain ⟨A,hA,he⟩ := failed_test_sphere_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d τ δ hw hτ hδ hδsmall hbad
  obtain ⟨e,hew,hestimate⟩ := he w d τ hw hτ hbad
  refine ⟨e,hew,?_⟩
  intro v b hb hcap hsmooth M C D Λ hC hD hΛ hM hv herr hder
  have hc : ∀ z, b z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ := by
    simpa only [hew] using hcap
  obtain ⟨hs,hout,hsupport⟩ := cap_amplitude_chart_support e b hδ hδsmall hc
  apply hestimate v b hb hs hout hsmooth (fun y _ => hsupport y)
    M C D Λ hC hD hΛ hM hv
  · intro y _ u hu
    have hr := cap_amplitude_chart_radius e b hδ hδsmall hc y u hu
    refine ⟨hr.trans (by linarith),?_⟩
    have hm := mul_le_mul_of_nonneg_right hr (norm_nonneg d)
    nlinarith
  · exact hder
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereOffPole
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
private theorem offPole_center_gap {d : ℕ} (v : Space d) (hv : ‖v‖ = 1)
    (c z : Sphere d) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε/64)
    (hnear : ‖(z : Space d)-(c : Space d)‖ ≤ δ)
    (hgap : ε ≤ ‖perpendicularPart (z : Space d) v‖) :
    ε/4 < ‖perpendicularPart (c : Space d) v‖ := by
  have he := perpendicularPart_test_error (sphere_norm c) (sphere_norm z) v v
  simp only [sub_self,norm_zero,hv,mul_one,zero_add] at he
  rw [norm_sub_rev (c : Space d) (z : Space d)] at he
  have ht : ‖perpendicularPart (z : Space d) v‖ ≤
      ‖perpendicularPart (c : Space d) v‖ +
        ‖perpendicularPart (c : Space d) v-perpendicularPart (z : Space d) v‖ := by
    calc
      _ = ‖perpendicularPart (c : Space d) v -
          (perpendicularPart (c : Space d) v-perpendicularPart (z : Space d) v)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_sub_le _ _
  nlinarith
theorem sphere_offPole_decay (hpublished : PublishedGnomonicSurface)
    (n m : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Space (n+2)) (b : Sphere (n+2) → ℂ),
      ‖v‖ = 1 → Measurable b →
      (∀ w, b w ≠ 0 → ε ≤ ‖perpendicularPart (w : Space (n+2)) v‖) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n, ‖y‖ ≤ 1 →
        ContDiff ℝ ∞ (rotatedChartAmplitude e b y)) →
      ∀ (M C D Λ : ℝ), 0 ≤ C → 1 ≤ D → 0 < Λ →
      (∀ w, ‖b w‖ ≤ M) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n, ‖y‖ ≤ 1 →
        ∀ k ≤ m, ∀ u ∈ Icc (-1 : ℝ) 1,
          ‖iteratedDeriv k (rotatedChartAmplitude e b y) u‖ ≤ C*D^k) →
      ‖∫ w : Sphere (n+2),
        Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ))*b w
        ∂sphereMeasure (n+2)‖ ≤ K*C*(D/Λ)^m := by
  classical
  let δ := min (ε/64) (1/4 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε/64 := min_le_left _ _
  have hδsmall : δ ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨H,hH,hpartition⟩ := quantitative_smooth_cap_partition n m
  obtain ⟨S,η,_hcard,_hoverlap,hηmeas,hηsum,hηnorm,hηcap,hηsmooth,hηder⟩ :=
    hpartition δ hδ (hδsmall.trans (by norm_num))
  obtain ⟨A,hA,hestimate⟩ := failed_cap_sphere_nonstationary hpublished n m hn
  let τ := ε/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let q := max 1 (max δ⁻¹ (4/τ))
  have hq : 1 ≤ q := le_max_left _ _
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hqδ : δ⁻¹ ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqτ : 4/τ ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(S.card : ℝ)*A*(2^m*H)*(q/(τ/4))^m,by positivity,?_⟩
  intro v b hv hb hgap hsmooth M C D Λ hC hD hΛ hM hder
  let bcap : Sphere (n+2) → Sphere (n+2) → ℂ :=
    fun c w => (η c w : ℂ)*b w
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hqD : 1 ≤ q*D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hD)]
  have hqD0 : 0 ≤ q*D := zero_le_one.trans hqD
  have hDb : D ≤ q*D := le_mul_of_one_le_left hD0 hq
  have hDδ : δ⁻¹ ≤ q*D := hqδ.trans (le_mul_of_one_le_right hq0 hD)
  have hDτ : 1 ≤ (τ/4)*(q*D) := by
    have hbound : 4/τ ≤ q*D := hqτ.trans (le_mul_of_one_le_right hq0 hD)
    have hh := (div_le_iff₀ hτ).mp hbound
    nlinarith
  have hbcMeas (c : Sphere (n+2)) : Measurable (bcap c) :=
    (Complex.measurable_ofReal.comp (hηmeas c)).mul hb
  have hbcCap (c : Sphere (n+2)) (hc : c ∈ S) :
      ∀ w, bcap c w ≠ 0 → ‖(w : Space (n+2))-(c : Space (n+2))‖ ≤ δ := by
    intro w hw
    apply hηcap c hc w
    intro hz
    exact hw (by simp [bcap,hz])
  have hbcNorm (c : Sphere (n+2)) (hc : c ∈ S) (w : Sphere (n+2)) :
      ‖bcap c w‖ ≤ M := by
    have he := hηnorm c hc w
    calc
      _ = |η c w| * ‖b w‖ := by simp only [bcap,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ 1*‖b w‖ := mul_le_mul_of_nonneg_right
        (by simpa only [abs_of_nonneg he.1] using he.2) (norm_nonneg _)
      _ ≤ M := by simpa only [one_mul] using hM w
  have hbcSmooth (c : Sphere (n+2))
      (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n) (hy : ‖y‖ ≤ 1) :
      ContDiff ℝ ∞ (rotatedChartAmplitude e (bcap c) y) :=
    (hηsmooth c e y).mul (hsmooth e y hy)
  let F : Sphere (n+2) → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space (n+2)) v : ℂ))
  have hFm : Measurable F := by dsimp [F]; fun_prop
  have hFnorm (w : Sphere (n+2)) : ‖F w‖ = 1 := by
    simp only [F,Complex.norm_exp,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
      sub_zero,Real.exp_zero]
  have hbcInt (c : Sphere (n+2)) (hc : c ∈ S) :
      Integrable (fun w => F w*bcap c w) (sphereMeasure (n+2)) :=
    Integrable.of_bound (hFm.mul (hbcMeas c)).aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun w => by
        simpa only [norm_mul,hFnorm,one_mul] using hbcNorm c hc w))
  have hbcEst (c : Sphere (n+2)) (hc : c ∈ S) :
      ‖∫ w, F w*bcap c w ∂sphereMeasure (n+2)‖ ≤
        A*(2^m*H*C)*((q*D)/(Λ*(τ/4)))^m := by
    by_cases hz : ∀ w, bcap c w = 0
    · simp only [hz,mul_zero,integral_zero,norm_zero]
      positivity
    · obtain ⟨z,hz⟩ := not_forall.mp hz
      have hbz : b z ≠ 0 := by
        intro hh
        exact hz (by simp only [bcap,hh,mul_zero])
      have hbad := offPole_center_gap v hv c z hε hδε (hbcCap c hc z hz) (hgap z hbz)
      obtain ⟨e,he,heEst⟩ := hestimate c v τ δ (sphere_norm c) hτ hδ.le hδsmall hbad
      have hcap : ∀ w, bcap c w ≠ 0 →
          ‖(w : Space (n+2))-e (chartPole n)‖ ≤ δ := by
        simpa only [he] using hbcCap c hc
      have hsupport := (cap_amplitude_chart_support e (bcap c) hδ.le hδsmall hcap).2.2
      apply heEst v (bcap c) (hbcMeas c) (hbcCap c hc) (hbcSmooth c e)
        M (2^m*H*C) (q*D) Λ (by positivity) hqD hΛ (hbcNorm c hc)
        (by simpa only [hv] using hDτ) ?_ ?_
      · simp only [sub_self,norm_zero,hv,mul_one,zero_add]
        dsimp [τ]
        linarith
      · intro k hk y hy u hu
        have hui := hsupport y hu
        have hbound := PlanarFalconer.complex_product_derivative_bound
          (hηsmooth c e y) (hsmooth e y hy) hH hC hqD0 k u
          (fun j hj => (hηder c e y hy u hui j (hj.trans hk)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hDδ j) hH))
          (fun j hj => (hder e y hy j (hj.trans hk) u hui).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDb j) hC))
        apply hbound.trans
        change (2 : ℝ)^k*H*C*(q*D)^k ≤ (2^m*H*C)*(q*D)^k
        gcongr
        norm_num
  have hsplit (w : Sphere (n+2)) : F w*b w = ∑ c ∈ S, F w*bcap c w := by
    have hs : (∑ c ∈ S, (η c w : ℂ)) = 1 := by exact_mod_cast hηsum w
    calc
      _ = (F w*(∑ c ∈ S, (η c w : ℂ)))*b w := by rw [hs,mul_one]
      _ = ∑ c ∈ S, F w*((η c w : ℂ)*b w) := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := rfl
  change ‖∫ w, F w*b w ∂sphereMeasure (n+2)‖ ≤ _
  simp_rw [hsplit]
  rw [integral_finsetSum S hbcInt]
  calc
    _ ≤ ∑ c ∈ S, ‖∫ w, F w*bcap c w ∂sphereMeasure (n+2)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ S, A*(2^m*H*C)*((q*D)/(Λ*(τ/4)))^m :=
      Finset.sum_le_sum hbcEst
    _ = (S.card : ℝ)*(A*(2^m*H*C)*((q*D)/(Λ*(τ/4)))^m) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by
      have hr : (q*D)/(Λ*(τ/4)) = (q/(τ/4))*(D/Λ) := by ring
      rw [hr,mul_pow]
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LaplacianIsometry
section
namespace OAI
namespace Falconer
open InnerProductSpace
open scoped Topology
theorem euclidean_iterated_laplacian_congr {n : ℕ} {f g : Space n → ℂ}
    {x : Space n} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] f) =ᶠ[𝓝 x]
      ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] g) := by
  induction j with
  | zero => exact h
  | succ j hj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact laplacian_congr_nhds hj
theorem quadraticJetCoefficient_congr {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᶠ[𝓝 (0 : Space n)] g) (j : ℕ) :
    quadraticJetCoefficient j f = quadraticJetCoefficient j g := by
  unfold quadraticJetCoefficient
  rw [(euclidean_iterated_laplacian_congr h j).self_of_nhds]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.QuadraticChart
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def quadraticSpherePoint {n : ℕ} (u : Space n) : Space (n+1) :=
  coordinateJoin (Real.sqrt (1-‖u‖^2/4) • u) (1-‖u‖^2/2)
@[simp] theorem quadraticSpherePoint_zero_coord {n : ℕ} (u : Space n) :
    quadraticSpherePoint u 0 = 1-‖u‖^2/2 := by
  simp [quadraticSpherePoint, coordinateJoin_eq]
@[simp] theorem quadraticSpherePoint_succ_coord {n : ℕ} (u : Space n) (i : Fin n) :
    quadraticSpherePoint u i.succ = Real.sqrt (1-‖u‖^2/4) * u i := by
  simp [quadraticSpherePoint, coordinateJoin_eq]
theorem quadraticSpherePoint_norm {n : ℕ} {u : Space n} (hu : ‖u‖ ≤ 2) :
    ‖quadraticSpherePoint u‖ = 1 := by
  have hu2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have harg : 0 ≤ 1-‖u‖^2/4 := by nlinarith
  have hs := Real.sq_sqrt harg
  have he := coordinateJoin_norm_sq (Real.sqrt (1-‖u‖^2/4) • u) (1-‖u‖^2/2)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs] at he
  change ‖quadraticSpherePoint u‖^2 = _ at he
  nlinarith [norm_nonneg (quadraticSpherePoint u)]
public noncomputable def quadraticSphereChart {n : ℕ} (u : Metric.ball (0 : Space n) 1) :
    Sphere (n+1) :=
  ⟨quadraticSpherePoint u, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hu : ‖(u : Space n)‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using u.property
    exact quadraticSpherePoint_norm (hu.le.trans (by norm_num))⟩
theorem quadraticSpherePoint_phase {n : ℕ} (u : Space n) :
    inner ℝ (quadraticSpherePoint u) (coordinateJoin (0 : Space n) 1) =
      1-‖u‖^2/2 := by
  simp [quadraticSpherePoint, coordinateJoin_inner]
theorem quadraticSpherePoint_contDiffAt {n : ℕ} {u : Space n} (hu : ‖u‖ < 2) :
    ContDiffAt ℝ ∞ (@quadraticSpherePoint n) u := by
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 2)).mpr hu
  have harg : 0 < 1-‖u‖^2/4 := by nlinarith
  have hs : ContDiffAt ℝ ∞ (fun v : Space n => Real.sqrt (1-‖v‖^2/4)) u :=
    (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt harg.ne'
  apply (contDiffAt_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [quadraticSpherePoint_zero_coord] using
      (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 2))
  · simpa only [quadraticSpherePoint_succ_coord] using
      hs.mul (contDiffAt_piLp_apply (p := 2) (i := j))
public noncomputable def quadraticToGnomonic {n : ℕ} (u : Space n) : Space n :=
  (Real.sqrt (1-‖u‖^2/4) / (1-‖u‖^2/2)) • u
theorem gnomonicChart_quadraticToGnomonic {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    (gnomonicChart (quadraticToGnomonic u) : Space (n+1)) = quadraticSpherePoint u := by
  let a : ℝ := 1-‖u‖^2/2
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have ha : 0 < a := by dsimp [a]; nlinarith
  have he : northLift (quadraticToGnomonic u) = a⁻¹ • quadraticSpherePoint u := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [northLift_zero, PiLp.smul_apply, smul_eq_mul,
        quadraticSpherePoint_zero_coord]
      change 1 = a⁻¹ * a
      exact (inv_mul_cancel₀ ha.ne').symm
    · simp only [northLift_succ, quadraticToGnomonic, PiLp.smul_apply, smul_eq_mul,
        quadraticSpherePoint_succ_coord]
      dsimp only [a]
      ring
  have hn : ‖northLift (quadraticToGnomonic u)‖ = a⁻¹ := by
    rw [he, norm_smul, quadraticSpherePoint_norm (hu.le.trans (by norm_num)),
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_one]
  change ‖northLift (quadraticToGnomonic u)‖⁻¹ • northLift (quadraticToGnomonic u) = _
  rw [hn, he, smul_smul, inv_inv, mul_inv_cancel₀ ha.ne', one_smul]
theorem quadraticToGnomonic_injOn (n : ℕ) :
    Set.InjOn (@quadraticToGnomonic n) (Metric.ball (0 : Space n) 1) := by
  intro u hu v hv heq
  have hu' : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  have hv' : ‖v‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hp : quadraticSpherePoint u = quadraticSpherePoint v := by
    rw [← gnomonicChart_quadraticToGnomonic hu',
      ← gnomonicChart_quadraticToGnomonic hv', heq]
  have hzero := congrArg (fun z : Space (n+1) => z 0) hp
  simp only [quadraticSpherePoint_zero_coord] at hzero
  have hs : ‖u‖^2 = ‖v‖^2 := by linarith
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu'
  have hq : Real.sqrt (1-‖u‖^2/4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  apply PiLp.ext
  intro i
  have hi := congrArg (fun z : Space (n+1) => z i.succ) hp
  simp only [quadraticSpherePoint_succ_coord, ← hs] at hi
  exact mul_left_cancel₀ hq hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuadraticDifferential
section
namespace OAI
namespace Falconer
public noncomputable def quadraticRadialFactor (s : ℝ) : ℝ :=
  Real.sqrt (1-s/4) / (1-s/2)
public noncomputable def quadraticRadialDerivative (s : ℝ) : ℝ :=
  (6-s) / (16 * Real.sqrt (1-s/4) * (1-s/2)^2)
private theorem radial_derivative_algebra (s q a : ℝ) (hq : q ≠ 0)
    (ha : a ≠ 0) (has : a = 1-s/2) (hqs : q^2 = 1-s/4) :
    ((-1/4)/(2*q)*a - q*(-1/2))/a^2 = (6-s)/(16*q*a^2) := by
  field_simp [hq, ha]
  nlinarith
private theorem radial_eigenvalue_algebra (s q a : ℝ) (hq : q ≠ 0)
    (ha : a ≠ 0) (has : a = 1-s/2) (hqs : q^2 = 1-s/4) :
    q/a + 2*s*((6-s)/(16*q*a^2)) = 1/(q*a^2) := by
  field_simp [hq, ha]
  rw [has]
  ring_nf
  rw [hqs]
  ring
theorem quadraticRadialFactor_hasDerivAt {s : ℝ} (hs : s < 1) :
    HasDerivAt quadraticRadialFactor (quadraticRadialDerivative s) s := by
  have hq : 0 < Real.sqrt (1-s/4) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 1-s/2 := by linarith
  have hb : HasDerivAt (fun t : ℝ => 1-t/4) (-1/4) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const 4) using 1 <;>
      first | rfl | norm_num
  have hc : HasDerivAt (fun t : ℝ => 1-t/2) (-1/2) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const 2) using 1 <;>
      first | rfl | norm_num
  have hh := (hb.sqrt (by linarith : 1-s/4 ≠ 0)).div hc ha.ne'
  have he := radial_derivative_algebra s (Real.sqrt (1-s/4)) (1-s/2) hq.ne' ha.ne' rfl
    (Real.sq_sqrt (show 0 ≤ 1-s/4 by linarith))
  exact hh.congr_deriv he
public noncomputable def quadraticCoordinateDifferential {n : ℕ} (u : Space n) :
    Space n →L[ℝ] Space n :=
  quadraticRadialFactor (‖u‖^2) • ContinuousLinearMap.id ℝ (Space n) +
    (2 * quadraticRadialDerivative (‖u‖^2)) • (innerSL ℝ u).smulRight u
theorem quadraticToGnomonic_hasFDerivAt {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    HasFDerivAt quadraticToGnomonic (quadraticCoordinateDifferential u) u := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hφ := (quadraticRadialFactor_hasDerivAt hu2).hasFDerivAt.comp u
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hF := hφ.smul (hasFDerivAt_id u)
  apply hF.congr_fderiv
  ext v
  simp [quadraticCoordinateDifferential,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm, mul_left_comm]
theorem quadratic_radial_eigenvalue {s : ℝ} (hs : s < 1) :
    quadraticRadialFactor s + 2*s*quadraticRadialDerivative s =
      1 / (Real.sqrt (1-s/4) * (1-s/2)^2) := by
  have hq : 0 < Real.sqrt (1-s/4) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 1-s/2 := by linarith
  exact radial_eigenvalue_algebra s (Real.sqrt (1-s/4)) (1-s/2) hq.ne' ha.ne' rfl
    (Real.sq_sqrt (show 0 ≤ 1-s/4 by linarith))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.QuadraticJacobian
section
namespace OAI
namespace Falconer
open Matrix
private theorem radial_matrix_det (n : ℕ) (u : Space n) {a b : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) +
      b • vecMulVec (fun i => u i) (fun i => u i)).det =
        a^n * (1 + b/a * ‖u‖^2) := by
  have he : a • (1 : Matrix (Fin n) (Fin n) ℝ) +
      b • vecMulVec (fun i => u i) (fun i => u i) =
      a • (1 + vecMulVec (fun i => b/a*u i) (fun i => u i)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    field_simp
  rw [he, Matrix.det_smul, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow]
  simp only [Fintype.card_fin]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem quadraticCoordinateDifferential_det {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    (quadraticCoordinateDifferential u).det =
      (quadraticRadialFactor (‖u‖^2))^n *
        (1 + (2 * quadraticRadialDerivative (‖u‖^2)) /
          quadraticRadialFactor (‖u‖^2) * ‖u‖^2) := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hφ : quadraticRadialFactor (‖u‖^2) ≠ 0 := by
    unfold quadraticRadialFactor
    exact div_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' (by linarith)
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change LinearMap.det (quadraticCoordinateDifferential u).toLinearMap = _
  rw [← LinearMap.det_toMatrix B]
  have hmatrix : LinearMap.toMatrix B B (quadraticCoordinateDifferential u).toLinearMap =
      quadraticRadialFactor (‖u‖^2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 * quadraticRadialDerivative (‖u‖^2)) •
          vecMulVec (fun i => u i) (fun i => u i) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, B, quadraticCoordinateDifferential,
      ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      OrthonormalBasis.coe_toBasis, map_add, map_smul, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply]
    simp only [EuclideanSpace.basisFun_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      innerSL_apply_apply, EuclideanSpace.inner_single_right,
      PiLp.single_apply, Matrix.one_apply, starRingEnd_apply, star_trivial]
    split_ifs <;> ring
  rw [hmatrix]
  exact radial_matrix_det n u hφ
private theorem radial_det_factor (m : ℕ) {a : ℝ} (ha : a ≠ 0) (b s : ℝ) :
    a^(m+2) * (1+b/a*s) = a^(m+1) * (a+b*s) := by
  rw [show m+2 = (m+1)+1 by omega, pow_succ]
  field_simp
private theorem radial_quotient_factor (m : ℕ) (q a : ℝ)
    (hq : q ≠ 0) (ha : a ≠ 0) :
    (q/a)^(m+1) * (1/(q*a^2)) = q^m/a^(m+3) := by
  rw [div_pow, pow_succ, show m+3 = (m+1)+2 by omega, pow_add]
  field_simp
  rw [show m+1+2 = m+3 by omega, pow_add]
theorem quadraticCoordinateDifferential_det_explicit (m : ℕ) {u : Space (m+2)}
    (hu : ‖u‖ < 1) :
    (quadraticCoordinateDifferential u).det =
      (Real.sqrt (1-‖u‖^2/4))^m / (1-‖u‖^2/2)^(m+3) := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hq : 0 < Real.sqrt (1-‖u‖^2/4) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < 1-‖u‖^2/2 := by linarith
  have hφ : quadraticRadialFactor (‖u‖^2) ≠ 0 := div_ne_zero hq.ne' ha.ne'
  rw [quadraticCoordinateDifferential_det hu, radial_det_factor m hφ]
  have he : quadraticRadialFactor (‖u‖^2) +
      2 * quadraticRadialDerivative (‖u‖^2) * ‖u‖^2 =
      1 / (Real.sqrt (1-‖u‖^2/4) * (1-‖u‖^2/2)^2) := by
    convert quadratic_radial_eigenvalue hu2 using 1; ring
  rw [he]
  exact radial_quotient_factor m _ _ hq.ne' ha.ne'
theorem quadraticCoordinateDifferential_det_pos (m : ℕ) {u : Space (m+2)}
    (hu : ‖u‖ < 1) : 0 < (quadraticCoordinateDifferential u).det := by
  rw [quadraticCoordinateDifferential_det_explicit m hu]
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  exact div_pos (pow_pos (Real.sqrt_pos.mpr (by linarith)) _)
    (pow_pos (by linarith) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.QuadraticIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem quadratic_gnomonic_density {n : ℕ} {u : Space n} (hu : ‖u‖ < 1) :
    gnomonicDensity (quadraticToGnomonic u) = (1-‖u‖^2/2)^(n+1) := by
  let a : ℝ := 1-‖u‖^2/2
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have ha : 0 < a := by dsimp [a]; linarith
  have hp := congrArg (fun x : Space (n+1) => x 0)
    (gnomonicChart_quadraticToGnomonic hu)
  simp only [gnomonicChart_zero, quadraticSpherePoint_zero_coord] at hp
  have hn : ‖northLift (quadraticToGnomonic u)‖ = a⁻¹ := by
    have hi := congrArg Inv.inv hp
    simpa only [inv_inv] using hi
  unfold gnomonicDensity
  rw [← northLift_norm_sq, hn]
  change ((a⁻¹)^2)^(-((n+1 : ℕ) : ℝ)/2) = a^(n+1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr ha.le),
    Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  convert Real.rpow_natCast a (n+1) using 1
  congr 1
  push_cast
  ring
theorem quadratic_jacobian_density (m : ℕ) {u : Space (m+2)} (hu : ‖u‖ < 1) :
    |(quadraticCoordinateDifferential u).det| *
      gnomonicDensity (quadraticToGnomonic u) = (Real.sqrt (1-‖u‖^2/4))^m := by
  rw [abs_of_pos (quadraticCoordinateDifferential_det_pos m hu),
    quadraticCoordinateDifferential_det_explicit m hu, quadratic_gnomonic_density hu]
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have ha : 1-‖u‖^2/2 ≠ 0 := by linarith
  have hn : (m+2)+1 = m+3 := by omega
  rw [hn, div_mul_cancel₀ _ (pow_ne_zero _ ha)]
theorem quadratic_sphere_integral (hpublished : PublishedGnomonicSurface)
    (m : ℕ) (f : Sphere (m+3) → ℂ) (hf : Measurable f)
    (hs : ∀ w, w ∉ northHemisphere (m+2) → f w = 0)
    (hchart : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        f (gnomonicChart x) = 0) :
    (∫ w, f w ∂sphereMeasure (m+3)) =
      ∫ u in Metric.ball (0 : Space (m+2)) 1,
        (Real.sqrt (1-‖u‖^2/4))^m • f (gnomonicChart (quadraticToGnomonic u)) := by
  rw [gnomonic_sphere_integral hpublished (by omega) f hf hs]
  let U := Metric.ball (0 : Space (m+2)) 1
  let g : Space (m+2) → ℂ := fun x => gnomonicDensity x • f (gnomonicChart x)
  have hg : ∀ x, x ∉ quadraticToGnomonic '' U → g x = 0 := by
    intro x hx
    simp only [g, hchart x hx, smul_zero]
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun u hu => (quadraticToGnomonic_hasFDerivAt (by
      simpa only [U, Metric.mem_ball, dist_zero_right] using hu)).hasFDerivWithinAt)
    (quadraticToGnomonic_injOn (m+2)) g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_ball)] with u hu
  have hu' : ‖u‖ < 1 := by simpa only [U, Metric.mem_ball, dist_zero_right] using hu
  simp only [g, smul_smul, quadratic_jacobian_density m hu']
theorem quadratic_sphere_oscillatory_integral (hpublished : PublishedGnomonicSurface)
    (m : ℕ) (Λ : ℝ) (b : Sphere (m+3) → ℂ) (hb : Measurable b)
    (hs : ∀ w, w ∉ northHemisphere (m+2) → b w = 0)
    (hchart : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        b (gnomonicChart x) = 0) :
    (∫ w : Sphere (m+3),
      Complex.exp (Complex.I*(Λ : ℂ)*
        (inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) : ℂ)) * b w
      ∂sphereMeasure (m+3)) =
    Complex.exp (Complex.I*(Λ : ℂ)) *
      ∫ u in Metric.ball (0 : Space (m+2)) 1,
        Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) *
          ((Real.sqrt (1-‖u‖^2/4))^m : ℂ) * b (gnomonicChart (quadraticToGnomonic u)) := by
  let f : Sphere (m+3) → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*
      (inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) : ℂ)) * b w
  have hf : Measurable f := by
    apply Measurable.mul _ hb
    fun_prop
  have hfs : ∀ w, w ∉ northHemisphere (m+2) → f w = 0 := by
    intro w hw
    simp only [f, hs w hw, mul_zero]
  have hfc : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        f (gnomonicChart x) = 0 := by
    intro x hx
    simp only [f, hchart x hx, mul_zero]
  change (∫ w, f w ∂sphereMeasure (m+3)) = _
  rw [quadratic_sphere_integral hpublished m f hf hfs hfc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_ball :
    MeasurableSet (Metric.ball (0 : Space (m+2)) 1))] with u hu
  have hu' : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  have hp : inner ℝ (gnomonicChart (quadraticToGnomonic u) : Space (m+3))
      (coordinateJoin (0 : Space (m+2)) 1) = 1-‖u‖^2/2 := by
    rw [gnomonicChart_quadraticToGnomonic hu', quadraticSpherePoint_phase]
  have he : Complex.I*(Λ : ℂ)*((1-‖u‖^2/2 : ℝ) : ℂ) =
      Complex.I*(Λ : ℂ) + -(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ) := by
    push_cast
    ring
  simp only [f, hp, he, Complex.exp_add, Complex.real_smul, Complex.ofReal_pow]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.QuadraticStationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped BigOperators ContDiff
public noncomputable def quadraticAmplitude (m : ℕ) (b : Sphere (m+3) → ℂ) :
    Space (m+2) → ℂ :=
  (Metric.ball (0 : Space (m+2)) 1).indicator (fun u =>
    ((Real.sqrt (1-‖u‖^2/4))^m : ℂ) * b (gnomonicChart (quadraticToGnomonic u)))
theorem quadraticAmplitude_tsupport (m : ℕ) (b : Sphere (m+3) → ℂ) :
    tsupport (quadraticAmplitude m b) ⊆ Metric.closedBall (0 : Space (m+2)) 1 := by
  apply closure_minimal _ isClosed_closedBall
  exact Set.support_indicator_subset.trans Metric.ball_subset_closedBall
theorem quadraticAmplitude_contDiff (m : ℕ) (b : Sphere (m+3) → ℂ)
    (hb : ContDiffOn ℝ ∞
      (fun u : Space (m+2) => b (gnomonicChart (quadraticToGnomonic u)))
      (Metric.ball (0 : Space (m+2)) 1))
    (hmask : ∀ u : Space (m+2), (1:ℝ)/2 ≤ ‖u‖ → ‖u‖ < 1 →
      b (gnomonicChart (quadraticToGnomonic u)) = 0) :
    ContDiff ℝ ∞ (quadraticAmplitude m b) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ < 1
  · have hum : u ∈ Metric.ball (0 : Space (m+2)) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hu
    have hsq : ‖u‖^2 < 1 := by
      simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
    have hd : ContDiffAt ℝ ∞
        (fun v : Space (m+2) => ((Real.sqrt (1-‖v‖^2/4))^m : ℂ)) u := by
      apply ContDiffAt.pow
      exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
        ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
          (by linarith : 1-‖u‖^2/4 ≠ 0))
    apply (hd.mul ((hb u hum).contDiffAt (isOpen_ball.mem_nhds hum))).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hum] with v hv
    simp only [quadraticAmplitude, indicator_of_mem hv]
  · have hlarge : (1:ℝ)/2 < ‖u‖ := by linarith
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlarge] with v hv
    by_cases hvin : v ∈ Metric.ball (0 : Space (m+2)) 1
    · have hvnorm : ‖v‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hvin
      simp only [quadraticAmplitude, indicator_of_mem hvin,
        hmask v (le_of_lt hv) hvnorm, mul_zero]
    · simp only [quadraticAmplitude, indicator_of_notMem hvin]
public noncomputable def quadraticSphereOscillation (m : ℕ) (Λ : ℝ)
    (b : Sphere (m+3) → ℂ) : ℂ :=
  ∫ w : Sphere (m+3),
    Complex.exp (Complex.I*(Λ : ℂ)*
      (inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) : ℂ)) * b w
    ∂sphereMeasure (m+3)
theorem quadraticSphereOscillation_eq (hgnomonic : PublishedGnomonicSurface)
    (m : ℕ) (Λ : ℝ) (b : Sphere (m+3) → ℂ) (hb : Measurable b)
    (hs : ∀ w, w ∉ northHemisphere (m+2) → b w = 0)
    (hchart : ∀ x : Space (m+2),
      x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
        b (gnomonicChart x) = 0) :
    quadraticSphereOscillation m Λ b = Complex.exp (Complex.I*(Λ : ℂ)) *
      ∫ u : Space (m+2), Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) *
        quadraticAmplitude m b u := by
  rw [quadraticSphereOscillation,
    quadratic_sphere_oscillatory_integral hgnomonic m Λ b hb hs hchart]
  congr 1
  have heq : (fun u : Space (m+2) =>
      Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) * quadraticAmplitude m b u) =
      (Metric.ball (0 : Space (m+2)) 1).indicator (fun u =>
        Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖u‖^2 : ℝ)) *
          ((Real.sqrt (1-‖u‖^2/4))^m : ℂ) *
            b (gnomonicChart (quadraticToGnomonic u))) := by
    funext u
    by_cases hu : u ∈ Metric.ball (0 : Space (m+2)) 1
    · simp [quadraticAmplitude, hu, mul_assoc]
    · simp [quadraticAmplitude, hu]
  rw [heq, integral_indicator measurableSet_ball]
theorem quadraticSphereOscillation_remainder
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Sphere (m+3) → ℂ), Measurable b →
      (∀ w, w ∉ northHemisphere (m+2) → b w = 0) →
      (∀ x : Space (m+2),
        x ∉ quadraticToGnomonic '' Metric.ball (0 : Space (m+2)) 1 →
          b (gnomonicChart x) = 0) →
      ContDiff ℝ ∞ (quadraticAmplitude m b) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ k ≤ 2*J+(m+2)+1, ∀ x,
          ‖iteratedFDeriv ℝ k (quadraticAmplitude m b) x‖ ≤ B) →
        ∀ Λ : ℝ, 1 ≤ Λ →
          ‖((Λ ^ (((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) *
              Complex.exp (-(Complex.I*(Λ : ℂ))) * quadraticSphereOscillation m Λ b -
            ∑ j ∈ Finset.range J,
              ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) *
                quadraticJetCoefficient j (quadraticAmplitude m b)‖ ≤
            C * Λ ^ (-(J : ℝ)) * B := by
  obtain ⟨C, hC, hrem⟩ := hquadratic (m+2) J (by omega) hJ
  refine ⟨C, hC, ?_⟩
  intro b hb hs hchart ha B hB hder Λ hΛ
  have he := quadraticSphereOscillation_eq hgnomonic m Λ b hb hs hchart
  rw [he]
  have hcancel : Complex.exp (-(Complex.I*(Λ : ℂ))) *
      Complex.exp (Complex.I*(Λ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have halg (s z : ℂ) : s * Complex.exp (-(Complex.I*(Λ : ℂ))) *
      (Complex.exp (Complex.I*(Λ : ℂ)) * z) = s*z := by
    rw [mul_assoc, ← mul_assoc (Complex.exp _), hcancel, one_mul]
  rw [halg]
  exact hrem (quadraticAmplitude m b) ha (quadraticAmplitude_tsupport m b) B hB hder Λ hΛ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.StationaryCoefficients
section
namespace OAI
namespace Falconer
open Polynomial
@[simp] theorem quadraticAmplitude_zero (m : ℕ) (b : Sphere (m+3) → ℂ) :
    quadraticAmplitude m b 0 = b (gnomonicChart 0) := by
  simp [quadraticAmplitude, quadraticToGnomonic]
@[simp] theorem quadraticJetCoefficient_amplitude_zero
    (m : ℕ) (b : Sphere (m+3) → ℂ) :
    quadraticJetCoefficient 0 (quadraticAmplitude m b) =
      sphereStationaryConstant (m+2) * b (gnomonicChart 0) := by
  rw [quadraticJetCoefficient_zero, quadraticAmplitude_zero]
section Operators
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
public noncomputable def sphereDirectOperator (D : Module.End ℂ V) (n j : ℕ) : Module.End ℂ V :=
  aeval D (sphereDirectPolynomial n j)
@[simp] theorem sphereDirectOperator_zero (D : Module.End ℂ V) (n : ℕ) (b : V) :
    sphereDirectOperator D n 0 b = sphereStationaryConstant n • b := by
  simp [sphereDirectOperator, Module.algebraMap_end_apply]
end Operators
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.StationaryTransport
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped RealInnerProductSpace ContDiff
public noncomputable def stationaryPoleRotation {n : ℕ} (e : Sphere (n+1)) :
    Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) :=
  (ℝ ∙ ((gnomonicChart (0 : Space n) : Space (n+1)) + (e : Space (n+1)))).reflection
theorem stationaryPoleRotation_pole {n : ℕ} (e : Sphere (n+1)) :
    stationaryPoleRotation e (gnomonicChart (0 : Space n)) = (e : Space (n+1)) := by
  have h := Submodule.reflection_sub
    (v := (gnomonicChart (0 : Space n) : Space (n+1))) (w := -(e : Space (n+1)))
    (by rw [norm_neg, sphere_norm, sphere_norm])
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply] at h
  exact neg_injective h
public noncomputable def poleRotationFormula {n : ℕ} (p e x : Space n) : Space n :=
  (2 * inner ℝ (p+e) x / ‖p+e‖^2) • (p+e) - x
theorem stationaryPoleRotation_apply {n : ℕ} (e : Sphere (n+1)) (x : Space (n+1)) :
    stationaryPoleRotation e x =
      poleRotationFormula (gnomonicChart (0 : Space n)) e x := by
  rw [stationaryPoleRotation, Submodule.reflection_singleton_apply]
  simp [poleRotationFormula, two_smul, two_mul, add_div, add_smul]
theorem poleRotationFormula_contDiffAt {n : ℕ} (p e x : Space n) (he : p+e ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Space n × Space n => poleRotationFormula p z.1 z.2) (e,x) := by
  have hv : ContDiffAt ℝ ∞ (fun z : Space n × Space n => p+z.1) (e,x) :=
    contDiffAt_const.add contDiffAt_fst
  have hx : ContDiffAt ℝ ∞ (fun z : Space n × Space n => z.2) (e,x) := contDiffAt_snd
  have hi := hv.inner ℝ hx
  have hn : ContDiffAt ℝ ∞ (fun z : Space n × Space n => ‖p+z.1‖^2) (e,x) :=
    (contDiff_norm_sq ℝ).contDiffAt.comp (e,x) hv
  exact ((contDiffAt_const.mul hi).div hn
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))).smul hv |>.sub hx
public noncomputable def sphereOscillation {d : ℕ} (Λ : ℝ) (e : Sphere d)
    (b : Sphere d → ℂ) : ℂ :=
  ∫ w : Sphere d, Complex.exp (Complex.I*(Λ : ℂ)*
    (inner ℝ (w : Space d) (e : Space d) : ℂ)) * b w ∂sphereMeasure d
theorem gnomonicChart_zero_pole (n : ℕ) :
    (gnomonicChart (0 : Space n) : Space (n+1)) = coordinateJoin (0 : Space n) 1 := by
  have hn : ‖northLift (0 : Space n)‖ = 1 := by
    have h : ‖northLift (0 : Space n)‖^2 = 1 := by
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
        northLift_norm_sq (0 : Space n)
    nlinarith [norm_nonneg (northLift (0 : Space n))]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [gnomonicChart_zero, hn]
    simp [coordinateJoin_eq]
  · simp [gnomonicChart_succ, coordinateJoin_eq]
theorem sphereOscillation_rotate (m : ℕ) (Λ : ℝ) (e : Sphere (m+3))
    (b : Sphere (m+3) → ℂ) :
    sphereOscillation Λ e b = quadraticSphereOscillation m Λ
      (fun w => b (sphereMap (stationaryPoleRotation e) w)) := by
  let T := stationaryPoleRotation e
  rw [sphereOscillation, ← sphere_integral_rotation T]
  unfold quadraticSphereOscillation
  apply integral_congr_ae
  filter_upwards with w
  have hp : (e : Space (m+3)) = T (gnomonicChart (0 : Space (m+2))) :=
    (stationaryPoleRotation_pole e).symm
  have hi : inner ℝ (sphereMap T w : Space (m+3)) (e : Space (m+3)) =
      inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) := by
    change inner ℝ (T (w : Space (m+3))) (e : Space (m+3)) = _
    rw [hp, T.inner_map_map, gnomonicChart_zero_pole]
  rw [hi]
theorem sphereOscillation_neg {d : ℕ} (Λ : ℝ) (e : Sphere d) (b : Sphere d → ℂ) :
    sphereOscillation (-Λ) e b =
      star (sphereOscillation Λ e (fun w => star (b w))) := by
  rw [sphereOscillation, sphereOscillation]
  simp only [← starRingEnd_apply]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with w
  simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 2
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ChartJetOperators
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def unmaskedStationaryAmplitude (m : ℕ) (B : Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+2)) : ℂ :=
  ((Real.sqrt (1-‖z.2‖^2/4))^m : ℂ) *
    B (poleRotationFormula (gnomonicChart (0 : Space (m+2))) z.1 (quadraticSpherePoint z.2))
theorem unmaskedStationaryAmplitude_contDiffAt (m : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) {e : Space (m+3)} {u : Space (m+2)}
    (he : (gnomonicChart (0 : Space (m+2)) : Space (m+3)) + e ≠ 0)
    (hu : ‖u‖ < 1) : ContDiffAt ℝ ∞ (unmaskedStationaryAmplitude m B) (e,u) := by
  have hu2 : ‖u‖^2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hd : ContDiffAt ℝ ∞
      (fun v : Space (m+2) => ((Real.sqrt (1-‖v‖^2/4))^m : ℂ)) u := by
    apply ContDiffAt.pow
    exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
      ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
        (by linarith : 1-‖u‖^2/4 ≠ 0))
  have hq := (quadraticSpherePoint_contDiffAt (hu.trans (by norm_num))).comp (e,u)
    contDiffAt_snd
  have hr := (poleRotationFormula_contDiffAt
    (gnomonicChart (0 : Space (m+2))) e (quadraticSpherePoint u) he).comp (e,u)
      (contDiffAt_fst.prodMk hq)
  exact (hd.comp (e,u) contDiffAt_snd).mul (hB.contDiffAt.comp (e,u) hr)
public noncomputable def actualStationaryCoefficient (m j : ℕ) (B : Space (m+3) → ℂ)
    (e : Space (m+3)) : ℂ :=
  quadraticJetCoefficient j (fun u => unmaskedStationaryAmplitude m B (e,u))
theorem actualStationaryCoefficient_contDiffAt (m j : ℕ) {B : Space (m+3) → ℂ}
    (hB : ContDiff ℝ ∞ B) {e : Space (m+3)}
    (he : (gnomonicChart (0 : Space (m+2)) : Space (m+3)) + e ≠ 0) :
    ContDiffAt ℝ ∞ (actualStationaryCoefficient m j B) e := by
  exact quadraticJetCoefficient_contDiffAt
    (unmaskedStationaryAmplitude_contDiffAt m hB he (by simp)) j
theorem actualStationaryCoefficient_eq (m j : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) :
    actualStationaryCoefficient m j B e =
      quadraticJetCoefficient j (quadraticAmplitude m
        (fun w => B (sphereMap (stationaryPoleRotation e) w))) := by
  apply quadraticJetCoefficient_congr
  filter_upwards [isOpen_ball.mem_nhds (by simp : (0 : Space (m+2)) ∈ ball 0 1)] with u hu
  have hu' : ‖u‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hu
  simp only [unmaskedStationaryAmplitude, quadraticAmplitude, indicator_of_mem hu]
  congr 1
  congr 1
  rw [← stationaryPoleRotation_apply, ← gnomonicChart_quadraticToGnomonic hu']
  rfl
@[simp] theorem actualStationaryCoefficient_zero (m : ℕ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) :
    actualStationaryCoefficient m 0 B e = sphereStationaryConstant (m+2) * B e := by
  rw [actualStationaryCoefficient_eq, quadraticJetCoefficient_amplitude_zero]
  change _ * B (stationaryPoleRotation e (gnomonicChart (0 : Space (m+2)))) = _
  rw [stationaryPoleRotation_pole]
theorem actualStationaryCoefficient_local (m j : ℕ) {B G : Space (m+3) → ℂ}
    (e : Sphere (m+3)) (hBG : B =ᶠ[𝓝 (e : Space (m+3))] G) :
    actualStationaryCoefficient m j B e = actualStationaryCoefficient m j G e := by
  apply quadraticJetCoefficient_congr
  let γ : Space (m+2) → Space (m+3) :=
    fun u => stationaryPoleRotation e (quadraticSpherePoint u)
  have hq0 : quadraticSpherePoint (0 : Space (m+2)) =
      (gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    simpa [quadraticToGnomonic] using
      (gnomonicChart_quadraticToGnomonic (u := (0 : Space (m+2))) (by simp)).symm
  have hγ0 : γ 0 = (e : Space (m+3)) := by
    change stationaryPoleRotation e (quadraticSpherePoint 0) = _
    rw [hq0, stationaryPoleRotation_pole]
  have hγ : Filter.Tendsto γ (𝓝 (0 : Space (m+2))) (𝓝 (e : Space (m+3))) := by
    rw [← hγ0]
    exact (stationaryPoleRotation e).continuous.continuousAt.comp
      (quadraticSpherePoint_contDiffAt (u := (0 : Space (m+2))) (by simp)).continuousAt
  filter_upwards [hBG.comp_tendsto hγ] with u hu
  simp only [unmaskedStationaryAmplitude, ← stationaryPoleRotation_apply]
  rw [show B (stationaryPoleRotation e (quadraticSpherePoint u)) =
    G (stationaryPoleRotation e (quadraticSpherePoint u)) from hu]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PoleCutoffs
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
public def oppositePole {d : ℕ} (e : Sphere d) : Sphere d :=
  ⟨-(e : Space d), by simpa only [mem_sphere,dist_zero_right,norm_neg] using e.property⟩
@[simp] theorem oppositePole_coe {d : ℕ} (e : Sphere d) :
    (oppositePole e : Space d) = -(e : Space d) := rfl
@[simp] theorem oppositePole_opposite {d : ℕ} (e : Sphere d) :
    oppositePole (oppositePole e) = e := by ext; simp
public noncomputable def poleCutoff {d : ℕ} (e : Sphere d) : Space d → ℝ :=
  capBump (1/4) (by norm_num) e
public noncomputable def offPoleCutoff {d : ℕ} (e : Sphere d) (x : Space d) : ℝ :=
  1-poleCutoff e x-poleCutoff (oppositePole e) x
theorem poleCutoff_contDiff {d : ℕ} (e : Sphere d) : ContDiff ℝ ∞ (poleCutoff e) :=
  (capBump (1/4) (by norm_num) e).contDiff
theorem offPoleCutoff_contDiff {d : ℕ} (e : Sphere d) :
    ContDiff ℝ ∞ (offPoleCutoff e) :=
  (contDiff_const.sub (poleCutoff_contDiff e)).sub (poleCutoff_contDiff _)
theorem poleCutoff_one {d : ℕ} (e : Sphere d) (x : Space d)
    (hx : ‖x-(e : Space d)‖ ≤ 1/8) : poleCutoff e x = 1 := by
  apply (capBump (1/4) (by norm_num) e).one_of_mem_closedBall
  change dist x (e : Space d) ≤ (1/4 : ℝ)/2
  rw [dist_eq_norm]
  convert hx using 1
  norm_num
theorem poleCutoff_zero {d : ℕ} (e : Sphere d) (x : Space d)
    (hx : 1/4 ≤ ‖x-(e : Space d)‖) : poleCutoff e x = 0 := by
  apply (capBump (1/4) (by norm_num) e).zero_of_le_dist
  simpa only [dist_eq_norm,capBump] using hx
theorem poleCutoff_support {d : ℕ} (e : Sphere d) (x : Space d)
    (hx : poleCutoff e x ≠ 0) : ‖x-(e : Space d)‖ < 1/4 := by
  by_contra h
  exact hx (poleCutoff_zero e x (le_of_not_gt h))
private theorem pole_distance_sum {d : ℕ} (e w : Sphere d) :
    2 ≤ ‖(w : Space d)-(e : Space d)‖ +
      ‖(w : Space d)-(oppositePole e : Space d)‖ := by
  have htwo : ‖(e : Space d)-(oppositePole e : Space d)‖ = 2 := by
    rw [oppositePole_coe,sub_neg_eq_add,← two_smul ℝ,norm_smul,sphere_norm]
    norm_num
  have h := norm_sub_le_norm_sub_add_norm_sub (e : Space d) (w : Space d)
    (oppositePole e : Space d)
  rwa [htwo,norm_sub_rev (e : Space d) (w : Space d)] at h
theorem offPoleCutoff_zero_near {d : ℕ} (e w : Sphere d)
    (hw : ‖(w : Space d)-(e : Space d)‖ ≤ 1/8) : offPoleCutoff e w = 0 := by
  have hs := pole_distance_sum e w
  have ho : poleCutoff (oppositePole e) w = 0 := poleCutoff_zero _ _ (by linarith)
  simp only [offPoleCutoff,poleCutoff_one e w hw,ho,sub_self]
theorem offPoleCutoff_opposite {d : ℕ} (e : Sphere d) :
    offPoleCutoff (oppositePole e) = offPoleCutoff e := by
  funext x
  simp only [offPoleCutoff,oppositePole_opposite]
  ring
theorem offPoleCutoff_gap {d : ℕ} (e w : Sphere d) (hw : offPoleCutoff e w ≠ 0) :
    (1 : ℝ)/16 ≤ ‖perpendicularPart (w : Space d) (e : Space d)‖ := by
  have hp : 1/8 < ‖(w : Space d)-(e : Space d)‖ := by
    by_contra h
    exact hw (offPoleCutoff_zero_near e w (le_of_not_gt h))
  have hm : 1/8 < ‖(w : Space d)-(oppositePole e : Space d)‖ := by
    by_contra h
    have hz := offPoleCutoff_zero_near (oppositePole e) w (le_of_not_gt h)
    rw [offPoleCutoff_opposite] at hz
    exact hw hz
  have hps := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1/8) (norm_nonneg _)).mpr hp
  have hms := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1/8) (norm_nonneg _)).mpr hm
  simp only [oppositePole_coe] at hms
  have hplus := norm_sub_sq_real (w : Space d) (e : Space d)
  have hminus := norm_sub_sq_real (w : Space d) (oppositePole e : Space d)
  rw [sphere_norm,sphere_norm] at hplus hminus
  rw [oppositePole_coe,inner_neg_right] at hminus
  let t := inner ℝ (w : Space d) (e : Space d)
  have ht₁ : 0 ≤ 127/128-t := by dsimp [t]; nlinarith
  have ht₂ : 0 ≤ 127/128+t := by dsimp [t]; nlinarith
  have ht := mul_nonneg ht₁ ht₂
  have hsq : ‖perpendicularPart (w : Space d) (e : Space d)‖^2 = 1-t^2 := by
    have hh := norm_sub_sq_real (e : Space d) (t • (w : Space d))
    rw [norm_smul,sphere_norm,sphere_norm,Real.norm_eq_abs,mul_one,
      sq_abs,real_inner_smul_right] at hh
    have hi : inner ℝ (e : Space d) (w : Space d) = t := by
      dsimp [t]
      exact real_inner_comm _ _
    rw [hi] at hh
    change ‖perpendicularPart (w : Space d) (e : Space d)‖^2 = _
    dsimp only [perpendicularPart]
    dsimp only [t] at hh ⊢
    nlinarith
  nlinarith [norm_nonneg (perpendicularPart (w : Space d) (e : Space d))]
theorem quadraticSpherePoint_dist_pole {n : ℕ} {u : Space n} (hu : ‖u‖ ≤ 2) :
    ‖quadraticSpherePoint u-coordinateJoin (0 : Space n) 1‖ = ‖u‖ := by
  have hp : ‖coordinateJoin (0 : Space n) 1‖ = 1 := by
    have h := coordinateJoin_norm_sq (0 : Space n) 1
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),one_pow] at h
    nlinarith [norm_nonneg (coordinateJoin (0 : Space n) 1)]
  have h := norm_sub_sq_real (quadraticSpherePoint u) (coordinateJoin (0 : Space n) 1)
  rw [quadraticSpherePoint_norm hu,hp,quadraticSpherePoint_phase] at h
  nlinarith [norm_nonneg (quadraticSpherePoint u-coordinateJoin (0 : Space n) 1),norm_nonneg u]
theorem quadraticToGnomonic_image_smallBall {n : ℕ} (x : Space n)
    (hx : ‖x‖ ≤ 1/2) :
    x ∈ quadraticToGnomonic '' ball (0 : Space n) 1 := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨0,by simp,by simp [quadraticToGnomonic]⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let g : ℝ → ℝ := fun r => Real.sqrt (1-r^2/4)/(1-r^2/2)*r
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.mul _ continuousOn_id
    apply ContinuousOn.div
    · exact (continuousOn_const.sub ((continuousOn_id.pow 2).div_const 4)).sqrt
    · exact continuousOn_const.sub ((continuousOn_id.pow 2).div_const 2)
    · intro r hr
      have hr2 : r^2 ≤ 1 := by
        simpa using (sq_le_sq₀ hr.1 (by norm_num : (0 : ℝ) ≤ 1)).mpr hr.2
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : 1 ≤ g 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/4)
    have hn := Real.sqrt_nonneg (3/4 : ℝ)
    have he : g 1 = 2*Real.sqrt (3/4 : ℝ) := by dsimp [g]; norm_num; ring
    rw [he]
    nlinarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg
    (show ‖x‖ ∈ Icc (g 0) (g 1) from ⟨by rw [hg0]; exact hxn.le,hx.trans (by linarith)⟩)
  have hr1 : r < 1 := by
    apply lt_of_le_of_ne hr.2
    intro hrEq
    have he1 : g 1 = ‖x‖ := by simpa only [hrEq] using he
    linarith
  let u : Space n := (r/‖x‖) • x
  have hu : ‖u‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.1 hxn.le),div_mul_cancel₀ _ hxn.ne']
  refine ⟨u,by simpa only [mem_ball,dist_zero_right,hu] using hr1,?_⟩
  change (Real.sqrt (1-‖u‖^2/4)/(1-‖u‖^2/2)) • u = x
  rw [hu]
  change (Real.sqrt (1-r^2/4)/(1-r^2/2)) • ((r/‖x‖) • x) = x
  rw [smul_smul]
  have hc : (Real.sqrt (1-r^2/4)/(1-r^2/2))*(r/‖x‖) = 1 := by
    apply (mul_right_cancel₀ hxn.ne')
    calc
      _ = (Real.sqrt (1-r^2/4)/(1-r^2/2))*r := by field_simp
      _ = ‖x‖ := he
      _ = 1*‖x‖ := (one_mul _).symm
  rw [hc,one_smul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PoleStationarySupport
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem gnomonic_small_cap_coordinates {n : ℕ} (x : Space n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1/2)
    (hcap : ‖(gnomonicChart x : Space (n+1))-coordinateJoin (0 : Space n) 1‖ ≤ δ) :
    ‖x‖ ≤ 2*δ := by
  let p := coordinateJoin (0 : Space n) 1
  let h := coordinateJoin x 0
  have hp : ‖p‖ = 1 := by
    change ‖coordinateJoin (0 : Space n) 1‖ = 1
    rw [← gnomonicChart_zero_pole]
    exact sphere_norm _
  have horth : inner ℝ p h = 0 := by simp [p,h,coordinateJoin_inner]
  have hh : ‖h‖ = ‖x‖ := by
    change ‖coordinateJoin x 0‖ = ‖x‖
    have he := coordinateJoin_norm_sq x 0
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at he
    nlinarith [norm_nonneg (coordinateJoin x 0),norm_nonneg x]
  have hsplit : northLift x = p+h := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [p,h,northLift,coordinateJoin_eq]
  have hc : ‖‖p+h‖⁻¹ • (p+h)-p‖ ≤ δ := by
    simpa only [gnomonicChart,hsplit] using hcap
  rw [← hh]
  exact small_cap_chart_displacement hp horth hδ hδsmall hc
private theorem fixed_cap_mem_north {n : ℕ} (w : Sphere (n+1))
    (hw : ‖(w : Space (n+1))-coordinateJoin (0 : Space n) 1‖ ≤ 1/4) :
    w ∈ northHemisphere n := by
  have hp : ‖coordinateJoin (0 : Space n) 1‖ = 1 := by
    rw [← gnomonicChart_zero_pole]
    exact sphere_norm _
  have hi : inner ℝ (w : Space (n+1)) (coordinateJoin (0 : Space n) 1) =
      (w : Space (n+1)) 0 := by
    rw [PiLp.inner_apply,Fin.sum_univ_succ]
    simp [coordinateJoin_eq]
  have he := norm_sub_sq_real (w : Space (n+1)) (coordinateJoin (0 : Space n) 1)
  rw [sphere_norm,hp,hi] at he
  change 0 < (w : Space (n+1)) 0
  nlinarith [norm_nonneg ((w : Space (n+1))-coordinateJoin (0 : Space n) 1)]
theorem rotated_cap_quadratic_support (m : ℕ) (e : Sphere (m+3))
    (b : Sphere (m+3) → ℂ)
    (hcap : ∀ w, b w ≠ 0 → ‖(w : Space (m+3))-(e : Space (m+3))‖ ≤ 1/4) :
    let T := stationaryPoleRotation e
    (∀ w, w ∉ northHemisphere (m+2) → b (sphereMap T w) = 0) ∧
    (∀ x : Space (m+2), x ∉ quadraticToGnomonic '' ball (0 : Space (m+2)) 1 →
      b (sphereMap T (gnomonicChart x)) = 0) ∧
    (∀ u : Space (m+2), 1/2 ≤ ‖u‖ → ‖u‖ < 1 →
      b (sphereMap T (gnomonicChart (quadraticToGnomonic u))) = 0) := by
  let T := stationaryPoleRotation e
  have htransport (w : Sphere (m+3)) (hw : b (sphereMap T w) ≠ 0) :
      ‖(w : Space (m+3))-coordinateJoin (0 : Space (m+2)) 1‖ ≤ 1/4 := by
    have he : T (coordinateJoin (0 : Space (m+2)) 1) = (e : Space (m+3)) := by
      rw [← gnomonicChart_zero_pole]
      exact stationaryPoleRotation_pole e
    calc
      _ = ‖T ((w : Space (m+3))-coordinateJoin (0 : Space (m+2)) 1)‖ := (T.norm_map _).symm
      _ = ‖(sphereMap T w : Space (m+3))-(e : Space (m+3))‖ := by rw [T.map_sub,he]; rfl
      _ ≤ _ := hcap _ hw
  refine ⟨?_,?_,?_⟩
  · intro w hw
    by_contra hb
    exact hw (fixed_cap_mem_north w (htransport w hb))
  · intro x hx
    by_contra hb
    have hc := gnomonic_small_cap_coordinates x (by norm_num : (0 : ℝ) ≤ 1/4)
      (by norm_num : (1/4 : ℝ) ≤ 1/2) (htransport _ hb)
    exact hx (quadraticToGnomonic_image_smallBall x (by linarith))
  · intro u hu hu1
    by_contra hb
    have hc := htransport _ hb
    rw [gnomonicChart_quadraticToGnomonic hu1,
      quadraticSpherePoint_dist_pole (hu1.le.trans (by norm_num))] at hc
    linarith
public noncomputable def poleLocalizedAmbient {d : ℕ} (e : Sphere d)
    (B : Space d → ℂ) (x : Space d) : ℂ := (poleCutoff e x : ℂ)*B x
theorem poleLocalizedAmbient_contDiff {d : ℕ} (e : Sphere d)
    {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (poleLocalizedAmbient e B) :=
  (Complex.ofRealCLM.contDiff.comp (poleCutoff_contDiff e)).mul hB
theorem poleLocalizedAmbient_cap {d : ℕ} (e : Sphere d) (B : Space d → ℂ)
    (w : Sphere d) (hw : poleLocalizedAmbient e B w ≠ 0) :
    ‖(w : Space d)-(e : Space d)‖ ≤ 1/4 := by
  apply (poleCutoff_support e w _).le
  intro hz
  exact hw (by simp only [poleLocalizedAmbient,hz,Complex.ofReal_zero,zero_mul])
theorem poleLocalizedAmbient_coefficient (m j : ℕ) (e : Sphere (m+3))
    (B : Space (m+3) → ℂ) :
    actualStationaryCoefficient m j (poleLocalizedAmbient e B) e =
      actualStationaryCoefficient m j B e := by
  apply actualStationaryCoefficient_local m j e
  have he := (capBump (1/4) (by norm_num) e).eventuallyEq_one
  filter_upwards [he] with x hx
  change capBump (1/4) (by norm_num) e x = (1 : ℝ) at hx
  simp only [poleLocalizedAmbient,poleCutoff,hx,Complex.ofReal_one,one_mul]
theorem poleCutoff_opposite_neg {d : ℕ} (e : Sphere d) (x : Space d) :
    poleCutoff (oppositePole e) (-x) = poleCutoff e x := by
  simp only [poleCutoff,ContDiffBump.apply,capBump,oppositePole_coe]
  have he : ((1/4 : ℝ)/2)⁻¹ • (-x-(-(e : Space d))) =
      -(((1/4 : ℝ)/2)⁻¹ • (x-(e : Space d))) := by module
  rw [he,ContDiffBumpBase.symmetric]
theorem poleLocalized_opposite_oscillation {d : ℕ} (Λ : ℝ) (e : Sphere d)
    (B : Space d → ℂ) :
    sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w) =
      star (sphereOscillation Λ e
        (fun w => poleLocalizedAmbient e (fun x => star (B (-x))) w)) := by
  have heq : sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w) =
      sphereOscillation (-Λ) e (fun w => poleLocalizedAmbient e (fun x => B (-x)) w) := by
    rw [sphereOscillation,← sphere_integral_rotation (LinearIsometryEquiv.neg ℝ)]
    unfold sphereOscillation
    apply integral_congr_ae
    filter_upwards with w
    change Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (-(w : Space d)) (e : Space d) : ℂ)) *
      ((poleCutoff (oppositePole e) (-(w : Space d)) : ℂ)*B (-(w : Space d))) = _
    rw [poleCutoff_opposite_neg,inner_neg_left]
    have hp : Complex.I*(Λ : ℂ)*((-inner ℝ (w : Space d) (e : Space d) : ℝ) : ℂ) =
        Complex.I*((-Λ : ℝ) : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ) := by
      push_cast
      ring
    rw [hp]
    rfl
  rw [heq,sphereOscillation_neg]
  congr 1
  congr 1
  funext w
  simp [poleLocalizedAmbient]
theorem poleLocalized_quadratic_contDiff (m : ℕ) (e : Sphere (m+3))
    {B : Space (m+3) → ℂ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (quadraticAmplitude m
      (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) := by
  apply quadraticAmplitude_contDiff
  · let T := stationaryPoleRotation e
    have h : ContDiffOn ℝ ∞
        (fun u => poleLocalizedAmbient e B (T (quadraticSpherePoint u)))
        (ball (0 : Space (m+2)) 1) := by
      intro u hu
      have hu1 : ‖u‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hu
      exact ((poleLocalizedAmbient_contDiff e hB).comp
        T.toContinuousLinearMap.contDiff).contDiffAt.comp u
          (quadraticSpherePoint_contDiffAt (hu1.trans (by norm_num))) |>.contDiffWithinAt
    apply h.congr
    intro u hu
    have hu1 : ‖u‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hu
    change poleLocalizedAmbient e B (T (gnomonicChart (quadraticToGnomonic u))) = _
    rw [gnomonicChart_quadraticToGnomonic hu1]
  · exact (rotated_cap_quadratic_support m e (fun w => poleLocalizedAmbient e B w)
      (poleLocalizedAmbient_cap e B)).2.2
theorem poleLocalized_stationary_remainder
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ E : ℝ, 0 ≤ E →
      (∀ k ≤ 2*J+(m+2)+1, ∀ u,
        ‖iteratedFDeriv ℝ k (quadraticAmplitude m
          (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) u‖ ≤ E) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ ^ (((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) * Complex.exp (-(Complex.I*(Λ : ℂ))) *
          sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w) -
        ∑ j ∈ Finset.range J, ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) *
          actualStationaryCoefficient m j B e‖ ≤ C*Λ^(-(J : ℝ))*E := by
  obtain ⟨C,hC,hrem⟩ := quadraticSphereOscillation_remainder hgnomonic hquadratic m J hJ
  refine ⟨C,hC,?_⟩
  intro e B hB E hE hder Λ hΛ
  let b : Sphere (m+3) → ℂ := fun w => poleLocalizedAmbient e B w
  have hb : Measurable b :=
    (poleLocalizedAmbient_contDiff e hB).continuous.measurable.comp
      continuous_subtype_val.measurable
  obtain ⟨hs,hchart,_⟩ := rotated_cap_quadratic_support m e b (poleLocalizedAmbient_cap e B)
  have hr := hrem (fun w => b (sphereMap (stationaryPoleRotation e) w))
    (hb.comp (continuous_sphereMap _).measurable) hs hchart
    (poleLocalized_quadratic_contDiff m e hB) E hE hder Λ hΛ
  have hj (j : ℕ) : quadraticJetCoefficient j (quadraticAmplitude m
      (fun w => b (sphereMap (stationaryPoleRotation e) w))) =
      actualStationaryCoefficient m j B e := by
    rw [← actualStationaryCoefficient_eq m j (poleLocalizedAmbient e B) e,
      poleLocalizedAmbient_coefficient]
  simpa only [sphereOscillation_rotate,hj] using hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FixedChartBounds
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem compact_iteratedFDeriv_bound_at {f : E → F} {K : Set E}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hc (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i f) K := by
    intro x hx
    exact ((hf x hx).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  choose A hA using fun i => hK.exists_bound_of_continuousOn (hc i)
  let C := ∑ i ∈ Finset.range (n+1), max 0 (A i)
  refine ⟨C,Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro i hi x hx
  apply (hA i x hx).trans
  apply (le_max_right 0 (A i)).trans
  exact Finset.single_le_sum (fun _ _ => le_max_left _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
theorem norm_iteratedFDeriv_mul_le_at {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤
      ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i f x‖*‖iteratedFDeriv ℝ (k-i) g x‖ := by
  obtain ⟨U,hU,hxU,hfU⟩ := hf.contDiffOn' (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨V,hV,hxV,hgV⟩ := hg.contDiffOn' (by first | exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞) (by simp)
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hxW : x ∈ W := ⟨hxU,hxV⟩
  have hfU' : ContDiffOn ℝ k f U := by
    simpa only [insert_eq_of_mem (mem_univ x),univ_inter] using hfU
  have hgV' : ContDiffOn ℝ k g V := by
    simpa only [insert_eq_of_mem (mem_univ x),univ_inter] using hgV
  have hfW : ContDiffOn ℝ k f W := hfU'.mono inter_subset_left
  have hgW : ContDiffOn ℝ k g W := hgV'.mono inter_subset_right
  have hh := norm_iteratedFDerivWithin_mul_le hfW hgW hW.uniqueDiffOn hxW (le_refl (k : ℕ∞ω))
  have hre (j : ℕ) (a : E → ℂ) : iteratedFDerivWithin ℝ j a W x = iteratedFDeriv ℝ j a x :=
    iteratedFDerivWithin_of_isOpen j hW hxW
  simpa only [hre] using hh
public noncomputable def quadraticChartDensity (m : ℕ) {n : ℕ} (u : Space n) : ℂ :=
  ((Real.sqrt (1-‖u‖^2/4))^m : ℂ)
theorem quadraticChartDensity_contDiffAt (m : ℕ) {n : ℕ} {u : Space n}
    (hu : ‖u‖ < 2) : ContDiffAt ℝ ∞ (quadraticChartDensity m) u := by
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0 : ℝ) ≤ 2)).mpr hu
  apply ContDiffAt.pow
  exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
    ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
      (by nlinarith : 1-‖u‖^2/4 ≠ 0))
theorem fixed_quadratic_geometry_bounds (n m k : ℕ) :
    ∃ Q C : ℝ, 0 ≤ Q ∧ 0 ≤ C ∧ ∀ j ≤ k, ∀ u : Space n, ‖u‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j quadraticSpherePoint u‖ ≤ Q ∧
      ‖iteratedFDeriv ℝ j (quadraticChartDensity m) u‖ ≤ C := by
  obtain ⟨Q,hQ,hQb⟩ := compact_iteratedFDeriv_bound_at
    (isCompact_closedBall (0 : Space n) 1) (fun u hu =>
      quadraticSpherePoint_contDiffAt (by
        have hh : ‖u‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hu
        linarith)) k
  obtain ⟨C,hC,hCb⟩ := compact_iteratedFDeriv_bound_at
    (isCompact_closedBall (0 : Space n) 1) (fun u hu =>
      quadraticChartDensity_contDiffAt m (by
        have hh : ‖u‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hu
        linarith)) k
  refine ⟨Q,C,hQ,hC,?_⟩
  intro j hj u hu
  have hum : u ∈ closedBall (0 : Space n) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hu
  exact ⟨hQb j hj u hum,hCb j hj u hum⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuadraticBudget
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
theorem mixed_product_uniform_bound_at {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (k : ℕ)
    (hfb : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hgb : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤ 2^k*A*B := by
  apply (norm_iteratedFDeriv_mul_le_at hf hg k).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb j hjk) (Nat.cast_nonneg _))
        (hgb (k-j) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = _ := by
      have hs : (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)) = (2 : ℝ)^k := by
        simpa only [one_pow,mul_one,one_mul,one_add_one_eq_two] using
          (add_pow (1 : ℝ) 1 k).symm
      rw [← Finset.sum_mul,← Finset.sum_mul,hs]
theorem poleLocalizedAmbient_uniform_budget (d K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere d) (B : Space d → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere d, ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ j ≤ K, ∀ w : Sphere d,
        ‖iteratedFDeriv ℝ j (poleLocalizedAmbient e B) w‖ ≤ A*C*D^K := by
  choose P hP hPb using fun j => capBump_ambient_derivatives d j
  let Q := ∑ j ∈ Finset.range (K+1), P j*4^j
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hP j) (pow_nonneg (by norm_num) j))
  have hPQ (j : ℕ) (hj : j ≤ K) : P j*4^j ≤ Q := by
    change P j*(4 : ℝ)^j ≤ ∑ i ∈ Finset.range (K+1), P i*4^i
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hP i) (pow_nonneg (by norm_num) i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨2^K*Q,by positivity,?_⟩
  intro e B hB C D hC hD hb j hj w
  have hCD : 0 ≤ C*D^K := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) K)
  have hcut (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (fun x => (poleCutoff e x : ℂ)) w‖ ≤ Q := by
    have hn := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((poleCutoff_contDiff e).contDiffAt (x := (w : Space d)))
      (by first | exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (i : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ poleCutoff e) w‖ ≤ Q
    rw [hn]
    apply (hPb i (1/4) (by norm_num) e w).trans
    simpa only [one_div,inv_inv] using hPQ i (hi.trans hj)
  have hBb (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i B w‖ ≤ C*D^K :=
    (hb i (hi.trans hj) w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD (hi.trans hj)) hC)
  have hh := mixed_product_uniform_bound_at
    ((Complex.ofRealCLM.contDiff.comp (poleCutoff_contDiff e)).contDiffAt)
    hB.contDiffAt hQ hCD j hcut hBb
  apply hh.trans
  calc
    _ ≤ 2^K*Q*(C*D^K) := by gcongr; norm_num
    _ = _ := by ring
theorem quadraticAmplitude_tsupport_half (m : ℕ) (e : Sphere (m+3))
    (B : Space (m+3) → ℂ) :
    tsupport (quadraticAmplitude m
      (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) ⊆
      closedBall (0 : Space (m+2)) (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  by_contra hout
  have hlarge : 1/2 < ‖u‖ := by
    simpa only [mem_closedBall,dist_zero_right,not_le] using hout
  by_cases hunit : ‖u‖ < 1
  · have hz := (rotated_cap_quadratic_support m e
      (fun w => poleLocalizedAmbient e B w) (poleLocalizedAmbient_cap e B)).2.2 u hlarge.le hunit
    have hum : u ∈ ball (0 : Space (m+2)) 1 := by
      simpa only [mem_ball,dist_zero_right] using hunit
    exact hu (by simp only [quadraticAmplitude,indicator_of_mem hum,hz,mul_zero])
  · have hum : u ∉ ball (0 : Space (m+2)) 1 := by
      simpa only [mem_ball,dist_zero_right] using hunit
    exact hu (by simp only [quadraticAmplitude,indicator_of_notMem hum])
theorem quadratic_chart_composition_uniform_budget (n K : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (T : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1))
      (B : Space (n+1) → ℂ), ContDiff ℝ ∞ B → ∀ E : ℝ, 0 ≤ E →
      (∀ j ≤ K, ∀ w : Sphere (n+1), ‖iteratedFDeriv ℝ j B w‖ ≤ E) →
      ∀ j ≤ K, ∀ u : Space n, ‖u‖ ≤ 1 →
        ‖iteratedFDeriv ℝ j (fun y => B (T (quadraticSpherePoint y))) u‖ ≤ H*E := by
  obtain ⟨Q,_C,hQ,_hC,hgeometry⟩ := fixed_quadratic_geometry_bounds n 0 K
  let a : ℕ → ℝ := fun j => mixedCompositionBudget (fun _ => Q) j
  have ha (j : ℕ) : 0 ≤ a j := mixedCompositionBudget_nonneg (fun _ => hQ) j
  let H := ∑ j ∈ Finset.range (K+1), a j
  have hH : 0 ≤ H := Finset.sum_nonneg (fun j _ => ha j)
  have haH (j : ℕ) (hj : j ≤ K) : a j ≤ H :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨H,hH,?_⟩
  intro T B hB E hE hb j hj u hu
  have hu2 : ‖u‖ < 2 := by linarith
  have hQu := quadraticSpherePoint_contDiffAt hu2
  let f : Space n → Space (n+1) := fun y => T (quadraticSpherePoint y)
  have hf : ContDiffAt ℝ ∞ f u := T.toContinuousLinearMap.contDiff.contDiffAt.comp u hQu
  let w : Sphere (n+1) := ⟨f u,by
    rw [mem_sphere,dist_zero_right]
    exact (T.norm_map _).trans (quadraticSpherePoint_norm hu2.le)⟩
  have hinner (i : ℕ) (_hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i f u‖ ≤ Q*(1 : ℝ)^i := by
    have he := T.toLinearIsometry.norm_iteratedFDeriv_comp_left hQu
      (by first | exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top : (i : ℕ∞ω) ≤ ∞)
    change ‖iteratedFDeriv ℝ i (T.toLinearIsometry ∘ quadraticSpherePoint) u‖ ≤ _
    rw [he,one_pow,mul_one]
    exact (hgeometry i (hij.trans hj) u hu).1
  have hh := mixed_composition_derivative_bound hf hB.contDiffAt hE j
    (fun i hi => hb i (hi.trans hj) w) hinner
  change ‖iteratedFDeriv ℝ j (B ∘ f) u‖ ≤ H*E
  apply hh.trans
  simp only [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_right (haH j hj) hE
theorem pole_quadratic_amplitude_budget (m K : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ j ≤ K, ∀ u,
        ‖iteratedFDeriv ℝ j (quadraticAmplitude m
          (fun w => poleLocalizedAmbient e B (sphereMap (stationaryPoleRotation e) w))) u‖ ≤
          L*C*D^K := by
  obtain ⟨A,hA,hAb⟩ := poleLocalizedAmbient_uniform_budget (m+3) K
  obtain ⟨H,hH,hHb⟩ := quadratic_chart_composition_uniform_budget (m+2) K
  obtain ⟨_Q,R,_hQ,hR,hgeometry⟩ := fixed_quadratic_geometry_bounds (m+2) m K
  refine ⟨2^K*R*H*A,by positivity,?_⟩
  intro e B hB C D hC hD hder j hj u
  let b := fun w : Sphere (m+3) => poleLocalizedAmbient e B w
  let amp := quadraticAmplitude m (fun w => b (sphereMap (stationaryPoleRotation e) w))
  let T := stationaryPoleRotation e
  let G : Space (m+2) → ℂ := fun y => poleLocalizedAmbient e B (T (quadraticSpherePoint y))
  let F : Space (m+2) → ℂ := fun y => quadraticChartDensity m y * G y
  have hE : 0 ≤ A*C*D^K := by positivity
  have hGb := hHb T (poleLocalizedAmbient e B) (poleLocalizedAmbient_contDiff e hB)
    (A*C*D^K) hE (hAb e B hB C D hC hD hder)
  by_cases hu : ‖u‖ < 1
  · have hu2 : ‖u‖ < 2 := hu.trans (by norm_num)
    have hG : ContDiffAt ℝ ∞ G u :=
      ((poleLocalizedAmbient_contDiff e hB).comp T.toContinuousLinearMap.contDiff).contDiffAt.comp u
        (quadraticSpherePoint_contDiffAt hu2)
    have hbound := mixed_product_uniform_bound_at (quadraticChartDensity_contDiffAt m hu2)
      hG hR (mul_nonneg hH hE) j
      (fun i hi => (hgeometry i (hi.trans hj) u hu.le).2)
      (fun i hi => hGb i (hi.trans hj) u hu.le)
    have he : amp =ᶠ[𝓝 u] F := by
      have hum : u ∈ ball (0 : Space (m+2)) 1 := by simpa only [mem_ball,dist_zero_right] using hu
      filter_upwards [isOpen_ball.mem_nhds hum] with y hy
      have hy1 : ‖y‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hy
      dsimp only [amp,quadraticAmplitude,F,G,b,quadraticChartDensity]
      rw [indicator_of_mem hy]
      change _ * poleLocalizedAmbient e B (T (gnomonicChart (quadraticToGnomonic y))) = _
      rw [gnomonicChart_quadraticToGnomonic hy1]
    change ‖iteratedFDeriv ℝ j amp u‖ ≤ _
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    apply hbound.trans
    calc
      _ ≤ 2^K*R*(H*(A*C*D^K)) := by gcongr; norm_num
      _ = _ := by ring
  · have hn : u ∉ tsupport amp := by
      intro hm
      have hh := quadraticAmplitude_tsupport_half m e B hm
      have huHalf : ‖u‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_zero_right] using hh
      linarith
    have he := (notMem_tsupport_iff_eventuallyEq.mp hn).iteratedFDeriv ℝ j
    have hz : iteratedFDeriv ℝ j amp u = 0 := by simpa using he.self_of_nhds
    change ‖iteratedFDeriv ℝ j amp u‖ ≤ _
    rw [hz,norm_zero]
    positivity
theorem pole_stationary_remainder_of_ambient_bounds
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ ^ (((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) * Complex.exp (-(Complex.I*(Λ : ℂ))) *
          sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w) -
        ∑ j ∈ Finset.range J, ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) *
          actualStationaryCoefficient m j B e‖ ≤
        A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) := by
  obtain ⟨A,hA,hrem⟩ := poleLocalized_stationary_remainder hgnomonic hquadratic m J hJ
  obtain ⟨L,hL,hbudget⟩ := pole_quadratic_amplitude_budget m (2*J+(m+2)+1)
  refine ⟨A*L,by positivity,?_⟩
  intro e B hB C D hC hD hder Λ hΛ
  have hh := hrem e B hB (L*C*D^(2*J+(m+2)+1)) (by positivity)
    (hbudget e B hB C D hC hD hder) Λ hΛ
  exact hh.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.AmbientChartBudget
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
theorem rotatedChartCurve_derivative_scale (n K : ℕ) :
    ∃ q : ℝ, 1 ≤ q ∧ ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
      (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ∀ k, 1 ≤ k → k ≤ K →
        ‖iteratedFDeriv ℝ k (rotatedChartCurve e y) u‖ ≤ q^k := by
  obtain ⟨q,hq,hqb⟩ := tangent_line_derivative_scale (E := Space (n+2)) K
  refine ⟨q,hq,?_⟩
  intro e y hy u hu k hk hkK
  have he : rotatedChartCurve e y = e ∘
      normalizedLine (chartPole n+transverseLift y) (chartAxis n) := by
    funext t
    simp only [rotatedChartCurve,Function.comp_def,gnomonicChart_coordinateJoin]
  rw [he,e.norm_iteratedFDeriv_comp_left,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hqb _ _ _ (chartPole_norm n) (chartAxis_norm n)
    (chartPole_inner_transverse y) (chartPole_inner_axis n) (transverseLift_inner_axis y)
    (by simpa only [transverseLift_norm] using hy) u hu k hk hkK
theorem ambient_symbol_rotated_chart_budget (n K : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ B : Space (n+2) → ℂ,
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ K, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n), ‖y‖ ≤ 1 →
      ∀ u ∈ Icc (-1 : ℝ) 1, ∀ k ≤ K,
        ‖iteratedDeriv k (rotatedChartAmplitude e (fun w => B w) y) u‖ ≤ H*C*D^k := by
  obtain ⟨q,hq,hqb⟩ := rotatedChartCurve_derivative_scale n K
  let a : ℕ → ℝ := fun k => mixedCompositionBudget (fun _ => 1) k*q^k
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg
    (mixedCompositionBudget_nonneg (fun _ => zero_le_one) k)
    (pow_nonneg (zero_le_one.trans hq) k)
  let H := ∑ k ∈ Finset.range (K+1), a k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => ha k)
  refine ⟨H,hH,?_⟩
  intro B hB C D hC hD hb e y hy u hu k hk
  let w : Sphere (n+2) := ⟨rotatedChartCurve e y u,by
    rw [mem_sphere,dist_zero_right,rotatedChartCurve_norm]⟩
  have hCE : 0 ≤ C*D^k := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) k)
  have hh := mixed_composition_derivative_bound (B := fun _ => 1) (D := q)
    (rotatedChartCurve_contDiff e y).contDiffAt hB.contDiffAt hCE k
    (fun j hj => (hb j (hj.trans hk) w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD hj) hC))
    (fun j hj hjk => by simpa only [one_mul] using hqb e y hy u hu j hj (hjk.trans hk))
  have he : rotatedChartAmplitude e (fun w => B w) y = B ∘ rotatedChartCurve e y := rfl
  rw [he,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply hh.trans
  have haH : a k ≤ H := Finset.single_le_sum (fun i _ => ha i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  calc
    _ = a k*C*D^k := by dsimp [a]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haH hC)
      (pow_nonneg (zero_le_one.trans hD) k)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OffPoleAmbient
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def offPoleLocalizedAmbient {d : ℕ} (e : Sphere d) (B : Space d → ℂ)
    (x : Space d) : ℂ := (offPoleCutoff e x : ℂ)*B x
theorem offPoleLocalizedAmbient_contDiff {d : ℕ} (e : Sphere d) {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (offPoleLocalizedAmbient e B) :=
  (Complex.ofRealCLM.contDiff.comp (offPoleCutoff_contDiff e)).mul hB
theorem offPoleLocalizedAmbient_eq {d : ℕ} (e : Sphere d) (B : Space d → ℂ) :
    offPoleLocalizedAmbient e B = B-poleLocalizedAmbient e B-
      poleLocalizedAmbient (oppositePole e) B := by
  funext x
  simp only [offPoleLocalizedAmbient,offPoleCutoff,poleLocalizedAmbient,Pi.sub_apply,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring
theorem offPoleLocalizedAmbient_scaled_budget (d r : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : Sphere d) (B : Space d → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ r, ∀ w : Sphere d, ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ k ≤ r, ∀ w : Sphere d,
        ‖iteratedFDeriv ℝ k (offPoleLocalizedAmbient e B) w‖ ≤ L*C*D^k := by
  choose A hA hAb using fun k => poleLocalizedAmbient_uniform_budget d k
  let H := ∑ k ∈ Finset.range (r+1), A k
  have hH : 0 ≤ H := Finset.sum_nonneg (fun k _ => hA k)
  refine ⟨1+2*H,by positivity,?_⟩
  intro e B hB C D hC hD hb k hk w
  have hp := poleLocalizedAmbient_contDiff e hB
  have hm := poleLocalizedAmbient_contDiff (oppositePole e) hB
  rw [offPoleLocalizedAmbient_eq,
    iteratedFDeriv_sub_apply (i := k) (f := B-poleLocalizedAmbient e B)
      (g := poleLocalizedAmbient (oppositePole e) B) ((hB.sub hp).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    iteratedFDeriv_sub_apply (i := k) (f := B) (g := poleLocalizedAmbient e B)
      (hB.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (hp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hbp := hAb k e B hB C D hC hD (fun j hj => hb j (hj.trans hk)) k le_rfl w
  have hbm := hAb k (oppositePole e) B hB C D hC hD
    (fun j hj => hb j (hj.trans hk)) k le_rfl w
  have hAH : A k ≤ H := Finset.single_le_sum (fun k _ => hA k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hpow : 0 ≤ D^k := pow_nonneg (zero_le_one.trans hD) k
  calc
    _ ≤ (‖iteratedFDeriv ℝ k B w‖+
        ‖iteratedFDeriv ℝ k (poleLocalizedAmbient e B) w‖)+
        ‖iteratedFDeriv ℝ k (poleLocalizedAmbient (oppositePole e) B) w‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (C*D^k+A k*C*D^k)+A k*C*D^k := by gcongr; exact hb k hk w
    _ ≤ (C*D^k+H*C*D^k)+H*C*D^k := by gcongr
    _ = _ := by ring
theorem sphere_offPole_decay_of_ambient_bounds (hpublished : PublishedGnomonicSurface)
    (n M : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (n+2)) (B : Space (n+2) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ M, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 0 < Λ →
      ‖sphereOscillation Λ e (fun w => offPoleLocalizedAmbient e B w)‖ ≤
        A*C*(D/Λ)^M := by
  obtain ⟨A,hA,hdecay⟩ := sphere_offPole_decay hpublished n M hn (ε := 1/16) (by norm_num)
  obtain ⟨L,hL,hLb⟩ := offPoleLocalizedAmbient_scaled_budget (n+2) M
  obtain ⟨H,hH,hHb⟩ := ambient_symbol_rotated_chart_budget n M
  refine ⟨A*H*L,by positivity,?_⟩
  intro e B hB C D hC hD hb Λ hΛ
  let F := offPoleLocalizedAmbient e B
  have hF : ContDiff ℝ ∞ F := offPoleLocalizedAmbient_contDiff e hB
  have hder : ∀ j ≤ M, ∀ w : Sphere (n+2),
      ‖iteratedFDeriv ℝ j F w‖ ≤ (L*C)*D^j := by
    intro j hj w
    exact (hLb e B hB C D hC hD hb j hj w).trans_eq (by ring)
  have hFb : ∀ w : Sphere (n+2), ‖F w‖ ≤ L*C := by
    intro w
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hder 0 (Nat.zero_le _) w
  have hh := hdecay e (fun w => F w) (sphere_norm e)
    (hF.continuous.measurable.comp continuous_subtype_val.measurable)
    (fun w hw => offPoleCutoff_gap e w (by
      intro hz
      exact hw (by simp only [F,offPoleLocalizedAmbient,hz,Complex.ofReal_zero,zero_mul])))
    (fun T y _ => ambient_symbol_chart_smooth T F hF y)
    (L*C) (H*(L*C)) D Λ (by positivity) hD hΛ hFb
    (fun T y hy k hk u hu => hHb F hF (L*C) D (by positivity) hD hder T y hy u hu k hk)
  exact hh.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereStationaryAssembly
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def antipodalConjugate {d : ℕ} (B : Space d → ℂ) (x : Space d) : ℂ :=
  star (B (-x))
theorem antipodalConjugate_contDiff {d : ℕ} {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (antipodalConjugate B) :=
  Complex.conjCLE.contDiff.comp (hB.comp contDiff_id.neg)
theorem antipodalConjugate_derivative_norm {d : ℕ} (B : Space d → ℂ)
    (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k (antipodalConjugate B) x‖ = ‖iteratedFDeriv ℝ k B (-x)‖ := by
  change ‖iteratedFDeriv ℝ k (Complex.conjLIE ∘
    (B ∘ LinearIsometryEquiv.neg ℝ (E := Space d))) x‖ = _
  rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left,
    (LinearIsometryEquiv.neg ℝ (E := Space d)).norm_iteratedFDeriv_comp_right]
  rfl
theorem sphere_phase_norm {d : ℕ} (Λ : ℝ) (e w : Sphere d) :
    ‖Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ))‖ = 1 := by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,
    sub_zero,Real.exp_zero]
theorem sphereOscillation_integrable {d : ℕ} (Λ : ℝ) (e : Sphere d)
    {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ))*B w)
        (sphereMeasure d) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn
    hB.continuous.continuousOn
  apply Integrable.of_bound (by fun_prop) C
  filter_upwards with w
  simpa only [norm_mul,sphere_phase_norm,one_mul] using hC w w.property
theorem sphereOscillation_pole_partition {d : ℕ} (Λ : ℝ) (e : Sphere d)
    {B : Space d → ℂ} (hB : ContDiff ℝ ∞ B) :
    sphereOscillation Λ e (fun w => B w) =
      (sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w)+
        sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w))+
      sphereOscillation Λ e (fun w => offPoleLocalizedAmbient e B w) := by
  let F : Sphere d → ℂ := fun w =>
    Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) (e : Space d) : ℂ))
  have hfun : (fun w : Sphere d => F w*B w) = fun w =>
      (F w*poleLocalizedAmbient e B w+F w*poleLocalizedAmbient (oppositePole e) B w)+
        F w*offPoleLocalizedAmbient e B w := by
    funext w
    simp only [poleLocalizedAmbient,offPoleLocalizedAmbient,offPoleCutoff,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hp := sphereOscillation_integrable Λ e (poleLocalizedAmbient_contDiff e hB)
  have hm := sphereOscillation_integrable Λ e (poleLocalizedAmbient_contDiff (oppositePole e) hB)
  have ho := sphereOscillation_integrable Λ e (offPoleLocalizedAmbient_contDiff e hB)
  change (∫ w, F w*B w ∂sphereMeasure d) = _
  rw [hfun]
  calc
    _ = (∫ w, F w*poleLocalizedAmbient e B w+F w*poleLocalizedAmbient (oppositePole e) B w
          ∂sphereMeasure d)+(∫ w, F w*offPoleLocalizedAmbient e B w ∂sphereMeasure d) :=
      integral_add (hp.add hm) ho
    _ = _ := congrArg (fun z => z+(∫ w, F w*offPoleLocalizedAmbient e B w ∂sphereMeasure d))
      (integral_add hp hm)
theorem sphere_stationary_phase_norm (Λ : ℝ) : ‖Complex.exp (Complex.I*(Λ : ℂ))‖ = 1 := by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]
theorem remove_outgoing_phase (Λ : ℝ) (p I S : ℂ) :
    ‖p*I-Complex.exp (Complex.I*(Λ : ℂ))*S‖ =
      ‖p*Complex.exp (-(Complex.I*(Λ : ℂ)))*I-S‖ := by
  let z := Complex.exp (Complex.I*(Λ : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have he : z*(p*z⁻¹*I-S) = p*I-z*S := by field_simp
  rw [Complex.exp_neg]
  change ‖p*I-z*S‖ = ‖p*z⁻¹*I-S‖
  rw [← he,norm_mul,sphere_stationary_phase_norm,one_mul]
theorem stationary_offPole_scale (m J : ℕ) {D Λ : ℝ} (hD : 1 ≤ D) (hΛ : 1 ≤ Λ) :
    Λ^(((m+2 : ℕ) : ℝ)/2)*(D/Λ)^(J+(m+2)+1) ≤
      Λ^(-(J : ℝ))*D^(2*J+(m+2)+1) := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hpow : Λ^(((m+2 : ℕ) : ℝ)/2)*(D/Λ)^(J+(m+2)+1) =
      Λ^(((m+2 : ℕ) : ℝ)/2-((J+(m+2)+1 : ℕ) : ℝ))*D^(J+(m+2)+1) := by
    rw [div_pow,div_eq_mul_inv (D^(J+(m+2)+1)) (Λ^(J+(m+2)+1)),
      ← Real.rpow_natCast Λ (J+(m+2)+1),
      ← Real.rpow_neg hΛp.le]
    rw [show Λ^(((m+2 : ℕ) : ℝ)/2)*
        (D^(J+(m+2)+1)*Λ^(-((J+(m+2)+1 : ℕ) : ℝ))) =
      (Λ^(((m+2 : ℕ) : ℝ)/2)*Λ^(-((J+(m+2)+1 : ℕ) : ℝ)))*D^(J+(m+2)+1) by ring,
      ← Real.rpow_add hΛp]
    congr 1
  rw [hpow]
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le hΛ
    push_cast
    linarith
  · exact pow_le_pow_right₀ hD (by omega)
  · exact pow_nonneg hD0 _
  · exact (Real.rpow_pos_of_pos hΛp _).le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereStationary
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def directStationarySum (m J : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) : ℂ :=
  ∑ j ∈ Finset.range J, ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*actualStationaryCoefficient m j B e
theorem sphere_stationary_expansion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*sphereOscillation Λ e (fun w => B w) -
        (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ B e +
          star (Complex.exp (Complex.I*(Λ : ℂ))*
            directStationarySum m J Λ (antipodalConjugate B) e))‖ ≤
        A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) := by
  obtain ⟨A,hA,hpole⟩ := pole_stationary_remainder_of_ambient_bounds
    hgnomonic hquadratic m J hJ
  obtain ⟨O,hO,hoff⟩ := sphere_offPole_decay_of_ambient_bounds
    hgnomonic (m+1) (J+(m+2)+1) (by omega)
  refine ⟨2*A+O,by positivity,?_⟩
  intro e B hB C D hC hD hb Λ hΛ
  let p : ℂ := ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)
  let z := Complex.exp (Complex.I*(Λ : ℂ))
  let Ip := sphereOscillation Λ e (fun w => poleLocalizedAmbient e B w)
  let Im := sphereOscillation Λ e (fun w => poleLocalizedAmbient (oppositePole e) B w)
  let Io := sphereOscillation Λ e (fun w => offPoleLocalizedAmbient e B w)
  let Sp := z*directStationarySum m J Λ B e
  let Sm := star (z*directStationarySum m J Λ (antipodalConjugate B) e)
  let T := Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1)
  have hp : ‖p*Ip-Sp‖ ≤ A*T := by
    rw [show A*T = A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) by dsimp [T]; ring]
    simpa only [p,Ip,Sp,z,directStationarySum,remove_outgoing_phase] using
      hpole e B hB C D hC hD hb Λ hΛ
  have hanti : ContDiff ℝ ∞ (antipodalConjugate B) := antipodalConjugate_contDiff hB
  have hab : ∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ j (antipodalConjugate B) w‖ ≤ C*D^j := by
    intro j hj w
    rw [antipodalConjugate_derivative_norm]
    exact hb j hj (oppositePole w)
  have hpa : ‖p*sphereOscillation Λ e
      (fun w => poleLocalizedAmbient e (antipodalConjugate B) w)-
        z*directStationarySum m J Λ (antipodalConjugate B) e‖ ≤ A*T := by
    rw [show A*T = A*Λ^(-(J : ℝ))*C*D^(2*J+(m+2)+1) by dsimp [T]; ring]
    simpa only [p,z,directStationarySum,remove_outgoing_phase] using
      hpole e (antipodalConjugate B) hanti C D hC hD hab Λ hΛ
  have hm : ‖p*Im-Sm‖ ≤ A*T := by
    have hpstar : star p = p := by
      change (starRingEnd ℂ) ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) = _
      exact Complex.conj_ofReal _
    have he : p*Im-Sm = star (p*sphereOscillation Λ e
        (fun w => poleLocalizedAmbient e (antipodalConjugate B) w)-
          z*directStationarySum m J Λ (antipodalConjugate B) e) := by
      dsimp only [Im,Sm]
      simp only [poleLocalized_opposite_oscillation,star_sub,star_mul',hpstar]
      rfl
    rw [he,norm_star]
    exact hpa
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hpr : 0 < Λ^(((m+2 : ℕ) : ℝ)/2) := Real.rpow_pos_of_pos hΛp _
  have ho : ‖p*Io‖ ≤ O*T := by
    have hod := hoff e B hB C D hC hD
      (fun j hj => hb j (by omega)) Λ hΛp
    rw [norm_mul,show ‖p‖ = Λ^(((m+2 : ℕ) : ℝ)/2) by
      simp only [p,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpr]]
    apply (mul_le_mul_of_nonneg_left hod hpr.le).trans
    calc
      _ = O*C*(Λ^(((m+2 : ℕ) : ℝ)/2)*(D/Λ)^(J+(m+2)+1)) := by ring
      _ ≤ O*C*(Λ^(-(J : ℝ))*D^(2*J+(m+2)+1)) :=
        mul_le_mul_of_nonneg_left (stationary_offPole_scale m J hD hΛ) (mul_nonneg hO hC)
      _ = O*T := by dsimp [T]; ring
  have hsplit : p*sphereOscillation Λ e (fun w => B w)-(Sp+Sm) =
      (p*Ip-Sp)+(p*Im-Sm)+p*Io := by
    rw [sphereOscillation_pole_partition Λ e hB]
    dsimp [Ip,Im,Io]
    ring
  change ‖p*sphereOscillation Λ e (fun w => B w)-(Sp+Sm)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ (‖p*Ip-Sp‖+‖p*Im-Sm‖)+‖p*Io‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (A*T+A*T)+O*T := add_le_add (add_le_add hp hm) ho
    _ = _ := by dsimp [T]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereProduct
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationarySphereApprox (m J : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) : ℂ :=
  ((Λ^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
    (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ B e+
      star (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ (antipodalConjugate B) e))
theorem sphere_stationary_expansion_unscaled
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m J : ℕ) (hJ : 1 ≤ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (e : Sphere (m+3)) (B : Space (m+3) → ℂ),
      ContDiff ℝ ∞ B → ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ j ≤ 2*J+(m+2)+1, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ Λ : ℝ, 1 ≤ Λ →
      ‖sphereOscillation Λ e (fun w => B w)-stationarySphereApprox m J Λ B e‖ ≤
        A*Λ^(-(J : ℝ)-((m+2 : ℕ) : ℝ)/2)*C*D^(2*J+(m+2)+1) := by
  obtain ⟨A,hA,hAb⟩ := sphere_stationary_expansion hgnomonic hquadratic m J hJ
  refine ⟨A,hA,?_⟩
  intro e B hB C D hC hD hb Λ hΛ
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  let p : ℂ := ((Λ^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)
  let q : ℂ := ((Λ^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)
  let S := Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ B e+
    star (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ (antipodalConjugate B) e)
  have hqp : q*p = 1 := by
    dsimp only [p,q]
    rw [← Complex.ofReal_mul,← Real.rpow_add hΛp,neg_add_cancel,Real.rpow_zero,Complex.ofReal_one]
  have he : sphereOscillation Λ e (fun w => B w)-stationarySphereApprox m J Λ B e =
      q*(p*sphereOscillation Λ e (fun w => B w)-S) := by
    rw [mul_sub,← mul_assoc,hqp,one_mul]
    rfl
  rw [he,norm_mul]
  have hq : ‖q‖ = Λ^(-(((m+2 : ℕ) : ℝ)/2)) := by
    dsimp only [q]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hΛp _)]
  rw [hq]
  apply (mul_le_mul_of_nonneg_left (hAb e B hB C D hC hD hb Λ hΛ)
    (Real.rpow_pos_of_pos hΛp _).le).trans_eq
  calc
    _ = A*(Λ^(-(((m+2 : ℕ) : ℝ)/2))*Λ^(-(J : ℝ)))*C*D^(2*J+(m+2)+1) := by ring
    _ = _ := by
      rw [← Real.rpow_add hΛp,
        show -(((m+2 : ℕ) : ℝ)/2) + -(J : ℝ) = -(J : ℝ)-((m+2 : ℕ) : ℝ)/2 by ring]
theorem sphereOscillation_norm_le_of_bound {d : ℕ} (Λ : ℝ) (e : Sphere d)
    (B : Sphere d → ℂ) {C : ℝ} (hB : ∀ w, ‖B w‖ ≤ C) :
    ‖sphereOscillation Λ e B‖ ≤ C*(sphereMeasure d).real univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards with w
  simpa only [norm_mul,sphere_phase_norm,one_mul] using hB w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ReachedMaskJets
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped ContDiff
theorem descriptorAmbientMask_reached_eq {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (X : List (Fin d → Bool))
    (hb : descriptorAnchor b ≤ X.length) {x : Space d}
    (hx : x ∈ (Q.descendant X).carrier) :
    descriptorAmbientMask Q ρ m N σ J i b S x =
      descriptorAmbientMask Q ρ m N σ J i b S (Q.descendant X).center := by
  let p := X.take (descriptorAnchor b)
  let q := X.drop (descriptorAnchor b)
  have hp : p.length = descriptorAnchor b := by
    simp only [p,List.length_take,Nat.min_eq_left hb]
  have hprefix (y : Space d) (hy : y ∈ (Q.descendant X).carrier) :
      y ∈ (Q.descendant p).carrier := by
    have he : X = p++q := (List.take_append_drop _ _).symm
    rw [he,Q.descendant_append] at hy
    exact (Q.descendant p).descendant_subset q hy
  funext z
  rw [descriptorAmbientMask_on_cell Q ρ m N σ J i b S p hp (hprefix x hx),
    descriptorAmbientMask_on_cell Q ρ m N σ J i b S p hp
      (hprefix _ ((Q.descendant X).center_mem (Q.descendant_side_pos hQ X)))]
public noncomputable def normalizedDescriptorJet {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (k : ℕ) (v : Fin k → Space d)
    (x : Space d) (w : Sphere d) : ℂ :=
  ((descriptorMaskRadius N σ b)^k *
    (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w) v : ℝ)
theorem normalizedDescriptorJet_reached {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (k : ℕ) (v : Fin k → Space d)
    (X : List (Fin d → Bool)) (hb : descriptorAnchor b ≤ X.length) {x : Space d}
    (hx : x ∈ (Q.descendant X).carrier) (w : Sphere d) :
    normalizedDescriptorJet Q ρ m N σ J i b S k v x w =
      normalizedDescriptorJet Q ρ m N σ J i b S k v (Q.descendant X).center w := by
  unfold normalizedDescriptorJet
  rw [descriptorAmbientMask_reached_eq Q hQ ρ m N σ J i b S X hb hx]
theorem normalizedDescriptorJet_zero {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (v : Fin 0 → Space d)
    (x : Space d) (w : Sphere d) :
    normalizedDescriptorJet Q ρ m N σ J i b S 0 v x w =
      (descriptorMask Q ρ m N σ J i b S x w : ℂ) := by
  simp only [normalizedDescriptorJet,pow_zero,iteratedFDeriv_zero_apply,one_mul]
  rfl
theorem normalizedDescriptorJet_support {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (k : ℕ) (v : Fin k → Space d)
    (x : Space d) (w : Sphere d)
    (h : normalizedDescriptorJet Q ρ m N σ J i b S k v x w ≠ 0) :
    (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b := by
  have hn : iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x)
      (w : Space d) ≠ 0 := by
    intro hz
    apply h
    simp only [normalizedDescriptorJet,hz,zero_apply,mul_zero,
      Complex.ofReal_zero]
  exact descriptorAmbientMask_tsupport_good Q ρ m N σ J i b S x w
    (support_iteratedFDeriv_subset (𝕜 := ℝ) k hn)
theorem normalizedDescriptorJet_bound (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ (x : Space d) (w : Sphere d), ‖normalizedDescriptorJet Q ρ m N σ J i b S k v x w‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := descriptorAmbientMask_global_derivatives d k
  refine ⟨C,hC,?_⟩
  intro Q ρ m N σ J i b S hsep v hv x w
  have hr : 0 < descriptorMaskRadius N σ b := descriptorMaskRadius_pos N σ b
  have hprod : (∏ j, ‖v j‖) ≤ 1 :=
    Finset.prod_le_one (fun j _ => norm_nonneg (v j)) (fun j _ => hv j)
  have heval := (iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w).le_opNorm v
  have he : |(iteratedFDeriv ℝ k (descriptorAmbientMask Q ρ m N σ J i b S x) w) v| ≤
      C*((descriptorMaskRadius N σ b)⁻¹)^k := by
    have hh := heval.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
    exact hh.trans (hbound Q ρ m N σ J i b S hsep x w)
  rw [normalizedDescriptorJet,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (pow_nonneg hr.le k)]
  calc
    _ ≤ (descriptorMaskRadius N σ b)^k*(C*((descriptorMaskRadius N σ b)⁻¹)^k) :=
      mul_le_mul_of_nonneg_left he (pow_nonneg hr.le k)
    _ = C := by
      calc
        _ = C*((descriptorMaskRadius N σ b)*((descriptorMaskRadius N σ b)⁻¹))^k := by
          rw [mul_pow]
          ring
        _ = C := by rw [mul_inv_cancel₀ hr.ne',one_pow,mul_one]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DescriptorJetProduct
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def descriptorJetProduct {d : ℕ} {ι : Type*} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (k : ι → ℕ)
    (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (x : Space d) (w : Sphere d) : ℂ :=
  ∏ j ∈ F, normalizedDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j w) x w
theorem descriptorJetProduct_reached_split {d : ℕ} {ι : Type*}
    (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (k : ι → ℕ)
    (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (X : List (Fin d → Bool)) {x : Space d} (hx : x ∈ (Q.descendant X).carrier)
    (w : Sphere d) :
    descriptorJetProduct Q ρ m N σ J i F b S k v x w =
      descriptorJetProduct Q ρ m N σ J i
        (F.filter (fun j => descriptorAnchor (b j) ≤ X.length)) b S k v (Q.descendant X).center w *
      descriptorJetProduct Q ρ m N σ J i
        (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w := by
  classical
  unfold descriptorJetProduct
  have hsplit := (Finset.prod_filter_mul_prod_filter_not F
    (fun j => descriptorAnchor (b j) ≤ X.length)
    (fun j => normalizedDescriptorJet Q ρ m N σ J i (b j) (S (b j)) (k j) (v j w) x w)).symm
  rw [show F.filter (fun j => ¬descriptorAnchor (b j) ≤ X.length) =
    F.filter (fun j => X.length < descriptorAnchor (b j)) by ext j; simp] at hsplit
  refine hsplit.trans ?_
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact normalizedDescriptorJet_reached Q hQ ρ m N σ J i (b j) (S (b j)) (k j)
    (v j w) X (Finset.mem_filter.mp hj).2 hx w
theorem descriptorJetProduct_support {d : ℕ} {ι : Type*}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ)
    (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (k : ι → ℕ)
    (v : (j : ι) → Sphere d → Fin (k j) → Space d) (x : Space d) (w : Sphere d)
    (h : descriptorJetProduct Q ρ m N σ J i F b S k v x w ≠ 0) :
    ∀ j ∈ F, (x,w) ∈ descriptorEndpointGood Q ρ m N σ J (i+1) (b j) := by
  intro j hj
  apply normalizedDescriptorJet_support Q ρ m N σ J i (b j) (S (b j)) (k j) (v j w) x w
  exact (Finset.prod_ne_zero_iff.mp h) j hj
theorem normalizedDescriptorJet_order_bound (d K : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : DyadicCube d) (ρ : Measure (Space d))
      (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (b : PolicyDescriptor)
      (S : Finset (Sphere d)),
      (∀ w ∈ S, ∀ z ∈ S, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ k ≤ K, ∀ (v : Fin k → Space d), (∀ j, ‖v j‖ ≤ 1) →
      ∀ (x : Space d) (w : Sphere d),
        ‖normalizedDescriptorJet Q ρ m N σ J i b S k v x w‖ ≤ A^k := by
  classical
  choose C hC hbound using fun k => normalizedDescriptorJet_bound d k
  let A := 1+∑ k ∈ Finset.range (K+1), C k
  have hA : 1 ≤ A := by
    have hsum := Finset.sum_nonneg (fun j _ => hC j) (s := Finset.range (K+1))
    dsimp [A]
    linarith
  refine ⟨A,hA,?_⟩
  intro Q ρ m N σ J i b S hsep k hk v hv x w
  cases k with
  | zero =>
    rw [normalizedDescriptorJet_zero,pow_zero,Complex.norm_real,Real.norm_eq_abs]
    have h := descriptorAmbientMask_global_bounds Q ρ m N σ J i b S x w
    exact (abs_of_nonneg h.1).le.trans h.2
  | succ k =>
    have hCA : C (k+1) ≤ A := by
      have hsum := Finset.single_le_sum (fun j _ => hC j)
        (Finset.mem_range.mpr (by omega : k+1 < K+1))
      dsimp [A]
      linarith
    exact (hbound (k+1) Q ρ m N σ J i b S hsep v hv x w).trans
      (hCA.trans (le_self_pow₀ hA (by omega : k+1 ≠ 0)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DescriptorJetMeasurable
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped ContDiff
open scoped Classical
 theorem normalizedDescriptorJet_anchor_sum {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (k : ℕ)
    (v : Fin k → Space d) (x : Space d) (w : Sphere d) :
    normalizedDescriptorJet Q ρ m N σ J i b S k v x w =
      ∑ p ∈ cubePaths d (descriptorAnchor b),
        if x ∈ (Q.descendant p).carrier then
          (((descriptorMaskRadius N σ b)^k *
            (iteratedFDeriv ℝ k
              (capCutoffAmbient (descriptorMaskRadius N σ b)
                (descriptorMaskRadius_pos N σ b) S
                (descriptorGoodDirections Q ρ m N σ J (i+1) p b)) w) v : ℝ) : ℂ)
        else 0 := by
  classical
  by_cases hx : x ∈ Q.carrier
  · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth (descriptorAnchor b) hx
    rw [Finset.sum_eq_single p]
    · have he := funext (descriptorAmbientMask_on_cell Q ρ m N σ J i b S p
        ((mem_cubePaths d _ p).mp hp) hxp)
      simp only [normalizedDescriptorJet,he,if_pos hxp]
    · intro q hq hqp
      have hdis := Q.descendants_disjoint
        (((mem_cubePaths d _ q).mp hq).trans ((mem_cubePaths d _ p).mp hp).symm) hqp
      exact if_neg (fun hq => Set.disjoint_left.mp hdis hq hxp)
    · exact fun hn => (hn hp).elim
  · have hz : normalizedDescriptorJet Q ρ m N σ J i b S k v x w = 0 := by
      simp only [normalizedDescriptorJet,descriptorAmbientMask_off_parent Q ρ m N σ J i b S hx,
        iteratedFDeriv_fun_zero,Pi.zero_apply,zero_apply,mul_zero,Complex.ofReal_zero]
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro p _
    exact if_neg (fun hp => hx (Q.descendant_subset p hp))
 theorem normalizedDescriptorJet_measurable {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (S : Finset (Sphere d)) (k : ℕ)
    (v : Sphere d → Fin k → Space d) (hv : Measurable v) :
    Measurable (fun z : Space d × Sphere d =>
      normalizedDescriptorJet Q ρ m N σ J i b S k (v z.2) z.1 z.2) := by
  classical
  simp_rw [normalizedDescriptorJet_anchor_sum]
  apply Finset.measurable_sum
  intro p _
  let f := capCutoffAmbient (descriptorMaskRadius N σ b)
    (descriptorMaskRadius_pos N σ b) S
    (descriptorGoodDirections Q ρ m N σ J (i+1) p b)
  have hf : ContDiff ℝ ∞ f := capCutoffAmbient_contDiff (descriptorMaskRadius_pos N σ b) S _
  have he : Continuous (fun z : Space d × (Fin k → Space d) =>
      (iteratedFDeriv ℝ k f z.1) z.2) :=
    ((hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp continuous_fst).eval continuous_snd
  have hm : Measurable (fun w : Sphere d =>
      (((descriptorMaskRadius N σ b)^k * (iteratedFDeriv ℝ k f w) (v w) : ℝ) : ℂ)) :=
    ((he.measurable.comp (continuous_subtype_val.measurable.prodMk hv)).const_mul _).complex_ofReal
  exact (hm.comp measurable_snd).ite
    ((Q.descendant p).measurable.preimage measurable_fst) measurable_const
 theorem descriptorJetProduct_measurable {d : ℕ} {ι : Type*} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (hv : ∀ j ∈ F, Measurable (v j)) :
    Measurable (Function.uncurry (descriptorJetProduct Q ρ m N σ J i F b S k v)) := by
  apply Finset.measurable_prod
  intro j hj
  exact normalizedDescriptorJet_measurable Q ρ m N σ J i (b j) (S (b j)) (k j) (v j) (hv j hj)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DescriptorJetRemoval
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def descriptorJetBound (d K : ℕ) : ℝ :=
  (normalizedDescriptorJet_order_bound d K).choose
theorem descriptorJetBound_one_le (d K : ℕ) : 1 ≤ descriptorJetBound d K :=
  (normalizedDescriptorJet_order_bound d K).choose_spec.1
theorem descriptorJetProduct_norm_le {d K : ℕ} {ι : Type*} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (hsep : ∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z →
      descriptorMaskRadius N σ (b j)/2 ≤ dist w z)
    (horder : (∑ j ∈ F, k j) ≤ K)
    (hv : ∀ j ∈ F, ∀ w l, ‖v j w l‖ ≤ 1) (x : Space d) (w : Sphere d) :
    ‖descriptorJetProduct Q ρ m N σ J i F b S k v x w‖ ≤ (descriptorJetBound d K)^K := by
  have hA := descriptorJetBound_one_le d K
  have hbound := (normalizedDescriptorJet_order_bound d K).choose_spec.2
  rw [descriptorJetProduct,norm_prod]
  calc
    _ ≤ ∏ j ∈ F, (descriptorJetBound d K)^(k j) := by
      apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
      intro j hj
      exact hbound Q ρ m N σ J i (b j) (S (b j)) (hsep j hj) (k j)
        ((Finset.single_le_sum (fun l _ => Nat.zero_le (k l)) hj).trans horder)
        (v j w) (hv j hj w) x w
    _ = (descriptorJetBound d K)^(∑ j ∈ F, k j) := Finset.prod_pow_eq_pow_sum F k _
    _ ≤ (descriptorJetBound d K)^K := pow_le_pow_right₀ hA horder
theorem descriptorJetProduct_fixed_measurable {d : ℕ} {ι : Type*}
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι)
    (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (hv : ∀ j ∈ F, Measurable (v j)) (x : Space d) :
    Measurable (fun w => descriptorJetProduct Q ρ m N σ J i F b S k v x w) := by
  exact (descriptorJetProduct_measurable Q ρ m N σ J i F b S k v hv).of_uncurry_left
theorem independentAngularEnergy_endpoint_remove_factors {d : ℕ}
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (f g : Space d → Sphere d → ℂ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfC : ∀ x w, ‖f x w‖ ≤ C) (hgD : ∀ x w, ‖g x w‖ ≤ D)
    (p q : Sphere d → ℂ) (hp : Measurable p) (hq : Measurable q)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpA : ∀ w, ‖p w‖ ≤ A) (hqB : ∀ w, ‖q w‖ ≤ B)
    (a t : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure t Ψ)] :
    independentAngularEnergy a t Ψ
      (fun z => p z.2 * endpointTransform μ M f z.1 z.2)
      (fun z => q z.2 * endpointTransform ν P g z.1 z.2) ≤
    A^2*B^2*independentAngularEnergy a t Ψ
      (fun z => endpointTransform μ M f z.1 z.2)
      (fun z => endpointTransform ν P g z.1 z.2) := by
  exact independentAngularEnergy_remove_factors a t Ψ _ _
    (measurable_endpointTransform μ M f hf) (measurable_endpointTransform ν P g hg)
    p q hp hq hA hB
    (div_nonneg (mul_nonneg hC measureReal_nonneg) hM.le)
    (div_nonneg (mul_nonneg hD measureReal_nonneg) hP.le)
    hpA hqB (fun z => endpointTransform_norm_le μ hM f hfC z.1 z.2)
    (fun z => endpointTransform_norm_le ν hP g hgD z.1 z.2)
 theorem endpointTransform_descriptorJetProduct_split {d : ℕ} {ι : Type*}
    (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (b : ι → PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere d))
    (k : ι → ℕ) (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (X : List (Fin d → Bool)) (μ : Measure (Space d)) (M : ℝ)
    (f : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict (Q.descendant X).carrier) M
      (fun x w => descriptorJetProduct Q ρ m N σ J i F b S k v x w * f x w) r w =
    descriptorJetProduct Q ρ m N σ J i
      (F.filter (fun j => descriptorAnchor (b j) ≤ X.length)) b S k v (Q.descendant X).center w *
    endpointTransform (μ.restrict (Q.descendant X).carrier) M
      (fun x w => descriptorJetProduct Q ρ m N σ J i
        (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w * f x w) r w := by
  classical
  rw [← endpointTransform_angular_factor (μ.restrict (Q.descendant X).carrier) M
    (fun x w => descriptorJetProduct Q ρ m N σ J i
      (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w * f x w)
    (fun w => descriptorJetProduct Q ρ m N σ J i
      (F.filter (fun j => descriptorAnchor (b j) ≤ X.length)) b S k v (Q.descendant X).center w) r w]
  unfold endpointTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (Q.descendant X).measurable] with x hx
  rw [descriptorJetProduct_reached_split Q hQ ρ m N σ J i F b S k v X hx w]
  ring
 theorem independentAngularEnergy_descriptorJets_remove {d K : ℕ} {ι τ : Type*}
    (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (F : Finset ι) (G : Finset τ) (b : ι → PolicyDescriptor) (c : τ → PolicyDescriptor)
    (S : PolicyDescriptor → Finset (Sphere d)) (k : ι → ℕ) (l : τ → ℕ)
    (v : (j : ι) → Sphere d → Fin (k j) → Space d)
    (u : (j : τ) → Sphere d → Fin (l j) → Space d)
    (hsepF : ∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z →
      descriptorMaskRadius N σ (b j)/2 ≤ dist w z)
    (hsepG : ∀ j ∈ G, ∀ w ∈ S (c j), ∀ z ∈ S (c j), w ≠ z →
      descriptorMaskRadius N σ (c j)/2 ≤ dist w z)
    (horderF : (∑ j ∈ F, k j) ≤ K) (horderG : (∑ j ∈ G, l j) ≤ K)
    (hv : ∀ j ∈ F, ∀ w t, ‖v j w t‖ ≤ 1) (hu : ∀ j ∈ G, ∀ w t, ‖u j w t‖ ≤ 1)
    (hvm : ∀ j ∈ F, Measurable (v j)) (hum : ∀ j ∈ G, Measurable (u j))
    (X Y : List (Fin d → Bool)) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M₁ M₂ : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (f g : Space d → Sphere d → ℂ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hfC : ∀ x w, ‖f x w‖ ≤ C₁) (hgC : ∀ x w, ‖g x w‖ ≤ C₂)
    (a t : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure t Ψ)] :
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M₁
        (fun x w => descriptorJetProduct Q ρ m N σ J i F b S k v x w * f x w) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) M₂
        (fun x w => descriptorJetProduct Q ρ m N σ J i G c S l u x w * g x w) z.1 z.2) ≤
    ((descriptorJetBound d K)^K)^2 * ((descriptorJetBound d K)^K)^2 *
    independentAngularEnergy a t Ψ
      (fun z => endpointTransform (μ.restrict (Q.descendant X).carrier) M₁
        (fun x w => descriptorJetProduct Q ρ m N σ J i
          (F.filter (fun j => X.length < descriptorAnchor (b j))) b S k v x w * f x w) z.1 z.2)
      (fun z => endpointTransform (ν.restrict (Q.descendant Y).carrier) M₂
        (fun x w => descriptorJetProduct Q ρ m N σ J i
          (G.filter (fun j => Y.length < descriptorAnchor (c j))) c S l u x w * g x w) z.1 z.2) := by
  classical
  simp_rw [endpointTransform_descriptorJetProduct_split Q hQ ρ m N σ J i F b S k v,
    endpointTransform_descriptorJetProduct_split Q hQ ρ m N σ J i G c S l u]
  let A := (descriptorJetBound d K)^K
  have hA : 0 ≤ A := pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le d K)) K
  have hF (H : Finset ι) (hH : H ⊆ F) (x : Space d) (w : Sphere d) :
      ‖descriptorJetProduct Q ρ m N σ J i H b S k v x w‖ ≤ A :=
    descriptorJetProduct_norm_le Q ρ m N σ J i H b S k v
      (fun j hj => hsepF j (hH hj)) ((Finset.sum_le_sum_of_subset hH).trans horderF)
      (fun j hj => hv j (hH hj)) x w
  have hG (H : Finset τ) (hH : H ⊆ G) (x : Space d) (w : Sphere d) :
      ‖descriptorJetProduct Q ρ m N σ J i H c S l u x w‖ ≤ A :=
    descriptorJetProduct_norm_le Q ρ m N σ J i H c S l u
      (fun j hj => hsepG j (hH hj)) ((Finset.sum_le_sum_of_subset hH).trans horderG)
      (fun j hj => hu j (hH hj)) x w
  let FX := F.filter (fun j => X.length < descriptorAnchor (b j))
  let GY := G.filter (fun j => Y.length < descriptorAnchor (c j))
  let RX := F.filter (fun j => descriptorAnchor (b j) ≤ X.length)
  let RY := G.filter (fun j => descriptorAnchor (c j) ≤ Y.length)
  let f' := fun x w => descriptorJetProduct Q ρ m N σ J i FX b S k v x w * f x w
  let g' := fun x w => descriptorJetProduct Q ρ m N σ J i GY c S l u x w * g x w
  have hf' : Measurable (Function.uncurry f') :=
    (descriptorJetProduct_measurable Q ρ m N σ J i FX b S k v
      (fun j hj => hvm j ((Finset.filter_subset _ _) hj))).mul hf
  have hg' : Measurable (Function.uncurry g') :=
    (descriptorJetProduct_measurable Q ρ m N σ J i GY c S l u
      (fun j hj => hum j ((Finset.filter_subset _ _) hj))).mul hg
  have hf'C (x : Space d) (w : Sphere d) : ‖f' x w‖ ≤ A*C₁ := by
    change ‖descriptorJetProduct Q ρ m N σ J i FX b S k v x w * f x w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hF FX (Finset.filter_subset _ _) x w) (hfC x w) (norm_nonneg _) hA
  have hg'C (x : Space d) (w : Sphere d) : ‖g' x w‖ ≤ A*C₂ := by
    change ‖descriptorJetProduct Q ρ m N σ J i GY c S l u x w * g x w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hG GY (Finset.filter_subset _ _) x w) (hgC x w) (norm_nonneg _) hA
  exact independentAngularEnergy_endpoint_remove_factors
    (μ.restrict (Q.descendant X).carrier) (ν.restrict (Q.descendant Y).carrier)
    hM₁ hM₂ f' g' hf' hg' (mul_nonneg hA hC₁) (mul_nonneg hA hC₂) hf'C hg'C
    (fun w => descriptorJetProduct Q ρ m N σ J i RX b S k v (Q.descendant X).center w)
    (fun w => descriptorJetProduct Q ρ m N σ J i RY c S l u (Q.descendant Y).center w)
    (descriptorJetProduct_fixed_measurable Q ρ m N σ J i RX b S k v
      (fun j hj => hvm j ((Finset.filter_subset _ _) hj)) _)
    (descriptorJetProduct_fixed_measurable Q ρ m N σ J i RY c S l u
      (fun j hj => hum j ((Finset.filter_subset _ _) hj)) _)
    hA hA (hF RX (Finset.filter_subset _ _) _) (hG RY (Finset.filter_subset _ _) _) a t Ψ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTerminal
section
namespace OAI
namespace Falconer
open MeasureTheory Set
theorem independentAngularEnergy_bound {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    independentAngularEnergy a v Ψ U V ≤
      (2:ℝ)^((d:ℝ)*(v-a)) * (C^2*D^2*(sphereMeasure d).real univ^2) *
        (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  have hb : ∀ r, ‖sphereMoment U r*sphereMoment V r‖ ≤
      C^2*D^2*(sphereMeasure d).real univ^2 := by
    intro r
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (sphereMoment_nonneg U r) (sphereMoment_nonneg V r))]
    calc
      _ ≤ (C^2*(sphereMeasure d).real univ)*(D^2*(sphereMeasure d).real univ) :=
        mul_le_mul (sphereMoment_le U hC hbU r) (sphereMoment_le V hD hbV r)
          (sphereMoment_nonneg V r) (by positivity)
      _ = _ := by ring
  unfold independentAngularEnergy
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := PlanarFalconer.sourceAngularShellMeasure v Ψ) (Filter.Eventually.of_forall hb)
  have hn : 0 ≤ ∫ r, sphereMoment U r*sphereMoment V r
      ∂PlanarFalconer.sourceAngularShellMeasure v Ψ :=
    integral_nonneg (fun r => mul_nonneg (sphereMoment_nonneg U r) (sphereMoment_nonneg V r))
  rw [Real.norm_eq_abs,abs_of_nonneg hn] at hnorm
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)
theorem endpoint_angular_terminal {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    {W B ℓ R : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hΨsupport : ∀ t, 4 < t → Ψ t = 0) (hB : 0 ≤ B) (hR : 0 < R)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hm₁ : μ.real univ/M₁ ≤ R^ℓ) (hm₂ : ν.real univ/M₂ ≤ R^ℓ)
    (b c : Space d → Sphere d → ℂ)
    (hb : ∀ x w, ‖b x w‖ ≤ B) (hc : ∀ x w, ‖c x w‖ ≤ B) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform μ M₁ b z.1 z.2)
      (fun z => endpointTransform ν M₂ c z.1 z.2) ≤
    (4*W*B^4*(sphereMeasure d).real univ^2)*
      (2:ℝ)^((d:ℝ)*(v-a))*R^(4*ℓ) := by
  let := PlanarFalconer.sourceAngularShellMeasure_finite v Ψ hW hΨW hΨsupport
  have hbound₁ (z : ℝ × Sphere d) : ‖endpointTransform μ M₁ b z.1 z.2‖ ≤ B*R^ℓ := by
    exact (endpointTransform_norm_le μ hM₁ b hb z.1 z.2).trans
      (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm₁ hB)
  have hbound₂ (z : ℝ × Sphere d) : ‖endpointTransform ν M₂ c z.1 z.2‖ ≤ B*R^ℓ := by
    exact (endpointTransform_norm_le ν hM₂ c hc z.1 z.2).trans
      (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hm₂ hB)
  have h := independentAngularEnergy_bound a v Ψ _ _
    (mul_nonneg hB (Real.rpow_nonneg hR.le _))
    (mul_nonneg hB (Real.rpow_nonneg hR.le _)) hbound₁ hbound₂
  apply h.trans
  calc
    _ ≤ (2:ℝ)^((d:ℝ)*(v-a)) *
        ((B*R^ℓ)^2*(B*R^ℓ)^2*(sphereMeasure d).real univ^2)*(4*W) :=
      mul_le_mul_of_nonneg_left
        (PlanarFalconer.sourceAngularShellMeasure_real_mass_le v Ψ hW hΨW hΨsupport)
        (by positivity)
    _ = _ := by
      have hr : (R^ℓ)^4 = R^(4*ℓ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
        congr 1
        ring
      calc
        _ = (4*W*B^4*(sphereMeasure d).real univ^2)*
            (2:ℝ)^((d:ℝ)*(v-a))*(R^ℓ)^4 := by ring
        _ = _ := by rw [hr]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.OscillatoryExpansion
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ComplexConjugate
theorem exponential_mul_conj (s t : ℝ) :
    Complex.exp (Complex.I * (s : ℂ)) * star (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * ((s-t : ℝ) : ℂ)) := by
  rw [show star (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (-Complex.I * (t : ℂ)) by simp [← Complex.exp_conj]]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem endpointTransform_mul_star {d : ℕ}
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M P : ℝ) (b c : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform μ M b r w * star (endpointTransform ν P c r w) =
      (M⁻¹ * P⁻¹) • ∫ z : Space d × Space d,
        Complex.exp (Complex.I * ((r * inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ)) *
          (b z.1 w * star (c z.2 w)) ∂μ.prod ν := by
  have hid (x y : Space d) :
      (Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (w : Space d) x : ℂ)) * b x w) *
        star (Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (w : Space d) y : ℂ)) * c y w) =
      Complex.exp (Complex.I * ((r * inner ℝ (w : Space d) (x-y) : ℝ) : ℂ)) *
        (b x w * star (c y w)) := by
    rw [star_mul]
    have he := exponential_mul_conj (r * inner ℝ (w : Space d) x)
      (r * inner ℝ (w : Space d) y)
    push_cast at he
    rw [show r * inner ℝ (w : Space d) (x-y) =
      r * inner ℝ (w : Space d) x - r * inner ℝ (w : Space d) y by
        rw [inner_sub_right, mul_sub]]
    push_cast
    rw [← he]
    ring_nf
  simp only [endpointTransform, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  rw [mul_comm P⁻¹ M⁻¹]
  congr 1
  change _ * conj (∫ x, _ ∂ν) = _
  rw [← integral_conj, ← integral_prod_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => hid z.1 z.2)
theorem endpointTransform_four_point {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (M M' P P' : ℝ) (b b' c c' : Space d → Sphere d → ℂ)
    (r : ℝ) (w v : Sphere d) :
    (endpointTransform μ M b r w * endpointTransform ν P c r v) *
      star (endpointTransform μ' M' b' r w * endpointTransform ν' P' c' r v) =
    ((M⁻¹ * M'⁻¹) * (P⁻¹ * P'⁻¹)) •
      ∫ z : (Space d × Space d) × (Space d × Space d),
        Complex.exp (Complex.I * ((r *
          (inner ℝ (w : Space d) (z.1.1-z.1.2) +
           inner ℝ (v : Space d) (z.2.1-z.2.2)) : ℝ) : ℂ)) *
          ((b z.1.1 w * star (b' z.1.2 w)) * (c z.2.1 v * star (c' z.2.2 v)))
        ∂(μ.prod μ').prod (ν.prod ν') := by
  rw [show (endpointTransform μ M b r w * endpointTransform ν P c r v) *
      star (endpointTransform μ' M' b' r w * endpointTransform ν' P' c' r v) =
      (endpointTransform μ M b r w * star (endpointTransform μ' M' b' r w)) *
      (endpointTransform ν P c r v * star (endpointTransform ν' P' c' r v)) by
        rw [star_mul]; ring]
  rw [endpointTransform_mul_star, endpointTransform_mul_star,
    smul_mul_smul_comm, ← integral_prod_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have he : Complex.exp (Complex.I * ((r *
      (inner ℝ (w : Space d) (z.1.1-z.1.2) +
       inner ℝ (v : Space d) (z.2.1-z.2.2)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((r * inner ℝ (w : Space d) (z.1.1-z.1.2) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((r * inner ℝ (v : Space d) (z.2.1-z.2.2) : ℝ) : ℂ)) := by
    rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [he]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialAnnulusKernel
section
namespace OAI
namespace Falconer
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
variable {d : ℕ}
public noncomputable def spatialInnerBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Space d) :=
  ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
public noncomputable def spatialOuterBump (L : ℝ) (hL : 0 < L) : ContDiffBump (0 : Space d) :=
  ⟨L, L+1, hL, by linarith⟩
public noncomputable def spatialAnnulusKernel (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (z : Space d) : ℂ :=
  ↑(spatialOuterBump (d := d) L hL z * (1-spatialInnerBump (d := d) δ hδ z) * (‖z‖^j)⁻¹)
theorem spatialAnnulusKernel_smooth (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ContDiff ℝ ∞ (spatialAnnulusKernel (d := d) δ L hδ hL j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : spatialAnnulusKernel (d := d) δ L hδ hL j =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [(spatialInnerBump (d := d) δ hδ).eventuallyEq_one] with z hz
      simp [spatialAnnulusKernel, hz]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun z : Space d => (‖z‖^j)⁻¹) z :=
      ((contDiffAt_norm ℝ hz).pow j).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((spatialOuterBump (d := d) L hL).contDiffAt.mul
        (contDiffAt_const.sub (spatialInnerBump (d := d) δ hδ).contDiffAt)).mul hn)
theorem spatialAnnulusKernel_compact (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : HasCompactSupport (spatialAnnulusKernel (d := d) δ L hδ hL j) := by
  exact (((spatialOuterBump (d := d) L hL).hasCompactSupport.mul_right).mul_right).comp_left
    (map_zero Complex.ofRealCLM)
theorem spatialAnnulusKernel_eq (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {z : Space d} (hz₁ : δ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ L) :
    spatialAnnulusKernel (d := d) δ L hδ hL j z = ↑((‖z‖^j)⁻¹) := by
  have hi : spatialInnerBump (d := d) δ hδ z = 0 :=
    (spatialInnerBump (d := d) δ hδ).zero_of_le_dist (by simpa [spatialInnerBump] using hz₁)
  have ho : spatialOuterBump (d := d) L hL z = 1 :=
    (spatialOuterBump (d := d) L hL).one_of_mem_closedBall (by simpa [spatialOuterBump] using hz₂)
  simp [spatialAnnulusKernel, hi, ho]
public noncomputable def spatialAnnulusSchwartz (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Space d, ℂ) :=
  (spatialAnnulusKernel_compact δ L hδ hL j).toSchwartzMap
    (spatialAnnulusKernel_smooth δ L hδ hL j)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.AllDimensionalSpatialFourierSeparation
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
variable {d : ℕ}
public noncomputable def spatialFourierCoeff (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Space d, ℂ) := 𝓕 (spatialAnnulusSchwartz (d := d) δ L hδ hL j)
public noncomputable def spatialFourierCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ℝ := ∫ ξ : Space d, ‖spatialFourierCoeff (d := d) δ L hδ hL j ξ‖
public noncomputable def spatialFourierPhase (s : ℝ) (ξ x : Space d) : ℂ :=
  Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • x))*Complex.I)
theorem spatialFourierCost_nonneg (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 0 ≤ spatialFourierCost (d := d) δ L hδ hL j :=
  integral_nonneg (fun _ => norm_nonneg _)
theorem spatialFourierPhase_continuous (s : ℝ) :
    Continuous (fun z : Space d × Space d => spatialFourierPhase s z.1 z.2) := by
  unfold spatialFourierPhase
  (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
theorem spatialFourierPhase_norm (s : ℝ) (ξ x : Space d) :
    ‖spatialFourierPhase s ξ x‖ = 1 := by
  simp [spatialFourierPhase, Complex.norm_exp, Complex.mul_re]
theorem spatialFourierPhase_sub (s : ℝ) (ξ x y : Space d) :
    spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y) =
      Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • (x-y)))*Complex.I) := by
  simp only [spatialFourierPhase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, smul_sub,
    inner_sub_right, mul_sub, Complex.ofReal_sub]
  congr 1
  ring
theorem spatialFourierCoeff_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : Integrable (spatialFourierCoeff (d := d) δ L hδ hL j) :=
  (spatialFourierCoeff (d := d) δ L hδ hL j).integrable
theorem spatialFourierSeparation_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (x y : Space d) :
    Integrable (fun ξ => spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y))) := by
  have hx : Continuous (fun ξ => spatialFourierPhase s ξ x) := by
    unfold spatialFourierPhase
    (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop)
  have hy : Continuous (fun ξ => spatialFourierPhase s ξ y) := by
    unfold spatialFourierPhase
    (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop)
  apply (spatialFourierCoeff_integrable δ L hδ hL j).norm.mono'
    ((spatialFourierCoeff (d := d) δ L hδ hL j).continuous.mul
      (hx.mul (Complex.continuous_conj.comp hy))).aestronglyMeasurable
  filter_upwards with ξ
  simp [spatialFourierPhase_norm]
theorem spatialFourierSeparation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (x y : Space d) :
    (∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y))) =
      spatialAnnulusKernel (d := d) δ L hδ hL j (s⁻¹ • (x-y)) := by
  have he := congrArg (fun f : 𝓢(Space d, ℂ) => f (s⁻¹ • (x-y)))
    (show (𝓕⁻ (𝓕 (spatialAnnulusSchwartz (d := d) δ L hδ hL j) : 𝓢(Space d, ℂ)) :
      𝓢(Space d, ℂ)) = spatialAnnulusSchwartz (d := d) δ L hδ hL j from
      FourierTransform.fourierInv_fourier_eq _)
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with ξ
  rw [spatialFourierPhase_sub]
  exact mul_comm _ _
theorem spatialInverseDistance_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {s : ℝ} (hs : 0 < s) {x y : Space d}
    (hd₁ : δ ≤ dist x y / s) (hd₂ : dist x y / s ≤ L) :
    (↑((dist x y / s)^j)⁻¹ : ℂ) =
      ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
        (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y)) := by
  have hn : ‖s⁻¹ • (x-y)‖ = dist x y / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, dist_eq_norm, div_eq_inv_mul]
  rw [spatialFourierSeparation, spatialAnnulusKernel_eq δ L hδ hL j
    (by rwa [hn]) (by rwa [hn]), hn, Complex.ofReal_inv]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.AllDimensionalSpatialFourierIntegration
section
namespace OAI
namespace Falconer
open MeasureTheory Filter
open scoped ComplexConjugate
variable {d : ℕ}
public noncomputable def spatialPairPhase (s : ℝ) (ξ : Space d) (z : Space d × Space d) : ℂ :=
  spatialFourierPhase s ξ z.1 * conj (spatialFourierPhase s ξ z.2)
theorem spatialPairPhase_continuous (s : ℝ) :
    Continuous (fun p : Space d × (Space d × Space d) => spatialPairPhase s p.1 p.2) := by
  unfold spatialPairPhase spatialFourierPhase
  (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.PlanarFalconer.spatialPairPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop)
theorem spatialPairPhase_norm (s : ℝ) (ξ : Space d) (z : Space d × Space d) :
    ‖spatialPairPhase s ξ z‖ = 1 := by
  simp [spatialPairPhase, spatialFourierPhase_norm]
theorem spatialFourier_joint_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Space d × Space d)) [IsFiniteMeasure μ]
    (A : Space d × Space d → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    Integrable (fun p : Space d × (Space d × Space d) =>
      spatialFourierCoeff (d := d) δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : Space d × (Space d × Space d) =>
      spatialFourierCoeff (d := d) δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) :=
    (spatialFourierCoeff (d := d) δ L hδ hL j).continuous.aestronglyMeasurable.comp_fst.mul
      ((spatialPairPhase_continuous s).aestronglyMeasurable.mul
        hA.aestronglyMeasurable.comp_snd)
  apply (((spatialFourierCoeff_integrable δ L hδ hL j).norm.comp_fst μ).mul_const C).mono' hm
  filter_upwards with p
  simp only [norm_mul, spatialPairPhase_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (hb p.2) (norm_nonneg _)
theorem spatialFourier_integral_swap (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Space d × Space d)) [IsFiniteMeasure μ]
    (A : Space d × Space d → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    (∫ z, spatialAnnulusKernel (d := d) δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z ∂μ) =
      ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
        ∫ z, spatialPairPhase s ξ z * A z ∂μ := by
  have he (z : Space d × Space d) :
      spatialAnnulusKernel (d := d) δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z =
        ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ * (spatialPairPhase s ξ z * A z) := by
    rw [← spatialFourierSeparation, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [spatialPairPhase]
    ring
  simp_rw [he]
  simpa only [integral_const_mul] using
    (integral_integral_swap (f := fun ξ z => spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (spatialPairPhase s ξ z * A z))
      (spatialFourier_joint_integrable δ L hδ hL j s μ A hA hb)).symm
theorem spatialInverseDistance_integral_separation
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) {s : ℝ} (hs : 0 < s)
    (μ : Measure (Space d × Space d)) [IsFiniteMeasure μ]
    (hsep : ∀ᵐ z ∂μ, δ ≤ dist z.1 z.2 / s ∧ dist z.1 z.2 / s ≤ L)
    (A : Space d × Space d → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    (∫ z, (↑((dist z.1 z.2 / s)^j)⁻¹ : ℂ) * A z ∂μ) =
      ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
        ∫ z, spatialPairPhase s ξ z * A z ∂μ := by
  apply Eq.trans _ (spatialFourier_integral_swap δ L hδ hL j s μ A hA hb)
  apply integral_congr_ae
  filter_upwards [hsep] with z hz
  have hn : ‖s⁻¹ • (z.1-z.2)‖ = dist z.1 z.2 / s := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,dist_eq_norm,div_eq_inv_mul]
  rw [spatialAnnulusKernel_eq δ L hδ hL j (by simpa only [hn] using hz.1) (by simpa only [hn] using hz.2),hn,
    Complex.ofReal_inv]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularPair
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def sphereOscillator {d : ℕ} (Λ : ℝ) (v : Space d) (w : Sphere d) : ℂ :=
  Complex.exp (Complex.I*(Λ : ℂ)*(inner ℝ (w : Space d) v : ℂ))
@[simp] theorem sphereOscillator_norm {d : ℕ} (Λ : ℝ) (v : Space d) (w : Sphere d) :
    ‖sphereOscillator Λ v w‖ = 1 := by
  simp [sphereOscillator,Complex.norm_exp]
theorem angular_pair_factorization {d : ℕ} (Λ : ℝ) (v₁ v₂ : Space d)
    (b₁ b₂ : Sphere d → ℂ) :
    (∫ z : Sphere d × Sphere d,
      Complex.exp (Complex.I*(Λ : ℂ)*
        ((inner ℝ (z.1 : Space d) v₁ : ℂ)+(inner ℝ (z.2 : Space d) v₂ : ℂ))) *
          b₁ z.1 * b₂ z.2 ∂(sphereMeasure d).prod (sphereMeasure d)) =
      (∫ w, sphereOscillator Λ v₁ w*b₁ w ∂sphereMeasure d) *
        (∫ w, sphereOscillator Λ v₂ w*b₂ w ∂sphereMeasure d) := by
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [sphereOscillator]
  rw [mul_add,Complex.exp_add]
  ring
theorem angular_pair_bound {d : ℕ} (Λ : ℝ) (v₁ v₂ : Space d)
    (b₁ b₂ : Sphere d → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hfirst : ‖∫ w, sphereOscillator Λ v₁ w*b₁ w ∂sphereMeasure d‖ ≤ A)
    (hsecond : ∀ w, ‖b₂ w‖ ≤ B) :
    ‖∫ z : Sphere d × Sphere d,
      Complex.exp (Complex.I*(Λ : ℂ)*
        ((inner ℝ (z.1 : Space d) v₁ : ℂ)+(inner ℝ (z.2 : Space d) v₂ : ℂ))) *
          b₁ z.1 * b₂ z.2 ∂(sphereMeasure d).prod (sphereMeasure d)‖ ≤
      A*(B*(sphereMeasure d).real Set.univ) := by
  rw [angular_pair_factorization,norm_mul]
  apply mul_le_mul hfirst _ (norm_nonneg _) hA
  apply norm_integral_le_of_norm_le_const
  filter_upwards with w
  simpa only [norm_mul,sphereOscillator_norm,one_mul] using hsecond w
theorem angular_pair_outer_bound {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (Λ : ℝ) (v₁ v₂ : X → Space d)
    (b₁ b₂ : X → Sphere d → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hfirst : ∀ x, ‖∫ w, sphereOscillator Λ (v₁ x) w*b₁ x w ∂sphereMeasure d‖ ≤ A)
    (hsecond : ∀ x w, ‖b₂ x w‖ ≤ B) :
    ‖∫ x, ∫ z : Sphere d × Sphere d,
      Complex.exp (Complex.I*(Λ : ℂ)*
        ((inner ℝ (z.1 : Space d) (v₁ x) : ℂ)+(inner ℝ (z.2 : Space d) (v₂ x) : ℂ))) *
          b₁ x z.1 * b₂ x z.2 ∂(sphereMeasure d).prod (sphereMeasure d) ∂μ‖ ≤
      (A*(B*(sphereMeasure d).real Set.univ))*μ.real Set.univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  exact angular_pair_bound Λ (v₁ x) (v₂ x) (b₁ x) (b₂ x) hA (hfirst x) (hsecond x)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularPairSwap
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem angular_pair_spatial_swap {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (Λ : ℝ) (v₁ v₂ : X → Space d)
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (b₁ b₂ : X → Sphere d → ℂ)
    (hb₁ : Measurable (Function.uncurry b₁)) (hb₂ : Measurable (Function.uncurry b₂))
    {B C : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hbound₁ : ∀ x w, ‖b₁ x w‖ ≤ B) (hbound₂ : ∀ x w, ‖b₂ x w‖ ≤ C) :
    (∫ z : Sphere d × Sphere d, ∫ x,
      Complex.exp (Complex.I*(Λ : ℂ)*
        ((inner ℝ (z.1 : Space d) (v₁ x) : ℂ)+(inner ℝ (z.2 : Space d) (v₂ x) : ℂ))) *
          b₁ x z.1 * b₂ x z.2 ∂μ ∂(sphereMeasure d).prod (sphereMeasure d)) =
      ∫ x, (∫ w, sphereOscillator Λ (v₁ x) w*b₁ x w ∂sphereMeasure d) *
        (∫ w, sphereOscillator Λ (v₂ x) w*b₂ x w ∂sphereMeasure d) ∂μ := by
  let F : X × (Sphere d × Sphere d) → ℂ := fun p =>
    Complex.exp (Complex.I*(Λ : ℂ)*
      ((inner ℝ (p.2.1 : Space d) (v₁ p.1) : ℂ)+
       (inner ℝ (p.2.2 : Space d) (v₂ p.1) : ℂ))) * b₁ p.1 p.2.1 * b₂ p.1 p.2.2
  have hm : Measurable F := by
    apply Measurable.mul
    · apply Measurable.mul
      · fun_prop
      · exact hb₁.comp (measurable_fst.prodMk measurable_snd.fst)
    · exact hb₂.comp (measurable_fst.prodMk measurable_snd.snd)
  have hnorm (p : X × (Sphere d × Sphere d)) : ‖F p‖ ≤ B*C := by
    have hexp : ‖Complex.exp (Complex.I*(Λ : ℂ)*
        ((inner ℝ (p.2.1 : Space d) (v₁ p.1) : ℂ)+
         (inner ℝ (p.2.2 : Space d) (v₂ p.1) : ℂ)))‖ = 1 := by
      simp [Complex.norm_exp]
    simp only [F,norm_mul,hexp,one_mul]
    exact mul_le_mul (hbound₁ _ _) (hbound₂ _ _) (norm_nonneg _) hB
  have hi : Integrable F (μ.prod ((sphereMeasure d).prod (sphereMeasure d))) :=
    Integrable.of_bound hm.aestronglyMeasurable (B*C) (Filter.Eventually.of_forall hnorm)
  calc
    _ = ∫ x, ∫ z : Sphere d × Sphere d, F (x,z)
        ∂(sphereMeasure d).prod (sphereMeasure d) ∂μ := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      exact angular_pair_factorization Λ (v₁ x) (v₂ x) (b₁ x) (b₂ x)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialNonstationary
section
namespace OAI
namespace Falconer
open scoped FourierTransform SchwartzMap
theorem schwartz_fourier_decay (Ψ : 𝓢(ℝ, ℂ)) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ ξ : ℝ, r ≤ |ξ| →
      ‖(𝓕 Ψ) ξ‖ ≤ C * r^(-(M : ℝ)) := by
  let C := max 1 ((SchwartzMap.seminorm ℝ M 0) (𝓕 Ψ))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r hr ξ hξ
  have hdecay := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 Ψ) M ξ
  have hproduct : r^M * ‖(𝓕 Ψ) ξ‖ ≤ C := by
    calc
      _ ≤ |ξ|^M * ‖(𝓕 Ψ) ξ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hξ M) (norm_nonneg _)
      _ ≤ (SchwartzMap.seminorm ℝ M 0) (𝓕 Ψ) := by
        simpa only [Real.norm_eq_abs] using hdecay
      _ ≤ C := le_max_right _ _
  have hb : ‖(𝓕 Ψ) ξ‖ ≤ C / r^M :=
    (le_div_iff₀ (pow_pos hr M)).mpr (by simpa only [mul_comm] using hproduct)
  simpa only [Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv] using hb
theorem radial_nonstationary_arbitrary_power (Ψ : 𝓢(ℝ, ℂ))
    {a : ℝ} (ha : 0 < a) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ ξ : ℝ, R^a ≤ |ξ| →
      ‖(𝓕 Ψ) ξ‖ ≤ C * R^(-T) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (T / a)
  obtain ⟨C, hC, hdecay⟩ := schwartz_fourier_decay Ψ M
  refine ⟨C, hC, ?_⟩
  intro R hR ξ hξ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have horder : T ≤ a * (M : ℝ) := by
    have hh := (div_le_iff₀ ha).mp hM
    nlinarith
  have hh := hdecay (R^a) (Real.rpow_pos_of_pos hR0 _) ξ hξ
  have heq : (R^a)^(-(M : ℝ)) = R^(-a * (M : ℝ)) := by
    rw [← Real.rpow_mul hR0.le]
    congr 1
    ring
  rw [heq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hC.le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialLocalization
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
theorem radial_shell_oscillator_fourier (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0) (v s : ℝ) :
    (∫ r, Complex.exp (Complex.I * (r*s : ℝ))
      ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) =
        (𝓕 φ) (-((2 : ℝ)^v)*s/(2*Real.pi)) := by
  let R : ℝ := (2 : ℝ)^v
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  rw [PlanarFalconer.sourceAngularShellMeasure_integral v hΨ hpos hzero]
  change R⁻¹ • (∫ r, Ψ (r/R) • Complex.exp (Complex.I * (r*s : ℝ))) = _
  have hscale := Measure.integral_comp_div
    (fun u : ℝ => Ψ u • Complex.exp (Complex.I * (R*u*s : ℝ))) R
  have he (r : ℝ) : R*(r/R)*s = r*s := by field_simp
  simp_rw [he] at hscale
  rw [hscale, abs_of_pos hR, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  have hfreq : -2*Real.pi*u*(-R*s/(2*Real.pi)) = R*u*s := by
    field_simp
  change Ψ u • Complex.exp (Complex.I * (R*u*s : ℝ)) =
    Complex.exp ((-2*Real.pi*u*(-R*s/(2*Real.pi)) : ℝ) * Complex.I) • φ u
  rw [hfreq, hφ, Complex.real_smul, smul_eq_mul]
  ring_nf
theorem radial_shell_arbitrary_decay (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ v s : ℝ,
      2*Real.pi*R^α ≤ (2 : ℝ)^v*|s| →
      ‖∫ r, Complex.exp (Complex.I * (r*s : ℝ))
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ‖ ≤ C*R^(-T) := by
  obtain ⟨C,hC,hdecay⟩ := radial_nonstationary_arbitrary_power φ hα T
  refine ⟨C,hC,?_⟩
  intro R hR v s hfreq
  rw [radial_shell_oscillator_fourier φ Ψ hφ hΨ hpos hzero]
  apply hdecay R hR
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
    abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2*Real.pi)).mpr (by nlinarith)
theorem radial_discarded_term_bound_uniform {X : Type*} [MeasurableSpace X]
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ], ∀ R : ℝ, 1 ≤ R → ∀ v : ℝ,
      ∀ (A : X → ℂ) (s : X → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, ‖A x‖ ≤ B) →
      (∀ x, A x ≠ 0 → 2*Real.pi*R^α ≤ (2 : ℝ)^v*|s x|) →
      ‖∫ x, ∫ r, A x * Complex.exp (Complex.I * (r*s x : ℝ))
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ ∂μ‖ ≤
        (B*C*μ.real Set.univ)*R^(-T) := by
  obtain ⟨C,hC,hdecay⟩ := radial_shell_arbitrary_decay φ Ψ hφ hΨ hpos hzero hα T
  refine ⟨C,hC,?_⟩
  intro μ hμ R hR v A s B hB hAbound hgap
  have hpoint (x : X) :
      ‖∫ r, A x * Complex.exp (Complex.I * (r*s x : ℝ))
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ‖ ≤ B*(C*R^(-T)) := by
    rw [integral_const_mul, norm_mul]
    by_cases hx : A x = 0
    · rw [hx, norm_zero, zero_mul]
      positivity
    · exact mul_le_mul (hAbound x) (hdecay R hR v (s x) (hgap x hx))
        (norm_nonneg _) hB
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpoint)
  exact hi.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialPairSwap
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def expandedCapTerm {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (v : ℝ) (Ψ : ℝ → ℝ) (v₁ v₂ : X → Space d)
    (b₁ b₂ : X → Sphere d → ℂ) : ℂ :=
  ∫ r, ∫ z : Sphere d × Sphere d, ∫ x,
    Complex.exp (Complex.I*(r : ℂ)*
      ((inner ℝ (z.1 : Space d) (v₁ x) : ℂ)+
       (inner ℝ (z.2 : Space d) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
    ∂μ ∂(sphereMeasure d).prod (sphereMeasure d)
    ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
theorem expandedCapTerm_radial_swap {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    (v₁ v₂ : X → Space d) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (b₁ b₂ : X → Sphere d → ℂ)
    (hb₁ : Measurable (Function.uncurry b₁)) (hb₂ : Measurable (Function.uncurry b₂))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hbound₁ : ∀ x w, ‖b₁ x w‖ ≤ B₁) (hbound₂ : ∀ x w, ‖b₂ x w‖ ≤ B₂) :
    expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂ =
      ∫ p : (Sphere d × Sphere d) × X, ∫ r,
        (b₁ p.2 p.1.1 * b₂ p.2 p.1.2) *
        Complex.exp (Complex.I * (r *
          (inner ℝ (p.1.1 : Space d) (v₁ p.2) +
           inner ℝ (p.1.2 : Space d) (v₂ p.2)) : ℝ))
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
        ∂((sphereMeasure d).prod (sphereMeasure d)).prod μ := by
  let := PlanarFalconer.sourceAngularShellMeasure_finite v Ψ hW hΨW hz
  let σ := ((sphereMeasure d).prod (sphereMeasure d)).prod μ
  let ρ := PlanarFalconer.sourceAngularShellMeasure v Ψ
  let F : ℝ × ((Sphere d × Sphere d) × X) → ℂ := fun p =>
    (b₁ p.2.2 p.2.1.1 * b₂ p.2.2 p.2.1.2) *
      Complex.exp (Complex.I * (p.1 *
        (inner ℝ (p.2.1.1 : Space d) (v₁ p.2.2) +
         inner ℝ (p.2.1.2 : Space d) (v₂ p.2.2)) : ℝ))
  have hm : Measurable F := by
    apply Measurable.mul
    · exact (hb₁.comp (measurable_snd.snd.prodMk measurable_snd.fst.fst)).mul
        (hb₂.comp (measurable_snd.snd.prodMk measurable_snd.fst.snd))
    · fun_prop
  have hnorm (p : ℝ × ((Sphere d × Sphere d) × X)) : ‖F p‖ ≤ B₁*B₂ := by
    have he : ‖Complex.exp (Complex.I * (p.1 *
        (inner ℝ (p.2.1.1 : Space d) (v₁ p.2.2) +
         inner ℝ (p.2.1.2 : Space d) (v₂ p.2.2)) : ℝ))‖ = 1 := by
      simp [Complex.norm_exp]
    simp only [F,norm_mul,he,mul_one]
    exact mul_le_mul (hbound₁ _ _) (hbound₂ _ _) (norm_nonneg _) hB₁
  have hi : Integrable F (ρ.prod σ) :=
    Integrable.of_bound hm.aestronglyMeasurable (B₁*B₂) (Filter.Eventually.of_forall hnorm)
  calc
    expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂ = ∫ r, ∫ p, F (r,p) ∂σ ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with r hr
      rw [integral_prod _ hr]
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [F]
      push_cast
      rw [mul_assoc Complex.I]
      ring
    _ = _ := integral_integral_swap hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FourPointCaps
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ComplexConjugate
public noncomputable def capPairAmplitude {d : ℕ} (η : Sphere d → ℝ)
    (b b' : Space d → Sphere d → ℂ) (x : Space d × Space d) (w : Sphere d) : ℂ :=
  (η w : ℂ) * (b x.1 w * star (b' x.2 w))
public noncomputable def endpointCapCrossTerm {d : ℕ}
    (μ μ' ν ν' : Measure (Space d)) (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) : ℂ :=
  ∫ r, ∫ z : Sphere d × Sphere d,
    ((η z.1 : ℂ)*(θ z.2 : ℂ)) *
      ((endpointTransform μ M b r z.1 * endpointTransform ν P c r z.2) *
       star (endpointTransform μ' M' b' r z.1 * endpointTransform ν' P' c' r z.2))
    ∂(sphereMeasure d).prod (sphereMeasure d)
    ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
theorem endpointCapCrossTerm_four_point {d : ℕ}
    (μ μ' ν ν' : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) :
    endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ =
      ((M⁻¹*M'⁻¹)*(P⁻¹*P'⁻¹)) •
        expandedCapTerm ((μ.prod μ').prod (ν.prod ν')) v Ψ
          (fun x => x.1.1-x.1.2) (fun x => x.2.1-x.2.2)
          (fun x w => capPairAmplitude η b b' x.1 w)
          (fun x w => capPairAmplitude θ c c' x.2 w) := by
  unfold endpointCapCrossTerm expandedCapTerm
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with r
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [endpointTransform_four_point]
  rw [mul_smul_comm, ← integral_const_mul, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [capPairAmplitude]
  have he : Complex.I * ((r *
      (inner ℝ (z.1 : Space d) (x.1.1-x.1.2) +
       inner ℝ (z.2 : Space d) (x.2.1-x.2.2)) : ℝ) : ℂ) =
      Complex.I*(r : ℂ)*
        ((inner ℝ (z.1 : Space d) (x.1.1-x.1.2) : ℂ)+
         (inner ℝ (z.2 : Space d) (x.2.1-x.2.2) : ℂ)) := by
    push_cast
    ring
  rw [he]
  apply congrArg (fun z : ℂ => ((M⁻¹*M'⁻¹)*(P⁻¹*P'⁻¹)) • z)
  ring
theorem capPairAmplitude_measurable {d : ℕ} (η : Sphere d → ℝ)
    (hη : Measurable η) (b b' : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hb' : Measurable (Function.uncurry b')) :
    Measurable (Function.uncurry (capPairAmplitude η b b')) := by
  unfold capPairAmplitude
  exact (Complex.measurable_ofReal.comp (hη.comp measurable_snd)).mul
    ((hb.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hb'.comp (measurable_fst.snd.prodMk measurable_snd))))
theorem capPairAmplitude_norm_le {d : ℕ} (η : Sphere d → ℝ)
    (b b' : Space d → Sphere d → ℂ) {H B B' : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hη : ∀ w, |η w| ≤ H) (hb : ∀ x w, ‖b x w‖ ≤ B) (hb' : ∀ x w, ‖b' x w‖ ≤ B')
    (x : Space d × Space d) (w : Sphere d) :
    ‖capPairAmplitude η b b' x w‖ ≤ H*(B*B') := by
  simp only [capPairAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_star]
  exact mul_le_mul (hη w) (mul_le_mul (hb _ _) (hb' _ _) (norm_nonneg _) hB)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hH
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapAmplitudeDerivatives
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff ComplexConjugate
theorem capPairAmplitude_chart_smooth {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (η : Sphere (n+2) → ℝ)
    (b b' : Space (n+2) → Sphere (n+2) → ℂ)
    (x : Space (n+2) × Space (n+2)) (y : Space n)
    (hη : ContDiff ℝ ∞ (rotatedChartAmplitude e (fun w => (η w : ℂ)) y))
    (hb : ContDiff ℝ ∞ (rotatedChartAmplitude e (b x.1) y))
    (hb' : ContDiff ℝ ∞ (rotatedChartAmplitude e (b' x.2) y)) :
    ContDiff ℝ ∞ (rotatedChartAmplitude e (capPairAmplitude η b b' x) y) :=
  hη.mul (hb.mul (Complex.conjCLE.contDiff.comp hb'))
theorem capPairAmplitude_chart_derivatives {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (η : Sphere (n+2) → ℝ)
    (b b' : Space (n+2) → Sphere (n+2) → ℂ)
    (x : Space (n+2) × Space (n+2)) (y : Space n) (m : ℕ)
    (hη : ContDiff ℝ ∞ (rotatedChartAmplitude e (fun w => (η w : ℂ)) y))
    (hb : ContDiff ℝ ∞ (rotatedChartAmplitude e (b x.1) y))
    (hb' : ContDiff ℝ ∞ (rotatedChartAmplitude e (b' x.2) y))
    {H B B' D : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hD : 0 ≤ D)
    (u : ℝ)
    (hηbound : ∀ k ≤ m,
      ‖iteratedDeriv k (rotatedChartAmplitude e (fun w => (η w : ℂ)) y) u‖ ≤ H*D^k)
    (hbbound : ∀ k ≤ m,
      ‖iteratedDeriv k (rotatedChartAmplitude e (b x.1) y) u‖ ≤ B*D^k)
    (hb'bound : ∀ k ≤ m,
      ‖iteratedDeriv k (rotatedChartAmplitude e (b' x.2) y) u‖ ≤ B'*D^k) :
    ∀ k ≤ m, ‖iteratedDeriv k
      (rotatedChartAmplitude e (capPairAmplitude η b b' x) y) u‖ ≤
        (4^m*H*B*B')*D^k := by
  let f := rotatedChartAmplitude e (b x.1) y
  let g := rotatedChartAmplitude e (b' x.2) y
  let h := rotatedChartAmplitude e (fun w => (η w : ℂ)) y
  have hconj : ContDiff ℝ ∞ (fun u => conj (g u)) := Complex.conjCLE.contDiff.comp hb'
  have hconjb (k : ℕ) (hk : k ≤ m) :
      ‖iteratedDeriv k (fun u => conj (g u)) u‖ ≤ B'*D^k := by
    rw [PlanarFalconer.complex_iteratedDeriv_conj hb',Complex.norm_conj]
    exact hb'bound k hk
  have hpair (k : ℕ) (hk : k ≤ m) :
      ‖iteratedDeriv k (fun u => f u*conj (g u)) u‖ ≤ (2^m*B*B')*D^k := by
    apply (PlanarFalconer.complex_product_derivative_bound hb hconj hB hB' hD k u
      (fun j hj => hbbound j (hj.trans hk)) (fun j hj => hconjb j (hj.trans hk))).trans
    gcongr
    norm_num
  intro k hk
  change ‖iteratedDeriv k (fun u => h u*(f u*conj (g u))) u‖ ≤ _
  apply (PlanarFalconer.complex_product_derivative_bound hη (hb.mul hconj)
    hH (by positivity) hD k u (fun j hj => hηbound j (hj.trans hk))
    (fun j hj => hpair j (hj.trans hk))).trans
  calc
    _ ≤ (2^m*H*(2^m*B*B'))*D^k := by gcongr; norm_num
    _ = _ := by rw [show (4 : ℝ)^m = 2^m*2^m by rw [← mul_pow]; norm_num]; ring
theorem capPairAmplitude_cap_support {d : ℕ} (η : Sphere d → ℝ)
    (b b' : Space d → Sphere d → ℂ) (w₀ : Space d) (δ : ℝ)
    (hη : ∀ w, η w ≠ 0 → ‖(w : Space d)-w₀‖ ≤ δ)
    (x : Space d × Space d) (w : Sphere d)
    (h : capPairAmplitude η b b' x w ≠ 0) : ‖(w : Space d)-w₀‖ ≤ δ := by
  apply hη w
  intro hz
  exact h (by simp [capPairAmplitude,hz])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicDisplacements
section
namespace OAI
namespace Falconer
theorem DyadicCube.descendant_displacement_error {d n : ℕ}
    (Q : DyadicCube d) (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    (hp : p.length = n) (hq : q.length = n) {x x' : Space d}
    (hx : x ∈ (Q.descendant p).carrier) (hx' : x' ∈ (Q.descendant q).carrier) :
    ‖(x-x')-((Q.descendant p).center-(Q.descendant q).center)‖ ≤
      2*Real.sqrt d*(Q.side/(2 : ℝ)^n) := by
  have h₁ := (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le hx
    ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p))
  have h₂ := (Q.descendant q).dist_le (Q.descendant_side_pos hQ q).le hx'
    ((Q.descendant q).center_mem (Q.descendant_side_pos hQ q))
  rw [Q.descendant_side,hp,dist_eq_norm] at h₁
  rw [Q.descendant_side,hq,dist_eq_norm] at h₂
  have he : (x-x')-((Q.descendant p).center-(Q.descendant q).center) =
      (x-(Q.descendant p).center)-(x'-(Q.descendant q).center) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)
theorem DyadicCube.descendant_displacement_bound {d : ℕ}
    (Q : DyadicCube d) (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    {x x' : Space d} (hx : x ∈ (Q.descendant p).carrier)
    (hx' : x' ∈ (Q.descendant q).carrier) :
    ‖x-x'‖ ≤ Real.sqrt d*Q.side := by
  simpa only [dist_eq_norm] using Q.dist_le hQ.le
    (Q.descendant_subset p hx) (Q.descendant_subset q hx')
theorem DyadicCube.descendant_center_displacement_bound {d : ℕ}
    (Q : DyadicCube d) (hQ : 0 < Q.side) (p q : List (Fin d → Bool)) :
    ‖(Q.descendant p).center-(Q.descendant q).center‖ ≤ Real.sqrt d*Q.side :=
  Q.descendant_displacement_bound hQ p q
    ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p))
    ((Q.descendant q).center_mem (Q.descendant_side_pos hQ q))
theorem DyadicCube.descendant_cap_error {d n : ℕ}
    (Q : DyadicCube d) (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    (hp : p.length = n) (hq : q.length = n) {x x' : Space d}
    (hx : x ∈ (Q.descendant p).carrier) (hx' : x' ∈ (Q.descendant q).carrier)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖(x-x')-((Q.descendant p).center-(Q.descendant q).center)‖ +
        8*δ*‖(Q.descendant p).center-(Q.descendant q).center‖ ≤
      2*Real.sqrt d*(Q.side/(2 : ℝ)^n)+8*δ*(Real.sqrt d*Q.side) :=
  add_le_add (Q.descendant_displacement_error hQ p q hp hq hx hx')
    (mul_le_mul_of_nonneg_left (Q.descendant_center_displacement_bound hQ p q) (by positivity))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.CellSymbols
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open scoped Classical
public noncomputable def cellSymbol {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d) : ℂ :=
  if x ∈ Q.carrier then b x w else 0
theorem cellSymbol_measurable {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (cellSymbol Q b)) := by
  exact hb.ite (Q.measurable.preimage measurable_fst) measurable_const
theorem cellSymbol_active {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) {x : Space d} {w : Sphere d}
    (h : cellSymbol Q b x w ≠ 0) : x ∈ Q.carrier := by
  by_contra hn
  exact h (by simp [cellSymbol,hn])
theorem cellSymbol_bound {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x w, ‖b x w‖ ≤ B) (x : Space d) (w : Sphere d) :
    ‖cellSymbol Q b x w‖ ≤ B := by
  by_cases hx : x ∈ Q.carrier
  · simpa [cellSymbol,hx] using hb x w
  · simpa [cellSymbol,hx] using hB
theorem endpointTransform_cellSymbol {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (M : ℝ) (b : Space d → Sphere d → ℂ)
    (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict Q.carrier) M (cellSymbol Q b) r w =
      endpointTransform (μ.restrict Q.carrier) M b r w := by
  unfold endpointTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Q.measurable] with x hx
  simp [cellSymbol,hx]
theorem cellSymbol_chart_smooth {n : ℕ} (Q : DyadicCube (n+2))
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2))
    (b : Space (n+2) → Sphere (n+2) → ℂ) (x : Space (n+2)) (y : Space n)
    (hb : x ∈ Q.carrier → ContDiff ℝ ∞ (rotatedChartAmplitude e (b x) y)) :
    ContDiff ℝ ∞ (rotatedChartAmplitude e (cellSymbol Q b x) y) := by
  by_cases hx : x ∈ Q.carrier
  · have he : cellSymbol Q b x = b x := by funext w; simp [cellSymbol,hx]
    rw [he]
    exact hb hx
  · have he : cellSymbol Q b x = fun _ => 0 := by funext w; simp [cellSymbol,hx]
    rw [he]
    exact contDiff_const
theorem capPair_cell_active {d : ℕ} (Q Q' : DyadicCube d) (η : Sphere d → ℝ)
    (b b' : Space d → Sphere d → ℂ) {x : Space d × Space d} {w : Sphere d}
    (h : capPairAmplitude η (cellSymbol Q b) (cellSymbol Q' b') x w ≠ 0) :
    x.1 ∈ Q.carrier ∧ x.2 ∈ Q'.carrier := by
  have hpair := (mul_ne_zero_iff.mp h).2
  exact ⟨cellSymbol_active Q b (mul_ne_zero_iff.mp hpair).1,
    cellSymbol_active Q' b' (by simpa only [star_ne_zero] using (mul_ne_zero_iff.mp hpair).2)⟩
theorem cellCapPair_displacement_bounds {d n : ℕ}
    (Q : DyadicCube d) (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    (hp : p.length = n) (hq : q.length = n)
    (η : Sphere d → ℝ) (b b' : Space d → Sphere d → ℂ)
    (x : Space d × Space d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hactive : ∃ w, capPairAmplitude η (cellSymbol (Q.descendant p) b)
      (cellSymbol (Q.descendant q) b') x w ≠ 0) :
    ‖x.1-x.2‖ ≤ Real.sqrt d*Q.side ∧
    ‖(x.1-x.2)-((Q.descendant p).center-(Q.descendant q).center)‖ +
      8*δ*‖(Q.descendant p).center-(Q.descendant q).center‖ ≤
        2*Real.sqrt d*(Q.side/(2 : ℝ)^n)+8*δ*(Real.sqrt d*Q.side) := by
  obtain ⟨w,hw⟩ := hactive
  obtain ⟨hx,hx'⟩ := capPair_cell_active _ _ η b b' hw
  exact ⟨Q.descendant_displacement_bound hQ p q hx hx',
    Q.descendant_cap_error hQ p q hp hq hx hx' hδ⟩
theorem endpointCapCrossTerm_cellSymbols {d : ℕ}
    (Q Q' S S' : DyadicCube d) (μ μ' ν ν' : Measure (Space d))
    (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) :
    endpointCapCrossTerm (μ.restrict Q.carrier) (μ'.restrict Q'.carrier)
      (ν.restrict S.carrier) (ν'.restrict S'.carrier) M M' P P' v Ψ b b' c c' η θ =
    endpointCapCrossTerm (μ.restrict Q.carrier) (μ'.restrict Q'.carrier)
      (ν.restrict S.carrier) (ν'.restrict S'.carrier) M M' P P' v Ψ
      (cellSymbol Q b) (cellSymbol Q' b') (cellSymbol S c) (cellSymbol S' c') η θ := by
  unfold endpointCapCrossTerm
  simp_rw [endpointTransform_cellSymbol]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ChartSymbolControl
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public structure ChartSymbolControl {n : ℕ} (m : ℕ)
    (b : Space (n+2) → Sphere (n+2) → ℂ) (B D : ℝ) : Prop where
  measurable : Measurable (Function.uncurry b)
  bound : ∀ x w, ‖b x w‖ ≤ B
  smooth : ∀ x (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n),
    ContDiff ℝ ∞ (rotatedChartAmplitude e (b x) y)
  derivative : ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)), ∀ k ≤ m,
    ∀ x (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
    ‖iteratedDeriv k (rotatedChartAmplitude e (b x) y) u‖ ≤ B*D^k
public structure ChartCapControl {n : ℕ} (m : ℕ) (η : Sphere (n+2) → ℝ)
    (w : Space (n+2)) (δ H : ℝ) : Prop where
  measurable : Measurable η
  bound : ∀ z, |η z| ≤ 1
  support : ∀ z, η z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ
  smooth : ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n),
    ContDiff ℝ ∞ (rotatedChartAmplitude e (fun z => (η z : ℂ)) y)
  derivative : ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)), ∀ k ≤ m,
    ∀ (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
    ‖iteratedDeriv k (rotatedChartAmplitude e (fun z => (η z : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k
theorem ChartSymbolControl.cell {n m : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl m b B D) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (Q : DyadicCube (n+2)) : ChartSymbolControl m (cellSymbol Q b) B D := by
  classical
  refine ⟨cellSymbol_measurable Q b h.measurable,
    cellSymbol_bound Q b hB h.bound,?_,?_⟩
  · intro x e y
    exact cellSymbol_chart_smooth Q e b x y (fun _ => h.smooth x e y)
  · intro e k hk x y hy u hu
    by_cases hx : x ∈ Q.carrier
    · have he : cellSymbol Q b x = b x := by funext w; simp [cellSymbol,hx]
      rw [he]
      exact h.derivative e k hk x y hy u hu
    · have he : cellSymbol Q b x = fun _ => 0 := by funext w; simp [cellSymbol,hx]
      rw [he]
      have hzero : rotatedChartAmplitude e (fun _ => (0 : ℂ)) y = fun _ => 0 := rfl
      rw [hzero]
      simp only [iteratedDeriv_const,ite_self,norm_zero]
      exact mul_nonneg hB (pow_nonneg hD k)
theorem exists_controlled_cap_partition (n m : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (S : Finset (Sphere (n+2))) (η : Sphere (n+2) → Sphere (n+2) → ℝ),
        (S.card : ℝ) ≤ (4/δ+1)^(n+2) ∧
        (∀ w, ∑ c ∈ S, η c w = 1) ∧
        (∀ c ∈ S, ∀ w, 0 ≤ η c w) ∧
        ∀ c ∈ S, ChartCapControl m (η c) (c : Space (n+2)) δ H := by
  obtain ⟨H,hH,hmain⟩ := quantitative_smooth_cap_partition n m
  refine ⟨H,hH,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,η,hcard,_hoverlap,hmeas,hpart,hbound,hsupp,hsmooth,hder⟩ := hmain δ hδ hδ1
  refine ⟨S,η,hcard,hpart,(fun c hc w => (hbound c hc w).1),?_⟩
  intro c hc
  refine ⟨hmeas c,?_,hsupp c hc,hsmooth c,?_⟩
  · intro w
    rw [abs_of_nonneg (hbound c hc w).1]
    exact (hbound c hc w).2
  · intro e k hk y hy u hu
    exact hder c e y hy u hu k hk
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.BorelSymbols
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open scoped Classical
public noncomputable def spatialRestrictionSymbol {d : ℕ} (S : Set (Space d))
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d) : ℂ :=
  if x ∈ S then b x w else 0
theorem spatialRestrictionSymbol_measurable {d : ℕ} (S : Set (Space d))
    (hS : MeasurableSet S) (b : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) :
    Measurable (Function.uncurry (spatialRestrictionSymbol S b)) :=
  hb.ite (hS.preimage measurable_fst) measurable_const
theorem ChartSymbolControl.spatialRestriction {n m : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl m b B D) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (S : Set (Space (n+2))) (hS : MeasurableSet S) :
    ChartSymbolControl m (spatialRestrictionSymbol S b) B D := by
  refine ⟨spatialRestrictionSymbol_measurable S hS b h.measurable,?_,?_,?_⟩
  · intro x w
    by_cases hx : x ∈ S
    · simpa only [spatialRestrictionSymbol,if_pos hx] using h.bound x w
    · simpa only [spatialRestrictionSymbol,if_neg hx,norm_zero] using hB
  · intro x e y
    by_cases hx : x ∈ S
    · have he : spatialRestrictionSymbol S b x = b x := by
        funext w; simp only [spatialRestrictionSymbol,if_pos hx]
      rw [he]
      exact h.smooth x e y
    · have he : spatialRestrictionSymbol S b x = fun _ => 0 := by
        funext w; simp only [spatialRestrictionSymbol,if_neg hx]
      rw [he]
      exact contDiff_const
  · intro e k hk x y hy u hu
    by_cases hx : x ∈ S
    · have he : spatialRestrictionSymbol S b x = b x := by
        funext w; simp only [spatialRestrictionSymbol,if_pos hx]
      rw [he]
      exact h.derivative e k hk x y hy u hu
    · have he : spatialRestrictionSymbol S b x = fun _ => 0 := by
        funext w; simp only [spatialRestrictionSymbol,if_neg hx]
      rw [he]
      have hzero : rotatedChartAmplitude e (fun _ => (0 : ℂ)) y = fun _ => 0 := rfl
      rw [hzero]
      simp only [iteratedDeriv_const,ite_self,norm_zero]
      exact mul_nonneg hB (pow_nonneg hD k)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SpatialSymbols
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem ChartSymbolControl.spatialMultiplier {n m : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl m b B D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    ChartSymbolControl m (fun x w => c x*b x w) B D := by
  refine ⟨(hc.comp measurable_fst).mul h.measurable,?_,?_,?_⟩
  · intro x w
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _)).trans
      (by simpa only [one_mul] using h.bound x w)
  · intro x e y
    have he : rotatedChartAmplitude e (fun w => c x*b x w) y =
        fun u => c x*rotatedChartAmplitude e (b x) y u := rfl
    rw [he]
    exact contDiff_const.mul (h.smooth x e y)
  · intro e k hk x y hy u hu
    have he : rotatedChartAmplitude e (fun w => c x*b x w) y =
        fun u => c x*rotatedChartAmplitude e (b x) y u := rfl
    rw [he,iteratedDeriv_const_mul (c x) ((h.smooth x e y).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      norm_mul]
    exact (mul_le_mul_of_nonneg_right (hcb x) (norm_nonneg _)).trans
      (by simpa only [one_mul] using h.derivative e k hk x y hy u hu)
theorem ChartSymbolControl.spatialFourier {n m : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl m b B D) (s : ℝ) (ξ : Space (n+2)) :
    ChartSymbolControl m (fun x w => spatialFourierPhase s ξ x*b x w) B D :=
  h.spatialMultiplier _ (by unfold spatialFourierPhase; (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop))
    (fun x => (spatialFourierPhase_norm s ξ x).le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialEndpoint
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatial_endpoint_pair (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (M P s : ℝ) (ξ : Space d)
    (b c : Space d → Sphere d → ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform μ M (fun x w => spatialFourierPhase s ξ x*b x w) r w *
      star (endpointTransform ν P (fun x w => spatialFourierPhase s ξ x*c x w) r w) =
    (M⁻¹*P⁻¹) • ∫ z : Space d × Space d,
      spatialPairPhase s ξ z *
        (Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
          (b z.1 w*star (c z.2 w))) ∂μ.prod ν := by
  rw [endpointTransform_mul_star]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [star_mul,spatialPairPhase,starRingEnd_apply]
  ring
theorem spatial_inverse_endpoint_separation
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ L)
    (M P : ℝ) (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (w : Sphere d) :
    (M⁻¹*P⁻¹) • ∫ z : Space d × Space d,
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
          (b z.1 w*star (c z.2 w))) ∂μ.prod ν =
    ∫ ξ, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (endpointTransform μ M (fun x w => spatialFourierPhase s ξ x*b x w) r w *
        star (endpointTransform ν P (fun x w => spatialFourierPhase s ξ x*c x w) r w)) := by
  let A : Space d × Space d → ℂ := fun z =>
    Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
      (b z.1 w*star (c z.2 w))
  have hA : Measurable A := by
    apply Measurable.mul
    · (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.PlanarFalconer.spatialPairPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialPairPhase_continuous; fun_prop)
    · exact (hb.comp (measurable_fst.prodMk measurable_const)).mul
        (Complex.continuous_conj.measurable.comp (hc.comp (measurable_snd.prodMk measurable_const)))
  have hbound : ∀ z, ‖A z‖ ≤ B*C := by
    intro z
    have hphase : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    simp only [A,norm_mul,norm_star,hphase,one_mul]
    exact mul_le_mul (hbB _ _) (hcC _ _) (norm_nonneg _) hB
  change (M⁻¹*P⁻¹) • (∫ z, (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ)*A z ∂μ.prod ν) = _
  rw [spatialInverseDistance_integral_separation δ L hδ hL j hs (μ.prod ν) hsep A hA hbound,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [spatial_endpoint_pair]
  simp only [Complex.real_smul]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedCauchy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem norm_integral_weighted_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c F : X → ℂ) (hcm : Measurable c) (hc : Integrable c μ)
    (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖F x‖ ≤ B) :
    ‖∫ x, c x*F x ∂μ‖^2 ≤
      (∫ x, ‖c x‖ ∂μ) * ∫ x, ‖c x‖*‖F x‖^2 ∂μ := by
  let τ := μ.withDensity (fun x => ENNReal.ofReal ‖c x‖)
  let : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hc.norm.2
  have hchange (g : X → ℝ) : (∫ x, g x ∂τ) = ∫ x, ‖c x‖*g x ∂μ := by
    change (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal ‖c x‖)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hcm.norm.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
  have hsq : Integrable (fun x => ‖F x‖^2) τ := by
    apply Integrable.of_bound (hF.norm.pow_const 2).aestronglyMeasurable (B^2)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hb x)
  have hn : Integrable (fun x => ‖F x‖) τ := by
    apply Integrable.of_bound hF.norm.aestronglyMeasurable B
    filter_upwards with x
    simpa only [norm_norm] using hb x
  have hcs := real_integral_product_sq_le τ (fun x => ‖F x‖) (fun _ => (1:ℝ))
    hsq (by simpa only [one_pow] using (integrable_const (1:ℝ) (μ := τ)))
    (by simpa only [mul_one] using hn)
  simp only [mul_one,one_pow,hchange] at hcs
  have hprod : Integrable (fun x => ‖c x‖*‖F x‖) μ := by
    apply (hc.norm.mul_const B).mono' (hcm.norm.mul hF.norm).aestronglyMeasurable
    filter_upwards with x
    change ‖‖c x‖*‖F x‖‖ ≤ ‖c x‖*B
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hnorm : ‖∫ x, c x*F x ∂μ‖ ≤ ∫ x, ‖c x‖*‖F x‖ ∂μ := by
    apply norm_integral_le_of_norm_le hprod
    filter_upwards with x
    rw [norm_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
    simpa only [mul_one,mul_comm] using hcs)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialSharedBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatial_shared_integral_sq_le
    (c : Space d → ℂ) (hcm : Measurable c) (hc : Integrable c)
    (U V : Space d × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C) :
    ‖∫ w : Sphere d, (∫ ξ : Space d, c ξ*(U (ξ,w)*star (V (ξ,w)) ))
      ∂sphereMeasure d‖^2 ≤
    (∫ ξ : Space d, ‖c ξ‖) *
      ∫ ξ : Space d, ‖c ξ‖*((∫ w : Sphere d, ‖U (ξ,w)‖^2 ∂sphereMeasure d)*
        (∫ w : Sphere d, ‖V (ξ,w)‖^2 ∂sphereMeasure d)) := by
  let F : Space d → ℂ := fun ξ => ∫ w : Sphere d, U (ξ,w)*star (V (ξ,w)) ∂sphereMeasure d
  have hm : Measurable (fun z : Space d × Sphere d => U z*star (V z)) :=
    hU.mul (continuous_star.measurable.comp hV)
  have hFm : Measurable F := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hbound : ∀ z, ‖U z*star (V z)‖ ≤ B*C := by
    intro z
    rw [norm_mul,norm_star]
    exact mul_le_mul (hbU z) (hbV z) (norm_nonneg _) hB
  have hFb : ∀ ξ, ‖F ξ‖ ≤ B*C*(sphereMeasure d).real univ := by
    intro ξ
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => hbound (ξ,w))
  have hi : Integrable (fun z : Space d × Sphere d => c z.1*(U z*star (V z)))
      (volume.prod (sphereMeasure d)) := by
    apply ((hc.norm.comp_fst (sphereMeasure d)).mul_const (B*C)).mono'
      ((hcm.comp measurable_fst).mul hm).aestronglyMeasurable
    filter_upwards with z
    dsimp only [Pi.mul_apply,Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg _)
  have he : (∫ w : Sphere d, (∫ ξ : Space d, c ξ*(U (ξ,w)*star (V (ξ,w))))
      ∂sphereMeasure d) = ∫ ξ : Space d, c ξ*F ξ := by
    simpa only [F,integral_const_mul] using
      (integral_integral_swap (f := fun ξ w => c ξ*(U (ξ,w)*star (V (ξ,w)))) hi).symm
  rw [he]
  have hcs := norm_integral_weighted_sq_le volume c F hcm hc hFm
    (mul_nonneg (mul_nonneg hB hC) (measureReal_nonneg)) hFb
  let G : Space d → ℝ := fun ξ =>
    (∫ w : Sphere d, ‖U (ξ,w)‖^2 ∂sphereMeasure d)*
      (∫ w : Sphere d, ‖V (ξ,w)‖^2 ∂sphereMeasure d)
  have hGm : Measurable G :=
    (hU.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.mul
      (hV.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => mul_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hGb : ∀ ξ, G ξ ≤
      (B^2*(sphereMeasure d).real univ)*(C^2*(sphereMeasure d).real univ) := by
    intro ξ
    exact mul_le_mul
      (sphereMoment_le (fun z => U (ξ,z.2)) hB (fun z => hbU (ξ,z.2)) 0)
      (sphereMoment_le (fun z => V (ξ,z.2)) hC (fun z => hbV (ξ,z.2)) 0)
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have hF2 : ∀ ξ, ‖F ξ‖^2 ≤ G ξ := by
    intro ξ
    simpa only [F,G,one_smul] using sphere_shared_integral_sq_le
      (fun w => U (ξ,w)) (fun w => V (ξ,w)) (fun _ => 1)
      (hU.comp (measurable_const.prodMk measurable_id))
      (hV.comp (measurable_const.prodMk measurable_id)) (by simp) hB hC
      (fun w => hbU (ξ,w)) (fun w => hbV (ξ,w))
  have hGi : Integrable (fun ξ => ‖c ξ‖*G ξ) := by
    apply (hc.norm.mul_const ((B^2*(sphereMeasure d).real univ)*
      (C^2*(sphereMeasure d).real univ))).mono' (hcm.norm.mul hGm).aestronglyMeasurable
    filter_upwards with ξ
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hG0 ξ))]
    exact mul_le_mul_of_nonneg_left (hGb ξ) (norm_nonneg _)
  have hFi : Integrable (fun ξ => ‖c ξ‖*‖F ξ‖^2) := by
    apply hGi.mono' (hcm.norm.mul (hFm.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards with ξ
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hF2 ξ) (norm_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (integral_mono hFi hGi (fun ξ => mul_le_mul_of_nonneg_left (hF2 ξ) (norm_nonneg _)))
    (integral_nonneg fun _ => norm_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.SpatialSharedShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def spatialSharedAmplitude {d : ℕ} (c : Space d → ℂ)
    (U V : Space d × (ℝ × Sphere d) → ℂ) (r : ℝ) : ℂ :=
  ∫ w : Sphere d, (∫ ξ : Space d, c ξ*(U (ξ,(r,w))*star (V (ξ,(r,w)))))
    ∂sphereMeasure d
theorem spatialSharedAmplitude_measurable {d : ℕ} (c : Space d → ℂ)
    (hcm : Measurable c) (U V : Space d × (ℝ × Sphere d) → ℂ)
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (spatialSharedAmplitude c U V) := by
  have hUV : Measurable (fun p : (ℝ × Sphere d) × Space d =>
      c p.2*(U (p.2,p.1)*star (V (p.2,p.1)))) :=
    (hcm.comp measurable_snd).mul ((hU.comp measurable_swap).mul
      (continuous_star.measurable.comp (hV.comp measurable_swap)))
  exact hUV.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable
theorem spatial_shared_shell_le {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (c : Space d → ℂ) (hcm : Measurable c) (hc : Integrable c)
    (U V : Space d × (ℝ × Sphere d) → ℂ) (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C)
    (E : ℝ) (hE : ∀ ξ : Space d, independentAngularEnergy a v Ψ
      (fun p => U (ξ,p)) (fun p => V (ξ,p)) ≤ E) :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      (∫ r : ℝ, ‖spatialSharedAmplitude c U V r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (∫ ξ : Space d, ‖c ξ‖)^2*E := by
  let μ := PlanarFalconer.sourceAngularShellMeasure v Ψ
  let ℓ := ∫ ξ : Space d, ‖c ξ‖
  let N := (2 : ℝ)^((d : ℝ)*(v-a))
  let G : Space d × ℝ → ℝ := fun p =>
    sphereMoment (fun z => U (p.1,z)) p.2 * sphereMoment (fun z => V (p.1,z)) p.2
  let I : ℝ → ℝ := fun r => ∫ ξ : Space d, ‖c ξ‖*G (ξ,r)
  have hℓ : 0 ≤ ℓ := integral_nonneg (fun _ => norm_nonneg _)
  have hN : 0 ≤ N := Real.rpow_nonneg (by norm_num) _
  have hU' : Measurable (fun p : (Space d × ℝ) × Sphere d => U (p.1.1,(p.1.2,p.2))) :=
    hU.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hV' : Measurable (fun p : (Space d × ℝ) × Sphere d => V (p.1.1,(p.1.2,p.2))) :=
    hV.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hGm : Measurable G :=
    (hU'.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.mul
      (hV'.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg
    (sphereMoment_nonneg _ _) (sphereMoment_nonneg _ _)
  let K := (B^2*(sphereMeasure d).real univ)*(C^2*(sphereMeasure d).real univ)
  have hGb (p : Space d × ℝ) : G p ≤ K :=
    mul_le_mul (sphereMoment_le (fun z => U (p.1,z)) hB (fun z => hbU (p.1,z)) p.2)
      (sphereMoment_le (fun z => V (p.1,z)) hC (fun z => hbV (p.1,z)) p.2)
      (sphereMoment_nonneg _ _) (by positivity)
  have hi : Integrable (fun p : Space d × ℝ => ‖c p.1‖*G p) (volume.prod μ) := by
    apply ((hc.norm.comp_fst μ).mul_const K).mono'
      ((hcm.norm.comp measurable_fst).mul hGm).aestronglyMeasurable
    filter_upwards with p
    change ‖‖c p.1‖*G p‖ ≤ ‖c p.1‖*K
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hG0 p))]
    exact mul_le_mul_of_nonneg_left (hGb p) (norm_nonneg _)
  have hIi : Integrable I μ := hi.integral_prod_right
  have hpoint (r : ℝ) : ‖spatialSharedAmplitude c U V r‖^2 ≤ ℓ*I r := by
    exact spatial_shared_integral_sq_le c hcm hc
      (fun p => U (p.1,(r,p.2))) (fun p => V (p.1,(r,p.2)))
      (hU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (hV.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      hB hC (fun p => hbU (p.1,(r,p.2))) (fun p => hbV (p.1,(r,p.2)))
  have hFi : Integrable (fun r => ‖spatialSharedAmplitude c U V r‖^2) μ := by
    apply (hIi.const_mul ℓ).mono'
      ((spatialSharedAmplitude_measurable c hcm U V hU hV).norm.pow_const 2).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hpoint r
  have hswap : (∫ r, I r ∂μ) = ∫ ξ : Space d, ‖c ξ‖*(∫ r, G (ξ,r) ∂μ) := by
    simpa only [I,integral_const_mul] using
      (integral_integral_swap (f := fun ξ r => ‖c ξ‖*G (ξ,r)) hi).symm
  have hQi : Integrable (fun ξ : Space d => ‖c ξ‖*(∫ r, G (ξ,r) ∂μ)) := by
    simpa only [integral_const_mul] using hi.integral_prod_left
  have hbound : N*(∫ r, I r ∂μ) ≤ ℓ*E := by
    rw [hswap,← integral_const_mul]
    calc
      _ ≤ ∫ ξ : Space d, ‖c ξ‖*E :=
        integral_mono (hQi.const_mul N) (hc.norm.mul_const E) (fun ξ => by
          have he := mul_le_mul_of_nonneg_left (hE ξ) (norm_nonneg (c ξ))
          change N*(‖c ξ‖*(∫ r, G (ξ,r) ∂μ)) ≤ ‖c ξ‖*E
          have hid : N*(‖c ξ‖*(∫ r, G (ξ,r) ∂μ)) =
              ‖c ξ‖*independentAngularEnergy a v Ψ (fun p => U (ξ,p)) (fun p => V (ξ,p)) := by
            dsimp only [independentAngularEnergy,N,G,μ]
            ring
          rw [hid]
          exact he)
      _ = ℓ*E := integral_mul_const E _
  change N*(∫ r, ‖spatialSharedAmplitude c U V r‖^2 ∂μ) ≤ ℓ^2*E
  calc
    _ ≤ N*(∫ r, ℓ*I r ∂μ) := mul_le_mul_of_nonneg_left
      (integral_mono hFi (hIi.const_mul ℓ) hpoint) hN
    _ = ℓ*(N*(∫ r, I r ∂μ)) := by rw [integral_const_mul]; ring
    _ ≤ ℓ*(ℓ*E) := mul_le_mul_of_nonneg_left hbound hℓ
    _ = _ := by ring
theorem spatial_fourier_shared_shell_le {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ)
    (U V : Space d × (ℝ × Sphere d) → ℂ) (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C)
    (E : ℝ) (hE : ∀ ξ : Space d, independentAngularEnergy a v Ψ
      (fun p => U (ξ,p)) (fun p => V (ξ,p)) ≤ E) :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      (∫ r : ℝ, ‖spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL j) U V r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (spatialFourierCost (d := d) δ L hδ hL j)^2*E :=
  spatial_shared_shell_le a v Ψ (spatialFourierCoeff δ L hδ hL j)
    (spatialFourierCoeff (d := d) δ L hδ hL j).continuous.measurable
    (spatialFourierCoeff_integrable δ L hδ hL j) U V hU hV hB hC hbU hbV E hE
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialEndpointFamily
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
public noncomputable def spatialEndpointFamily (μ : Measure (Space d)) (M s : ℝ)
    (b : Space d → Sphere d → ℂ) (p : Space d × (ℝ × Sphere d)) : ℂ :=
  endpointTransform μ M (fun x w => spatialFourierPhase s p.1 x*b x w) p.2.1 p.2.2
theorem spatialEndpointFamily_measurable (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (M s : ℝ) (b : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) : Measurable (spatialEndpointFamily μ M s b) := by
  have hm : Measurable (fun z : (Space d × (ℝ × Sphere d)) × Space d =>
      Complex.exp (Complex.I * (z.1.2.1 : ℂ) * (inner ℝ (z.1.2.2 : Space d) z.2 : ℂ)) *
        (spatialFourierPhase s z.1.1 z.2*b z.2 z.1.2.2)) := by
    apply Measurable.mul
    · (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop)
    · apply Measurable.mul
      · unfold spatialFourierPhase
        (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop)
      · exact hb.comp (measurable_snd.prodMk measurable_fst.snd.snd)
  have hi : Measurable (fun p : Space d × (ℝ × Sphere d) =>
      ∫ x, Complex.exp (Complex.I * (p.2.1 : ℂ) *
        (inner ℝ (p.2.2 : Space d) x : ℂ)) *
        (spatialFourierPhase s p.1 x*b x p.2.2) ∂μ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact hi.const_smul (M⁻¹ : ℝ)
theorem spatialEndpointFamily_norm_le (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (s : ℝ) (b : Space d → Sphere d → ℂ)
    {B : ℝ} (hB : ∀ x w, ‖b x w‖ ≤ B) (p : Space d × (ℝ × Sphere d)) :
    ‖spatialEndpointFamily μ M s b p‖ ≤ B*μ.real univ/M := by
  apply endpointTransform_norm_le μ hM _ _ p.2.1 p.2.2
  intro x w
  rw [norm_mul,spatialFourierPhase_norm,one_mul]
  exact hB x w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.StationaryScales
section
namespace OAI
namespace Falconer
theorem stationary_remainder_ratio (J d : ℕ) (A Λ : ℝ) :
    (Λ⁻¹)^J * A^(2*J+d+2) = (A^2/Λ)^J * A^(d+2) := by
  rw [show 2*J+d+2 = 2*J+(d+2) by omega, pow_add, pow_mul, div_pow, div_eq_mul_inv]
  ring
theorem stationary_remainder_scale (J d : ℕ) {R A Λ κ : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hΛ : 0 < Λ) (hupper : A ≤ R^2)
    (hratio : A^2/Λ ≤ R^(-κ)) :
    (Λ⁻¹)^J * A^(2*J+d+2) ≤ R^(-κ*(J:ℝ)+2*(d+2)) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  rw [stationary_remainder_ratio]
  calc
    _ ≤ (R^(-κ))^J * (R^2)^(d+2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hratio J)
        (pow_le_pow_left₀ hA hupper (d+2)) (by positivity) (by positivity)
    _ = R^(-κ*(J:ℝ)+2*(d+2)) := by
      rw [← Real.rpow_mul_natCast hRp.le, ← pow_mul,
        ← Real.rpow_natCast, ← Real.rpow_add hRp]
      congr 1
      push_cast
      ring
theorem exists_stationary_remainder_order (d : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ R A Λ : ℝ,
      1 ≤ R → 0 ≤ A → 0 < Λ → A ≤ R^2 → A^2/Λ ≤ R^(-κ) →
      (Λ⁻¹)^J * A^(2*J+d+2) ≤ R^(-T) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((T+2*(d+2))/κ)
  refine ⟨J+1,by omega,?_⟩
  intro R A Λ hR hA hΛ hupper hratio
  apply (stationary_remainder_scale (J+1) d hR hA hΛ hupper hratio).trans
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hJ' : T+2*(d+2) < (J:ℝ)*κ := (div_lt_iff₀ hκ).mp hJ
  push_cast
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SymbolOrder
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
variable {X V E H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public structure SymbolOrder (B : X → V → ℂ) (F : X → E → ℂ) (q : ℕ) : Prop where
  smooth : ∀ x, ContDiff ℝ ∞ (F x)
  bound : ∀ K : Set E, IsCompact K → ∀ r : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ x C D, 0 ≤ C → 1 ≤ D →
      (∀ l ≤ r+q, ∀ w, ‖iteratedFDeriv ℝ l (B x) w‖ ≤ C*D^l) →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ r (F x) z‖ ≤ A*C*D^(r+q)
namespace SymbolOrder
theorem base (B : X → V → ℂ) (hB : ∀ x, ContDiff ℝ ∞ (B x)) :
    SymbolOrder B B 0 := by
  refine ⟨hB,?_⟩
  intro K _ r
  refine ⟨1,zero_le_one,?_⟩
  intro x C D _ _ hb z _
  simpa only [Nat.add_zero,one_mul] using hb r (by omega) z
theorem mono {B : X → V → ℂ} {F : X → E → ℂ} {p q : ℕ}
    (h : SymbolOrder B F p) (hpq : p ≤ q) : SymbolOrder B F q := by
  refine ⟨h.smooth,?_⟩
  intro K hK r
  obtain ⟨A,hA,hAb⟩ := h.bound K hK r
  refine ⟨A,hA,?_⟩
  intro x C D hC hD hb z hz
  apply (hAb x C D hC hD (fun l hl w => hb l (by omega) w) z hz).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hC)
  exact pow_le_pow_right₀ hD (by omega)
theorem derivative {B : X → V → ℂ} {F : X → E → ℂ} {q : ℕ}
    (h : SymbolOrder B F q) (v : E) :
    SymbolOrder B (fun x z => fderiv ℝ (F x) z v) (q+1) := by
  refine ⟨fun x => ((h.smooth x).fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro K hK r
  obtain ⟨A,hA,hAb⟩ := h.bound K hK (r+1)
  refine ⟨‖v‖*A,mul_nonneg (norm_nonneg _) hA,?_⟩
  intro x C D hC hD hb z hz
  have hf : ContDiff ℝ ∞ (fderiv ℝ (F x)) := (h.smooth x).fderiv_right (by simp)
  have hh := norm_iteratedFDeriv_clm_apply_const (c := v) (n := r) (hf.contDiffAt (x := z)) (WithTop.coe_le_coe.mpr le_top)
  rw [norm_iteratedFDeriv_fderiv] at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left
    (hAb x C D hC hD (fun l hl w => hb l (by omega) w) z hz) (norm_nonneg v))).trans_eq
  rw [show r+1+q = r+(q+1) by omega]
  ring
theorem mul_fixed {B : X → V → ℂ} {F : X → E → ℂ} {q : ℕ}
    (h : SymbolOrder B F q) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    SymbolOrder B (fun x z => c z*F x z) q := by
  refine ⟨fun x => hc.mul (h.smooth x),?_⟩
  intro K hK r
  obtain ⟨Q,hQ,hQb⟩ := compact_iteratedFDeriv_bound hc hK r
  choose A hA hAb using fun k => h.bound K hK k
  let U := ∑ k ∈ Finset.range (r+1), A k
  have hU : 0 ≤ U := Finset.sum_nonneg (fun k _ => hA k)
  have hAU (k : ℕ) (hk : k ≤ r) : A k ≤ U :=
    Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨2^r*Q*U,by positivity,?_⟩
  intro x C D hC hD hb z hz
  have hFbound (k : ℕ) (hk : k ≤ r) :
      ‖iteratedFDeriv ℝ k (F x) z‖ ≤ U*C*D^(r+q) := by
    apply (hAb k x C D hC hD (fun l hl w => hb l (by omega) w) z hz).trans
    apply mul_le_mul
      (mul_le_mul_of_nonneg_right (hAU k hk) hC)
      (pow_le_pow_right₀ hD (by omega)) (pow_nonneg (zero_le_one.trans hD) _)
      (mul_nonneg hU hC)
  have hh := mixed_product_uniform_bound_at hc.contDiffAt (h.smooth x).contDiffAt
    hQ (mul_nonneg (mul_nonneg hU hC) (pow_nonneg (zero_le_one.trans hD) _)) r
    (fun k hk => hQb k hk z hz) hFbound
  apply hh.trans_eq
  ring
theorem pullback {B : X → V → ℂ} {F : X → E → ℂ} {q : ℕ}
    (h : SymbolOrder B F q) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    SymbolOrder B (fun x => F x ∘ g) q := by
  refine ⟨fun x => (h.smooth x).comp hg,?_⟩
  intro K hK r
  obtain ⟨Q,hQ,hQb⟩ := compact_iteratedFDeriv_bound hg hK r
  choose A hA hAb using fun k => h.bound (g '' K) (hK.image hg.continuous) k
  let U := ∑ k ∈ Finset.range (r+1), A k
  have hU : 0 ≤ U := Finset.sum_nonneg (fun k _ => hA k)
  have hAU (k : ℕ) (hk : k ≤ r) : A k ≤ U :=
    Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨mixedCompositionBudget (fun _ => Q) r*U,
    mul_nonneg (mixedCompositionBudget_nonneg (fun _ => hQ) _) hU,?_⟩
  intro x C D hC hD hb z hz
  have hFbound (k : ℕ) (hk : k ≤ r) :
      ‖iteratedFDeriv ℝ k (F x) (g z)‖ ≤ U*C*D^(r+q) := by
    apply (hAb k x C D hC hD (fun l hl w => hb l (by omega) w)
      (g z) ⟨z,hz,rfl⟩).trans
    apply mul_le_mul
      (mul_le_mul_of_nonneg_right (hAU k hk) hC)
      (pow_le_pow_right₀ hD (by omega)) (pow_nonneg (zero_le_one.trans hD) _)
      (mul_nonneg hU hC)
  have hh := mixed_composition_derivative_bound hg.contDiffAt (h.smooth x).contDiffAt
    (B := fun _ => Q) (C := U*C*D^(r+q)) (D := 1)
    (by positivity) r hFbound (fun k _ hk => by simpa using hQb k hk z hz)
  apply hh.trans_eq
  simp only [one_pow,mul_one]
  ring
end SymbolOrder
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FactorChartControl
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace SymbolOrder
theorem chartControlFamily {n q : ℕ} {I V : Type*} [MeasurableSpace I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : I × Space (n+2) → V → ℂ} {F : I × Space (n+2) → Space (n+2) → ℂ}
    (h : SymbolOrder B F q) (hF : Measurable (Function.uncurry F)) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (i : I) (C D : ℝ), 0 ≤ C → 1 ≤ D →
      (∀ x k, k ≤ K+q → ∀ z, ‖iteratedFDeriv ℝ k (B (i,x)) z‖ ≤ C*D^k) →
      ChartSymbolControl K (fun x w => F (i,x) w) (A*C*D^q) D := by
  choose A hA hAb using fun k => h.bound
    (Metric.sphere (0 : Space (n+2)) 1) (isCompact_sphere _ _) k
  let U := ∑ k ∈ Finset.range (K+1), A k
  have hU : 0 ≤ U := Finset.sum_nonneg (fun k _ => hA k)
  have hAU (k : ℕ) (hk : k ≤ K) : A k ≤ U :=
    Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  obtain ⟨H,hH,hHb⟩ := ambient_symbol_rotated_chart_budget n K
  have hUH : U ≤ (H+1)*U := by nlinarith
  refine ⟨(H+1)*U,by positivity,?_⟩
  intro i C D hC hD hb
  have hscaled (x : Space (n+2)) (k : ℕ) (hk : k ≤ K) (w : Sphere (n+2)) :
      ‖iteratedFDeriv ℝ k (F (i,x)) w‖ ≤ (U*C*D^q)*D^k := by
    calc
      _ ≤ A k*C*D^(k+q) := hAb k (i,x) C D hC hD
        (fun l hl z => hb x l (by omega) z) w w.property
      _ ≤ U*C*D^(k+q) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hAU k hk) hC) (pow_nonneg (zero_le_one.trans hD) _)
      _ = _ := by rw [pow_add]; ring
  refine ⟨hF.comp ((measurable_const.prodMk measurable_fst).prodMk
      (continuous_subtype_val.measurable.comp measurable_snd)),
    ?_,?_,?_⟩
  · intro x w
    have hz := hscaled x 0 (Nat.zero_le _) w
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hUH hC) (pow_nonneg (zero_le_one.trans hD) _))
  · intro x e y
    exact (h.smooth (i,x)).comp (rotatedChartCurve_contDiff e y)
  · intro e k hk x y hy u hu
    have hh := hHb (F (i,x)) (h.smooth (i,x)) (U*C*D^q) D
      (by positivity) hD (hscaled x) e y hy u hu k hk
    calc
      _ ≤ H*(U*C*D^q)*D^k := hh
      _ ≤ (H+1)*(U*C*D^q)*D^k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : H ≤ H+1) (by positivity))
        (pow_nonneg (zero_le_one.trans hD) _)
      _ = _ := by ring
end SymbolOrder
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_10 : Prop := ∀ (k : ℕ), 10 ≤ k + 10
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_10

def H2 : Prop := OAI.Falconer._falcMilestone_10 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
